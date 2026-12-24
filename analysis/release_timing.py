"""Measure released native operations in nanoseconds and actual CPU core cycles."""

from __future__ import annotations

import argparse
import dataclasses
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import sys
import tempfile
import time
import zipfile

from analysis.platform_metadata import platform_document as _platform_document, processor_document as _processor_document

ROOT = Path(__file__).resolve().parent.parent


def _digest_output(value) -> str:
    digest = hashlib.sha256()

    def update(item):
        if isinstance(item, bytes):
            digest.update(b"bytes")
            digest.update(len(item).to_bytes(8, "little"))
            digest.update(item)
        elif isinstance(item, (tuple, list)):
            digest.update(b"sequence")
            digest.update(len(item).to_bytes(4, "little"))
            for element in item:
                update(element)
        elif isinstance(item, (bool, int)):
            digest.update(b"integer" + str(item).encode("ascii"))
        else:
            raise TypeError(f"unsupported timed output type: {type(item).__name__}")

    update(value)
    return digest.hexdigest()


def _lifecycle(
    common,
    kem,
    pke,
    bch,
    evaluation,
    iterations: int,
    warmup: int,
    counter,
    corpus_id: str | None = None,
    key_id: str | None = None,
) -> list:
    from vcb_kem.randomness import hash_h

    coins = pke.derive_coins(hash_h(b"ek", evaluation.ek), evaluation.message)
    secret = evaluation.dk[:kem.SECRET_BYTES]
    operations = [
        ("keygen", lambda: kem.keygen_deterministic(evaluation.d, evaluation.z), (evaluation.ek, evaluation.dk)),
        ("encaps", lambda: kem.encaps_deterministic(evaluation.ek, evaluation.message), (evaluation.valid_ciphertext, evaluation.valid_shared_key)),
        ("encrypt", lambda: pke.encrypt(evaluation.ek, evaluation.message, coins), evaluation.valid_ciphertext),
        ("decrypt", lambda: pke.decrypt(secret, evaluation.valid_ciphertext), evaluation.message),
        ("derive_coins", lambda: pke.derive_coins(hash_h(b"ek", evaluation.ek), evaluation.message), coins),
        ("derive_key", lambda: pke.derive_key(evaluation.message, evaluation.valid_ciphertext), evaluation.valid_shared_key),
        ("bch_encode", lambda: bch.encode_block(evaluation.message[:16]), bch.encode_block(evaluation.message[:16])),
    ]
    rng = random.Random(common.DEFAULT_SCHEDULE_SEED ^ 0x4C494645)
    for _ in range(warmup):
        order = list(range(len(operations)))
        rng.shuffle(order)
        for index in order:
            name, function, expected = operations[index]
            if function() != expected:
                raise RuntimeError(f"lifecycle warmup semantic failure: {name}")
    records = []
    sequence = 0
    for round_index in range(iterations):
        order = list(range(len(operations)))
        rng.shuffle(order)
        for order_index, index in enumerate(order):
            name, function, expected = operations[index]
            started_ns = time.perf_counter_ns()
            started_cycles = counter.read()
            output = function()
            cycles = counter.read() - started_cycles
            elapsed_ns = time.perf_counter_ns() - started_ns
            output_ok = output == expected
            fixture_id = (
                f"{key_id}:lifecycle:{name}"
                if key_id is not None
                else None
            )
            records.append(common.TimingRecord(
                measurement="lifecycle",
                category=name,
                block=None,
                round=round_index,
                order=order_index,
                sequence=sequence,
                elapsed_ns=elapsed_ns,
                semantic_check="exact deterministic native lifecycle output",
                output_ok=output_ok,
                output_sha256=_digest_output(output),
                expected_sha256=_digest_output(expected),
                operation_id=f"lifecycle:{fixture_id or name}",
                elapsed_cycles=cycles,
                corpus_id=corpus_id,
                key_id=key_id,
                fixture_id=fixture_id,
                round_id=(
                    f"{corpus_id}:lifecycle-round-{round_index:06d}"
                    if corpus_id is not None
                    else None
                ),
                stratum_id="lifecycle",
            ))
            sequence += 1
            if not output_ok:
                raise RuntimeError(f"lifecycle timed semantic failure: {name}")
    return records


def _validate_native_binding(
    archive: Path,
    module_name: str,
    module,
    metadata: dict[str, object],
) -> None:
    if metadata.get("module") != module_name:
        raise RuntimeError(f"native manifest module mismatch for {module_name}")
    binary = metadata.get("binary")
    target = metadata.get("target")
    loaded = metadata.get("loaded_binary")
    if not isinstance(binary, dict) or not isinstance(target, dict) or not isinstance(loaded, dict):
        raise RuntimeError(f"incomplete native binding metadata for {module_name}")
    expected_filename = f"{module_name}{target.get('ext_suffix')}"
    if binary.get("filename") != expected_filename:
        raise RuntimeError(f"native filename/ABI mismatch for {module_name}")
    expected_hash = binary.get("sha256")
    python_id = metadata.get("python_sha256")
    if not isinstance(expected_hash, str) or not isinstance(python_id, str):
        raise RuntimeError(f"incomplete native source binding for {module_name}")
    path = Path(loaded.get("path", "")).resolve()
    expected_directory = f"{module_name}-{python_id[:16]}-{expected_hash}"
    if (
        loaded.get("source") != "verified-per-user-copy"
        or path.name != expected_filename
        or path.parent.name != expected_directory
    ):
        raise RuntimeError(f"{module_name} was not loaded from its bound protected native copy")
    module_file = getattr(module, "__file__", None)
    if module_file is None or Path(module_file).resolve() != path:
        raise RuntimeError(f"actual native module path mismatch for {module_name}")
    actual_hash = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual_hash != expected_hash or loaded.get("sha256") != expected_hash:
        raise RuntimeError(f"actual loaded native hash mismatch for {module_name}")

    manifest_path = archive.parent / f"{module_name}.json"
    with zipfile.ZipFile(archive) as application:
        archived_manifest = application.read(f"vcb_kem/{module_name}.json")
    if manifest_path.read_bytes() != archived_manifest:
        raise RuntimeError(f"release and archived native manifests differ for {module_name}")
    if hashlib.sha256(archived_manifest).hexdigest() != metadata.get("manifest_sha256"):
        raise RuntimeError(f"loaded native manifest hash mismatch for {module_name}")
    manifest = json.loads(archived_manifest)
    for key in ("schema", "module", "target", "python_sha256", "source", "binary"):
        if manifest.get(key) != metadata.get(key):
            raise RuntimeError(f"loaded native manifest field mismatch for {module_name}: {key}")
    release_binary = archive.parent / expected_filename
    if hashlib.sha256(release_binary.read_bytes()).hexdigest() != expected_hash:
        raise RuntimeError(f"measured release native hash mismatch for {module_name}")


def expected_record_count(
    iterations: int = 128,
    lifecycle_iterations: int = 16,
    key_count: int = 2,
    messages_per_key: int = 1,
) -> int:
    from analysis import side_channel as common

    if any(isinstance(value, bool) or not isinstance(value, int) for value in (
        iterations, lifecycle_iterations, key_count, messages_per_key
    )):
        raise ValueError("release record-count parameters must be integers")
    if min(iterations, lifecycle_iterations, key_count, messages_per_key) < 1:
        raise ValueError("release record-count parameters must be positive")
    counts = common.release_operation_counts(key_count, messages_per_key)
    return iterations * (counts["bch_per_round"] + counts["decaps_per_round"]) + lifecycle_iterations * counts["lifecycle_operations"]


def expected_release_record_count(
    iterations: int = 128,
    lifecycle_iterations: int = 16,
    key_count: int = 2,
    messages_per_key: int = 1,
) -> int:
    return expected_record_count(iterations, lifecycle_iterations, key_count, messages_per_key)


def validate_report(
    document: dict[str, object],
    archive: Path | str | None = None,
    iterations: int | None = None,
    lifecycle_iterations: int | None = None,
    key_count: int | None = None,
    messages_per_key: int | None = None,
) -> dict[str, object]:
    schema = document.get("schema")
    if schema not in ("vcb-release-cpu-cycles-v1", "vcb-release-cpu-cycles-v2"):
        raise RuntimeError("unsupported release timing report schema")
    if document.get("passed") is not True:
        raise RuntimeError("release timing report did not pass its integrity checks")
    parameters = document.get("parameters")
    records = document.get("records")
    if not isinstance(parameters, dict) or not isinstance(records, list) or not records:
        raise RuntimeError("release timing report lacks parameters or records")
    actual_iterations = parameters.get("iterations_per_bch_and_decaps_category")
    actual_lifecycle = parameters.get("lifecycle_iterations_per_operation")
    if any(
        isinstance(value, bool) or not isinstance(value, int) or value < 1
        for value in (actual_iterations, actual_lifecycle)
    ):
        raise RuntimeError("release timing report has invalid iteration counts")
    if iterations is not None and actual_iterations != iterations:
        raise RuntimeError("release timing iteration count differs from the build request")
    if lifecycle_iterations is not None and actual_lifecycle != lifecycle_iterations:
        raise RuntimeError("release lifecycle iteration count differs from the build request")
    if schema == "vcb-release-cpu-cycles-v1":
        expected = 15 * actual_iterations + 7 * actual_lifecycle
        expected_counts = {
            "decode_block": 8 * actual_iterations,
            "decaps": 7 * actual_iterations,
            "lifecycle": 7 * actual_lifecycle,
        }
        expected_keys = 1
        expected_messages = 1
    else:
        from analysis import side_channel as common

        expected_keys = parameters.get("corpus_key_count")
        expected_messages = parameters.get("corpus_messages_per_key")
        expected = expected_record_count(
            actual_iterations,
            actual_lifecycle,
            expected_keys,
            expected_messages,
        )
        operation_counts = common.release_operation_counts(expected_keys, expected_messages)
        expected_counts = {
            "decode_block": operation_counts["bch_per_round"] * actual_iterations,
            "decaps": operation_counts["decaps_per_round"] * actual_iterations,
            "lifecycle": operation_counts["lifecycle_operations"] * actual_lifecycle,
        }
        if parameters.get("expected_records") != expected:
            raise RuntimeError("release timing report has an inconsistent expected record count")
    if key_count is not None and expected_keys != key_count:
        raise RuntimeError("release timing corpus key count differs from the build request")
    if messages_per_key is not None and expected_messages != messages_per_key:
        raise RuntimeError("release timing corpus message count differs from the build request")
    if len(records) != expected:
        raise RuntimeError(f"release timing report has {len(records)} records; expected {expected}")
    identities = set()
    operation_rounds = {}
    measurement_counts = {name: 0 for name in expected_counts}
    for record in records:
        if not isinstance(record, dict):
            raise RuntimeError("release timing record is not an object")
        measurement = record.get("measurement")
        if measurement not in expected_counts:
            raise RuntimeError("release timing record has an unknown measurement family")
        measurement_counts[measurement] += 1
        round_value = record.get("round")
        if isinstance(round_value, bool) or not isinstance(round_value, int) or round_value < 0:
            raise RuntimeError("release timing record has an invalid numeric round")
        if record.get("output_ok") is not True:
            raise RuntimeError("release timing record failed its output semantic check")
        for metric in ("elapsed_ns", "elapsed_cycles"):
            value = record.get(metric)
            if isinstance(value, bool) or not isinstance(value, int) or value < 0:
                raise RuntimeError(f"release timing record has invalid {metric}")
        operation = (measurement, record.get("category"), record.get("block"))
        if schema == "vcb-release-cpu-cycles-v2":
            for field in ("corpus_id", "key_id", "fixture_id", "round_id"):
                if not isinstance(record.get(field), str) or not record[field]:
                    raise RuntimeError(f"release timing record lacks {field}")
            if measurement == "decode_block":
                if not isinstance(record.get("block_id"), str) or not record["block_id"]:
                    raise RuntimeError("BCH timing record lacks block_id")
            identity = (
                measurement,
                record["fixture_id"],
                record["round_id"],
                record.get("block_id"),
            )
            if identity in identities:
                raise RuntimeError("duplicate release timing record identity")
            identities.add(identity)
            operation = (measurement, record["fixture_id"], record.get("block_id"))
        operation_rounds.setdefault(operation, []).append(round_value)
    if measurement_counts != expected_counts:
        raise RuntimeError("release timing family record counts are incomplete")
    for (measurement, _, _), rounds in operation_rounds.items():
        expected_round_count = actual_lifecycle if measurement == "lifecycle" else actual_iterations
        if len(rounds) != expected_round_count or set(rounds) != set(range(expected_round_count)):
            raise RuntimeError("release timing operation does not contain every expected round")
    if schema == "vcb-release-cpu-cycles-v2":
        fixtures = document.get("fixtures")
        if not isinstance(fixtures, dict) or fixtures.get("schema") != "vcb-kem-release-timing-corpus-v1":
            raise RuntimeError("release timing report lacks its versioned corpus document")
        if (
            fixtures.get("key_count") != expected_keys
            or fixtures.get("message_count") != expected_keys * expected_messages
        ):
            raise RuntimeError("release timing corpus input accounting is inconsistent")
        corpus_id = fixtures.get("corpus_id")
        if not isinstance(corpus_id, str) or any(
            record["corpus_id"] != corpus_id for record in records
        ):
            raise RuntimeError("release timing records are not bound to the documented corpus")
        actual_keys = {
            record["key_id"] for record in records
            if record["measurement"] in ("decode_block", "decaps")
        }
        if len(actual_keys) != expected_keys:
            raise RuntimeError("release records do not cover every corpus key")
        statistics = document.get("statistics")
        if not isinstance(statistics, dict):
            raise RuntimeError("release timing report lacks statistics")
        for family in ("bch", "pke_fo"):
            for metric in ("ns", "cycles"):
                result = statistics[family][metric]
                correction = result.get("multiple_comparison")
                control = result.get("positive_control")
                if not isinstance(correction, dict) or correction.get("preregistered") is not True:
                    raise RuntimeError("release statistics lack preregistered Holm correction")
                if (
                    not isinstance(control, dict)
                    or control.get("synthetic") is not True
                    or control.get("included_in_measured_records") is not False
                    or control.get("offset_recovered") is not True
                ):
                    raise RuntimeError("release statistics lack a valid synthetic offset positive control")
                accounting = result.get("input_accounting")
                if not isinstance(accounting, dict) or accounting.get("repeated_measurements_are_independent_inputs") is not False:
                    raise RuntimeError("release statistics misstate repeated-measurement independence")
        accounting = document.get("record_accounting")
        if (
            not isinstance(accounting, dict)
            or accounting.get("expected_records") != expected
            or accounting.get("actual_records") != len(records)
            or accounting.get("repeated_measurements_are_independent_inputs") is not False
        ):
            raise RuntimeError("release timing record accounting is incomplete")
    counter = document.get("counter")
    if (
        not isinstance(counter, dict)
        or counter.get("affinity_restored") is not True
        or counter.get("counter", {}).get("units") != "core_cycles"
    ):
        raise RuntimeError("release timing report lacks core-cycle or affinity integrity")
    if archive is not None:
        archive_path = Path(archive).resolve()
        archive_document = document.get("archive", {})
        if (
            Path(archive_document.get("path", "")).resolve() != archive_path
            or archive_document.get("sha256") != hashlib.sha256(archive_path.read_bytes()).hexdigest()
        ):
            raise RuntimeError("release timing report belongs to a different archive")
    return {
        "passed": True,
        "scope": "integrity and completeness only; not constant-time or memory-safety certification",
        "schema": schema,
        "records": len(records),
        "expected_records": expected,
        "key_count": expected_keys,
        "messages_per_key": expected_messages,
    }


def validate_release_report(
    document: dict[str, object],
    archive: Path | str | None = None,
    **expectations,
) -> dict[str, object]:
    return validate_report(document, archive, **expectations)


def measure(
    archive: Path,
    iterations: int,
    permutations: int,
    lifecycle_iterations: int,
    cpu=None,
    reduction_reason: str = "",
    corpus_seed: int = 0x56CB_0204,
    key_count: int = 2,
    messages_per_key: int = 1,
    bootstrap_resamples: int = 2000,
) -> dict[str, object]:
    from analysis import bch_native_timing as bch_timing
    from analysis import pke_native_timing as pke_timing
    from analysis import side_channel as common
    from analysis.cpu_cycles import CycleCounter
    from vcb_kem import bch, kem, pke
    from vcb_kem._native import native_metadata

    if min(iterations, permutations, lifecycle_iterations, bootstrap_resamples) < 1:
        raise ValueError("release timing iteration and resampling counts must be positive")
    archive = archive.resolve()
    wrappers = {"bch": bch, "pke": pke}
    module_names = {"bch": "_bch_native", "pke": "_pke_native"}
    native = {}
    for name, wrapper in wrappers.items():
        loaded = wrapper._native_module()
        metadata = native_metadata(loaded)
        _validate_native_binding(archive, module_names[name], loaded, metadata)
        native[name] = metadata
    started = time.perf_counter()
    corpus = common.build_release_corpus(corpus_seed, key_count, messages_per_key)
    representative = corpus.entries[0]
    evaluation = representative.evaluation
    with CycleCounter(cpu) as counter:
        bch_records = bch_timing.run_decode_measurements(
            corpus, iterations, 16, cycle_counter=counter
        )
        pke_records = pke_timing.run_decaps_measurements(
            corpus, iterations, 1, cycle_counter=counter
        )
        lifecycle_records = _lifecycle(
            common,
            kem,
            pke,
            bch,
            evaluation,
            lifecycle_iterations,
            1,
            counter,
            corpus.corpus_id,
            representative.key_id,
        )
        overhead = []
        for _ in range(64):
            before = counter.read()
            after = counter.read()
            overhead.append(after - before)
    counter_metadata = counter.metadata()
    counter_metadata["overhead"] = {
        "samples_core_cycles": overhead,
        "description": common.describe(overhead),
        "subtracted_from_operation_samples": False,
    }
    if not counter_metadata["affinity_restored"]:
        raise RuntimeError("CPU affinity was not restored after measurement")
    records = [*bch_records, *pke_records, *lifecycle_records]
    if not all(record.output_ok for record in records):
        raise RuntimeError("a release timing output failed its semantic check")
    loaded_after = {}
    for name, wrapper in wrappers.items():
        loaded = wrapper._native_module()
        metadata = native_metadata(loaded)
        _validate_native_binding(archive, module_names[name], loaded, metadata)
        loaded_after[name] = metadata["loaded_binary"]["sha256"]
    if loaded_after != {
        name: metadata["loaded_binary"]["sha256"] for name, metadata in native.items()
    }:
        raise RuntimeError("a native binary changed during measurement")
    source_paths = tuple(dict.fromkeys((*bch_timing.SOURCE_PATHS, *pke_timing.SOURCE_PATHS)))
    clock = time.get_clock_info("perf_counter")
    statistics = {
        "bch": {
            metric: bch_timing.build_statistics(
                bch_records,
                permutations,
                metric=f"elapsed_{metric}",
                bootstrap_resamples=bootstrap_resamples,
            )
            for metric in ("ns", "cycles")
        },
        "pke_fo": {
            metric: pke_timing.build_statistics(
                pke_records,
                permutations,
                metric=f"elapsed_{metric}",
                bootstrap_resamples=bootstrap_resamples,
            )
            for metric in ("ns", "cycles")
        },
        "lifecycle": {
            metric: {
                name: common.describe(
                    common._samples(
                        lifecycle_records,
                        "lifecycle",
                        name,
                        metric=f"elapsed_{metric}",
                    )
                )
                for name in (
                    "keygen",
                    "encaps",
                    "encrypt",
                    "decrypt",
                    "derive_coins",
                    "derive_key",
                    "bch_encode",
                )
            }
            for metric in ("ns", "cycles")
        },
    }
    expected = expected_record_count(
        iterations, lifecycle_iterations, key_count, messages_per_key
    )
    document = {
        "schema": "vcb-release-cpu-cycles-v2",
        "passed": True,
        "pass_meaning": "Exact outputs, expected record identities and counts, binary binding, and counter/affinity integrity passed; this is neither constant-time nor memory-safety certification.",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "archive": {"path": str(archive), "sha256": hashlib.sha256(archive.read_bytes()).hexdigest()},
        "native": native,
        "loaded_binary_sha256_after": loaded_after,
        "source_sha256": {
            path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
            for path in source_paths
        },
        "counter": counter_metadata,
        "environment": {
            "python": sys.version,
            "python_executable": sys.executable,
            "platform": _platform_document(),
            "machine": platform.machine(),
            "processor": _processor_document(),
            "command": shlex.join(getattr(sys, "orig_argv", [sys.executable] + sys.argv)),
            "cwd": os.getcwd(),
            "gc_enabled": __import__("gc").isenabled(),
        },
        "parameters": {
            "iterations_per_bch_and_decaps_category": iterations,
            "iteration_semantics": "The legacy iteration field is the number of rounds; every fixture/block operation occurs once per round, so categories with multiple fixtures have more raw samples.",
            "iterations_per_fixture_operation": iterations,
            "lifecycle_iterations_per_operation": lifecycle_iterations,
            "bch_warmup_rounds": 16,
            "decaps_and_lifecycle_warmup_rounds": 1,
            "permutations_per_comparison": permutations,
            "bootstrap_resamples_per_comparison": bootstrap_resamples,
            "schedule_seed": common.DEFAULT_SCHEDULE_SEED,
            "permutation_seed": common.DEFAULT_PERMUTATION_SEED,
            "corpus_seed": corpus_seed,
            "corpus_key_count": key_count,
            "corpus_messages_per_key": messages_per_key,
            "expected_records": expected,
            "schedule": "Each BCH or decapsulation fixture operation occurs once per family round; a fixed-seed shuffle permutes operation order within every round.",
            "reduction_reason": reduction_reason or None,
            "wall_seconds_including_fixture_setup_and_statistics": time.perf_counter() - started,
            "wall_clock": {
                "name": "time.perf_counter_ns",
                "implementation": clock.implementation,
                "monotonic": clock.monotonic,
                "adjustable": clock.adjustable,
                "resolution": clock.resolution,
            },
        },
        "fixtures": common.fixture_document(corpus),
        "record_accounting": {
            **common.timing_input_accounting(records),
            "expected_records": expected,
            "actual_records": len(records),
            "lifecycle_scope": "Lifecycle operations use only the recorded representative key; their rounds are not additional independent keys or messages.",
        },
        "statistics": statistics,
        "records": [dataclasses.asdict(record) for record in records],
        "limitations": [
            "Core cycles are measured with the recorded target OS API, never substituted with TSC ticks.",
            "A finite seeded corpus with multiple keys, messages and fixtures on one logical CPU does not establish constant-time behavior or exploitability.",
            "Repeated rounds are dependent measurements of the recorded inputs, not new independent keys, messages, ciphertexts or blocks.",
            "Python dispatch, allocation, garbage collection, caches, frequency scaling and OS scheduling remain in scope as residual effects.",
            "Counter overhead is reported separately and is not subtracted or used to rescale samples.",
            "Holm-adjusted significance, nonsignificance and synthetic positive-control diagnostics are not release safety proofs; no outlier samples are removed.",
        ],
    }
    validate_report(
        document,
        archive,
        iterations,
        lifecycle_iterations,
        key_count,
        messages_per_key,
    )
    return document


def _atomic_json(path: Path, document: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary = tempfile.mkstemp(prefix=f".{path.name}-", dir=path.parent)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(document, stream, indent=2, ensure_ascii=False, allow_nan=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)


def _cpu(value: str):
    if "," in value:
        parts = value.split(",")
        if len(parts) != 2:
            raise argparse.ArgumentTypeError("Windows CPU must be an index or group,number")
        return tuple(int(part, 0) for part in parts)
    return int(value, 0)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--iterations", type=int, default=128)
    parser.add_argument("--lifecycle-iterations", type=int, default=16)
    parser.add_argument("--permutations", type=int, default=4000)
    parser.add_argument("--bootstrap-resamples", type=int, default=2000)
    parser.add_argument("--corpus-seed", type=int, default=0x56CB_0204)
    parser.add_argument("--key-count", type=int, default=2)
    parser.add_argument("--messages-per-key", type=int, default=1)
    parser.add_argument("--cpu", type=_cpu)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--reduction-reason", default="")
    arguments = parser.parse_args()
    if not arguments.smoke:
        if arguments.iterations < 64:
            parser.error("a release run requires at least 64 iterations")
        if arguments.iterations < 128 and not arguments.reduction_reason:
            parser.error("fewer than 128 iterations requires --reduction-reason")
        if arguments.permutations < 4000:
            parser.error("a release run requires at least 4000 permutations")
        if arguments.bootstrap_resamples < 2000:
            parser.error("a release run requires at least 2000 bootstrap resamples")
        if arguments.lifecycle_iterations < 8:
            parser.error("a release run requires at least 8 lifecycle iterations")
    archive = arguments.archive.resolve()
    os.environ["VCB_RELEASE_ARCHIVE"] = str(archive)
    sys.path.insert(0, str(archive))
    sys.path.insert(1, str(ROOT))
    try:
        result = measure(
            archive,
            2 if arguments.smoke else arguments.iterations,
            20 if arguments.smoke else arguments.permutations,
            2 if arguments.smoke else arguments.lifecycle_iterations,
            arguments.cpu,
            arguments.reduction_reason,
            arguments.corpus_seed,
            arguments.key_count,
            arguments.messages_per_key,
            20 if arguments.smoke else arguments.bootstrap_resamples,
        )
    except (OSError, RuntimeError, ValueError) as error:
        parser.exit(1, f"cycle measurement failed: {error}\n")
    if arguments.smoke:
        result["mode"] = "smoke-not-release-evidence"
        print(json.dumps({
            "passed": result["passed"],
            "mode": result["mode"],
            "records": len(result["records"]),
            "counter": result["counter"]["counter"],
            "files_written": False,
        }, indent=2))
        return
    result["mode"] = "release-measurement"
    _atomic_json(arguments.output, result)
    print(json.dumps({
        "passed": True,
        "records": len(result["records"]),
        "output": str(arguments.output),
        "native": {
            name: metadata["loaded_binary"]
            for name, metadata in result["native"].items()
        },
    }, indent=2))


if __name__ == "__main__":
    main()
