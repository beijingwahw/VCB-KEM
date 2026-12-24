"""Native full-decapsulation local timing retest; not a constant-time certification."""

from __future__ import annotations

import argparse
import csv
from datetime import datetime, timezone
import gc
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from analysis.platform_metadata import platform_document as _platform_document, processor_document as _processor_document
from analysis import side_channel as common
from vcb_kem import bch, pke

CSV_PATH = ROOT / "analysis" / "results" / "pke-native-timing.csv"
JSON_PATH = ROOT / "analysis" / "results" / "pke-native-timing.json"
REQUESTED_CATEGORIES = (
    "valid",
    "random-invalid",
    "tampered-u",
    "tampered-v",
    "valid-zero",
    "valid-ones",
    "valid-pattern",
)
CATEGORIES = tuple(
    category for category in REQUESTED_CATEGORIES
    if category in common.KEM_CATEGORIES
)
SOURCE_PATHS = (
    "src/vcb_kem/_native.py",
    "src/vcb_kem/bch.py",
    "src/vcb_kem/kem.py",
    "src/vcb_kem/pke.py",
    "src/vcb_kem/modulation.py",
    "src/vcb_kem/codec.py",
    "src/vcb_kem/randomness.py",
    "src/vcb_kem/ring.py",
    "src/vcb_kem/params.py",
    "src/vcb_kem/_bch_native.c",
    "src/vcb_kem/_pke_native.c",
    "scripts/build_native.py",
    "scripts/build.py",
    "analysis/side_channel.py",
    "analysis/platform_metadata.py",
    "tests/vectors/kem.json",
    "analysis/cpu_cycles.py",
    "analysis/pke_native_timing.py",
    "analysis/release_timing.py",
    "analysis/small_stack.py",
    "analysis/native_audit.py",
)
LIMITATIONS = [
    "This is a local diagnostic measurement of the current native full-decapsulation path, not a constant-time certification.",
    "Nonsignificance does not certify constant-time behavior; finite samples and permutation tests cannot establish the absence of timing leakage.",
    "A significant result alone does not quantify practical key-recovery exploitability; Holm correction covers only the preregistered round-permutation families, not every descriptive statistic.",
    "One deterministic key and fixture family, one process, and one machine do not cover key populations, devices, compilers, microarchitectures, or remote attacks.",
    "Python dispatch, hashing, allocation, garbage collection, OS scheduling, frequency scaling, caches, and concurrent workloads remain in or affect the measurements.",
    "Welch tail probabilities use a normal approximation; permutation p-values use the add-one estimator and have finite resolution.",
    "Only the standalone decoder corpus has assigned BCH weights. The three additional valid cases use public message boundaries.",
]


def _sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def _source_hashes() -> dict[str, str]:
    return {
        path: _sha256((ROOT / path).read_bytes())
        for path in SOURCE_PATHS
    }


def _binary_document(module: object) -> dict[str, object]:
    from vcb_kem._native import native_metadata

    path = Path(module.__file__).resolve()
    metadata = native_metadata(module)
    if Path(metadata["loaded_binary"]["path"]) != path:
        raise RuntimeError("timing loaded a different native binary")
    try:
        name = path.relative_to(ROOT).as_posix()
    except ValueError:
        name = str(path)
    return {"path": name, "sha256": _sha256(path.read_bytes()), "build": metadata}


def _native_binaries() -> dict[str, dict[str, object]]:
    return {
        "pke": _binary_document(pke._native_module()),
        "bch": _binary_document(bch._native_module()),
    }


def run_decaps_measurements(
    evaluation: common.Evaluation | common.ReleaseCorpus,
    iterations: int,
    warmup: int,
    schedule_seed: int = common.DEFAULT_SCHEDULE_SEED,
    cycle_counter=None,
) -> list[common.TimingRecord]:
    if iterations < 1 or warmup < 0:
        raise ValueError("iterations must be positive and warmup nonnegative")
    _native_binaries()
    if isinstance(evaluation, common.ReleaseCorpus):
        operations = [
            operation
            for operation in common.release_operations(evaluation)
            if operation.measurement == "decaps"
        ]
        expected_operations = common.release_operation_counts(
            len({entry.key_id for entry in evaluation.entries}),
            len(evaluation.entries) // len({entry.key_id for entry in evaluation.entries}),
        )["decaps_per_round"]
        if len(operations) != expected_operations:
            raise RuntimeError("unexpected release decaps operation count")
    else:
        operations = [
            operation
            for operation in common._operations(evaluation)
            if operation.measurement == "decaps" and operation.category in CATEGORIES
        ]
        if tuple(operation.category for operation in operations) != CATEGORIES:
            raise RuntimeError("unexpected native decaps operation set or order")

    warmup_rng = random.Random(schedule_seed ^ 0xFFFF_FFFF)
    for _ in range(warmup):
        order = list(range(len(operations)))
        warmup_rng.shuffle(order)
        for index in order:
            operation = operations[index]
            if operation.function() != operation.expected:
                raise RuntimeError(f"warmup semantic failure: {operation.operation_id}")

    schedule_rng = random.Random(schedule_seed)
    records = []
    sequence = 0
    for round_index in range(iterations):
        order = list(range(len(operations)))
        schedule_rng.shuffle(order)
        for order_index, operation_index in enumerate(order):
            operation = operations[operation_index]
            started = time.perf_counter_ns()
            cycles_started = cycle_counter.read() if cycle_counter is not None else None
            output = operation.function()
            cycles_ended = cycle_counter.read() if cycle_counter is not None else None
            elapsed_ns = time.perf_counter_ns() - started
            output_ok = output == operation.expected
            record = common._record_for_operation(
                operation,
                round_index,
                order_index,
                sequence,
                elapsed_ns,
                output,
                output_ok,
                None if cycles_started is None else cycles_ended - cycles_started,
            )
            records.append(record)
            sequence += 1
            if not output_ok:
                raise RuntimeError(f"timed semantic failure: {operation.operation_id}")
    return records


def build_statistics(
    records: list[common.TimingRecord],
    permutations: int = common.DEFAULT_PERMUTATIONS,
    seed: int = common.DEFAULT_PERMUTATION_SEED,
    metric: str = "elapsed_ns",
    bootstrap_resamples: int = common.DEFAULT_BOOTSTRAP_RESAMPLES,
) -> dict[str, object]:
    if permutations < 1 or bootstrap_resamples < 1:
        raise ValueError("permutations and bootstrap resamples must be positive")
    present = {record.category for record in records if record.measurement == "decaps"}
    preferred = (
        "valid",
        "random-invalid",
        "tampered-u",
        "tampered-v",
        "valid-zero",
        "valid-ones",
        "valid-pattern",
        "BCH0",
        "BCH1",
        "BCH15",
        "BCH16",
        "BCH17",
        "BCH-mixed",
    )
    categories = tuple(category for category in preferred if category in present)
    categories += tuple(sorted(present - set(preferred)))
    if "valid" not in categories:
        raise ValueError("decapsulation statistics require the preregistered valid baseline")
    decaps = {
        category: common.describe(common._samples(records, "decaps", category, metric=metric))
        for category in categories
    }
    comparisons = {}
    for category in categories[1:]:
        comparisons[category] = common.compare_timing_records(
            records,
            "decaps",
            "valid",
            category,
            permutations,
            seed,
            metric,
            bootstrap_resamples=bootstrap_resamples,
        )
    comparisons, multiple_comparison = common.apply_preregistered_holm(
        comparisons, f"pke-fo:{metric}:valid-vs-corpus-v1"
    )
    positive_control = common.synthetic_offset_positive_control(
        records,
        "decaps",
        "valid",
        categories[1],
        1000,
        permutations,
        seed,
        metric,
        bootstrap_resamples=bootstrap_resamples,
    )
    return {
        "units": "core_cycles" if metric == "elapsed_cycles" else "ns",
        "sample_sd": "statistics.stdev (n-1)",
        "percentile_method": "linear interpolation at zero-based sorted position (n-1)*p",
        "decaps": decaps,
        "decaps_valid_vs": comparisons,
        "multiple_comparison": multiple_comparison,
        "positive_control": positive_control,
        "input_accounting": common.timing_input_accounting(records),
        "analysis_unit": "Raw samples are descriptive; inference pairs category means within round clusters and never counts repetitions as new corpus inputs.",
    }


def _write_csv(records: list[common.TimingRecord]) -> None:
    CSV_PATH.parent.mkdir(parents=True, exist_ok=True)
    with CSV_PATH.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            (
                "measurement",
                "category",
                "block",
                "round",
                "order",
                "sequence",
                "elapsed_ns",
                "semantic_check",
                "output_ok",
                "output_sha256",
                "expected_sha256",
                "operation_id",
            )
        )
        for record in records:
            writer.writerow(
                (
                    record.measurement,
                    record.category,
                    "" if record.block is None else record.block,
                    record.round,
                    record.order,
                    record.sequence,
                    record.elapsed_ns,
                    record.semantic_check,
                    int(record.output_ok),
                    record.output_sha256,
                    record.expected_sha256,
                    record.operation_id,
                )
            )


def _metadata(
    evaluation: common.Evaluation,
    iterations: int,
    warmup: int,
    permutations: int,
    schedule_seed: int,
    permutation_seed: int,
    reduction_reason: str,
    wall_seconds: float,
) -> dict[str, object]:
    clock = time.get_clock_info("perf_counter")
    return {
        "status": "current native full-decapsulation local retest; not a constant-time certification",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "python": sys.version,
        "gil_enabled": sys._is_gil_enabled(),
        "python_implementation": platform.python_implementation(),
        "python_executable": sys.executable,
        "os": _platform_document(),
        "machine": platform.machine(),
        "processor": _processor_document(),
        "cpu_count": os.cpu_count(),
        "command": shlex.join(getattr(sys, "orig_argv", [sys.executable] + sys.argv)),
        "cwd": os.getcwd(),
        "source_sha256": _source_hashes(),
        "native_binaries": _native_binaries(),
        "categories": CATEGORIES,
        "iterations_per_decaps_category": iterations,
        "warmup_rounds_all_categories_interleaved": warmup,
        "schedule_seed": schedule_seed,
        "permutation_seed": permutation_seed,
        "permutations_per_comparison": permutations,
        "explicit_reduction_from_128": iterations < common.DEFAULT_ITERATIONS,
        "reduction_reason": reduction_reason or None,
        "no_implicit_sample_deletion": "Every post-warmup timed call is emitted once to CSV; no outlier filtering or truncation.",
        "timer": {
            "function": "time.perf_counter_ns",
            "clock_info": {
                field: getattr(clock, field)
                for field in ("implementation", "monotonic", "adjustable", "resolution")
            },
            "decaps_boundary": "Start immediately before real kem.decaps(dk,ciphertext), stop immediately after return; includes key and format checks, native pke.decrypt, G, complete native pke.encrypt reencryption, compare_digest, KDF and implicit-reject computation, and native key selection.",
            "excluded": "Fixture generation, native binary hashing, output hashing/equality/semantic checks, CSV writing, and statistics are outside each timed interval.",
            "complete_reencrypt_included": True,
        },
        "schedule": "After warmup, every round contains every selected decaps category once; a fixed-seed shuffle independently interleaves their order within every round.",
        "gc_enabled": gc.isenabled(),
        "gc_stats_before_write": gc.get_stats(),
        "fixture_output_checks": "Construction and every warmup/timed call check exact output bytes against expected shared-key or implicit-reject semantics; CSV stores semantic labels, success flags, and output digests rather than secret material.",
        "statistical_notes": "All comparisons are other-minus-valid. Legacy pooled-label permutations, round-cluster sign-flip permutations and cluster-bootstrap CIs are labeled separately. Preregistered Holm families use round-permutation p-values; normal-approximation Welch tails remain descriptive. Synthetic positive controls are excluded from measured records and real hypothesis families. Nonsignificance is not a constant-time certification.",
        "limitations": LIMITATIONS,
        "fixture_setup_seconds": evaluation.setup_seconds,
        "measurement_wall_seconds_including_statistics": wall_seconds,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true", help="run two rounds, print checks, and write no files")
    parser.add_argument("--iterations", type=int, default=common.DEFAULT_ITERATIONS)
    parser.add_argument("--warmup", type=int, default=1)
    parser.add_argument("--permutations", type=int, default=common.DEFAULT_PERMUTATIONS)
    parser.add_argument("--schedule-seed", type=int, default=common.DEFAULT_SCHEDULE_SEED)
    parser.add_argument("--permutation-seed", type=int, default=common.DEFAULT_PERMUTATION_SEED)
    parser.add_argument("--reduction-reason", default="")
    arguments = parser.parse_args()
    if arguments.warmup < 0:
        parser.error("warmup must be nonnegative")
    if not arguments.smoke:
        if arguments.iterations < 64:
            parser.error("a full run requires at least 64 iterations; use --smoke for small runs")
        if arguments.iterations < common.DEFAULT_ITERATIONS and not arguments.reduction_reason:
            parser.error("iterations below 128 require an explicit --reduction-reason")
        if arguments.permutations < 4000:
            parser.error("a full run requires at least 4000 label permutations")

    started = time.perf_counter()
    evaluation = common.build_evaluation()
    iterations = 2 if arguments.smoke else arguments.iterations
    records = run_decaps_measurements(
        evaluation,
        iterations,
        arguments.warmup,
        arguments.schedule_seed,
    )
    if arguments.smoke:
        print(
            json.dumps(
                {
                    "mode": "native-pke-smoke",
                    "categories": CATEGORIES,
                    "records": len(records),
                    "all_output_semantics_passed": all(record.output_ok for record in records),
                    "files_written": False,
                    "native_binaries": _native_binaries(),
                },
                indent=2,
            )
        )
        return

    statistics = build_statistics(
        records,
        arguments.permutations,
        arguments.permutation_seed,
    )
    _write_csv(records)
    wall_seconds = time.perf_counter() - started
    document = {
        "schema": "vcb-kem-v0.4-pke-native-timing-v1",
        "metadata": _metadata(
            evaluation,
            iterations,
            arguments.warmup,
            arguments.permutations,
            arguments.schedule_seed,
            arguments.permutation_seed,
            arguments.reduction_reason,
            wall_seconds,
        ),
        "fixtures": common.fixture_document(evaluation),
        "raw_data": {
            "path": CSV_PATH.relative_to(ROOT).as_posix(),
            "sha256": _sha256(CSV_PATH.read_bytes()),
            "records": len(records),
            "all_output_semantics_passed": all(record.output_ok for record in records),
        },
        "statistics": statistics,
    }
    JSON_PATH.write_text(
        json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "mode": "native-pke-full",
                "categories": CATEGORIES,
                "records": len(records),
                "csv": str(CSV_PATH),
                "json": str(JSON_PATH),
                "all_output_semantics_passed": True,
                "wall_seconds": wall_seconds,
                "decaps_valid_vs": statistics["decaps_valid_vs"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
