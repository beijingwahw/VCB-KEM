"""Native BCH local timing retest; this is not a constant-time certification."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))

from analysis.platform_metadata import platform_document as _platform_document
from analysis import side_channel as common
from vcb_kem import bch

CSV_PATH = ROOT / "analysis" / "results" / "bch-native-timing.csv"
JSON_PATH = ROOT / "analysis" / "results" / "bch-native-timing.json"
PREVIOUS_AFTER_PATH = ROOT / "analysis" / "results" / "side-channel-after.json"
SOURCE_PATHS = (
    "src/vcb_kem/_native.py",
    "src/vcb_kem/bch.py",
    "src/vcb_kem/_bch_native.c",
    "scripts/build_native.py",
    "scripts/build.py",
    "analysis/bch_native_timing.py",
    "analysis/side_channel.py",
    "analysis/platform_metadata.py",
    "tests/vectors/kem.json",
    "src/vcb_kem/params.py",
    "analysis/cpu_cycles.py",
    "analysis/release_timing.py",
)
LIMITATIONS = [
    "The native core uses fixed-width integers, public loop bounds, fixed-size stack arrays and masks rather than secret-dependent branches or table indices.",
    "The measured public API still includes Python sequence validation, bytes conversion, extension dispatch and output allocation; malformed-input rejection is outside the valid-input timing contract.",
    "Source review and equal work shape do not prove constant-time machine code on every compiler, CPU or microarchitecture.",
    "Randomized interleaving and permutation tests can detect residual differences in this setup; nonsignificance alone is not an acceptance proof.",
    "One deterministic fixture family and one CPython machine do not cover keys, devices, compilers, power, electromagnetic or remote attacks.",
    "PKE/FO/sampling/hash/ring paths are outside this BCH-scoped measurement and require their own native-path review and timing evidence.",
]


def _sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def _source_hashes() -> dict[str, str]:
    return {
        path: _sha256((ROOT / path).read_bytes())
        for path in SOURCE_PATHS
    }


def _native_binary() -> dict[str, object]:
    from vcb_kem._native import native_metadata

    module = bch._native_module()
    path = Path(module.__file__).resolve()
    metadata = native_metadata(module)
    if Path(metadata["loaded_binary"]["path"]) != path:
        raise RuntimeError("timing loaded a different native binary")
    try:
        name = path.relative_to(ROOT).as_posix()
    except ValueError:
        name = str(path)
    return {"path": name, "sha256": _sha256(path.read_bytes()), "build": metadata}


def run_decode_measurements(
    evaluation: common.Evaluation | common.ReleaseCorpus,
    iterations: int,
    warmup: int,
    schedule_seed: int = common.DEFAULT_SCHEDULE_SEED,
    cycle_counter=None,
) -> list[common.TimingRecord]:
    if iterations < 1 or warmup < 0:
        raise ValueError("iterations must be positive and warmup nonnegative")
    if isinstance(evaluation, common.ReleaseCorpus):
        operations = [
            operation
            for operation in common.release_operations(evaluation)
            if operation.measurement == "decode_block"
        ]
        expected_operations = common.release_operation_counts(
            len({entry.key_id for entry in evaluation.entries}),
            len(evaluation.entries) // len({entry.key_id for entry in evaluation.entries}),
        )["bch_per_round"]
    else:
        operations = [
            operation
            for operation in common._operations(evaluation)
            if operation.measurement == "decode_block"
        ]
        expected_operations = 2 * len(common.MICRO_CATEGORIES)
    if len(operations) != expected_operations:
        raise RuntimeError("unexpected BCH microbenchmark operation count")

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
    present = {record.category for record in records if record.measurement == "decode_block"}
    categories = tuple(
        category
        for category in (f"BCH{weight}" for weight in common.RELEASE_BCH_WEIGHTS)
        if category in present
    ) + tuple(sorted(present - {f"BCH{weight}" for weight in common.RELEASE_BCH_WEIGHTS}))
    if "BCH0" not in categories:
        raise ValueError("BCH statistics require the preregistered BCH0 baseline")
    blocks = sorted({
        record.block for record in records
        if record.measurement == "decode_block" and record.block is not None
    })
    combined = {
        category: common.describe(common._samples(records, "decode_block", category, metric=metric))
        for category in categories
    }
    by_block = {
        category: {
            str(block): common.describe(
                common._samples(records, "decode_block", category, block, metric)
            )
            for block in blocks
            if any(
                record.measurement == "decode_block"
                and record.category == category
                and record.block == block
                for record in records
            )
        }
        for category in categories
    }
    comparisons = {}
    for category in categories[1:]:
        comparisons[category] = common.compare_timing_records(
            records,
            "decode_block",
            "BCH0",
            category,
            permutations,
            seed,
            metric,
            bootstrap_resamples=bootstrap_resamples,
        )
    comparisons, multiple_comparison = common.apply_preregistered_holm(
        comparisons, f"bch:{metric}:pooled-v1"
    )
    flat_stratified = {}
    for block in blocks:
        for category in categories[1:]:
            if not any(
                record.measurement == "decode_block"
                and record.category == category
                and record.block == block
                for record in records
            ):
                continue
            flat_stratified[f"block{block}:{category}"] = common.compare_timing_records(
                records,
                "decode_block",
                "BCH0",
                category,
                permutations,
                seed,
                metric,
                block,
                bootstrap_resamples,
            )
    flat_stratified, stratified_multiple_comparison = common.apply_preregistered_holm(
        flat_stratified, f"bch:{metric}:weight-block-strata-v1"
    )
    stratified = {
        str(block): {
            category: flat_stratified[f"block{block}:{category}"]
            for category in categories[1:]
            if f"block{block}:{category}" in flat_stratified
        }
        for block in blocks
    }
    positive_control = common.synthetic_offset_positive_control(
        records,
        "decode_block",
        "BCH0",
        categories[1],
        1000,
        permutations,
        seed,
        metric,
        bootstrap_resamples=bootstrap_resamples,
    )
    return {
        "units": "core_cycles" if metric == "elapsed_cycles" else "ns",
        "decode_block": combined,
        "decode_block_by_block": by_block,
        "decode_block_bch0_vs": comparisons,
        "decode_block_stratified_bch0_vs": stratified,
        "multiple_comparison": multiple_comparison,
        "stratified_multiple_comparison": stratified_multiple_comparison,
        "positive_control": positive_control,
        "input_accounting": common.timing_input_accounting(records),
        "bch_stratification": "Comparisons are preregistered separately for each BCH weight and block; pooled results remain descriptive and retain their own Holm family.",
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
                    record.block,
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


def _previous_descriptive(statistics: dict[str, object]) -> dict[str, object]:
    if not PREVIOUS_AFTER_PATH.is_file():
        return {
            "note": "Historical Python after-stage report is absent in this checkout; no cross-stage comparison is claimed.",
            "previous_document": PREVIOUS_AFTER_PATH.relative_to(ROOT).as_posix(),
            "available": False,
            "decode_block": {},
        }
    previous = json.loads(PREVIOUS_AFTER_PATH.read_text(encoding="utf-8"))
    result = {
        "note": "Separate sequential runs and different implementations; descriptive only, not a paired causal comparison.",
        "previous_document": "analysis/results/side-channel-after.json",
        "available": True,
        "decode_block": {},
    }
    for category in common.MICRO_CATEGORIES:
        result["decode_block"][category] = {
            "python_after_mean": previous["statistics"]["decode_block"][category]["mean"],
            "native_mean": statistics["decode_block"][category]["mean"],
        }
    return result


def _document(
    evaluation: common.Evaluation,
    records: list[common.TimingRecord],
    statistics: dict[str, object],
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
        "schema": "vcb-kem-v0.4-bch-native-timing-v1",
        "metadata": {
            "status": "native fixed-work BCH local retest; not a constant-time certification",
            "python": sys.version,
            "gil_enabled": sys._is_gil_enabled(),
            "platform": _platform_document(),
            "timer": {
                "name": "time.perf_counter_ns",
                "clock_info": {
                    "implementation": clock.implementation,
                    "monotonic": clock.monotonic,
                    "adjustable": clock.adjustable,
                    "resolution": clock.resolution,
                },
            },
            "iterations": iterations,
            "warmup": warmup,
            "permutations": permutations,
            "schedule_seed": schedule_seed,
            "permutation_seed": permutation_seed,
            "reduction_reason": reduction_reason,
            "wall_seconds_including_fixture_setup_and_statistics": wall_seconds,
            "source_sha256": _source_hashes(),
            "native_binary": _native_binary(),
            "limitations": LIMITATIONS,
            "acceptance": "Require exact independent-reference differential behavior, native-only public entry points, successful packaged self-test and review of fixed public loop bounds. Timing results are diagnostic and nonsignificance is not a constant-time proof.",
            "residual_production_blockers": "Compiler/microarchitecture review and separate non-BCH PKE/FO measurements remain necessary; no whole-system production or constant-time claim is made.",
        },
        "fixtures": common.fixture_document(evaluation),
        "previous_after_descriptive": _previous_descriptive(statistics),
        "raw_data": {
            "path": CSV_PATH.relative_to(ROOT).as_posix(),
            "sha256": _sha256(CSV_PATH.read_bytes()),
            "records": len(records),
            "all_output_semantics_passed": all(record.output_ok for record in records),
        },
        "statistics": statistics,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--iterations", type=int, default=common.DEFAULT_ITERATIONS)
    parser.add_argument("--warmup", type=int, default=16)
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
    records = run_decode_measurements(
        evaluation,
        iterations,
        arguments.warmup,
        arguments.schedule_seed,
    )
    if arguments.smoke:
        print(
            json.dumps(
                {
                    "mode": "native-bch-smoke",
                    "records": len(records),
                    "all_output_semantics_passed": all(record.output_ok for record in records),
                    "files_written": False,
                    "native_binary": _native_binary(),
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
    document = _document(
        evaluation,
        records,
        statistics,
        iterations,
        arguments.warmup,
        arguments.permutations,
        arguments.schedule_seed,
        arguments.permutation_seed,
        arguments.reduction_reason,
        wall_seconds,
    )
    JSON_PATH.write_text(
        json.dumps(document, indent=2, ensure_ascii=False, allow_nan=False) + "\n",
        encoding="utf-8",
    )
    print(
        json.dumps(
            {
                "mode": "native-bch-full",
                "records": len(records),
                "csv": str(CSV_PATH),
                "json": str(JSON_PATH),
                "all_output_semantics_passed": True,
                "wall_seconds": wall_seconds,
                "decode_block_bch0_vs": statistics["decode_block_bch0_vs"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
