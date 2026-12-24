"""Replay public fixture timing records and encode finite arithmetic for Lean."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import math
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(ROOT))
from analysis import bch_native_timing, pke_native_timing, side_channel as common

RESULTS = ROOT / "analysis/results"
CONTRACT = RESULTS / "side-channel-contract.json"
FORMAL = ROOT / "formal/SideChannel.lean"
TARGETS = {"windows-msvc": "msvc", "linux-gcc": "gcc", "linux-clang": "clang"}
START, END = "-- BEGIN timing witness\n", "-- END timing witness\n"
ROUNDS, BUDGET = 128, 4000
COLUMNS = list(common.TimingRecord.__dataclass_fields__)[:12]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, field):
    """Allow only final floating point roundoff between OS math libraries."""
    if isinstance(expected, dict):
        require(isinstance(actual, dict) and actual.keys() == expected.keys(), field)
        for k, v in expected.items():
            same(actual[k], v, f"{field}.{k}")
    elif isinstance(expected, (list, tuple)):
        require(isinstance(actual, (list, tuple)) and len(actual) == len(expected), field)
        for x, y in zip(actual, expected):
            same(x, y, field)
    elif isinstance(expected, float):
        require(type(actual) is float and math.isfinite(actual)
                and math.isclose(actual, expected, rel_tol=1e-12, abs_tol=1e-14), field)
    else:
        require(type(actual) is type(expected) and actual == expected, field)


def read_records(data, operations):
    reader = csv.DictReader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(reader.fieldnames == COLUMNS, "unexpected CSV columns")
    rng = random.Random(common.DEFAULT_SCHEDULE_SEED)
    records = []
    for r in range(ROUNDS):
        order = list(operations)
        rng.shuffle(order)
        for i, op in enumerate(order):
            row = next(reader, None)
            require(row is not None and None not in row, "incomplete CSV")
            ns = int(row["elapsed_ns"])
            require(ns > 0, "nonpositive timer reading")
            expected = common._record_for_operation(op, r, i, len(records), ns, op.expected, True)
            fields = {key: str(getattr(expected, key)) for key in COLUMNS}
            fields["output_ok"] = "1"
            fields["block"] = "" if op.block is None else str(op.block)
            require(row == fields, f"invalid CSV schedule or output at row {len(records)}")
            records.append(expected)
    require(next(reader, None) is None, "extra CSV rows")
    return records


def check_binary(binary, compiler, module):
    build = binary["build"]
    target = build["target"]
    linux = compiler != "msvc"
    require(build["compiler"]["family"] == compiler
            and target["platform"] == ("linux-x86_64" if linux else "win-amd64")
            and target["gil_disabled"] is linux and target["python_version"] == [3, 14, 8],
            "wrong native target")
    require(binary["sha256"] == build["binary"]["sha256"] == build["loaded_binary"]["sha256"]
            and len(bytes.fromhex(binary["sha256"])) == 32, "native digest mismatch")
    source = f"src/vcb_kem/_{module}_native.c"
    require(build["source"]["path"] == source
            and build["source"]["sha256"] == digest((ROOT / source).read_bytes()), "native source")
    return binary["sha256"]


def family_data(comparisons, metadata, size):
    require(len(comparisons) == metadata["family_size"] == size
            and metadata["preregistered"] is True and metadata["method"] == "Holm step-down",
            "wrong comparison family")
    result = []
    adjusted = previous = 0
    for i, c in enumerate(sorted(comparisons, key=lambda item: item["holm"]["rank"])):
        perm = c["round_label_permutation"]
        p = perm["extreme"] + 1
        require(type(p) is int and 1 <= p <= BUDGET + 1 and previous <= p
                and perm["permutations"] == BUDGET and c["paired_round_cluster_count"] == ROUNDS
                and perm["p_value_resolution"] == 1 / (BUDGET + 1)
                and perm["p_value"] == p / (BUDGET + 1), "invalid paired permutation")
        previous = p
        adjusted = max(adjusted, min(BUDGET + 1, (size - i) * p))
        holm = c["holm"]
        require(holm["rank"] == i + 1 and holm["family"] == metadata["family"]
                and math.isclose(holm["adjusted_p_value"], adjusted / (BUDGET + 1), rel_tol=1e-14),
                "invalid Holm correction")
        result.append((p, round(holm["adjusted_p_value"] * (BUDGET + 1))))
    return result


def extract(directory, compiler, kind, fixtures, operations, replay):
    bch = kind == "bch"
    driver = bch_native_timing if bch else pke_native_timing
    report_bytes = (directory / driver.JSON_PATH.name).read_bytes()
    data = (directory / driver.CSV_PATH.name).read_bytes()
    doc = json.loads(report_bytes)
    require(doc["schema"] == f"vcb-kem-v0.4-{kind}-native-timing-v1", "timing schema")
    meta, raw, stats = doc["metadata"], doc["raw_data"], doc["statistics"]
    require(meta["iterations" if bch else "iterations_per_decaps_category"] == ROUNDS
            and meta["permutations" if bch else "permutations_per_comparison"] == BUDGET
            and meta["warmup" if bch else "warmup_rounds_all_categories_interleaved"] == (16 if bch else 1)
            and not meta["reduction_reason"] and (bch or meta["explicit_reduction_from_128"] is False)
            and meta["schedule_seed"] == common.DEFAULT_SCHEDULE_SEED
            and meta["permutation_seed"] == common.DEFAULT_PERMUTATION_SEED
            and meta["gil_enabled"] is (compiler == "msvc"), "timing configuration")
    same(meta["source_sha256"], driver._source_hashes(), "measurement source")
    same({k: v for k, v in doc["fixtures"].items() if k != "setup_seconds"}, fixtures, "fixtures")
    binaries = {"bch": meta["native_binary"]} if bch else meta["native_binaries"]
    require(set(binaries) == ({"bch"} if bch else {"bch", "pke"}), "binary set")
    hashes = {k: check_binary(v, compiler, k) for k, v in binaries.items()}
    measurement = "decode_block" if bch else "decaps"
    ops = [op for op in operations if op.measurement == measurement]
    require(len(ops) == (8 if bch else 7), "unexpected operation count")
    same(raw, {"path": driver.CSV_PATH.relative_to(ROOT).as_posix(), "sha256": digest(data),
               "records": len(ops) * ROUNDS, "all_output_semantics_passed": True}, "raw data")
    records = read_records(data, ops)
    samples = []
    categories = common.MICRO_CATEGORIES if bch else common.KEM_CATEGORIES
    require(tuple(stats[measurement]) == categories, "category order")
    for category in categories:
        values = common._samples(records, measurement, category)
        same(stats[measurement][category], common.describe(values), "sample summary")
        for block in ((0, 1) if bch else (None,)):
            xs = common._samples(records, measurement, category, block)
            if bch:
                same(stats["decode_block_by_block"][category][str(block)], common.describe(xs), "block summary")
            samples.append((len(xs), min(xs), sum(xs), max(xs)))
    same(stats["input_accounting"], common.timing_input_accounting(records), "input accounting")
    pooled = stats["decode_block_bch0_vs" if bch else "decaps_valid_vs"]
    require(tuple(pooled) == categories[1:], "incomplete comparisons")
    groups = [family_data(list(pooled.values()), stats["multiple_comparison"], len(categories) - 1)]
    if bch:
        by_block = stats["decode_block_stratified_bch0_vs"]
        require(set(by_block) == {"0", "1"} and all(tuple(v) == categories[1:] for v in by_block.values()),
                "incomplete block comparisons")
        groups.append(family_data([c for v in by_block.values() for c in v.values()],
                                  stats["stratified_multiple_comparison"], 6))
    if replay:
        same(stats, driver.build_statistics(records, BUDGET, common.DEFAULT_PERMUTATION_SEED), "statistics")
    return {
        "records": len(records), "samples": samples, "holm_numerators": groups,
        "mismatches": sum(not r.output_ok or r.output_sha256 != r.expected_sha256 for r in records),
        "csv_sha256": digest(data), "report_sha256": digest(report_bytes), "native_sha256": hashes,
    }


def witness(runs):
    lines = [START.rstrip()]
    for name, run in runs.items():
        for kind, report in run.items():
            lines.append(f"-- {name} {kind} CSV {report['csv_sha256']} JSON {report['report_sha256']}")
    for kind in ("bch", "pke"):
        samples = [s for run in runs.values() for s in run[kind]["samples"]]
        lines.append(f"def {kind}Samples : List (Nat × Nat × Nat × Nat) := [\n  "
                     + ",\n  ".join(map(str, samples)) + "]")
    reports = [r for run in runs.values() for r in run.values()]
    lines.append(f"def mismatchCounts : List Nat := {[r['mismatches'] for r in reports]}")
    groups = [g for r in reports for g in r["holm_numerators"]]
    lines.append("def holmFamilies : List (List (Nat × Nat)) := [\n  " + ",\n  ".join(map(str, groups)) + "]")
    return "\n".join(lines) + "\n" + END


def verify(*, replay=False, refresh=False):
    require(not refresh or replay, "full statistical replay required before refresh")
    ev = common.build_evaluation()
    fixtures = common.fixture_document(ev)
    del fixtures["setup_seconds"]
    operations = common._operations(ev)
    runs = {}
    for name, compiler in TARGETS.items():
        directory = RESULTS if compiler == "msvc" else RESULTS / name
        runs[name] = run = {kind: extract(directory, compiler, kind, fixtures, operations, replay)
                            for kind in ("bch", "pke")}
        require(run["bch"]["native_sha256"]["bch"] == run["pke"]["native_sha256"]["bch"], "mixed BCH binaries")
    text = FORMAL.read_text(encoding="utf-8")
    require(text.count(START) == text.count(END) == 1, "missing or duplicate witness marker")
    expected = text[:text.index(START)] + witness(runs) + text[text.index(END) + len(END):]
    if refresh:
        FORMAL.write_text(expected, encoding="utf-8", newline="\n")
    else:
        require(text == expected, "stale Lean timing witness")
    counts = {k: sum(run[k]["records"] for run in runs.values()) for k in ("bch", "pke")}
    counts["total"] = sum(counts.values())
    return {
        "schema": "vcb-side-channel-diagnostic-contract-v2", "status": "diagnostic-only",
        "records": counts, "permutations": BUDGET, "p_value_resolution": "1/4001",
        "semantic_outputs": {k: all(run[k]["mismatches"] == 0 for run in runs.values()) for k in ("bch", "pke")},
        "holm_preregistered": {"bch": True, "pke": True},
        "sample_fields": ["count", "minimum_ns", "sum_ns", "maximum_ns"],
        "runs": runs, "formal_sha256": digest(FORMAL.read_bytes()), "verifier_sha256": digest(Path(__file__).read_bytes()),
        "scope": "Public v0.4 test vectors. Finite arithmetic only. No constant-time, leakage or security conclusion.",
    }


def encoded(result):
    return (json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode()


def checked_digest(*, replay=False):
    data = CONTRACT.read_bytes()
    require(data == encoded(verify(replay=replay)), "stale diagnostic contract")
    return digest(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=CONTRACT)
    parser.add_argument("--refresh-witness", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check and args.refresh_witness:
        parser.error("--check cannot rewrite the witness")
    result = verify(replay=True, refresh=args.refresh_witness)
    if args.check:
        require(args.output.read_bytes() == encoded(result), "stale diagnostic contract")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(encoded(result))
    print(json.dumps({"status": result["status"], "records": result["records"]}))


if __name__ == "__main__":
    main()
