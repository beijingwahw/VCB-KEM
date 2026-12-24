"""Bind v0.5 public benchmark inputs and outputs to finite Lean arithmetic."""

from __future__ import annotations

import argparse
import csv
import io
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis import v5_paths as paths
from analysis.side_channel_contract import RESULTS, TARGETS, check_binary, digest, encoded, require, same
from vcb_kem import pure_public_v5 as v5

FORMAL = ROOT / "formal/V5Paths.lean"
CONTRACT = RESULTS / "pure-public-v5-path-contract.json"
START = "-- BEGIN public v5 readings\n"
END = "-- END public v5 readings\n"


def read_rows(raw, keys=None):
    reader = csv.reader(io.StringIO(raw.decode("ascii"), newline=""), strict=True)
    require(next(reader, None) == paths.HEADER, "v0.5 CSV header")
    seen = set()
    samples = {name: [] for name in paths.PATHS}
    failures = dict.fromkeys(paths.PATHS, 0)
    for index in range(paths.ROUNDS):
        row = next(reader, None)
        require(row and len(row) == len(paths.HEADER) and row[0] == str(index), "v0.5 round sequence")
        ct = bytes.fromhex(row[1])
        require(len(ct) == v5.CIPHERTEXT_SIZE and ct.hex() == row[1] and ct not in seen, "v0.5 input")
        seen.add(ct)
        expected = row[2]
        require(len(bytes.fromhex(expected)) == 32, "v0.5 output digest")
        if keys is not None:
            seed, ek, dk = keys
            message, key = paths.reference(ek, dk, ct)
            require(digest(key) == expected and v5.encaps_deterministic(ek, message) == (ct, key)
                    and v5.decaps(dk, ct) == key and v5.decaps_from_seed(seed, ct) == key,
                    f"v0.5 functional replay, row {index}")
        for i, name in enumerate(paths.PATHS):
            value = row[3 + i*2]
            ns = int(value)
            require(ns > 0 and str(ns) == value, "elapsed ns")
            samples[name].append(ns)
            failures[name] += int(row[4 + i*2] != expected)
    require(next(reader, None) is None and not any(failures.values()), "extra rows or mismatched keys")
    return samples, failures


def extract(target, keys):
    compiler = TARGETS[target]
    directory = RESULTS if compiler == "msvc" else RESULTS / target
    raw = (directory / (paths.BASE + ".csv")).read_bytes()
    data = (directory / (paths.BASE + ".json")).read_bytes()
    doc = json.loads(data)
    require(doc["schema"] == "vcb-public-v5-paths-v1" and doc["target"] == target
            and doc["gil_enabled"] is (compiler == "msvc") and doc["timer"] == "perf_counter_ns"
            and doc["paths"] == list(paths.PATHS) and doc["rounds"] == 128 and doc["warmup"] == 4
            and doc["csv_sha256"] == digest(raw), "v0.5 report metadata")
    same(doc["source_sha256"], paths.sources(), "v0.5 source")
    require(set(doc["binaries"]) == {"bch", "pke"}, "v0.5 native modules")
    binaries = {k: check_binary(v, compiler, k) for k, v in doc["binaries"].items()}
    samples, failures = read_rows(raw, keys)
    stats = paths.summaries(samples)
    same(doc["statistics"], stats, "v0.5 path summaries")
    run = {"csv_sha256": digest(raw), "report_sha256": digest(data), "native_sha256": binaries,
           "interpreter_sha256": doc["interpreter_sha256"], "statistics": stats, "mismatches": failures}
    return run, samples


def lean_block(reports, observations):
    lines = [START.rstrip(), "def runs : List (List Series) := ["]
    groups = []
    for target, report in reports.items():
        group = ["  -- " + target + " " + report["csv_sha256"] + " " + report["report_sha256"], "  ["]
        entries = []
        for name in paths.PATHS:
            stats = report["statistics"][name]
            values = observations[target][name]
            chunks = [", ".join(map(str, values[i:i+8])) for i in range(0, len(values), 8)]
            entries.append("    -- " + name + "\n    ⟨[\n      " + ",\n      ".join(chunks)
                           + "], " + ", ".join(str(stats[k]) for k in ("minimum_ns", "sum_ns", "maximum_ns"))
                           + f", {report['mismatches'][name]}⟩")
        groups.append("\n".join(group) + "\n" + ",\n".join(entries) + "]")
    return "\n".join(lines) + "\n" + ",\n".join(groups) + "]\n" + END


def verify(*, replay=False, refresh=False):
    require(replay or not refresh, "replay required before updating Lean")
    keys = paths.fixture() if replay else None
    reports, observations = {}, {}
    for target in TARGETS:
        reports[target], observations[target] = extract(target, keys)
    text = FORMAL.read_text(encoding="utf-8")
    require(text.count(START) == text.count(END) == 1, "v0.5 witness markers")
    full = text[:text.index(START)] + lean_block(reports, observations) + text[text.index(END) + len(END):]
    if refresh:
        FORMAL.write_text(full, encoding="utf-8", newline="\n")
    else:
        require(text == full, "v0.5 Lean readings are stale")
    return {"schema": "vcb-v5-path-contract-v1", "runs": reports,
            "calls": sum(s["count"] for r in reports.values() for s in r["statistics"].values()),
            "verifier_sha256": digest(Path(__file__).read_bytes()), "formal_sha256": digest(FORMAL.read_bytes()),
            "scope": "Wall-clock performance of successful v0.5 test calls. No leakage inference or security premise."}


def checked_digest(*, replay=False):
    data = CONTRACT.read_bytes()
    require(encoded(verify(replay=replay)) == data, "stale v0.5 path contract")
    return digest(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh-witness", action="store_true")
    args = parser.parse_args()
    if args.refresh_witness:
        result = verify(replay=True, refresh=True)
        CONTRACT.write_bytes(encoded(result))
        print(result["calls"], "calls replayed")
    else:
        print("Replayed v0.5 public call records", checked_digest(replay=True))
