"""Offline FIPS 203 checks with a fixed vector inventory and explicit test IDs."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from mlkem_ref import ML_KEM_512, ML_KEM_768, ML_KEM_1024
from scripts.prepare_acvp import PINS, REVISION, load

SUITES = {s.name: s for s in (ML_KEM_512, ML_KEM_768, ML_KEM_1024)}
COUNTS = {
    "keyGen": 25,
    "encapsulation": 25,
    "decapsulation": 10,
    "encapsulationKeyCheck": 10,
    "decapsulationKeyCheck": 10,
}


def paired(prompts, answers, field):
    def index(rows):
        result = {row[field]: row for row in rows}
        if len(result) != len(rows):
            raise ValueError(f"duplicate {field}")
        return result
    left, right = index(prompts), index(answers)
    if left.keys() != right.keys():
        raise ValueError(f"unmatched {field}")
    for key in sorted(left):
        yield left[key], right[key]


def cases():
    seen = set()
    for mode in ("keyGen", "encapDecap"):
        prompt, answer = (load(f"{mode}-{kind}") for kind in ("prompt", "expectedResults"))
        for doc in (prompt, answer):
            if (doc["algorithm"], doc["revision"], doc["mode"]) != ("ML-KEM", "FIPS203", mode):
                raise ValueError("unexpected ACVP suite")
        for group, outputs in paired(prompt["testGroups"], answer["testGroups"], "tgId"):
            suite = SUITES[group["parameterSet"]]
            op = "keyGen" if mode == "keyGen" else group["function"]
            key = (suite.name, op)
            if key in seen or len(group["tests"]) != COUNTS[op]:
                raise ValueError(f"unexpected ACVP inventory for {key}")
            seen.add(key)
            for question, expected in paired(group["tests"], outputs["tests"], "tcId"):
                yield suite, op, group["tgId"], question, expected
    if seen != {(s, op) for s in SUITES for op in COUNTS}:
        raise ValueError("incomplete FIPS 203 inventory")


def matches(suite, op, question, expected):
    def data(key):
        return bytes.fromhex(question[key])

    if op == "keyGen":
        return suite.keygen(data("d"), data("z")) == (
            bytes.fromhex(expected["ek"]), bytes.fromhex(expected["dk"])
        )
    if op == "encapsulation":
        return suite.encaps(data("ek"), data("m")) == (
            bytes.fromhex(expected["c"]), bytes.fromhex(expected["k"])
        )
    if op == "decapsulation":
        return suite.decaps(data("dk"), data("c")) == bytes.fromhex(expected["k"])
    validator, key = {
        "encapsulationKeyCheck": (suite.check_ek, "ek"),
        "decapsulationKeyCheck": (suite.check_dk, "dk"),
    }[op]
    raw = data(key)
    try:
        validator(raw)
    except ValueError:
        accepted = False
    else:
        accepted = True
    return accepted is expected["testPassed"]


def verify():
    counts = {name: dict.fromkeys(COUNTS, 0) for name in SUITES}
    failures = []
    for suite, op, tg_id, question, expected in cases():
        counts[suite.name][op] += 1
        try:
            if matches(suite, op, question, expected):
                continue
            error = "output mismatch"
        except Exception as exc:
            error = f"{type(exc).__name__}: {exc}"
        failures.append({"suite": suite.name, "op": op, "tgId": tg_id,
                         "tcId": question["tcId"], "error": error})
    return {
        "source": f"https://github.com/usnistgov/ACVP-Server/tree/{REVISION}/gen-val/json-files",
        "source_sha256": PINS,
        "counts": counts,
        "total": sum(sum(v.values()) for v in counts.values()),
        "passed": not failures,
        "failures": failures,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "analysis/results/acvp.json")
    args = parser.parse_args()
    result = verify()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(result, indent=2) + "\n"
    args.output.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if not result["passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
