"""Reproduce the conditional ideal-oracle PSK scenario in formal/VCB.lean."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.qrom import early_loss, replay_certificate


def scenario(width=10_000, layers=2**96, classical=2**96, pre=2**96):
    budgets = dict(logical_width=width, quantum_query_layers=layers,
                   classical_mask_calls=classical, pre_challenge_decaps=pre)
    if any(type(x) is not int or x < 0 for x in budgets.values()):
        raise ValueError("budgets must be nonnegative integers")
    calls = width * layers + classical
    mask = Fraction(2 * calls, 2**256)
    early = early_loss(pre) if pre else Fraction(0)
    covered = width <= 10_000 and max(layers, classical, pre) <= 2**96
    return {
        "profile": "VCB-KEM v0.4 + independent PSK512/v1 only",
        "conditions": [
            "One key pair and one challenge. Uniform independent secret of 512 bits, no exposure.",
            "Separate ideal quantum random oracle for the mask. Classical decapsulation.",
            "Each simultaneous quantum call uses at least one distinct logical qubit.",
            "Adaptive case uses the ideal sampling correctness certificate.",
        ],
        "exclusions": "No hardware, fixed SHAKE, deployment, entropy source or public-key-only guarantee.",
        "budgets": budgets, "external_mask_slots_upper": calls,
        "mask_loss": str(mask), "early_loss": str(early),
        "advantage_upper": str(min(Fraction(1, 2), early + mask)),
        "within_lean_ten_thousand_schedule": covered,
        "strictly_under_2^-145_in_model": early + mask < Fraction(1, 2**145),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=10_000)
    for name in ("layers", "classical", "pre"):
        parser.add_argument("--" + name, type=int, default=2**96)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        doc = scenario(args.width, args.layers, args.classical, args.pre)
    except ValueError as error:
        parser.error(str(error))
    doc["certificate_replayed"] = replay_certificate()
    text = json.dumps(doc, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
