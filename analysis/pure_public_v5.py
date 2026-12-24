"""Exact resource calculation for the pure-public v0.5 profile.

The 512-bit rejection seed removes the old secret-prefix term's 128-bit
square-root ceiling.  The XOF seed-transition and MLWE terms remain explicit
assumptions.  This script never converts an operation count into an MLWE
advantage.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]
from analysis.qrom import Budget, D, MU, Queries, early_loss, probability, sqrt_upper, replay_certificate

REJECT_MU = Fraction(1, 2**512)
DEFAULT_WIDTH = 10_000
DEFAULT_DEPTH = 2**12
DEFAULT_CLASSICAL = 2**12
DEFAULT_DECAPS = 2**12
DEFAULT_PRE = DEFAULT_DECAPS
TARGET = Fraction(1, 2**64)


def evaluate(q: Queries, alpha4=None, alpha88=None, *, pre=0):
    if type(pre) is not int or pre < 0 or pre > q.q_d:
        raise ValueError("pre must be included in the total classical decapsulation budget")
    if (alpha4 is None) != (alpha88 is None):
        raise ValueError("provide both MLWE gaps or neither")
    budget = Budget.of(q)
    report = {
        "theorem": "VCB.adaptive_ind_cca_512" if pre else "VCB.conditional_ind_cca_512",
        "profile": "pure public v0.5, 512-bit private rejection seed",
        "model": "single key, classical decapsulation, programmable QROM and ideal prefix XOF",
        "mode": "symbolic-only" if alpha4 is None else "explicit-numeric",
        "scope": "Conditional formula. No MLWE upper bound is established.",
        "queries": vars(q).copy(), "pre": pre, "budgets": vars(budget).copy(),
        "hybrid_expression": "84*alpha4 + alpha88",
    }
    terms = {
        "rejection_512": 2 * q.q_j * sqrt_upper(REJECT_MU),
        "correctness": 2 * (budget.real_g + budget.sim_g) * sqrt_upper(D),
        "seed_extraction": 4 * budget.rows * budget.private_calls * sqrt_upper(MU),
    }
    if pre:
        terms["early_decapsulation"] = early_loss(pre)
    if alpha4 is None:
        report["known_terms_upper"] = {key: str(value) for key, value in terms.items()}
        report["ideal_extraction"] = "2*rows*sqrt(2^-256 + 84*alpha4 + alpha88)"
        return report
    for value in (alpha4, alpha88):
        if not isinstance(value, Fraction) or not 0 <= value <= 1:
            raise ValueError("MLWE gaps must be Fractions in [0,1]")
    gap = 84 * alpha4 + alpha88
    terms["ideal_extraction"] = 2 * budget.rows * sqrt_upper(MU + gap)
    raw = sum(terms.values())
    report.update({
        "alpha4": str(alpha4), "alpha88": str(alpha88), "hybrid_gap": str(gap),
        "terms_upper": {key: str(value) for key, value in terms.items()},
        "raw_upper": str(raw), "capped_upper": str(min(Fraction(1, 2), raw)),
        "nontrivial_under_2^-64": raw < TARGET,
        "satisfies_joint_premise": gap <= 99 * MU,
    })
    return report


def ten_thousand(width=DEFAULT_WIDTH, depth=DEFAULT_DEPTH,
                 classical=DEFAULT_CLASSICAL, pre=DEFAULT_PRE, *,
                 decaps=DEFAULT_DECAPS, alpha4=None, alpha88=None):
    values = (width, depth, classical, pre, decaps)
    if any(type(value) is not int or value < 0 for value in values):
        raise ValueError("resource limits must be nonnegative integers")
    if width > DEFAULT_WIDTH:
        raise ValueError("this certificate is fixed to 10,000 logical qubits")
    q_bound = classical + width * depth
    q = Queries(q_g=q_bound, q_h=q_bound, q_j=q_bound, q_d=decaps,
                q_rs=q_bound, q_x=q_bound)
    report = evaluate(q, alpha4, alpha88, pre=pre)
    within = depth <= DEFAULT_DEPTH and classical <= DEFAULT_CLASSICAL and decaps <= DEFAULT_DECAPS
    report.update({
        "resource_limits": {"logical_width": width, "quantum_layers": depth,
                            "classical_calls": classical, "pre_challenge_decaps": pre,
                            "total_decaps": decaps},
        "query_bound": q_bound,
        "certificate_replayed": replay_certificate(),
        "within_certificate_schedule": within,
        "formal_theorem": ("VCB.public_adaptive_10k_64"
                           if pre and within and report.get("satisfies_joint_premise") else None),
        "implementation": {
            "module": "src/vcb_kem/pure_public_v5.py",
            "sha256": hashlib.sha256((ROOT / "src/vcb_kem/pure_public_v5.py").read_bytes()).hexdigest(),
            "reject_seed_bytes": 64,
            "compact_seed_bytes": 96,
            "ciphertext_bytes": 1576,
            "shared_key_bytes": 32,
        },
    })
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=DEFAULT_WIDTH)
    parser.add_argument("--depth", type=int, default=DEFAULT_DEPTH)
    parser.add_argument("--classical", type=int, default=DEFAULT_CLASSICAL)
    parser.add_argument("--pre", type=int, default=DEFAULT_PRE)
    parser.add_argument("--decaps", type=int, default=DEFAULT_DECAPS)
    parser.add_argument("--alpha4", type=probability)
    parser.add_argument("--alpha88", type=probability)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = ten_thousand(args.width, args.depth, args.classical, args.pre,
                              decaps=args.decaps, alpha4=args.alpha4, alpha88=args.alpha88)
    except ValueError as error:
        parser.error(str(error))
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
