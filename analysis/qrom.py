"""Exact outward evaluation of the conditional theorem in formal/VCB.lean."""

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path[:0] = [str(ROOT), str(ROOT / "src")]

from analysis.ind_cca_bound import Queries

MU = Fraction(1, 2**256)
D = Fraction(1, 2**342)
BITS = 384
CERT = ROOT / "analysis/results/correctness-v04.json"


def sqrt_upper(x: Fraction) -> Fraction:
    """Smallest k/2^BITS with k>=0 and k^2/2^(2*BITS)>=x."""
    if not isinstance(x, Fraction) or x < 0:
        raise ValueError("expected a nonnegative Fraction")
    numerator = x.numerator << (2 * BITS)
    k = isqrt(numerator // x.denominator)
    if k * k * x.denominator < numerator:
        k += 1
    return Fraction(k, 1 << BITS)


def probability(s: str) -> Fraction:
    try:
        exponent = re.fullmatch(r"2\^-(\d{1,4})", s)
        value = Fraction(1, 1 << int(exponent[1])) if exponent else Fraction(s)
        if 0 <= value <= 1:
            return value
    except (ValueError, ZeroDivisionError):
        pass
    raise argparse.ArgumentTypeError("expected probability in [0,1] as a rational or 2^-k")


@dataclass(frozen=True)
class Budget:
    real_g: int
    sim_g: int
    rows: int
    private_calls: int

    @classmethod
    def of(cls, q: Queries):
        return cls(q.q_g + q.q_d + 1, q.q_g + 2 * q.q_h + 1,
                   q.q_g + q.q_h, q.q_rs + q.q_x + 2 * (4 + 4 + 84) * q.q_h)


def early_loss(calls: int) -> Fraction:
    if type(calls) is not int or calls < 0:
        raise ValueError("pre-challenge calls must be a nonnegative integer")
    return calls * MU + D


def evaluate(q: Queries, alpha4=Fraction(1), alpha88=Fraction(1), *, pre=0):
    """The alphas bound output-probability gaps for the derived experiments."""
    for a in (alpha4, alpha88):
        if not isinstance(a, Fraction) or not 0 <= a <= 1:
            raise ValueError("expected Fraction in [0,1] for each gap")
    budget = Budget.of(q)
    early = early_loss(pre)
    if pre > q.q_d:
        raise ValueError("pre-challenge calls must be included in q_d")
    ow = MU + 84 * alpha4 + alpha88
    seed = 2 * budget.private_calls * sqrt_upper(MU)
    terms = {
        "rejection": 2 * q.q_j * sqrt_upper(MU),
        "correctness": 2 * (budget.real_g + budget.sim_g) * sqrt_upper(D),
        "ideal_extraction": 2 * budget.rows * sqrt_upper(ow),
        "seed_extraction": 2 * budget.rows * seed,
    }
    if pre:
        terms["early_decapsulation"] = early
    raw = sum(terms.values())
    half = Fraction(1, 2)
    return {
        "theorem": "VCB.adaptive_ind_cca" if pre else "VCB.conditional_ind_cca",
        "model": ("single key, " + (f"up to {pre} pre-challenge decaps" if pre else "challenge first")
                  + ", classical decapsulation, programmable QROM and ideal prefix XOF"),
        "advantage": "absolute deviation of win probability from 1/2",
        "scope": "Conditional calculation only. No concrete MLWE advantage or security level is inferred.",
        "gap_inputs": {"alpha4": str(alpha4), "alpha88": str(alpha88)},
        "gap_status": "trivial" if alpha4 == alpha88 == 1 else "user assumptions",
        "queries": asdict(q), "budget": asdict(budget),
        "sqrt_upper_fraction_bits": BITS,
        "ideal_ow_raw_upper": str(ow),
        "seed_amplitude": str(seed),
        "terms_upper": {key: str(value) for key, value in terms.items()},
        "raw_upper": str(raw), "capped_upper": str(min(half, raw)),
        "nontrivial_for_supplied_inputs": raw < half,
    }


def replay_certificate(path=CERT):
    from analysis.correctness import verify
    cert = verify(path)
    numerator = cert["two_block_upper_numerator"]
    bits = cert["denominator_bits"]
    if (numerator, bits, cert["strict_bound"]) != (14354996873342744723274, 416, "2^-342"):
        raise ValueError("certificate differs from VCB.certificate_rounding")
    if Fraction(numerator, 1 << bits) >= D:
        raise ValueError("certificate must establish the strict bound")
    return {"numerator": numerator, "denominator_bits": bits, "strict_bound": cert["strict_bound"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("q-g", "q-h", "q-j", "q-d", "q-rs", "q-x"):
        parser.add_argument("--" + name, type=int, default=0)
    for name in ("alpha4", "alpha88"):
        parser.add_argument("--" + name, type=probability, default=Fraction(1))
    parser.add_argument("--q-pre", type=int, default=0,
                        help="pre-challenge decapsulation budget already counted in --q-d")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        q = Queries(args.q_g, args.q_h, args.q_j, args.q_d, args.q_rs, args.q_x)
        report = evaluate(q, args.alpha4, args.alpha88, pre=args.q_pre)
    except ValueError as error:
        parser.error(str(error))
    report["certificate_replayed"] = replay_certificate()
    text = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
