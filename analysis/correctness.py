"""Replay the v0.4 selector-correctness certificate using integer arithmetic.

See docs/correctness.md for the probabilistic argument. Only the numerical
inequalities, parameter contract and finite alphabets are checked here.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(ROOT / "src"))

from vcb_kem import params as p
from vcb_kem.codec import compress, decompress
from vcb_kem.modulation import demodulate

BITS = 416
CLAIM_BITS = 342
X = F(15, 13)
Y = F(5, 6)
S = F(3, 5)
DOUBLE_CUT = 480
R_CUT = 400


def centered(x):
    return (x + p.Q // 2) % p.Q - p.Q // 2


def rounded(x, width):
    return decompress(compress(x, width), width)


def alphabets():
    """Return thresholds and all conditional |w| laws (equiprobable slots)."""
    radius = max(abs(centered(x - rounded(x, p.DV))) for x in range(p.Q))
    thresholds = [p.Q] * 3
    for offset in range(0, p.Q, p.LAYERS):
        decoded = demodulate(range(offset, offset + p.LAYERS))
        for received, symbol in enumerate(decoded, start=offset):
            if received >= p.Q:
                break
            for sent, level in enumerate(p.PAM_LEVELS):
                errors = (p.GRAY_VALUES[sent] ^ p.GRAY_VALUES[symbol]).bit_count()
                distance = max(0, abs(centered(received - level)) - radius)
                for i in range(errors):
                    thresholds[i] = min(thresholds[i], distance)
    profiles = Counter(
        tuple(sorted(abs(centered(rounded(x + e, p.DU) - x)) for e in (-1, 0, 0, 1)))
        for x in range(p.Q)
    )
    return radius, thresholds, profiles


def mgf(x):
    return (1 + x) ** 2 / (4 * x)


def mode_mass(n, odds):
    """Largest atom of Binomial(n, odds/(1+odds))."""
    j = (n + 1) * odds.numerator // (odds.numerator + odds.denominator)
    return comb(n, j) * odds**j / (1 + odds)**n


def w_factor(profiles, a, b, marker):
    weights = (1, a, b * marker)
    return max(sum((weights[i] for i in profile), F(0)) / 4 for profile in profiles)


def ceil_product(*factors):
    """Round up once per branch. Avoid large intermediate fraction reductions."""
    numerator, denominator = 1 << BITS, 1
    for factor, exponent in factors:
        numerator *= factor.numerator**exponent
        denominator *= factor.denominator**exponent
    return -(-numerator // denominator)


def certificate():
    parameters = (p.Q, p.N, p.K, p.LAYERS, p.CODE_BLOCKS, p.BCH_T,
                  p.ETA1, p.ETA2, p.DU, p.DV, p.SYMBOLS_PER_BLOCK)
    if parameters != (3329, 256, 4, 84, 2, 16, 1, 1, 11, 8, 84):
        raise ValueError("requires the v0.4 parameter set")
    radius, thresholds, profiles = alphabets()
    if radius != 7 or thresholds != [201, 617, 1033] or max(map(max, profiles)) > 2:
        raise ValueError("unexpected rounding or demodulation alphabet")
    if not (X > 1 and 0 < Y < 1 and 0 < S < 1):
        raise ValueError("invalid exponential markers")
    geometric = X / (X - 1)
    parity = (1 + ((X - 1) / (X + 1)) ** 2) / 2
    cap_double = geometric * parity * mode_mass(2 * DOUBLE_CUT, X**2)
    cap_unit = geometric * mode_mass(2 * (R_CUT + 1), X)
    count = p.N * p.K
    errors = p.BCH_T + 1
    terms = {}
    for t in range((errors + 2) // 3, errors + 1):
        distance = 416 * errors - 215 * t
        a, b = mgf(X)**t, mgf(X**2)**t
        prefactor = comb(p.LAYERS, t) * 2**t * a / X**distance

        def branch(*, y=F(1), s=F(1), cap=F(1)):
            return ceil_product(
                (prefactor, 1), ((1 + s * a) / 2, count),
                (w_factor(profiles, a, b, y), count),
                (1 / y, DOUBLE_CUT - 1), (1 / s, R_CUT - 1), (cap, t),
            )

        if t < errors:
            terms[str(t)] = branch()
        else:
            # Only here does every selected layer individually exceed 200.
            terms["17:many_double"] = branch(cap=cap_double)
            terms["17:few_double_many_r"] = branch(y=Y, cap=cap_unit)
            terms["17:few_double_few_r"] = branch(y=Y, s=S)
    total = p.CODE_BLOCKS * sum(terms.values())
    if not 0 < total < 1 << (BITS - CLAIM_BITS):
        raise ArithmeticError("certificate did not reach the claimed strict bound")
    return {
        "schema": "vcb-v04-selector-correctness-v1",
        "scope": "ideal independent CBD streams, key-averaged worst message, two blocks",
        "v_radius": radius,
        "thresholds": thresholds,
        "w_profiles": [{"slots": list(k), "residues": v} for k, v in sorted(profiles.items())],
        "markers": {"x": str(X), "y": str(Y), "s": str(S)},
        "cutoffs": {"double": DOUBLE_CUT, "r": R_CUT},
        "denominator_bits": BITS,
        "per_block_upper_numerators": terms,
        "two_block_upper_numerator": total,
        "strict_bound": f"2^-{CLAIM_BITS}",
    }


def verify(path):
    result = certificate()
    if path.read_text(encoding="utf-8") != json.dumps(result, indent=2) + "\n":
        raise ValueError("certificate differs from exact replay")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    destination = parser.add_mutually_exclusive_group()
    destination.add_argument("--output", type=Path)
    destination.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        result = verify(args.verify)
        print("Verified v0.4 ideal-model correctness upper bound < " + result["strict_bound"])
        return
    text = json.dumps(certificate(), indent=2) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8", newline="\n")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
