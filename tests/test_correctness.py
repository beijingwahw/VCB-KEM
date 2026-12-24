from collections import Counter
import json
from math import comb
from pathlib import Path
import tempfile
import unittest

from analysis import correctness
from analysis.ind_cca_bound import D_ENV_LOG2, Queries, evaluate


def integer_replay():
    """Independent expansion into integer counts. No Fraction or generator calls."""
    terms = {}
    for t in range(6, 18):
        # Enumerate feasible costs instead of using the affine expression.
        distance = min(
            i * 201 + j * 617 + k * 1033
            for i in range(t + 1) for j in range(t + 1 - i) for k in [t - i - j]
            if i + 2 * j + 3 * k >= 17
        )
        num = comb(84, t) * 2**t * 196**t * 13**distance
        den = 195**t * 15**distance
        r_num, r_den = 195**t + 196**t, 2 * 195**t
        w_num, w_den = 38025**t + 38809**t, 2 * 38025**t
        if w_num * 195**t < w_den * 196**t:
            raise ArithmeticError("wrong maximum for the unmarked alphabet")
        full_num = num * (r_num * w_num)**1024
        full_den = den * (r_den * w_den)**1024
        if t < 17:
            terms[str(t)] = ((full_num << 416) + full_den - 1) // full_den

    # At 17 the marked maximum is the all-unit profile.
    if (6 * 38025**17 + 5 * 38809**17) * 195**17 > 12 * 38025**17 * 196**17:
        raise ArithmeticError("wrong maximum for the marked alphabet")

    def record(name, top, bottom):
        q, rem = divmod(top << 416, bottom)
        terms["17:" + name] = q + int(rem > 0)

    # Maximize over all atoms instead of using the mode formula.
    double = max(comb(960, j) * 225**j * 169**(960-j) for j in range(961))
    unit = max(comb(802, j) * 15**j * 13**(802-j) for j in range(803))
    record("many_double",
           full_num * (15 * 197 * double)**17,
           full_den * (2 * 392 * 394**960)**17)
    low_num = num * 196**(17 * 1024) * 6**479
    low_den = den * 195**(17 * 1024) * 5**479
    record("few_double_many_r",
           low_num * r_num**1024 * (15 * unit)**17,
           low_den * r_den**1024 * (2 * 28**802)**17)
    record("few_double_few_r",
           low_num * (5 * 195**17 + 3 * 196**17)**1024 * 5**399,
           low_den * (10 * 195**17)**1024 * 3**399)
    return terms


class CorrectnessCertificateTests(unittest.TestCase):
    def test_replay_rejects_modified_claim(self):
        with tempfile.TemporaryDirectory() as folder:
            altered = correctness.certificate()
            altered["strict_bound"] = "2^-343"
            path = Path(folder) / "altered.json"
            path.write_text(json.dumps(altered, indent=2) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "differs"):
                correctness.verify(path)

    def test_decision_envelope_exhaustive(self):
        levels = [0, 416, 832, 1248, 1665, 2081, 2497, 2913]
        gray = [0, 1, 3, 2, 6, 7, 5, 4]
        def nearest(value):
            return min(range(8), key=lambda i: min(
                (value - levels[i]) % 3329, (levels[i] - value) % 3329
            ))
        table = list(map(nearest, range(3329)))
        minima = [3329] * 3
        for sent, level in enumerate(levels):
            for n in range(-1664, 1665):
                for delta in range(-7, 8):
                    received = table[(level + n - delta) % 3329]
                    w = (gray[sent] ^ gray[received]).bit_count()
                    for i in range(w):
                        minima[i] = min(minima[i], abs(n))
        self.assertEqual(minima, [201, 617, 1033])
        self.assertEqual(correctness.alphabets()[1], minima)

    def test_rounding_profiles_with_independent_integer_rounding(self):
        def quantize(value, bins):
            slot = ((2 * value * bins + 3329) // 6658) % bins
            return (2 * slot * 3329 + bins) // (2 * bins)
        def distance(x, y):
            return min((x - y) % 3329, (y - x) % 3329)
        laws = Counter(
            tuple(sorted(distance(x, quantize(x + e, 2048)) for e in (-1, 0, 0, 1)))
            for x in range(3329)
        )
        self.assertEqual(laws, correctness.alphabets()[2])
        self.assertEqual(max(distance(x, quantize(x, 256)) for x in range(3329)), 7)

    def test_integer_replay_and_model_binding(self):
        path = Path(__file__).resolve().parents[1] / "analysis/results/correctness-v04.json"
        cert = json.loads(path.read_bytes())
        self.assertEqual(correctness.certificate(), cert)
        terms = integer_replay()
        self.assertEqual(cert["per_block_upper_numerators"], terms)
        total = 2 * sum(terms.values())
        self.assertEqual(total, 14354996873342744723274)
        self.assertLess(total, 1 << (416 - 342))
        self.assertEqual(D_ENV_LOG2, -342)
        result = evaluate(D_ENV_LOG2, -1, Queries())["qrom_bound"]
        self.assertEqual(result["correctness_term"], 8 * 2**-171)
        self.assertFalse(result["bound"]["nontrivial_under_half_advantage_convention"])
