"""Regression tests for the live sampler templates and conditional proofs."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import unittest

from analysis import v5_dynamic_contract as matrix, v5_sampler_lift as lift
from scripts import verify_qrom


class DynamicSamplerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c = lift.C_SOURCE.read_text(encoding="utf8")
        cls.py = lift.PY.read_text(encoding="utf8")
        cls.lean = lift.LEAN.read_text(encoding="utf8")

    def test_last_pair_and_refill_boundaries(self):
        _, raw, result = matrix.witness()
        self.assertEqual(len(raw), 8192)
        self.assertEqual(result["c_triples"][5:8], [256, 256, 257])
        self.assertEqual(result["c_triples"][-1], 1024)
        self.assertEqual(result["python_prefix_bytes"][6:8], [[768], [768, 1536]])
        self.assertEqual(result["python_prefix_bytes"][12:14], [[768, 1536], [768, 1536, 3072]])
        self.assertEqual(raw[:4], bytes([0, 0, 0, 13]))

    def test_python_rejects_substituted_data_or_schedule(self):
        streams, values, _, sizes = matrix.streams()
        with self.assertRaisesRegex(ValueError, "refill order"):
            matrix.check_python(streams, values, [[768]] * 16)
        changed = list(streams)
        changed[0] = bytes([1]) + changed[0][1:]
        with self.assertRaisesRegex(ValueError, "values"):
            matrix.check_python(changed, values, sizes)

    def test_bit_expressions_agree_in_three_languages(self):
        self.assertEqual(lift.check(self.c, self.py, self.lean), {
            "first": "(a.toNat ||| ((b.toNat &&& 15) <<< 8))",
            "second": "((b.toNat >>> 4) ||| (c.toNat <<< 4))",
        })
        for index, before, after in ((0, "0x0fu", "0x0eu"), (0, "data[1] >> 4", "data[1] >> 3"),
                                     (1, "offset + 2] << 4", "offset + 2] << 5"),
                                     (2, "b.toNat &&& 15", "b.toNat &&& 14")):
            texts = [self.c, self.py, self.lean]
            self.assertIn(before, texts[index])
            texts[index] = texts[index].replace(before, after)
            with self.subTest(before=before), self.assertRaises(ValueError):
                lift.check(*texts)

    def test_source_structure_is_fail_closed(self):
        for before, after in (("second < Q && accepted < N", "second < Q"),
                              ("while (accepted < N)", "while (accepted <= N)"),
                              ("#define Q 3329u", "#define Q 3330u"),
                              ("first < Q", "first <= Q")):
            with self.subTest(change=before), self.assertRaises(ValueError):
                lift.c_terms(self.c.replace(before, after))
        for before, after in (("size *= 2", "size += 2"), ("offset += 3", "offset += 2"),
                              ("and len(values) < N", ""), ("offset + 3 >", "offset + 3 >=")):
            with self.subTest(change=before), self.assertRaises(ValueError):
                lift.python_terms(self.py.replace(before, after))

    def test_conditioned_prefix_tiny_model(self):
        # Independent analogue with 4 candidates, 3 admissible values.
        for n in range(5):
            for k in range(6):
                histogram = Counter()
                for xs in product(range(4), repeat=k):
                    good = tuple(x for x in xs if x < 3)[:n]
                    if len(good) == n:
                        histogram[good] += 1
                if k < n:
                    self.assertFalse(histogram)
                else:
                    self.assertEqual(set(histogram), set(product(range(3), repeat=n)))
                    self.assertEqual(len(set(histogram.values())), 1)

    def test_registers_the_live_game_and_sampler(self):
        result = Path("analysis/results")
        proof = json.loads((result / "qrom-lean.json").read_bytes())
        outer = json.loads((result / "pure-public-v5-contract.json").read_bytes())
        core = json.loads((result / "pke-core-semantics.json").read_bytes())
        self.assertEqual(outer["matrix_source"], lift.verify())
        self.assertEqual(core["matrix_source"], lift.verify())
        self.assertEqual(proof["v5_game_replay"]["dynamic_matrix"], matrix.witness()[2])
        self.assertEqual(outer["games"]["dynamic_matrix"], matrix.witness()[2])
        for name in ("conditional_poly", "label_law", "refresh_identity", "refreshed_upper",
                     "reduced_mass", "coupled_prefix", "pre_coupling", "seeded_bound",
                     "grow_terminates", "universal_api", "dynamic_bound", "productive_bound"):
            axioms = proof["checked_axioms"]["VCB.QGame.Joint.V5." + name]
            self.assertLessEqual(set(axioms), verify_qrom.STANDARD)
        self.assertEqual(outer["games"]["coin_row_loss"], "8*q^2/2^256")
        self.assertEqual(outer["games"]["prefix_loss"], "pre/2^256 + fixedError")


if __name__ == "__main__":
    unittest.main()
