"""Small-instance semantics and exact arithmetic for docs/qrom.md."""

import argparse
from fractions import Fraction as F
from itertools import permutations, product
import json
import unittest
from unittest.mock import patch

from analysis import qrom
from analysis.ind_cca_bound import Queries
from scripts import verify_qrom


class BoundTests(unittest.TestCase):
    def test_exact_outward_rounding(self):
        step = F(1, 1 << qrom.BITS)
        for value in (F(0), qrom.MU, qrom.D, F(2, 3), F(85), F(1, 1 << 1000)):
            root = qrom.sqrt_upper(value)
            self.assertGreaterEqual(root**2, value)
            if value:
                self.assertLess((root - step)**2, value)
        self.assertEqual(qrom.sqrt_upper(qrom.MU), F(1, 2**128))
        self.assertEqual(qrom.sqrt_upper(qrom.D), F(1, 2**171))

    def test_assumption_validation(self):
        self.assertEqual(qrom.probability("2^-256"), qrom.MU)
        self.assertEqual(qrom.probability("1/3"), F(1, 3))
        for s in ("Infinity", "nan", "-1/8", "0/0", "3/2"):
            with self.assertRaises(argparse.ArgumentTypeError):
                qrom.probability(s)
        for alpha in (-1, F(3, 2), 0.25, True):
            with self.assertRaises(ValueError):
                qrom.evaluate(Queries(), alpha)
        with self.assertRaises(ValueError):
            Queries(q_j=True)

    def test_reversible_budget(self):
        q = Queries(q_g=2, q_h=3, q_j=5, q_d=7, q_rs=11, q_x=13)
        self.assertEqual(qrom.Budget.of(q), qrom.Budget(10, 9, 5, 576))
        r = qrom.evaluate(q, F(0), F(0))
        self.assertEqual({k: F(v) for k, v in r["terms_upper"].items()}, {
            "rejection": F(10, 2**128), "correctness": F(38, 2**171),
            "ideal_extraction": F(10, 2**128), "seed_extraction": F(11520, 2**128),
        })
        self.assertEqual(F(r["raw_upper"]), F(11540, 2**128) + F(38, 2**171))

    def test_no_extraction_or_rejection_from_classical_decaps(self):
        r = qrom.evaluate(Queries(q_d=1000, q_x=2**500))
        self.assertEqual(F(r["raw_upper"]), F(2004, 2**171))
        self.assertEqual(r["terms_upper"]["seed_extraction"], "0")

    def test_direct_event_and_seed_scaling(self):
        a, b = F(1, 2**203), F(1, 2**197)
        base = qrom.evaluate(Queries(q_g=7), a, b)
        changed = qrom.evaluate(Queries(q_g=7, q_x=2**31), a, b)
        self.assertEqual(F(base["ideal_ow_raw_upper"]), qrom.MU + 84*a + b)
        self.assertEqual(F(changed["raw_upper"]) - F(base["raw_upper"]), F(28 * 2**31, 2**128))
        self.assertEqual(changed["gap_status"], "user assumptions")

    def test_cap_and_large_query_counts(self):
        for count in (1, 2**800):
            r = qrom.evaluate(Queries(q_h=count))
            self.assertFalse(r["nontrivial_for_supplied_inputs"])
            self.assertEqual(r["capped_upper"], "1/2")
            self.assertEqual(r["gap_status"], "trivial")

    def test_checked_in_calculation(self):
        example = qrom.evaluate(Queries(1, 1, 1, 1, 1, 1))
        example["certificate_replayed"] = qrom.replay_certificate()
        self.assertEqual(example, json.loads((qrom.CERT.parent / "qrom.json").read_text()))

    def test_axiom_filter(self):
        transcript = "\n".join(f"'VCB.{name}' depends on axioms: [propext,\n Quot.sound]"
                               for name in verify_qrom.THEOREMS)
        self.assertIn("VCB.conditional_ind_cca", verify_qrom.dependencies(transcript))
        for invalid in ("", transcript + "\n" + transcript,
                        transcript.replace("propext", "sorryAx", 1),
                        transcript.replace("Quot.sound", "extra", 1)):
            with self.assertRaises(ValueError):
                verify_qrom.dependencies(invalid)


class GameTests(unittest.TestCase):
    def test_all_good_tables(self):
        # Two messages, three ciphertexts, one unused column and all binary keys.
        messages, ciphertexts = range(2), range(3)
        for g in permutations(ciphertexts, 2):
            invalid = next(c for c in ciphertexts if c not in g)
            for fallback, star in product(messages, g):
                dec = {g[0]: 0, g[1]: 1, invalid: fallback}
                for table in product(range(2), repeat=9):
                    # In each column the first entry is private rejection.
                    def swap(t):
                        result = list(t)
                        for c in ciphertexts:
                            if c != star and g[dec[c]] == c:
                                i, j = 3*c, 3*c + 1 + dec[c]
                                result[i], result[j] = t[j], t[i]
                        return tuple(result)
                    real = swap(table)
                    self.assertEqual(swap(real), table)
                    for c in ciphertexts:
                        if c != star:
                            idx = 1 + dec[c] if g[dec[c]] == c else 0
                            self.assertEqual(real[3*c + idx], table[3*c])
                        for m in messages:
                            idx = 0 if c != star and g[m] == c else 1 + m
                            self.assertEqual(real[3*c + 1 + m], table[3*c + idx])

    def test_imperfect_table_mismatch_is_local_to_failed_kdf_addresses(self):
        # Distinct labels expose a changed address even when binary keys could collide.
        for g in product(range(2), repeat=3):
            for dec in product(range(3), repeat=2):
                for star, c, m in product(range(2), range(2), range(3)):
                    column = [None, 0, 1, 2]
                    if c != star and g[dec[c]] == c:
                        j = 1 + dec[c]
                        column[0], column[j] = column[j], column[0]
                    simulated = None if c != star and g[m] == c else m
                    failed = c != star and g[m] == c and dec[c] != m
                    self.assertEqual(column[m + 1] != simulated, failed)
                    if c != star:
                        self.assertIsNone(column[1 + dec[c] if g[dec[c]] == c else 0])

    def test_challenge_collisions_leave_other_rows_unchanged(self):
        for g in product(range(2), repeat=3):
            for target, star in product(range(3), range(2)):
                planted = list(g)
                planted[target] = star
                for m, c in product(range(3), range(2)):
                    if m == target:
                        continue
                    def public(mapping):
                        return ("reject", c) if c != star and mapping[m] == c else ("H", m, c)
                    self.assertEqual(public(g), public(planted))
                    if c == star:
                        self.assertEqual(public(planted), ("H", m, c))

    def test_single_tag_mass_including_coincident_seeds(self):
        weights = ((1, 2, 3), (4, 5, 6), (7, 8, 9))
        total = sum(map(sum, weights))
        mass = sum(weights[0][d] + weights[1][s] + weights[2][r]
                   for d, s, r in product(range(3), repeat=3))
        self.assertEqual(F(mass, total * 3**3), F(1, 3))

    def test_reference_uses_disjoint_stream_addresses(self):
        from vcb_kem import pke, randomness
        seed = bytes(32)
        with patch.object(randomness, "_xof", wraps=randomness._xof) as stream:
            ek, _ = pke._generate_key_reference(seed)
            keys = [call.args[1:] for call in stream.call_args_list]
            stream.reset_mock()
            pke._encrypt_reference(ek, seed, seed)
            enc = [call.args[1:] for call in stream.call_args_list]
        matrix = {(b"A", i, j) for i in range(4) for j in range(4)}
        private = set(keys) - matrix
        ephemeral = set(enc) - matrix
        self.assertEqual((len(keys), len(enc)), (688, 108))
        self.assertEqual(set(keys) & set(enc), matrix)
        self.assertEqual(private, set(product((b"s", b"e"), range(84), range(4))))
        self.assertEqual(ephemeral, set(product((b"r", b"e1"), (0,), range(4))) |
                         {(b"e2", i, 0) for i in range(84)})
        self.assertEqual(2 * len(ephemeral), qrom.Budget.of(Queries(q_h=1)).private_calls)


if __name__ == "__main__":
    unittest.main()
