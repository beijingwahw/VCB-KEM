"""Regression tests for the pure-public v0.5 profile."""

import json
import hashlib
from fractions import Fraction as F
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis import pure_public_v5
from vcb_kem import pure_public_v5 as v5


class PurePublicV5Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = json.loads((Path(__file__).parent / "vectors/kem.json").read_bytes())
        cls.message = bytes.fromhex(cls.vector["message"])
        cls.d = bytes.fromhex(cls.vector["d"])
        cls.z = bytes.fromhex("40" * 64)
        cls.seed = cls.d + cls.z
        cls.ek, cls.dk = v5.expand_seed(cls.seed)

    def test_lengths_and_round_trip(self):
        self.assertEqual(len(self.ek), v5.EK_SIZE)
        self.assertEqual(len(self.dk), v5.DK_V5_SIZE)
        self.assertEqual(len(self.seed), v5.COMPACT_SEED_BYTES)
        with patch.object(v5.secrets, "token_bytes", return_value=self.message):
            ct, ss = v5.encaps(self.ek)
        self.assertEqual(len(ct), v5.CIPHERTEXT_SIZE)
        self.assertEqual(v5.decaps(self.dk, ct), ss)
        v5.check_keypair(self.ek, self.dk, seed=self.seed)

    def test_deterministic_known_answer(self):
        ct, ss = v5.encaps_deterministic(self.ek, self.message)
        self.assertEqual(hashlib.sha256(ct).hexdigest(), "3ee554998e8c39d61aa034afcea03b776e6c8b43a1757ac3dc8da068ab9f615c")
        self.assertEqual(ss.hex(), "287ecd850e72e3efa7aa174744bcc8bfbe830c42bde4ff9053a7fafb6c921be4")
        self.assertNotEqual(ct, bytes.fromhex(self.vector["ciphertext"]))
        self.assertEqual(v5.decaps(self.dk, ct), ss)

    def test_tamper_uses_512_bit_seed_profile(self):
        ct = bytearray(v5.encaps_deterministic(self.ek, self.message)[0])
        ct[0] ^= 1
        reject = v5.decaps(self.dk, bytes(ct))
        self.assertEqual(reject.hex(), "48986c33285bd104a609cc2ae5ab2d8203e9a05c9b2aee8a4ff2da943ece70de")
        self.assertNotEqual(reject, self.v5_valid_key())

    def v5_valid_key(self):
        return v5.encaps_deterministic(self.ek, self.message)[1]

    def test_no_pre_shared_secret_parameter(self):
        self.assertNotIn("psk", v5.keygen.__annotations__)
        for value in (bytes(95), bytes(97)):
            with self.assertRaises(ValueError):
                v5.expand_seed(value)
        with self.assertRaises(ValueError):
            v5.decaps(self.dk[:-1], bytes.fromhex(self.vector["ciphertext"]))

    def test_resource_certificate_is_pure_public(self):
        report = pure_public_v5.ten_thousand(alpha4=F(1, 2**256), alpha88=F(1, 2**256))
        self.assertEqual(report, json.loads(Path('analysis/results/qrom-pure-public-v5.json').read_bytes()))
        self.assertTrue(report["within_certificate_schedule"])
        self.assertTrue(report["nontrivial_under_2^-64"])
        self.assertEqual(report["formal_theorem"], "VCB.public_adaptive_10k_64")
        self.assertEqual(
            report["implementation"]["sha256"],
            hashlib.sha256(Path(v5.__file__).read_bytes()).hexdigest(),
        )

    def test_no_default_hardness_assumption(self):
        report = pure_public_v5.ten_thousand()
        self.assertEqual(report["mode"], "symbolic-only")
        self.assertIsNone(report["formal_theorem"])
        for key in ("alpha4", "alpha88", "raw_upper", "nontrivial_under_2^-64"):
            self.assertNotIn(key, report)
        with self.assertRaises(ValueError):
            pure_public_v5.ten_thousand(alpha4=F(0))

    def test_pre_challenge_cost_and_total_budget(self):
        q = pure_public_v5.Queries(q_d=7)
        first = pure_public_v5.evaluate(q, F(0), F(0))
        both = pure_public_v5.evaluate(q, F(0), F(0), pre=3)
        self.assertEqual(F(both["raw_upper"]) - F(first["raw_upper"]), F(3, 2**256) + F(1, 2**342))
        self.assertEqual(both["budgets"]["real_g"], 8)
        for bad in (True, -1, 8):
            with self.assertRaises(ValueError):
                pure_public_v5.evaluate(q, pre=bad)

    def test_joint_premise_is_separate_from_numeric_comparison(self):
        for numerator, expected in [(99, True), (100, False)]:
            r = pure_public_v5.ten_thousand(alpha4=F(0), alpha88=F(numerator, 2**256))
            self.assertEqual(r["satisfies_joint_premise"], expected)
            self.assertEqual(bool(r["formal_theorem"]), expected)

    def test_deeper_schedule_is_not_silently_claimed(self):
        report = pure_public_v5.ten_thousand(depth=2**14, alpha4=F(0), alpha88=F(0))
        self.assertFalse(report["within_certificate_schedule"])
        self.assertFalse(report["nontrivial_under_2^-64"])


if __name__ == "__main__":
    unittest.main()
