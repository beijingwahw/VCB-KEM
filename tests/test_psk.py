"""Independent vectors for the optional mask, and the width/depth corollary."""

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis import psk_profile, qrom
from vcb_kem import kem, psk


class PSKTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.v = json.loads((Path(__file__).parent / "vectors/kem.json").read_bytes())
        cls.ek, cls.dk = kem.expand_seed(bytes.fromhex(cls.v["d"] + cls.v["z"]))
        cls.ct = bytes.fromhex(cls.v["ciphertext"])
        cls.secret = psk.SharedSecret(bytes(range(64, 128)))

    def test_masked_known_answer(self):
        message = bytes.fromhex(self.v["message"])
        with patch.object(kem.secrets, "token_bytes", return_value=message):
            ct, ss = psk.encaps(self.ek, psk=self.secret)
        self.assertEqual(ct, self.ct)
        self.assertEqual(ss.hex(), "cb4de8ebea0c7e63451e45fdffe6d7d59fa4e010bba813c8f0ded5b137c8fd00")
        self.assertEqual(psk.decaps(self.dk, ct, psk=self.secret), ss)
        self.assertEqual(kem.decaps(self.dk, ct).hex(), self.v["shared_key"])

    def test_masked_reject(self):
        ct = bytearray(self.ct)
        case = self.v["tamper"]
        ct[case["offset"]] ^= case["xor"]
        ss = psk.decaps(self.dk, bytes(ct), psk=self.secret)
        self.assertEqual(ss.hex(), "67cb531bd89f5cd461c545ff64dce609f7577451be777f7e391de41f0bb38197")
        self.assertEqual(psk.decaps(self.dk, bytes(ct), psk=self.secret), ss)
        self.assertEqual(kem.decaps(self.dk, bytes(ct)).hex(), case["fallback_key"])

    def test_random_roundtrip_and_setup(self):
        sender = psk.SharedSecret.generate()
        receiver = psk.SharedSecret(sender.material)
        other = psk.SharedSecret.generate()
        ct, shared = psk.encaps(self.ek, psk=sender)
        self.assertEqual(len(sender.material), 64)
        self.assertEqual(repr(sender), "SharedSecret()")
        self.assertEqual(psk.decaps(self.dk, ct, psk=receiver), shared)
        self.assertNotEqual(psk.decaps(self.dk, ct, psk=other), shared)
        self.assertNotEqual(kem.decaps(self.dk, ct), shared)

    def test_no_implicit_mode_selection(self):
        for value in (bytes(63), bytes(65)):
            with self.assertRaises(ValueError):
                psk.SharedSecret(value)
        with self.assertRaises(TypeError):
            psk.SharedSecret(bytearray(64))
        for value in (None, bytes(64)):
            with self.assertRaises(TypeError):
                psk.encaps(self.ek, psk=value)
            with self.assertRaises(TypeError):
                psk.decaps(self.dk, self.ct, psk=value)
        with self.assertRaises(ValueError):
            psk.decaps(self.dk, self.ct[:-1], psk=self.secret)

    def test_full_ciphertext_binding(self):
        base = bytes(32)
        mask = psk._combine(self.secret, self.ct, base)
        for offset in (0, 1575):
            ct = bytearray(self.ct)
            ct[offset] ^= 1
            self.assertNotEqual(psk._combine(self.secret, bytes(ct), base), mask)
        self.assertEqual(psk._combine(self.secret, self.ct, mask), base)


class ScenarioTests(unittest.TestCase):
    def test_all_small_early_histories(self):
        for g, dec, present in product(product(range(2), repeat=3),
                                       product(range(3), repeat=2), product(range(2), repeat=2)):
            hits = sum(present[c] for c in g)
            errors = sum(dec[c] != m for m, c in enumerate(g))
            self.assertLessEqual(hits, sum(present) + errors)

    def test_adaptive_game_includes_early_queries_once(self):
        q = qrom.Queries(q_d=9)
        first = qrom.evaluate(q)
        adaptive = qrom.evaluate(q, pre=7)
        self.assertEqual(adaptive["budget"], first["budget"])
        self.assertEqual(F(adaptive["raw_upper"]) - F(first["raw_upper"]), F(7, 2**256) + F(1, 2**342))
        for bad in (10, -1, True):
            with self.assertRaises(ValueError):
                qrom.evaluate(q, pre=bad)

    def test_ten_thousand_corollary(self):
        s = psk_profile.scenario()
        upper = F(20003, 2**160) + F(1, 2**342)
        self.assertEqual(s["external_mask_slots_upper"], 10001 * 2**96)
        self.assertEqual(F(s["advantage_upper"]), upper)
        self.assertLess(upper, F(1, 2**145))
        self.assertGreater(upper, F(1, 2**146))
        s["certificate_replayed"] = qrom.replay_certificate()
        self.assertEqual(s, json.loads((qrom.CERT.parent / "qrom-psk.json").read_text()))

    def test_no_width_only_claim(self):
        s = psk_profile.scenario(layers=2**300)
        self.assertEqual(s["advantage_upper"], "1/2")
        self.assertFalse(s["within_lean_ten_thousand_schedule"])
        self.assertFalse(s["strictly_under_2^-145_in_model"])
        self.assertEqual(psk_profile.scenario(pre=0)["early_loss"], "0")
        for bad in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                psk_profile.scenario(width=bad)


if __name__ == "__main__":
    unittest.main()
