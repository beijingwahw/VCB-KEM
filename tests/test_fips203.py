import hashlib
import unittest

from analysis.verify_mlkem_acvp import COUNTS, SUITES, paired, verify
from scripts.prepare_acvp import checked


class FIPS203Tests(unittest.TestCase):
    def test_full_pinned_inventory(self):
        report = verify()
        self.assertEqual(report["total"], 240)
        self.assertEqual(report["counts"], dict.fromkeys(SUITES, COUNTS))
        self.assertEqual(report["failures"], [])
        self.assertTrue(report["passed"])

    def test_id_pairing_and_digest_checks(self):
        a, b = {"tgId": 1}, {"tgId": 2}
        self.assertEqual(list(paired([b, a], [a, b], "tgId")), [(a, a), (b, b)])
        for left, right in (([a], [a, b]), ([a, a], [a]), ([b], [b, b])):
            with self.assertRaises(ValueError):
                list(paired(left, right, "tgId"))
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            checked("keyGen-prompt", b"{}")

    def test_wire_sizes_and_rejection_for_each_parameter_set(self):
        sizes = {
            "ML-KEM-512": (800, 1632, 768),
            "ML-KEM-768": (1184, 2400, 1088),
            "ML-KEM-1024": (1568, 3168, 1568),
        }
        for name, suite in SUITES.items():
            with self.subTest(name=name):
                d, z, message = (hashlib.sha3_256((name + tag).encode()).digest()
                                 for tag in ("d", "z", "m"))
                ek, dk = suite.keygen(d, z)
                ct, ss = suite.encaps(ek, message)
                self.assertEqual((len(ek), len(dk), len(ct)), sizes[name])
                self.assertEqual(suite.decaps(dk, ct), ss)
                for i in (0, suite.u_bytes - 1, suite.u_bytes, len(ct) - 1):
                    bad = ct[:i] + bytes([ct[i] ^ 1]) + ct[i+1:]
                    self.assertEqual(suite.decaps(dk, bad), hashlib.shake_256(z + bad).digest(32))
                with self.assertRaises(ValueError):
                    suite.check_ek(ek[:-1])
                with self.assertRaises(ValueError):
                    suite.check_dk(dk + b"\0")
                with self.assertRaises(ValueError):
                    suite.decaps(dk, ct[:-1])
