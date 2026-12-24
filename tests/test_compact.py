import contextlib
import hashlib
import io
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import vcb_kem as vcb
from vcb_kem import cli, kem


class CompactKeyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.vector = json.loads((Path(__file__).parent / "vectors/kem.json").read_bytes())
        cls.seed = bytes.fromhex(cls.vector["d"] + cls.vector["z"])
        cls.ek, cls.dk = vcb.expand_seed(cls.seed)
        cls.ct = bytes.fromhex(cls.vector["ciphertext"])

    def test_original_v04_known_answers(self):
        for label, value in (("ek", self.ek), ("dk", self.dk)):
            self.assertEqual(hashlib.sha256(value).hexdigest(), self.vector[label + "_sha256"])
        self.assertEqual(vcb.decaps_from_seed(self.seed, self.ct).hex(), self.vector["shared_key"])
        damaged = bytearray(self.ct)
        case = self.vector["tamper"]
        damaged[case["offset"]] ^= case["xor"]
        self.assertEqual(vcb.decaps_from_seed(self.seed, bytes(damaged)).hex(), case["fallback_key"])

    def test_random_key_reuse(self):
        ek, seed = vcb.keygen_compact()
        self.assertEqual(len(seed), vcb.SEED_SIZE)
        self.assertEqual(vcb.SEED_SIZE, 64)
        restored, dk = vcb.expand_seed(seed)
        self.assertEqual(restored, ek)
        vcb.check_keypair(ek, dk, seed=seed)
        for _ in range(2):
            ct, ss = vcb.encaps(ek)
            self.assertEqual(vcb.decaps_from_seed(seed, ct), ss)
            self.assertEqual(vcb.decaps(dk, ct), ss)

    def test_separate_formats_and_fail_fast(self):
        for value in (b"", self.seed[:-1], self.seed + b"x", self.dk):
            with self.assertRaises(ValueError):
                vcb.expand_seed(value)
        with self.assertRaises(TypeError):
            vcb.expand_seed(bytearray(self.seed))
        with self.assertRaises(ValueError):
            vcb.decaps(self.seed, self.ct)
        with patch.object(kem, "expand_seed", side_effect=AssertionError("premature expansion")):
            with self.assertRaises(ValueError):
                vcb.decaps_from_seed(self.seed, self.ct[:-1])
            with self.assertRaises(TypeError):
                vcb.decaps_from_seed(self.seed, bytearray(self.ct))

    def test_pairwise_and_seed_checks_are_distinct(self):
        other_ek, other_dk = vcb.expand_seed(bytes(reversed(self.seed)))
        with self.assertRaisesRegex(ValueError, "encapsulation key"):
            vcb.check_keypair(other_ek, self.dk)
        mismatched = other_dk[:kem.SECRET_BYTES] + self.dk[kem.SECRET_BYTES:]
        with self.assertRaisesRegex(ValueError, "consistency"):
            vcb.check_keypair(self.ek, mismatched)
        wrong_z = self.dk[:-1] + bytes([self.dk[-1] ^ 1])
        vcb.check_keypair(self.ek, wrong_z)
        with self.assertRaisesRegex(ValueError, "seed"):
            vcb.check_keypair(self.ek, wrong_z, seed=self.seed)

    def test_archive_kat_checks_exact_rejection(self):
        with contextlib.redirect_stdout(io.StringIO()):
            cli.self_test()
        with patch.object(cli, "decaps_from_seed", return_value=bytes(32)):
            with self.assertRaisesRegex(RuntimeError, "known-answer"):
                cli.self_test()
