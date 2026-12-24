import hashlib
import json
import unittest
from pathlib import Path
from unittest.mock import patch

from vcb_kem import decaps, encaps, keygen
from vcb_kem.kem import EK_HASH_OFFSET, encaps_deterministic, keygen_deterministic
from vcb_kem.params import CIPHERTEXT_SIZE, DK_SIZE, DOMAIN, EK_SIZE
from vcb_kem.pke import U_BYTES


class KEMTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (Path(__file__).parent / "vectors" / "kem.json").open(encoding="utf-8") as stream:
            cls.vector = json.load(stream)
        cls.d = bytes.fromhex(cls.vector["d"])
        cls.z = bytes.fromhex(cls.vector["z"])
        cls.message = bytes.fromhex(cls.vector["message"])
        cls.ek, cls.dk = keygen_deterministic(cls.d, cls.z)
        cls.ciphertext, cls.shared_key = encaps_deterministic(cls.ek, cls.message)

    def test_project_generated_known_answer(self):
        self.assertEqual(self.vector["source"], "project-generated")
        self.assertEqual(len(self.ek), EK_SIZE)
        self.assertEqual(len(self.dk), DK_SIZE)
        self.assertEqual(len(self.ciphertext), CIPHERTEXT_SIZE)
        self.assertEqual(hashlib.sha256(self.ek).hexdigest(), self.vector["ek_sha256"])
        self.assertEqual(hashlib.sha256(self.dk).hexdigest(), self.vector["dk_sha256"])
        self.assertEqual(hashlib.sha256(self.ciphertext).hexdigest(), self.vector["ciphertext_sha256"])
        self.assertEqual(self.ciphertext.hex(), self.vector["ciphertext"])
        self.assertEqual(self.shared_key.hex(), self.vector["shared_key"])
        self.assertEqual(decaps(self.dk, self.ciphertext), self.shared_key)

    def test_encapsulation_secret_derivation_does_not_use_python_hash_helpers(self):
        with (
            patch("vcb_kem.randomness.hash_g", side_effect=AssertionError("Python G called")),
            patch("vcb_kem.randomness.derive_key", side_effect=AssertionError("Python KDF called")),
        ):
            ciphertext, shared_key = encaps_deterministic(self.ek, self.message)
        self.assertEqual(ciphertext, self.ciphertext)
        self.assertEqual(shared_key, self.shared_key)

    def test_real_random_api_roundtrip(self):
        ek, dk = keygen()
        ciphertext, shared_key = encaps(ek)
        self.assertEqual(len(ciphertext), CIPHERTEXT_SIZE)
        self.assertEqual(decaps(dk, ciphertext), shared_key)

    def test_multiple_message_roundtrips(self):
        seeded = hashlib.shake_256(b"VCB roundtrip messages").digest(11 * 32)
        messages = [
            bytes(32),
            bytes([0xFF]) * 32,
            bytes(range(32)),
            bytes(reversed(range(32))),
            hashlib.sha3_256(b"second BCH block").digest(),
        ]
        messages.extend(seeded[offset:offset + 32] for offset in range(0, len(seeded), 32))
        self.assertEqual(len(messages), 16)
        for message in messages:
            with self.subTest(message=message.hex()):
                ciphertext, shared_key = encaps_deterministic(self.ek, message)
                self.assertEqual(decaps(self.dk, ciphertext), shared_key)

    def expected_fallback(self, ciphertext):
        return hashlib.shake_256(DOMAIN + b"/J" + self.z + ciphertext).digest(32)

    def test_tampering_uses_exact_implicit_rejection(self):
        offsets = (
            0, 1, 17, 319, 640, 1023,
            U_BYTES - 1, U_BYTES, U_BYTES + 1,
            CIPHERTEXT_SIZE - 49, CIPHERTEXT_SIZE - 2, CIPHERTEXT_SIZE - 1,
        )
        for index in offsets:
            tampered = bytearray(self.ciphertext)
            tampered[index] ^= 1 << (index % 8)
            tampered = bytes(tampered)
            with self.subTest(offset=index):
                fallback = decaps(self.dk, tampered)
                self.assertNotEqual(fallback, self.shared_key)
                self.assertEqual(fallback, self.expected_fallback(tampered))
                self.assertEqual(decaps(self.dk, tampered), fallback)

    def test_all_zero_and_tampered_known_answer(self):
        zero_ciphertext = bytes(CIPHERTEXT_SIZE)
        self.assertEqual(decaps(self.dk, zero_ciphertext), self.expected_fallback(zero_ciphertext))
        item = self.vector["tamper"]
        tampered = bytearray(self.ciphertext)
        tampered[item["offset"]] ^= item["xor"]
        self.assertEqual(decaps(self.dk, bytes(tampered)).hex(), item["fallback_key"])

    def test_invalid_ciphertext_and_key_lengths(self):
        for length in (0, 1, CIPHERTEXT_SIZE - 1, CIPHERTEXT_SIZE + 1):
            with self.subTest(length=length):
                with self.assertRaises(ValueError):
                    decaps(self.dk, bytes(length))
        with self.assertRaises(ValueError):
            decaps(self.dk[:-1], self.ciphertext)
        with self.assertRaises(ValueError):
            encaps_deterministic(self.ek[:-1], self.message)
        with self.assertRaises(ValueError):
            encaps_deterministic(self.ek, self.message[:-1])
        with self.assertRaises(ValueError):
            keygen_deterministic(self.d[:-1], self.z)

    def test_invalid_public_coefficient(self):
        invalid = bytearray(self.ek)
        invalid[0] = 0x01
        invalid[1] = (invalid[1] & 0xF0) | 0x0D
        with self.assertRaises(ValueError):
            encaps_deterministic(bytes(invalid), self.message)

    def test_invalid_decapsulation_key_hash(self):
        invalid = bytearray(self.dk)
        invalid[EK_HASH_OFFSET] ^= 1
        with self.assertRaises(ValueError):
            decaps(bytes(invalid), self.ciphertext)


if __name__ == "__main__":
    unittest.main()
