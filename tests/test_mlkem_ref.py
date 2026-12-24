import hashlib
import json
import random
import unittest
from pathlib import Path

from mlkem_ref import (
    CIPHERTEXT_SIZE,
    CT_SIZE,
    DK_SIZE,
    EK_SIZE,
    SHARED_KEY_SIZE,
    decaps,
    encaps,
    keygen,
)

PROJECT_KAT = {
    "ek_sha256": "c7b8fa0aa471d5ae18922d6ccad5b31e1d84f92ae723abfd13747018740a8530",
    "dk_sha256": "3a2a676c5a242ee683cb6097c8f3e64fbef4d90267f9250ec2beab8f99621fad",
    "ciphertext_sha256": "bde0f5f0d8b4729062d5273782266d239c035de812fce8f69261683ea8cae3d0",
    "shared_key": "5ff1e110b4cc788bb3db34169bc5297a38f77838c5ebdfb88b2f8bdd64590512",
    "tamper_fallback": "3df22483c78bfdbeca478081f3918cea05cd8927e41331a95083d4d6f629ab01",
}


def _load_acvp_cases(mode):
    vector_path = Path(__file__).resolve().parent / "vectors" / "mlkem1024-acvp.json"
    if not vector_path.exists():
        raise RuntimeError(f"official ACVP vector subset is missing: {vector_path}")
    with vector_path.open(encoding="utf-8") as stream:
        document = json.load(stream)
    if not document["source"].startswith("NIST ACVP-Server official FIPS203"):
        raise ValueError("ACVP vector subset has an unexpected source")
    if mode == "keyGen":
        return [("keyGen", 0, item, item) for item in document["keygen"]]
    cases = []
    for function in (
        "encapsulation",
        "decapsulation",
        "decapsulationKeyCheck",
        "encapsulationKeyCheck",
    ):
        cases.extend((function, 0, item, item) for item in document[function])
    return cases


class MLKEMReferenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.d = bytes(range(32))
        cls.z = bytes(range(32, 64))
        cls.message = bytes(reversed(range(32)))
        cls.ek, cls.dk = keygen(cls.d, cls.z)
        cls.ciphertext, cls.shared_key = encaps(cls.ek, cls.message)

    def expected_fallback(self, ciphertext):
        return hashlib.shake_256(self.z + ciphertext).digest(32)

    def test_project_generated_known_answer(self):
        self.assertEqual((EK_SIZE, DK_SIZE, CT_SIZE), (1568, 3168, 1568))
        self.assertEqual(CIPHERTEXT_SIZE, CT_SIZE)
        self.assertEqual(SHARED_KEY_SIZE, 32)
        self.assertEqual(hashlib.sha256(self.ek).hexdigest(), PROJECT_KAT["ek_sha256"])
        self.assertEqual(hashlib.sha256(self.dk).hexdigest(), PROJECT_KAT["dk_sha256"])
        self.assertEqual(
            hashlib.sha256(self.ciphertext).hexdigest(),
            PROJECT_KAT["ciphertext_sha256"],
        )
        self.assertEqual(self.shared_key.hex(), PROJECT_KAT["shared_key"])
        self.assertEqual(decaps(self.dk, self.ciphertext), self.shared_key)
        tampered = bytes([self.ciphertext[0] ^ 1]) + self.ciphertext[1:]
        self.assertEqual(decaps(self.dk, tampered).hex(), PROJECT_KAT["tamper_fallback"])

    def test_deterministic_interfaces(self):
        self.assertEqual(keygen(self.d, self.z), (self.ek, self.dk))
        self.assertEqual(encaps(self.ek, self.message), (self.ciphertext, self.shared_key))

    def test_random_seeded_roundtrips(self):
        rng = random.Random(0xF2031024)
        for key_index in range(3):
            d = rng.randbytes(32)
            z = rng.randbytes(32)
            ek, dk = keygen(d, z)
            for message_index in range(4):
                message = rng.randbytes(32)
                with self.subTest(key=key_index, message=message_index):
                    ciphertext, shared_key = encaps(ek, message)
                    self.assertEqual(len(ciphertext), CT_SIZE)
                    self.assertEqual(len(shared_key), SHARED_KEY_SIZE)
                    self.assertEqual(decaps(dk, ciphertext), shared_key)

    def test_edge_message_roundtrips(self):
        messages = (
            bytes(32),
            bytes([0xFF]) * 32,
            bytes(range(32)),
            bytes(reversed(range(32))),
            hashlib.sha3_256(b"ML-KEM-1024 reference").digest(),
        )
        for message in messages:
            with self.subTest(message=message.hex()):
                ciphertext, shared_key = encaps(self.ek, message)
                self.assertEqual(decaps(self.dk, ciphertext), shared_key)

    def test_tampering_uses_exact_implicit_rejection(self):
        offsets = (0, 1, 17, 319, 703, 1023, 1407, 1408, 1409, 1565, 1566, 1567)
        for index in offsets:
            tampered = bytearray(self.ciphertext)
            tampered[index] ^= 1 << (index % 8)
            tampered = bytes(tampered)
            with self.subTest(offset=index):
                fallback = decaps(self.dk, tampered)
                self.assertNotEqual(fallback, self.shared_key)
                self.assertEqual(fallback, self.expected_fallback(tampered))
                self.assertEqual(decaps(self.dk, tampered), fallback)

    def test_arbitrary_equal_length_ciphertexts_return_fallback(self):
        for ciphertext in (bytes(CT_SIZE), bytes([0xFF]) * CT_SIZE):
            with self.subTest(first_byte=ciphertext[0]):
                self.assertEqual(decaps(self.dk, ciphertext), self.expected_fallback(ciphertext))

    def test_invalid_seed_and_message_lengths(self):
        for length in (0, 1, 31, 33):
            with self.subTest(argument="d", length=length):
                with self.assertRaises(ValueError):
                    keygen(bytes(length), self.z)
            with self.subTest(argument="z", length=length):
                with self.assertRaises(ValueError):
                    keygen(self.d, bytes(length))
            with self.subTest(argument="m", length=length):
                with self.assertRaises(ValueError):
                    encaps(self.ek, bytes(length))

    def test_invalid_key_and_ciphertext_lengths(self):
        for length in (0, 1, EK_SIZE - 1, EK_SIZE + 1):
            with self.subTest(argument="ek", length=length):
                with self.assertRaises(ValueError):
                    encaps(bytes(length), self.message)
        for length in (0, 1, DK_SIZE - 1, DK_SIZE + 1):
            with self.subTest(argument="dk", length=length):
                with self.assertRaises(ValueError):
                    decaps(bytes(length), self.ciphertext)
        for length in (0, 1, CT_SIZE - 1, CT_SIZE + 1):
            with self.subTest(argument="c", length=length):
                with self.assertRaises(ValueError):
                    decaps(self.dk, bytes(length))

    def test_invalid_public_coefficients(self):
        for polynomial, coefficient in ((0, 3329), (1, 4095), (3, 3346)):
            invalid = bytearray(self.ek)
            offset = 384 * polynomial
            invalid[offset] = coefficient & 0xFF
            invalid[offset + 1] = (invalid[offset + 1] & 0xF0) | (coefficient >> 8)
            with self.subTest(polynomial=polynomial, coefficient=coefficient):
                with self.assertRaises(ValueError):
                    encaps(bytes(invalid), self.message)

    def test_invalid_decapsulation_key_hash(self):
        invalid = bytearray(self.dk)
        invalid[DK_SIZE - 64] ^= 1
        with self.assertRaises(ValueError):
            decaps(bytes(invalid), self.ciphertext)


class ACVPTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.keygen_cases = _load_acvp_cases("keyGen")
        cls.encap_decap_cases = _load_acvp_cases("encapDecap")

    def cases(self, function):
        source = self.keygen_cases if function == "keyGen" else self.encap_decap_cases
        selected = [case for case in source if case[0] == function]
        if not selected:
            self.skipTest(f"ML-KEM-1024 ACVP {function} prompt/expected vectors are unavailable")
        return selected

    def test_acvp_keygen(self):
        for _, tg_id, prompt, expected in self.cases("keyGen"):
            with self.subTest(tgId=tg_id, tcId=prompt["tcId"]):
                ek, dk = keygen(bytes.fromhex(prompt["d"]), bytes.fromhex(prompt["z"]))
                self.assertEqual(ek, bytes.fromhex(expected["ek"]))
                self.assertEqual(dk, bytes.fromhex(expected["dk"]))

    def test_acvp_encapsulation(self):
        for _, tg_id, prompt, expected in self.cases("encapsulation"):
            with self.subTest(tgId=tg_id, tcId=prompt["tcId"]):
                ciphertext, shared_key = encaps(
                    bytes.fromhex(prompt["ek"]), bytes.fromhex(prompt["m"])
                )
                self.assertEqual(ciphertext, bytes.fromhex(expected["c"]))
                self.assertEqual(shared_key, bytes.fromhex(expected["k"]))

    def test_acvp_decapsulation(self):
        for _, tg_id, prompt, expected in self.cases("decapsulation"):
            with self.subTest(tgId=tg_id, tcId=prompt["tcId"]):
                shared_key = decaps(
                    bytes.fromhex(prompt["dk"]), bytes.fromhex(prompt["c"])
                )
                self.assertEqual(shared_key, bytes.fromhex(expected["k"]))

    def test_acvp_encapsulation_key_check(self):
        for _, tg_id, prompt, expected in self.cases("encapsulationKeyCheck"):
            with self.subTest(tgId=tg_id, tcId=prompt["tcId"]):
                try:
                    encaps(bytes.fromhex(prompt["ek"]), bytes(32))
                except ValueError:
                    passed = False
                else:
                    passed = True
                self.assertEqual(passed, expected["testPassed"])

    def test_acvp_decapsulation_key_check(self):
        for _, tg_id, prompt, expected in self.cases("decapsulationKeyCheck"):
            with self.subTest(tgId=tg_id, tcId=prompt["tcId"]):
                try:
                    decaps(bytes.fromhex(prompt["dk"]), bytes(CT_SIZE))
                except ValueError:
                    passed = False
                else:
                    passed = True
                self.assertEqual(passed, expected["testPassed"])


if __name__ == "__main__":
    unittest.main()
