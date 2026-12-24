import hashlib
import json
from pathlib import Path
import random
import unittest
from unittest.mock import patch

from vcb_kem import pke
from vcb_kem.params import CIPHERTEXT_SIZE, EK_SIZE, MESSAGE_BYTES
from vcb_kem.randomness import derive_key, hash_g, implicit_reject


class PKENativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (Path(__file__).parent / "vectors" / "kem.json").open(encoding="utf-8") as stream:
            cls.vector = json.load(stream)
        cls.d = bytes.fromhex(cls.vector["d"])
        cls.message = bytes.fromhex(cls.vector["message"])
        cls.coins = hashlib.sha3_256(b"native PKE differential").digest()
        cls.ek, cls.secret = pke.generate_key(cls.d)

    def test_keygen_matches_independent_python_reference(self):
        self.assertEqual((self.ek, self.secret), pke._generate_key_reference(self.d))
        self.assertEqual(len(self.ek), EK_SIZE)

    def test_encrypt_and_decrypt_match_python_reference(self):
        ciphertext = pke.encrypt(self.ek, self.message, self.coins)
        self.assertEqual(ciphertext, pke._encrypt_reference(self.ek, self.message, self.coins))
        self.assertEqual(pke.decrypt(self.secret, ciphertext), self.message)
        self.assertEqual(pke._decrypt_reference(self.secret, ciphertext), self.message)
        self.assertEqual(len(ciphertext), CIPHERTEXT_SIZE)

    def test_multiple_messages_match_reference(self):
        stream = hashlib.shake_256(b"native PKE messages").digest(4 * MESSAGE_BYTES)
        for offset in range(0, len(stream), MESSAGE_BYTES):
            message = stream[offset:offset + MESSAGE_BYTES]
            with self.subTest(message=message.hex()):
                ciphertext = pke.encrypt(self.ek, message, self.coins)
                self.assertEqual(ciphertext, pke._encrypt_reference(self.ek, message, self.coins))
                self.assertEqual(pke.decrypt(self.secret, ciphertext), message)

    def test_message_and_coin_boundaries_match_python_reference(self):
        cases = (
            (bytes(32), bytes(32)),
            (bytes([255]) * 32, bytes([255]) * 32),
            (bytes(range(32)), bytes(reversed(range(32)))),
            (bytes([0x55, 0xAA]) * 16, bytes([0xAA, 0x55]) * 16),
        )
        for message, coins in cases:
            with self.subTest(message=message.hex(), coins=coins.hex()):
                ciphertext = pke.encrypt(self.ek, message, coins)
                self.assertEqual(
                    ciphertext,
                    pke._encrypt_reference(self.ek, message, coins),
                )
                self.assertEqual(pke.decrypt(self.secret, ciphertext), message)
                self.assertEqual(
                    pke._decrypt_reference(self.secret, ciphertext), message
                )

    def test_coefficient_and_ciphertext_boundaries_match_python_reference(self):
        boundary = (
            0, 1, pke.Q - 2, pke.Q - 1,
            pke.Q // 2 - 1, pke.Q // 2, pke.Q // 2 + 1,
            832, 833, 1664, 1665, 2047, 2048,
        )
        vector = [
            [
                [
                    boundary[(index + 3 * row + 5 * layer) % len(boundary)]
                    for index in range(pke.N)
                ]
                for row in range(pke.K)
            ]
            for layer in range(pke.LAYERS)
        ]
        packed = pke._pack_vector(vector)
        rho = hashlib.sha3_256(b"native PKE boundary matrix").digest()
        ek = packed + rho
        message = bytes(range(32))
        coins = bytes(reversed(range(32)))
        ciphertext = pke.encrypt(ek, message, coins)
        self.assertEqual(ciphertext, pke._encrypt_reference(ek, message, coins))

        for name, candidate in (
            ("zero", bytes(CIPHERTEXT_SIZE)),
            ("one", bytes([255]) * CIPHERTEXT_SIZE),
            ("encrypted", ciphertext),
        ):
            with self.subTest(ciphertext=name):
                self.assertEqual(
                    pke.decrypt(packed, candidate),
                    pke._decrypt_reference(packed, candidate),
                )

    def test_deterministic_random_inputs_match_python_reference(self):
        rng = random.Random(0xC0FFEE)
        for key_case in range(2):
            d = rng.randbytes(32)
            ek, secret = pke.generate_key(d)
            with self.subTest(key_case=key_case, operation="generate_key"):
                self.assertEqual((ek, secret), pke._generate_key_reference(d))
            for message_case in range(3):
                message = rng.randbytes(MESSAGE_BYTES)
                coins = rng.randbytes(32)
                with self.subTest(key_case=key_case, message_case=message_case):
                    ciphertext = pke.encrypt(ek, message, coins)
                    self.assertEqual(
                        ciphertext, pke._encrypt_reference(ek, message, coins)
                    )
                    self.assertEqual(pke.decrypt(secret, ciphertext), message)
                    self.assertEqual(
                        pke._decrypt_reference(secret, ciphertext), message
                    )

    def test_decrypt_prefix_matches_full_ntt_at_accumulator_boundaries(self):
        # Exercise large unsigned row sums, negacyclic wrap and both positive terms.
        u = [[2047 - (i + row) % 3 for i in range(pke.N)] for row in range(pke.K)]
        u_ntt = pke._ntt_vector([pke.decompress_poly(row, pke.DU) for row in u])
        encoded = pke.pack_coefficients((x for row in u for x in row), pke.DU)
        message = bytes(range(32))
        levels = pke._message_levels(message)
        secret = []
        v = [0] * (pke.CODE_BLOCKS * pke.LAYERS)
        for layer in range(pke.LAYERS):
            rows = []
            for row in range(pke.K):
                poly = [0 if layer % 2 == 0 else pke.Q - 1] * pke.N
                poly[:2] = [pke.Q - 1, (layer + row) % pke.Q]
                poly[-1] = (41 * layer + row) % pke.Q
                rows.append(poly)
            secret.append(rows)
            product = pke._dot_ntt(pke._ntt_vector(rows), u_ntt)
            for block in range(pke.CODE_BLOCKS):
                v[block * pke.LAYERS + layer] = pke.compress(
                    product[block] + levels[block][layer], pke.DV
                )
        self.assertEqual(pke.decrypt(pke._pack_vector(secret), encoded + bytes(v)), message)

    def test_controlled_bch_and_tamper_semantics(self):
        from analysis import side_channel

        evaluation = side_channel.build_evaluation()
        for operation in side_channel._operations(evaluation):
            if operation.measurement != "decaps":
                continue
            with self.subTest(operation=operation.operation_id):
                self.assertEqual(operation.function(), operation.expected)

    def test_public_entry_points_do_not_use_python_secret_helpers(self):
        helpers = ("ntt", "intt", "multiply_ntt", "sample_poly", "sample_matrix", "demodulate")
        with patch.multiple(pke, **{name: unittest.mock.Mock(side_effect=AssertionError(name)) for name in helpers}):
            ciphertext = pke.encrypt(self.ek, self.message, self.coins)
            self.assertEqual(pke.decrypt(self.secret, ciphertext), self.message)
            self.assertEqual(pke.generate_key(self.d), (self.ek, self.secret))

    def test_fo_derivation_and_final_selection(self):
        valid = bytes(range(32))
        reject = bytes(reversed(range(32)))
        self.assertEqual(pke.select_key(valid, reject, 1), valid)
        self.assertEqual(pke.select_key(valid, reject, 0), reject)
        ek_hash = hashlib.sha3_256(self.ek).digest()
        self.assertEqual(pke.derive_coins(ek_hash, self.message), hash_g(ek_hash + self.message))
        ciphertext = pke.encrypt(self.ek, self.message, self.coins)
        z = bytes(reversed(range(32)))
        self.assertEqual(pke.derive_key(self.message, ciphertext), derive_key(self.message, ciphertext))
        self.assertEqual(
            pke.finish(self.message, ciphertext, z, 1),
            derive_key(self.message, ciphertext),
        )
        self.assertEqual(
            pke.finish(self.message, ciphertext, z, 0),
            implicit_reject(z, ciphertext),
        )

    def test_selector_is_a_native_bit_not_python_truth_conversion(self):
        class Selector(int):
            def __bool__(self):
                raise AssertionError("Python truth conversion was invoked")

        valid = bytes(range(32))
        reject = bytes(reversed(range(32)))
        ciphertext = pke.encrypt(self.ek, self.message, self.coins)
        z = bytes(reversed(range(32)))
        self.assertEqual(pke.select_key(valid, reject, Selector(1)), valid)
        self.assertEqual(pke.finish(self.message, ciphertext, z, Selector(0)), implicit_reject(z, ciphertext))
        for function, arguments in (
            (pke.select_key, (valid, reject)),
            (pke.finish, (self.message, ciphertext, z)),
        ):
            for value in (-1, 2):
                with self.subTest(function=function.__name__, value=value):
                    with self.assertRaises(ValueError):
                        function(*arguments, value)
            with self.subTest(function=function.__name__, value="overflow"):
                with self.assertRaises(OverflowError):
                    function(*arguments, 1 << 100)
            for value in (None, 1.0, "1", []):
                with self.subTest(function=function.__name__, value=repr(value)):
                    with self.assertRaises(TypeError):
                        function(*arguments, value)

    def test_public_input_validation(self):
        ciphertext = pke.encrypt(self.ek, self.message, self.coins)
        for function, arguments in (
            (pke.generate_key, (self.d[:-1],)),
            (pke.encrypt, (self.ek[:-1], self.message, self.coins)),
            (pke.encrypt, (self.ek, self.message[:-1], self.coins)),
            (pke.encrypt, (self.ek, self.message, self.coins[:-1])),
            (pke.decrypt, (self.secret[:-1], ciphertext)),
            (pke.decrypt, (self.secret, ciphertext[:-1])),
        ):
            with self.subTest(function=function.__name__, arguments=len(arguments)):
                with self.assertRaises(ValueError):
                    function(*arguments)
        with self.assertRaises(TypeError):
            pke.decrypt(self.secret, bytearray(ciphertext))

        invalid_ek = bytearray(self.ek)
        invalid_ek[0] = 1
        invalid_ek[1] = (invalid_ek[1] & 0xF0) | 0x0D
        with self.assertRaises(ValueError):
            pke.encrypt(bytes(invalid_ek), self.message, self.coins)
        with self.assertRaises(ValueError):
            pke.decrypt(bytes(invalid_ek[:len(self.secret)]), ciphertext)


if __name__ == "__main__":
    unittest.main()
