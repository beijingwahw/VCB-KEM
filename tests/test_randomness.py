import hashlib
import unittest

from vcb_kem.params import DOMAIN, ETA1, K, N, Q
from vcb_kem.randomness import (
    derive_key,
    hash_g,
    hash_h,
    implicit_reject,
    sample_matrix,
    sample_poly,
)


class RandomnessTests(unittest.TestCase):
    def test_cbd_determinism_domains_and_range(self):
        seed = bytes(range(32))
        first = sample_poly(seed, b"s", 3, 2, ETA1)
        self.assertEqual(first, sample_poly(seed, b"s", 3, 2, ETA1))
        self.assertNotEqual(first, sample_poly(seed, b"e", 3, 2, ETA1))
        self.assertNotEqual(first, sample_poly(seed, b"s", 4, 2, ETA1))
        self.assertNotEqual(first, sample_poly(seed, b"s", 3, 3, ETA1))
        self.assertEqual(len(first), N)
        centered = [value if value <= ETA1 else value - Q for value in first]
        self.assertTrue(all(-ETA1 <= value <= ETA1 for value in centered))
        self.assertLess(abs(sum(centered)), 100)

    def test_matrix_rejection_sampling(self):
        seed = bytes(reversed(range(32)))
        matrix = sample_matrix(seed, K, K)
        self.assertEqual(matrix, sample_matrix(seed, K, K))
        self.assertEqual(len(matrix), K)
        self.assertTrue(all(len(row) == K for row in matrix))
        self.assertTrue(all(len(poly) == N for row in matrix for poly in row))
        self.assertTrue(all(0 <= value < Q for row in matrix for poly in row for value in poly))

    def test_hash_and_reject_known_answers(self):
        self.assertEqual(hash_h(b"test"), hashlib.sha3_256(DOMAIN + b"/Htest").digest())
        self.assertEqual(hash_g(b"test"), hashlib.sha3_256(DOMAIN + b"/Gtest").digest())
        message = bytes(range(32))
        ciphertext = b"test ciphertext"
        self.assertEqual(
            derive_key(message, ciphertext),
            hashlib.shake_256(DOMAIN + b"/KDF" + message + ciphertext).digest(32),
        )
        ciphertext = b"ciphertext"
        self.assertEqual(
            implicit_reject(bytes(32), ciphertext),
            hashlib.shake_256(DOMAIN + b"/J" + bytes(32) + ciphertext).digest(32),
        )

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            sample_poly(bytes(31), b"s", 0, 0, ETA1)
        with self.assertRaises(ValueError):
            sample_poly(bytes(32), b"s", 256, 0, ETA1)
        with self.assertRaises(ValueError):
            sample_poly(bytes(32), b"s", 0, 0, 3)


if __name__ == "__main__":
    unittest.main()
