import hashlib
import random
import unittest

from vcb_kem.codec import pack_coefficients
from vcb_kem.params import N, Q
from vcb_kem.ring import intt, multiply, multiply_naive, multiply_ntt, ntt


class RingTests(unittest.TestCase):
    def test_negacyclic_wrap(self):
        x = [0, 1] + [0] * (N - 2)
        highest = [0] * (N - 1) + [1]
        square = multiply_naive(x, x)
        self.assertEqual(square[2], 1)
        self.assertEqual(sum(square), 1)
        wrap = multiply_naive(highest, x)
        self.assertEqual(wrap[0], Q - 1)
        self.assertEqual(sum(wrap), Q - 1)

    def test_incomplete_ntt_known_answer_and_roundtrip(self):
        delta = [1] + [0] * (N - 1)
        self.assertEqual(ntt(delta), [1, 0] * (N // 2))
        self.assertEqual(intt(ntt(delta)), delta)
        rng = random.Random(203)
        for _ in range(4):
            values = [rng.randrange(Q) for _ in range(N)]
            self.assertEqual(intt(ntt(values)), values)

    def test_ntt_product_matches_independent_naive_product(self):
        rng = random.Random(3329)
        for _ in range(4):
            left = [rng.randrange(-20, 21) for _ in range(N)]
            right = [rng.randrange(-20, 21) for _ in range(N)]
            expected = multiply_naive(left, right)
            self.assertEqual(multiply(left, right), expected)
            self.assertEqual(intt(multiply_ntt(ntt(left), ntt(right))), expected)

    def test_ntt_product_extreme_values(self):
        highest = [0] * (N - 1) + [Q - 1]
        alternating = [Q - 1 if i % 2 else 1 for i in range(N)]
        cases = [
            ([Q - 1] * N, [Q - 1] * N),
            (highest, highest),
            (alternating, list(reversed(alternating))),
        ]
        for left, right in cases:
            self.assertEqual(multiply(left, right), multiply_naive(left, right))

    def test_product_known_answer(self):
        left = [(3 * i + 1) % 17 - 8 for i in range(N)]
        right = [(5 * i + 7) % 19 - 9 for i in range(N)]
        product = multiply(left, right)
        self.assertEqual(product[:16], [50, 60, 3311, 55, 3315, 128, 3143, 133, 3152, 206, 3235, 194, 3018, 36, 3188, 157])
        self.assertEqual(
            hashlib.sha256(pack_coefficients(product, 12)).hexdigest(),
            "d6c33b062c6962d5f11d0bfe4bff7960d4faac9c152b6816c6a111128f1a7f5c",
        )

    def test_invalid_length(self):
        with self.assertRaises(ValueError):
            ntt([0] * 255)
        with self.assertRaises(ValueError):
            multiply_naive([0] * N, [0] * 255)


if __name__ == "__main__":
    unittest.main()
