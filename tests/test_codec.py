import random
import unittest

from vcb_kem.codec import (
    compress,
    compress_poly,
    decompress,
    decompress_poly,
    pack_coefficients,
    unpack_coefficients,
)
from vcb_kem.params import Q


class CodecTests(unittest.TestCase):
    def test_compression_known_answers(self):
        self.assertEqual(compress(0, 1), 0)
        self.assertEqual(compress(832, 1), 0)
        self.assertEqual(compress(833, 1), 1)
        self.assertEqual(decompress(0, 1), 0)
        self.assertEqual(decompress(1, 1), 1665)
        self.assertEqual(compress(Q - 1, 4), 0)
        self.assertEqual(decompress(15, 4), (15 * Q + 8) // 16)

    def test_pack_known_answer(self):
        self.assertEqual(pack_coefficients([0, 1], 12), bytes.fromhex("001000"))
        self.assertEqual(unpack_coefficients(bytes.fromhex("001000"), 12, 2), [0, 1])
        self.assertEqual(pack_coefficients([0, 1, 2, 3], 6), bytes.fromhex("40200c"))

    def test_pack_roundtrip(self):
        rng = random.Random(106)
        for width in (6, 10, 12):
            values = [rng.randrange(1 << width) for _ in range(256)]
            packed = pack_coefficients(values, width)
            self.assertEqual(len(packed), 256 * width // 8)
            self.assertEqual(unpack_coefficients(packed, width, 256), values)
            self.assertEqual(pack_coefficients(unpack_coefficients(packed, width, 256), width), packed)

    def test_poly_compression_roundtrip_shape(self):
        values = list(range(Q)) + [Q - 1]
        for width in (6, 10):
            compressed = compress_poly(values, width)
            self.assertTrue(all(0 <= value < 1 << width for value in compressed))
            self.assertEqual(decompress_poly(compressed, width), [decompress(value, width) for value in compressed])

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            pack_coefficients([1 << 12], 12)
        with self.assertRaises(ValueError):
            pack_coefficients([0], 6)
        with self.assertRaises(ValueError):
            unpack_coefficients(b"\x00", 12, 2)
        with self.assertRaises(ValueError):
            unpack_coefficients(b"\x00\x00\x00", 12, 1)
        with self.assertRaises(ValueError):
            decompress(64, 6)


if __name__ == "__main__":
    unittest.main()
