import unittest

from vcb_kem.modulation import (
    bits_to_symbols,
    decode_levels,
    demodulate,
    symbols_to_bits,
    symbols_to_levels,
)
from vcb_kem.params import GRAY_VALUES, PAM_LEVELS, Q


class ModulationTests(unittest.TestCase):
    def test_all_gray_values_and_levels(self):
        bits = []
        for gray in GRAY_VALUES:
            bits.extend((gray >> 2 & 1, gray >> 1 & 1, gray & 1))
        bits.extend([0] * (252 - len(bits)))
        symbols = bits_to_symbols(bits)
        self.assertEqual(symbols[:8], list(range(8)))
        self.assertEqual(symbols_to_levels(symbols[:8] + [0] * 76), list(PAM_LEVELS) + [0] * 76)
        self.assertEqual(symbols_to_bits(symbols), bits)

    def test_every_level_and_wraparound(self):
        for symbol, level in enumerate(PAM_LEVELS):
            for delta in (-1, 0, 1, Q, -Q):
                decoded = demodulate([(level + delta) % Q] * 84)
                self.assertEqual(decoded, [symbol] * 84)

    def test_roundtrip_fixed_pattern(self):
        bits = [(i * i + 3 * i) % 2 for i in range(252)]
        levels = symbols_to_levels(bits_to_symbols(bits))
        self.assertEqual(decode_levels(levels), bits)

    def test_nearest_distance_and_tie_break(self):
        for value in range(Q):
            distances = [min((value - level) % Q, (level - value) % Q) for level in PAM_LEVELS]
            expected = min(range(8), key=lambda symbol: (distances[symbol], symbol))
            self.assertEqual(demodulate([value] * 84), [expected] * 84)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            bits_to_symbols([0] * 251)
        with self.assertRaises(ValueError):
            bits_to_symbols([2] * 252)
        with self.assertRaises(ValueError):
            symbols_to_bits([0] * 83)
        with self.assertRaises(ValueError):
            symbols_to_levels([8] * 84)
        with self.assertRaises(ValueError):
            demodulate([0] * 85)


if __name__ == "__main__":
    unittest.main()
