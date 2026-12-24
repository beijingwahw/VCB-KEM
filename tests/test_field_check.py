import unittest

from analysis.field_check import gcd, multiply_mod, pow_mod, remainder


class FieldCheckTests(unittest.TestCase):
    def test_binomial_reduction(self):
        modulus = [1, 0, 1]
        self.assertEqual(remainder([1, 0, 2], modulus, 3), [2])
        self.assertEqual(multiply_mod([0, 1], [0, 1], modulus, 3), [2])

    def test_polynomial_gcd(self):
        self.assertEqual(gcd([1, 0, 1], [0, 1], 3), [1])
        self.assertEqual(gcd([1, 0, 1], [1, 1], 2), [1, 1])

    def test_small_field_power(self):
        modulus = [1, 0, 1]
        self.assertEqual(pow_mod([0, 1], 2, modulus, 3), [2])
        self.assertEqual(pow_mod([0, 1], 4, modulus, 3), [1])


if __name__ == "__main__":
    unittest.main()
