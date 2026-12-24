import math
import unittest

from analysis.dfr import (
    centered_binomial,
    compression_error_law,
    convolve,
    error_weight_laws,
    final_noise_law,
    iter_convolution,
    markov_dfr,
    model_dfr,
    product,
    shared_noise_fourth_moment_gap,
)
from vcb_kem.codec import compress, decompress
from vcb_kem.params import Q


class DFRTests(unittest.TestCase):
    def test_centered_binomial(self):
        law = centered_binomial()
        self.assertEqual(sum(law.values()), 1.0)
        self.assertEqual(law, {-2: 1 / 16, -1: 1 / 4, 0: 3 / 8, 1: 1 / 4, 2: 1 / 16})

    def test_convolution_and_product(self):
        left = {-1: 0.25, 1: 0.75}
        right = {0: 0.5, 2: 0.5}
        self.assertEqual(convolve(left, right), {-1: 0.125, 1: 0.5, 3: 0.375})
        self.assertEqual(product(left, right), {-2: 0.125, 0: 0.5, 2: 0.375})

    def test_iter_convolution(self):
        law = {-1: 0.5, 1: 0.5}
        stats = {"pruned_mass": 0.0, "pruning_events": 0}
        result = iter_convolution(law, 4, 0.0, stats)
        expected = {-4: 1 / 16, -2: 1 / 4, 0: 3 / 8, 2: 1 / 4, 4: 1 / 16}
        for value, probability in expected.items():
            self.assertAlmostEqual(result[value], probability)

    def test_compression_law_matches_project_rounding(self):
        for width in (4, 6, 10):
            law = compression_error_law(width)
            self.assertAlmostEqual(sum(law.values()), 1.0)
            expected = {}
            for value in range(Q):
                error = value - decompress(compress(value, width), width)
                error = (error + Q // 2) % Q - Q // 2
                expected[error] = expected.get(error, 0) + 1 / Q
            self.assertEqual(law, expected)

    def test_joint_symbol_error_weights(self):
        weights = error_weight_laws({0: 1.0})
        for law in weights:
            self.assertEqual(law, {0: 1.0, 1: 0.0, 2: 0.0, 3: 0.0})
        self.assertEqual(model_dfr(weights)["log2"], -math.inf)
        self.assertEqual(markov_dfr(weights), -math.inf)

    def test_shared_noise_is_not_unconditionally_independent(self):
        self.assertEqual(shared_noise_fourth_moment_gap(), 3.0)

    def test_tiny_noise_law(self):
        law, stats = final_noise_law(1, 10, 6, prune_log2=80)
        self.assertGreater(stats["retained_mass"], 0.999999)
        self.assertGreater(len(law), 1)

    def test_reference_parameter_estimates_and_pruning_stability(self):
        from analysis.dfr import analyze

        baseline = analyze(4, 11, 5, 300)
        candidate = analyze(4, 10, 6, 300)
        self.assertGreater(baseline["binary_256_union_log2"], -176)
        self.assertLess(baseline["binary_256_union_log2"], -174)
        self.assertAlmostEqual(candidate["independent_layer_model_dfr"]["log2"], -141.4056727793, places=8)
        self.assertAlmostEqual(candidate["raw_bit_probabilities"]["average"], 2.67280407813e-5, places=15)
        self.assertAlmostEqual(candidate["no_independence_markov_log2"], -8.6611058313, places=8)
        coarse = analyze(4, 10, 6, 200)
        self.assertAlmostEqual(
            coarse["independent_layer_model_dfr"]["log2"],
            candidate["independent_layer_model_dfr"]["log2"],
            places=8,
        )
        eta1 = analyze(4, 10, 6, 300, eta=1)
        self.assertAlmostEqual(eta1["variance"], 1211.2238801117, places=8)
        self.assertAlmostEqual(eta1["independent_layer_model_dfr"]["log2"], -452.3805141623, places=8)
        self.assertAlmostEqual(eta1["raw_bit_probabilities"]["average"], 7.78515244792e-11, places=20)


if __name__ == "__main__":
    unittest.main()
