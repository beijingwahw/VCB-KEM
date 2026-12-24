import json
from fractions import Fraction as F
from pathlib import Path
import unittest

from analysis.mlwe_reduction import profile, reduction, symbolic_reduction, symbolic_resource_scenario


class MLWEReductionTests(unittest.TestCase):
    def test_exact_hybrid_count_and_composition(self):
        result = reduction(F(1, 2**256), F(1, 2**256))
        self.assertEqual(result["single_column_hybrids"], 84)
        self.assertEqual(result["joint_88_row_hybrids"], 1)
        self.assertEqual(F(result["vcb_cpa_gap"]), F(85, 2**256))
        self.assertIn("U4(resources4)", result["formula"])
        self.assertEqual(result["resources"]["single_column"], "R4+(A)")
        self.assertEqual(result["resources"]["joint_88_row"], "R88+(A)")

    def test_checked_in_profile(self):
        checked = json.loads(Path("analysis/results/mlwe-pure-public-v5.json").read_text())
        self.assertEqual(checked, profile(F(1, 2**256), F(1, 2**256)))
        self.assertEqual(checked["mode"], "explicit-numeric")
        self.assertEqual(checked["formal_theorem"], "VCB.MLWEResourceProfile.hybrid_gap")
        self.assertEqual(checked["reduction"]["vcb_cpa_gap"], str(F(85, 2**256)))

    def test_custom_inputs_propagate_to_the_nested_resource_bound(self):
        result = profile(F(1, 4), F(1, 5))
        scenario = result["resource_scenario"]
        self.assertEqual((scenario["alpha4"], scenario["alpha88"]), ("1/4", "1/5"))
        self.assertEqual(scenario["hybrid_gap"], result["reduction"]["vcb_cpa_gap"])
        self.assertEqual(scenario["capped_upper"], "1/2")
        self.assertFalse(scenario["nontrivial_under_2^-64"])
        self.assertIsNone(scenario["formal_theorem"])
        for bad in ((F(0), None), (None, F(1)), (F(1), 0.5), (F(2), F(0))):
            with self.assertRaises(ValueError):
                profile(*bad)

    def test_symbolic_mode_does_not_insert_numeric_mlwe_claim(self):
        result = symbolic_reduction()
        self.assertEqual(result["vcb_cpa_gap"], "84*U4(resources4) + U88(resources88)")
        self.assertIn("uninstantiated", result["alpha4"])
        self.assertEqual(symbolic_resource_scenario()["query_bound"], 10001 * 2**12)


if __name__ == "__main__":
    unittest.main()
