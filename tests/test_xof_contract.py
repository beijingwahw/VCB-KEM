"""Regression tests for the fixed SHAKE-256 source/runtime contract."""

import json
from fractions import Fraction
from pathlib import Path
import unittest

from analysis import xof_bridge, xof_contract


class XOFContractTests(unittest.TestCase):
    def test_fixed_source_and_runtime_contract(self):
        result = xof_contract.verify(Fraction(1, 2**256))
        self.assertEqual(result["source"]["algorithm"], "SHAKE256")
        self.assertTrue(result["source"]["domains_disjoint"])
        self.assertEqual(result["source"]["output_bytes"], 32)
        self.assertEqual(result["ideal_bridge"]["epsilon_xof"], str(Fraction(1, 2**256)))
        self.assertEqual(result, json.loads(Path("analysis/results/xof-contract.json").read_text(encoding="utf-8")))

    def test_domain_strings_are_distinct(self):
        result = xof_contract.verify()
        self.assertNotEqual(result["source"]["valid_domain"], result["source"]["reject_domain"])
        self.assertEqual(set(result["runtime"]), {"kdf_sha256", "reject_sha256", "sampling_sha256"})

    def test_fixed_xof_distance_is_composed_into_qrom_bound(self):
        result = xof_bridge.compose(Fraction(1, 2**256))
        checked = json.loads(Path("analysis/results/qrom-pure-public-v5-xof.json").read_text(encoding="utf-8"))
        self.assertEqual(result, checked)
        self.assertTrue(result["nontrivial_under_2^-64"])


if __name__ == "__main__":
    unittest.main()
