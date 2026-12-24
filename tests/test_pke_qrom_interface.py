"""Regression tests for the concrete PKE to abstract QROM adapter."""

import json
from pathlib import Path
import unittest

from analysis import pke_qrom_interface


class PKEQROMInterfaceTests(unittest.TestCase):
    def test_runtime_witness_matches_checked_in_report(self):
        result = pke_qrom_interface.verify()
        checked = json.loads(
            Path("analysis/results/pke-qrom-interface.json").read_text(encoding="utf-8")
        )
        self.assertEqual(result, checked)
        self.assertEqual(result["formal_interface"], "VCB.Interface.Wrapper")
        self.assertEqual(result["counts"], {"valid": 4, "tampered": 4})

    def test_valid_and_reject_branches_are_bound(self):
        result = pke_qrom_interface.verify()
        self.assertTrue(all(row["valid_match"] for row in result["vectors"]))
        self.assertTrue(all(row["reject_match"] for row in result["vectors"]))


if __name__ == "__main__":
    unittest.main()
