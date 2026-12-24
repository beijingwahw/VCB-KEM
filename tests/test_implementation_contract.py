"""Regression tests for the source-level pure-public contract."""

import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis.implementation_contract import _checked_lean, verify
from vcb_kem import pure_public_v5


class ImplementationContractTests(unittest.TestCase):
    def test_contract_matches_source(self):
        result = verify()
        self.assertEqual(result["constants"]["REJECT_SEED_BYTES"], 64)
        self.assertEqual(result["constants"]["COMPACT_SEED_BYTES"], 96)
        self.assertEqual(result["constants"]["CIPHERTEXT_SIZE"], 1576)
        self.assertEqual(result["constants"]["SHARED_KEY_BYTES"], 32)
        self.assertEqual(result["lean_contract"]["constants"], {
            "v5RejectSeedBytes": 64,
            "v5CompactSeedBytes": 96,
            "v5CiphertextBytes": 1576,
            "v5SharedKeyBytes": 32,
        })
        self.assertIn("v5_honest_roundtrip", result["lean_contract"]["theorems"])
        self.assertIn("resource_pure_public_10k_64", result["lean_contract"]["theorems"])
        self.assertEqual(
            result["sources"]["python"]["sha256"],
            hashlib.sha256(Path(pure_public_v5.__file__).read_bytes()).hexdigest(),
        )

    def test_wrapper_proof_cannot_be_stale_or_missing(self):
        name = "v5_failure_subset"
        report = json.loads(Path("analysis/results/qrom-lean.json").read_bytes())
        self.assertIn(name, _checked_lean(report, [name]))
        for bad in (["sorryAx"], None):
            report["checked_axioms"]["VCB." + name] = bad
            with self.assertRaisesRegex(ValueError, "untrusted"):
                _checked_lean(report, [name])
        report["formal_sha256"]["VCB.lean"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "stale"):
            _checked_lean(report, [name])

    def test_functional_replay_without_numeric_scenarios(self):
        scenarios = {"qrom-pure-public-v5.json", "qrom-pure-public-v5-xof.json",
                     "mlwe-bound-certificate.json", "xof-contract.json"}
        read = Path.read_bytes

        def guarded(path):
            if path.name in scenarios:
                raise FileNotFoundError(path.name)
            return read(path)

        with patch.object(Path, "read_bytes", guarded):
            result = verify(functional_only=True)
            with self.assertRaises(FileNotFoundError):
                verify()
        self.assertEqual(result, json.loads(Path("analysis/results/pure-public-v5-functional.json").read_bytes()))
        self.assertEqual(result["schema"], "vcb-pure-public-v5-functional-v1")
        self.assertNotIn("mlwe_numeric_witness", result)
        self.assertNotIn("qrom_bridge", result["fixed_xof_contract"])
        self.assertIsNone(result["fixed_xof_contract"]["report"]["ideal_bridge"]["epsilon_xof"])
        closure = result["security_obligations"]["functional_closure"].removeprefix("VCB.")
        self.assertIn(closure, result["games"]["checked_axioms"]["V5ConcreteClosure.lean"])
        for field, module in (("byte_model", "V5ByteAPI"), ("byte_game", "V5ByteGame"),
                              ("byte_bound", "V5ByteGame"), ("ideal_failure", "V5RowFailure"),
                              ("byte_row_bound", "V5RowFailure"), ("reader_extent", "V5Validation"),
                              ("reader_equivalence", "V5Accumulator"), ("decoder_equivalence", "V5Slices"),
                              ("reader_fragments", "V5KeySource"), ("decoded_game", "V5DecodedGame"),
                              ("decoded_bound", "V5DecodedGame")):
            key = result["security_obligations"][field].removeprefix("VCB.")
            self.assertIn(key, result["games"]["checked_axioms"][module + ".lean"])

    def test_checked_in_contract(self):
        result = verify()
        checked = json.loads(
            Path("analysis/results/pure-public-v5-contract.json").read_text(encoding="utf-8")
        )
        self.assertEqual(result, checked)
        self.assertEqual(
            checked["sources"]["native_c"]["sha256"],
            hashlib.sha256(Path("src/vcb_kem/_pke_native.c").read_bytes()).hexdigest(),
        )


if __name__ == "__main__":
    unittest.main()
