import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from scripts import key_lifecycle, release_signing as signing


class KeyLifecycleAcceptanceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.openssl = shutil.which("openssl")
        if cls.openssl is None:
            raise unittest.SkipTest("OpenSSL is required for the real key lifecycle drill")

    def test_real_rotation_revocation_and_rollback_acceptance(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "acceptance"
            report = key_lifecycle.run_local_acceptance(output, openssl=self.openssl)
            expected_checks = {
                "custody-local-access-control",
                "initial-trust-activation",
                "sign-with-initial-key",
                "overlapping-key-rotation",
                "old-key-remains-valid-during-overlap",
                "sign-with-rotated-key",
                "revoke-old-key",
                "revoked-key-cannot-authenticate",
                "rotated-key-remains-valid",
                "authenticated-release-pointer-rollback",
                "revoked-key-rollback-is-rejected",
                "tampered-rollback-target-is-rejected",
                "stale-trust-rollback-is-rejected",
                "same-generation-key-reactivation-is-rejected",
            }
            self.assertTrue(report["passed"])
            self.assertEqual(
                {check["name"] for check in report["checks"]}, expected_checks
            )
            self.assertTrue(all(check["passed"] for check in report["checks"]))
            self.assertEqual(report["final_trust"]["generation"], 3)
            self.assertEqual(report["final_trust"]["active_key_ids"], ["lifecycle-b"])
            self.assertEqual(report["final_trust"]["revoked_key_ids"], ["lifecycle-a"])
            self.assertFalse(report["private_key_material_retained"])
            self.assertEqual(report["production_acceptance"]["status"], "blocked")
            self.assertFalse(report["production_acceptance"]["accepted"])
            self.assertEqual(
                report["source_sha256"]["scripts/release_signing.py"],
                hashlib.sha256(Path(signing.__file__).read_bytes()).hexdigest(),
            )
            report_path = output / "key-lifecycle-acceptance.json"
            self.assertEqual(json.loads(report_path.read_bytes()), report)
            self.assertEqual(list(output.iterdir()), [report_path])
            self.assertFalse(list(output.rglob("*.pem")))

    def test_acceptance_does_not_overwrite_existing_evidence(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            existing = output / "keep.json"
            existing.write_bytes(b"previous evidence")
            with self.assertRaisesRegex(key_lifecycle.KeyLifecycleError, "new or empty"):
                key_lifecycle.run_local_acceptance(output, openssl=self.openssl)
            self.assertEqual(existing.read_bytes(), b"previous evidence")


if __name__ == "__main__":
    unittest.main()
