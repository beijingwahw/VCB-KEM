"""Regression tests for the numeric MLWE witness certificate."""

import json
import os
from fractions import Fraction as F
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis.mlwe_bound_certificate import _source_sha256, certificate


class MLWEBoundCertificateTests(unittest.TestCase):
    def test_provenance_is_portable_but_preserves_non_eol_bytes(self):
        def digest(raw):
            with patch.object(Path, "read_bytes", return_value=raw):
                return _source_sha256(Path("fixture.py"))

        self.assertEqual(digest(b"a\nb\n"), digest(b"a\r\nb\r\n"))
        for changed in (b"a\nb", b"a\rb\n", b"a \nb\n", b"a\nc\n"):
            self.assertNotEqual(digest(b"a\nb\n"), digest(changed))

    def test_git_subprocess_preserves_empty_config_values(self):
        # An explicit Python environment retains empty entries on Windows.
        environment = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "test.empty",
                       "GIT_CONFIG_VALUE_0": ""}
        with (patch.dict(os.environ, environment),
              patch("analysis.source_manifest.subprocess.run") as run):
            run.return_value.stdout = ""
            certificate(F(0), F(0))
        self.assertEqual(run.call_count, 2)
        for invocation in run.call_args_list:
            env = invocation.kwargs.get("env", {})
            for key, value in environment.items():
                self.assertEqual(env.get(key), value)

    def test_checked_in_numeric_witness(self):
        result = certificate(F(1, 2**256), F(1, 2**256))
        checked = json.loads(Path("analysis/results/mlwe-bound-certificate.json").read_text(encoding="utf-8"))
        self.assertEqual(result, checked)
        self.assertTrue(result["margin_satisfied"])
        self.assertEqual(result["joint_gap"], str(F(85, 2**256)))
        self.assertTrue(result["estimator"]["available"])

    def test_margin_rejects_large_external_witness(self):
        result = certificate(F(1, 2**256), F(100, 2**256))
        self.assertFalse(result["margin_satisfied"])


if __name__ == "__main__":
    unittest.main()
