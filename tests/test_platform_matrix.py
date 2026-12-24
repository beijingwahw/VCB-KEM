"""Unit checks for the cross-platform accounting rules."""

import unittest

from scripts import verify_platform as matrix


def reports():
    return {
        name: {
            "target": name,
            "source_sha256": "common",
            "gil_enabled": name == "windows-msvc",
            "passed": ["windows-only"] if name == "windows-msvc" else sorted(matrix.REQUIRED),
            "skipped": dict.fromkeys(matrix.REQUIRED, "requires Linux") if name == "windows-msvc"
                       else {"windows-only": "requires Windows"},
        }
        for name in matrix.TARGETS
    }


class PlatformCoverageTests(unittest.TestCase):
    def test_coverage_counts_each_test_once(self):
        result = matrix.combine(reports())
        self.assertEqual(result["discovered"], 7)
        self.assertEqual(result["passed_on_at_least_one_target"], 7)

    def test_missing_compiler_execution_is_not_covered_by_another_compiler(self):
        runs = reports()
        gcc = runs["linux-gcc"]
        gcc["skipped"][gcc["passed"].pop()] = "skipped"
        with self.assertRaisesRegex(RuntimeError, "Linux integration"):
            matrix.combine(runs)

    def test_rejects_common_skip_and_mismatched_sources(self):
        runs = reports()
        for report in runs.values():
            report["skipped"]["extra"] = "unavailable"
        with self.assertRaisesRegex(RuntimeError, "uncovered"):
            matrix.combine(runs)
        runs["linux-clang"]["source_sha256"] = "changed"
        with self.assertRaisesRegex(RuntimeError, "source revisions"):
            matrix.combine(runs)
