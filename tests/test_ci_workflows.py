from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = (
    ROOT / ".github" / "workflows" / "native-linux.yml",
    ROOT / ".github" / "workflows" / "native-macos.yml",
)
USES_LINE = re.compile(r"^\s*uses\s*:\s*(.*)$")
PINNED_ACTION = re.compile(
    r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-fA-F]{40}"
)


class WorkflowActionPinningTests(unittest.TestCase):
    def test_every_action_uses_a_full_commit_sha(self):
        for workflow in (*WORKFLOWS, ROOT / ".github/workflows/kem-correctness.yml"):
            action_count = 0
            for line_number, line in enumerate(
                workflow.read_text(encoding="utf-8").splitlines(), start=1
            ):
                match = USES_LINE.match(line)
                if match is None:
                    continue
                action_count += 1
                reference = match.group(1).split("#", 1)[0].strip()
                with self.subTest(workflow=workflow.name, line=line_number):
                    self.assertIsNotNone(
                        PINNED_ACTION.fullmatch(reference),
                        f"{workflow.name}:{line_number}: action must use a full 40-character commit SHA: {reference!r}",
                    )
            self.assertGreater(action_count, 0, f"no actions found in {workflow}")

    def test_mutable_and_abbreviated_references_are_rejected(self):
        references = (
            "actions/checkout@v4",
            "actions/setup-python@v5",
            "actions/checkout@main",
            "actions/checkout@08c6903",
            "actions/checkout@08c6903cd8c0fde910a37f88322edcfb5dd907a",
        )
        for reference in references:
            with self.subTest(reference=reference):
                self.assertIsNone(PINNED_ACTION.fullmatch(reference))


class WorkflowAcceptanceTests(unittest.TestCase):
    def setUp(self):
        self.linux = WORKFLOWS[0].read_text(encoding="utf-8")
        self.macos = WORKFLOWS[1].read_text(encoding="utf-8")
        self.linux_acceptance = self.linux.split(
            "  release-acceptance-linux-x86_64:\n", 1
        )[1]
        self.macos_capability = self.macos.split("  acceptance-capability:\n", 1)[1]

    def test_acceptance_cannot_be_downgraded_with_continue_on_error(self):
        for workflow in WORKFLOWS:
            text = workflow.read_text(encoding="utf-8")
            with self.subTest(workflow=workflow.name):
                self.assertNotIn("continue-on-error", text)
        self.assertNotIn("if: always()", self.linux_acceptance)
        self.assertNotIn("if: always()", self.macos_capability)

    def test_every_artifact_upload_fails_when_files_are_missing(self):
        for workflow in WORKFLOWS:
            text = workflow.read_text(encoding="utf-8")
            with self.subTest(workflow=workflow.name):
                self.assertEqual(
                    text.count("uses: actions/upload-artifact@"),
                    text.count("if-no-files-found: error"),
                )
                self.assertNotIn("if-no-files-found: warn", text)
                self.assertNotIn("if-no-files-found: ignore", text)

    def test_artifacts_are_bound_to_the_current_run_and_attempt(self):
        for name, text in (("native-linux", self.linux), ("native-macos", self.macos)):
            with self.subTest(workflow=name):
                self.assertIn('acceptance-run.json', text)
                self.assertIn('vcb-kem-ci-run-context-v1', text)
                self.assertIn('${{ github.run_id }}', text)
                self.assertIn('${{ github.run_attempt }}', text)
                self.assertIn('${{ github.repository }}', text)
                self.assertIn('${{ github.sha }}', text)
                self.assertIn('evidence_sha256', text)
                self.assertIn('artifact is not bound to the current run', text)
                self.assertIn('actions/download-artifact@d3f86a106a0bac45b974a628896c90dbdf5c8093', text)
                self.assertNotIn('run-id:', text)
                self.assertNotIn('pattern:', text)
                self.assertNotIn('workflow_run', text)

    def test_linux_release_acceptance_is_distinct_from_diagnostic_green(self):
        self.assertIn('needs: cpython-314-build-baseline', self.linux_acceptance)
        self.assertIn('summary.get("kind") == "diagnostic-not-a-release"', self.linux_acceptance)
        self.assertIn('summary.get("release_eligible") is False', self.linux_acceptance)
        self.assertIn('"release_timing": "not-established-by-this-step"', self.linux_acceptance)
        self.assertIn('"kind": "local-technical-release-acceptance"', self.linux_acceptance)
        self.assertIn('"local_technical_acceptance_passed": True', self.linux_acceptance)
        self.assertIn('"production_release_acceptance_passed": False', self.linux_acceptance)
        self.assertIn('"production_release_published": False', self.linux_acceptance)
        self.assertIn('native-linux-x86_64-local-technical-acceptance', self.linux_acceptance)
        self.assertNotIn('"kind": "scoped-release-acceptance"', self.linux_acceptance)
        self.assertNotIn('"release_acceptance": "passed"', self.linux_acceptance)

    def test_linux_acceptance_checks_out_the_current_run_source(self):
        self.assertIn('uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683', self.linux_acceptance)
        self.assertIn('ref: ${{ github.sha }}', self.linux_acceptance)
        self.assertIn('subprocess.check_output(["git", "rev-parse", "HEAD"]', self.linux_acceptance)
        self.assertIn('local release source differs from the current run checkout', self.linux_acceptance)

    def test_linux_acceptance_runs_non_build_only_with_ephemeral_local_signing(self):
        build_step = self.linux_acceptance.split(
            '      - name: Run full non-build-only local release verification\n', 1
        )[1].split('      - name: Read back authenticated release', 1)[0]
        self.assertIn('python3 scripts/build.py --output-root', build_step)
        self.assertNotIn('--build-only', build_step)
        self.assertIn('VCB_RELEASE_SIGNING_KEY:', build_step)
        self.assertIn('VCB_RELEASE_TRUST_ANCHOR:', build_step)
        self.assertIn('VCB_RELEASE_SIGNING_KEY_ID: ci-local-technical-nonproduction', build_step)
        self.assertIn('build.get("build_only") is False', self.linux_acceptance)
        self.assertIn('build.get("release_published") is True', self.linux_acceptance)
        self.assertIn('"production_trust_root": False', self.linux_acceptance)
        self.assertIn('"ephemeral": True', self.linux_acceptance)
        self.assertIn('openssl", "genpkey', self.linux_acceptance)

    def test_linux_acceptance_requires_complete_v2_release_timing(self):
        self.assertIn('from analysis.release_timing import expected_record_count, validate_release_report', self.linux_acceptance)
        self.assertIn('cycles.get("schema") == "vcb-release-cpu-cycles-v2"', self.linux_acceptance)
        self.assertIn('cycles.get("mode") == "release-measurement"', self.linux_acceptance)
        self.assertIn('parameters.get("iterations_per_bch_and_decaps_category") == 128', self.linux_acceptance)
        self.assertIn('parameters.get("lifecycle_iterations_per_operation") == 16', self.linux_acceptance)
        self.assertIn('parameters["permutations_per_comparison"] >= 4000', self.linux_acceptance)
        self.assertIn('parameters["bootstrap_resamples_per_comparison"] >= 2000', self.linux_acceptance)
        self.assertIn('expected_records = expected_record_count(128, 16, 2, 1)', self.linux_acceptance)
        self.assertIn('timing.get("records") == expected_records', self.linux_acceptance)
        self.assertIn('cycles.get("archive", {}).get("sha256") == sha256(archive)', self.linux_acceptance)
        self.assertIn('validate_release_report(', self.linux_acceptance)
        self.assertIn('evidence.validate_candidate(', self.linux_acceptance)
        self.assertNotIn('--smoke', self.linux_acceptance)

    def test_linux_acceptance_requires_authenticated_run_release_self_test(self):
        self.assertIn('python3 scripts/run_release.py --output-root', self.linux_acceptance)
        self.assertIn('self-test | tee', self.linux_acceptance)
        self.assertIn('verify_release(pointer_path(release_root), release_root)', self.linux_acceptance)
        self.assertIn('verified_archive == archive and verified_manifest == manifest', self.linux_acceptance)
        self.assertIn('research KEM self-test passed; not a security validation', self.linux_acceptance)
        self.assertIn('run_release.py self-test readback evidence is missing or incomplete', self.linux_acceptance)

    def test_linux_acceptance_rejects_blocked_build_only_and_not_run_pmu(self):
        for status in (
            'environment-blocked',
            'blocked',
            'build-only',
            'not-run-build-only',
            'not-run',
            'not-covered',
        ):
            with self.subTest(status=status):
                self.assertIn(f'"{status}"', self.linux_acceptance)
        self.assertIn(
            'PMU blocked/build-only/not-run evidence cannot pass release acceptance',
            self.linux_acceptance,
        )
        self.assertIn('pmu.get("status") == "completed"', self.linux_acceptance)
        self.assertIn('pmu_document.get("probe_completed") is True', self.linux_acceptance)
        self.assertIn('validation["successful_reads"] > 0', self.linux_acceptance)
        self.assertIn('"release_blocker" not in pmu', self.linux_acceptance)
        self.assertIn('counter.get("counter_closed") is True', self.linux_acceptance)
        self.assertIn('counter_validation["successful_reads"] > 0', self.linux_acceptance)
        self.assertIn('release timing lacks a completed real PMU core-cycle measurement', self.linux_acceptance)

    def test_linux_acceptance_requires_and_hashes_all_diagnostic_files(self):
        self.assertIn('records = summary.get("output_files")', self.linux_acceptance)
        self.assertIn('required_files.issubset(records)', self.linux_acceptance)
        self.assertIn('path.is_file() and not path.is_symlink()', self.linux_acceptance)
        self.assertIn('acceptance evidence hash mismatch', self.linux_acceptance)
        self.assertIn('acceptance evidence size mismatch', self.linux_acceptance)
        for path in (
            'pmu-probe.json',
            'sanitizer-gcc.json',
            'gcc/native-audit.json',
            'gcc/small-stack.json',
            'clang/native-audit.json',
            'clang/small-stack.json',
        ):
            with self.subTest(path=path):
                self.assertIn(f'"{path}"', self.linux_acceptance)

    def test_macos_and_arm64_sanitizer_scaffolding_is_not_a_pass(self):
        self.assertEqual(self.macos.count('vcb-build-only-summary-v1'), 2)
        self.assertNotIn('vcb-build-result-v1', self.macos)
        self.assertIn('not release acceptance', self.macos_capability)
        self.assertIn('"status": "not-covered"', self.macos_capability)
        self.assertIn('"acceptance_passed": False', self.macos_capability)
        self.assertIn('"release_acceptance_passed": False', self.macos_capability)
        self.assertIn('"native_sanitizer": {', self.macos_capability)
        self.assertIn('"native_execution_required": True', self.macos_capability)
        self.assertIn('Linux/QEMU diagnostics are not substitutes', self.macos_capability)
        workflow = (ROOT / ".github/workflows/native-macos.yml").read_text(encoding="utf-8")
        self.assertEqual(workflow.count("os: [macos-15-intel, macos-15]"), 2)
        self.assertIn('"macos-15": ("ARM64", "macos-arm64")', self.macos_capability)
        self.assertIn('"macos-15-intel": ("X64", "macos-x86_64")', self.macos_capability)
        self.assertIn('expected_context["runner_arch"] == expected_arch', self.macos_capability)
        self.assertIn('cycle_measurements.get("status") == "not-run-build-only"', self.macos_capability)
        self.assertNotIn('scripts/arm64_sanitizer.py', self.macos_capability)
        self.assertNotIn('--no-lsan', self.macos_capability)

    def test_acceptance_evidence_does_not_claim_complete_security_proofs(self):
        for name, text in (("linux", self.linux_acceptance), ("macos", self.macos_capability)):
            with self.subTest(workflow=name):
                self.assertIn('"complete_constant_time_proof": False', text)
                self.assertIn('"complete_memory_safety_proof": False', text)
                self.assertIn('"secret_erasure_proof": False', text)


if __name__ == "__main__":
    unittest.main()
