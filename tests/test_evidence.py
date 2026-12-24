import copy
import json
from pathlib import Path
import tempfile
import unittest

from scripts import build, evidence, release
from vcb_kem import _native


class EvidenceContextTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def _stage(self, name: str) -> Path:
        stage = self.root / name
        stage.mkdir()
        (stage / "vcb-kem.pyz").write_bytes(f"archive-{name}".encode())
        (stage / "launcher.py").write_bytes(release.LAUNCHER_SOURCE.encode("utf-8"))
        target = _native.runtime_target()
        for module in evidence.MODULES:
            filename = f"{module}{target['ext_suffix']}"
            binary = f"binary-{module}".encode()
            source = f"/* {module} test source */\n".encode()
            source_path = stage / "workspace" / "src" / "vcb_kem" / f"{module}.c"
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (stage / filename).write_bytes(binary)
            (stage / f"{module}.json").write_text(json.dumps({
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": "a" * 64,
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": evidence.sha256(source),
                },
                "binary": {
                    "filename": filename,
                    "sha256": evidence.sha256(binary),
                },
                "compiler": {"family": "test", "argv": ["test-compiler"]},
            }), encoding="utf-8")
        for tool in evidence.TOOLS.values():
            path = stage / "workspace" / tool
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"tool source: {tool}\n", encoding="utf-8")
        return stage

    def _checks(self, stage: Path) -> tuple[dict[str, dict], dict]:
        from tests.test_release_evidence import bind_semantic_reports, prepare_workspace

        prepare_workspace(stage)
        context = build._source_snapshot(stage)
        return bind_semantic_reports(stage, context), context

    def _candidate(self, name: str):
        stage = self._stage(name)
        checks, context = self._checks(stage)
        return stage, checks, context

    def test_each_candidate_gets_a_new_run_id_and_complete_bindings(self):
        first_stage, first_checks, first = self._candidate("first")
        _, _, second = self._candidate("second")
        self.assertNotEqual(first["run_id"], second["run_id"])
        self.assertEqual(first["archive"]["sha256"], evidence.sha256(
            (first_stage / "vcb-kem.pyz").read_bytes()
        ))
        self.assertEqual(set(first["native"]), set(evidence.MODULES))
        self.assertEqual(set(first["tools"]), set(evidence.TOOLS))
        self.assertEqual(set(first["toolchain"]), set(evidence.MODULES))
        self.assertEqual(first["abi"], _native.runtime_target())
        for check in first_checks.values():
            self.assertEqual(
                check["evidence_context"], evidence.context_reference(first)
            )
        self.assertEqual(evidence.validate_candidate(
            first_stage, first_checks, False
        ), first)

    def test_new_acceptance_still_works_after_workspace_removal(self):
        stage, checks, context = self._candidate("candidate")
        for path in sorted((stage / "workspace").rglob("*"), reverse=True):
            if path.is_file():
                path.unlink()
            else:
                path.rmdir()
        (stage / "workspace").rmdir()
        manifest = release.make_manifest(stage, checks, False)
        self.assertEqual(manifest["evidence_context"], context)
        self.assertEqual(evidence.validate_candidate(
            stage, checks, False, expected_context=context
        ), context)

    def test_missing_or_legacy_source_snapshot_cannot_satisfy_new_acceptance(self):
        stage, checks, _ = self._candidate("snapshot-required")
        del checks["source_snapshot"]
        with self.assertRaisesRegex(RuntimeError, "source snapshot"):
            release.make_manifest(stage, checks, False)

        stage, checks, context = self._candidate("snapshot-v1")
        snapshot = stage / evidence.SOURCE_SNAPSHOT_PATH
        document = json.loads(snapshot.read_text(encoding="utf-8"))
        document["schema"] = evidence.LEGACY_SOURCE_SNAPSHOT_SCHEMA
        snapshot.write_text(json.dumps(document), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "v2 source snapshot"):
            release.make_manifest(stage, checks, False)
        with self.assertRaisesRegex(RuntimeError, "historical-only"):
            evidence.validate_context({
                "schema": evidence.LEGACY_CONTEXT_SCHEMA,
                "run_id": context["run_id"],
            })

    def test_missing_and_cross_candidate_report_contexts_are_rejected(self):
        stage, checks, context = self._candidate("report-owner")
        other_stage, _, _ = self._candidate("other-owner")
        report = stage / evidence.REPORT_PATHS["native_audit"]
        original = report.read_bytes()
        document = json.loads(original)
        del document["evidence_context"]
        report.write_text(json.dumps(document), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "cross-candidate|missing"):
            evidence.validate_report(report, context)

        report.write_bytes((other_stage / evidence.REPORT_PATHS["native_audit"]).read_bytes())
        checks["native_audit"]["sha256"] = evidence.sha256(report.read_bytes())
        with self.assertRaisesRegex(RuntimeError, "cross-candidate|stale"):
            release.make_manifest(stage, checks, False)

    def test_every_context_binding_is_checked_not_only_passed(self):
        stage, checks, context = self._candidate("bindings")
        cases = (
            "archive", "native", "tool", "toolchain", "abi", "source_snapshot",
        )
        for case in cases:
            with self.subTest(case=case):
                changed = copy.deepcopy(context)
                if case == "archive":
                    changed["archive"]["sha256"] = "0" * 64
                elif case == "native":
                    changed["native"]["_bch_native"]["binary"]["sha256"] = "0" * 64
                elif case == "tool":
                    changed["tools"]["native_audit"]["sha256"] = "0" * 64
                elif case == "toolchain":
                    changed["toolchain"]["_bch_native"]["family"] = "other"
                elif case == "abi":
                    changed["abi"]["soabi"] = "other-abi"
                else:
                    changed["source_snapshot"]["snapshot_sha256"] = "0" * 64
                with self.assertRaises(RuntimeError):
                    evidence.validate_context_files(stage, changed)
        self.assertEqual(evidence.validate_candidate(stage, checks, False), context)

    def test_changed_artifacts_and_snapshot_are_rejected(self):
        for case in ("archive", "binary", "manifest", "snapshot"):
            with self.subTest(case=case):
                stage, checks, _ = self._candidate(f"changed-{case}")
                if case == "archive":
                    (stage / "vcb-kem.pyz").write_bytes(b"other archive")
                elif case == "binary":
                    target = _native.runtime_target()
                    (stage / f"_bch_native{target['ext_suffix']}").write_bytes(b"other binary")
                elif case == "manifest":
                    path = stage / "_bch_native.json"
                    document = json.loads(path.read_text(encoding="utf-8"))
                    document["compiler"]["family"] = "other"
                    path.write_text(json.dumps(document), encoding="utf-8")
                else:
                    path = stage / evidence.SOURCE_SNAPSHOT_PATH
                    document = json.loads(path.read_text(encoding="utf-8"))
                    document["files"]["analysis/native_audit.py"] = "0" * 64
                    path.write_text(json.dumps(document), encoding="utf-8")
                with self.assertRaises(RuntimeError):
                    release.make_manifest(stage, checks, False)

    def test_legacy_manifest_cannot_be_newly_published(self):
        stage, checks, _ = self._candidate("legacy-publish")
        manifest = release.make_manifest(stage, checks, False)
        del manifest["evidence_context"]
        with self.assertRaisesRegex(RuntimeError, "requires a v2 evidence context"):
            release.publish(stage, self.root / "output", manifest, False)
        self.assertTrue(stage.is_dir())

    def test_sanitized_context_recomputes_from_both_stages_and_cannot_be_rebound(self):
        release_stage, _, release_context = self._candidate("release-stage")
        sanitized_stage, _, sanitized_candidate = self._candidate("sanitized-stage")
        for module in evidence.MODULES:
            filename = sanitized_candidate["native"][module]["binary"]["path"]
            content = f"instrumented-{module}".encode()
            (sanitized_stage / filename).write_bytes(content)
            digest = evidence.sha256(content)
            manifest_path = sanitized_stage / f"{module}.json"
            manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
            manifest["binary"]["sha256"] = digest
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
            sanitized_candidate["native"][module]["binary"]["sha256"] = digest
            sanitized_candidate["native"][module]["manifest"]["sha256"] = evidence.sha256(
                manifest_path.read_bytes()
            )
        context = evidence.bind_sanitized_context(
            release_stage,
            release_context,
            sanitized_stage,
            sanitized_candidate,
        )
        self.assertEqual(context["archive"]["path"], evidence.SANITIZED_ARCHIVE_PATH)
        self.assertEqual(context["source_snapshot"], release_context["source_snapshot"])
        self.assertFalse(context["release_acceptance"])
        self.assertFalse(context["release_binary_substitute"])
        document = {
            "kind": "diagnostic-not-a-release",
            "passed": True,
            "release_eligible": False,
            "release_published": False,
            "timing_eligible": False,
            "baseline_evidence_context": release_context,
            "evidence_context": context,
        }
        self.assertEqual(
            evidence.validate_sanitized_report(document, release_context), document
        )
        path = sanitized_stage / "sanitizer-report.json"
        path.write_text(json.dumps(document), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "cannot be bound"):
            evidence.bind_report(path, release_context)

        snapshot_path = sanitized_stage / evidence.SOURCE_SNAPSHOT_PATH
        snapshot = json.loads(snapshot_path.read_text(encoding="utf-8"))
        snapshot["files"]["analysis/native_audit.py"] = "0" * 64
        snapshot_path.write_text(json.dumps(snapshot), encoding="utf-8")
        with self.assertRaises(RuntimeError):
            evidence.bind_sanitized_context(
                release_stage,
                release_context,
                sanitized_stage,
                sanitized_candidate,
            )

    def test_sanitized_same_source_different_binary_is_diagnostic_only(self):
        stage, _, context = self._candidate("sanitized")
        native = copy.deepcopy(context["native"])
        for module in evidence.MODULES:
            native[module]["binary"]["sha256"] = "c" * 64
        sanitized = evidence.sanitized_context(
            context,
            archive={"path": "sanitized/vcb-kem.pyz", "sha256": "d" * 64},
            native=native,
            tools=context["tools"],
            toolchain=context["toolchain"],
            abi=context["abi"],
        )
        self.assertEqual(sanitized["source_snapshot"], context["source_snapshot"])
        self.assertEqual(sanitized["run_id"], context["run_id"])
        self.assertEqual(
            sanitized["artifact_relationship"], "same-source/different-binary"
        )
        self.assertFalse(sanitized["release_acceptance"])
        self.assertFalse(sanitized["release_binary_substitute"])
        self.assertFalse(sanitized["memory_safety_certification"])
        self.assertFalse(sanitized["constant_time_certification"])
        document = {
            "schema": "vcb-kem-sanitizer-diagnostics-v1",
            "kind": "diagnostic-not-a-release",
            "passed": True,
            "release_eligible": False,
            "release_published": False,
            "timing_eligible": False,
            "baseline_evidence_context": context,
            "evidence_context": sanitized,
        }
        self.assertEqual(evidence.validate_sanitized_report(document, context), document)
        path = stage / "evidence" / "sanitizer.json"
        path.write_text(json.dumps(document), encoding="utf-8")
        with self.assertRaisesRegex(RuntimeError, "cannot replace|cannot be bound"):
            evidence.validate_report(path, context)
        with self.assertRaisesRegex(RuntimeError, "cannot be bound"):
            evidence.bind_report(path, context)
        with self.assertRaisesRegex(RuntimeError, "different binary"):
            evidence.sanitized_context(
                context,
                archive={"path": evidence.SANITIZED_ARCHIVE_PATH, "sha256": "e" * 64},
                native=context["native"],
                tools=context["tools"],
                toolchain=context["toolchain"],
                abi=context["abi"],
            )
        with self.assertRaisesRegex(RuntimeError, "different archive"):
            evidence.sanitized_context(
                context,
                archive={
                    "path": evidence.SANITIZED_ARCHIVE_PATH,
                    "sha256": context["archive"]["sha256"],
                },
                native=native,
                tools=context["tools"],
                toolchain=context["toolchain"],
                abi=context["abi"],
            )
        for archive_path in (
            "vcb-kem.pyz", "other/vcb-kem.pyz", "../vcb-kem.pyz",
            "/vcb-kem.pyz", "sanitized/../vcb-kem.pyz", "sanitized\\vcb-kem.pyz",
        ):
            with self.subTest(archive_path=archive_path):
                with self.assertRaisesRegex(RuntimeError, "unexpected location|unsafe"):
                    evidence.sanitized_context(
                        context,
                        archive={"path": archive_path, "sha256": "d" * 64},
                        native=native,
                        tools=context["tools"],
                        toolchain=context["toolchain"],
                        abi=context["abi"],
                    )
        release_archive = copy.deepcopy(context)
        release_archive["archive"]["path"] = evidence.SANITIZED_ARCHIVE_PATH
        with self.assertRaisesRegex(RuntimeError, "unexpected location"):
            evidence.validate_context(release_archive)


if __name__ == "__main__":
    unittest.main()
