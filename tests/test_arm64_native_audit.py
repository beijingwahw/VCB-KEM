import copy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from analysis.native_audit import sha256
from scripts import arm64_native_audit as arm64
from scripts.linux_diagnostics import DiagnosticsError
from tests.test_arm64_small_stack import temporary_workspace


def make_completion():
    target = {
        "cache_tag": "cpython-314",
        "platform": "linux-aarch64",
        "machine": "aarch64",
        "pointer_bits": 64,
        "byteorder": "little",
        "gil_disabled": False,
    }
    artifacts = {"_bch_native": "b" * 64, "_pke_native": "c" * 64}
    return {
        "full_baseline_orchestration_completed": False,
        "functional_evidence_complete": True,
        "status": "artifacts-verified-parent-timed-out",
        "parent_summary": {"not_rewritten": True, "status_at_capture": "running"},
        "independent_archive_self_tests": {"gcc": True, "clang": True},
        "release_eligible": False,
        "release_published": False,
        "toolchain_image": {"id": "sha256:" + "a" * 64},
        "compilers": {
            compiler: {
                "target": copy.deepcopy(target),
                "release_id": str(index + 1) * 32,
                "archive_sha256": "a" * 64,
                "native": {module: {"machine": 183, "sha256": digest} for module, digest in artifacts.items()},
            }
            for index, compiler in enumerate(("gcc", "clang"))
        },
    }


def make_report(compiler="gcc"):
    completion = make_completion()
    artifacts = {module: completion["compilers"][compiler]["native"][module]["sha256"] for module in arm64.MODULES}
    metadata = {}
    machine = {}
    source_analysis = {}
    for module, artifact in artifacts.items():
        metadata[module] = {
            "target": copy.deepcopy(completion["compilers"][compiler]["target"]),
            "source": {"path": f"src/vcb_kem/{module}.c", "sha256": sha256((arm64.ROOT / "src" / "vcb_kem" / f"{module}.c").read_bytes())},
            "binary": {"machine": 183, "sha256": artifact},
            "loaded_binary": {"sha256": artifact},
        }
        machine[module] = {
            "passed": True,
            "binary": {"sha256": artifact},
            "architecture": {"passed": True, "expected": "aarch64", "disassembler": "aarch64"},
            "violations": [],
            "conditional_branches": [],
            "secure_zero_evidence": [],
            "source_line_map": {},
            "dwarf_stack_cleanup": {
                "available": False,
                "passed": True,
                "required": [],
                "tool": {"path": "analysis/native_dwarf.py", "sha256": sha256((arm64.ROOT / "analysis" / "native_dwarf.py").read_bytes())},
            },
        }
        source_analysis[module] = {"violations": []}
    return {
        "schema": "vcb-native-audit-v1",
        "passed": True,
        "tool": {"path": "analysis/native_audit.py", "sha256": sha256((arm64.ROOT / "analysis" / "native_audit.py").read_bytes())},
        "artifacts": artifacts,
        "source_analysis": source_analysis,
        "machine_code": machine,
        "provenance": {
            "passed": True,
            "archive": {"sha256": "a" * 64},
            "modules": metadata,
        },
    }


class FakeRunner:
    def __init__(self, output_root):
        self.output_root = output_root
        self.log_root = output_root / "logs"
        self.log_root.mkdir(parents=True, exist_ok=True)
        self.command_log = output_root / "commands.jsonl"
        self.command_log.write_text("", encoding="utf-8")
        self.records = []

    def run(self, name, argv, *, expected_returncodes=None):
        if name == "toolchain-image-inspect":
            stdout = json.dumps([{
                "Id": "sha256:" + "a" * 64,
                "Architecture": "arm64",
                "Os": "linux",
                "RepoDigests": [],
                "RepoTags": [],
            }])
        else:
            compiler = name.rsplit("-", 1)[-1]
            (self.output_root / compiler).mkdir(exist_ok=True)
            report = make_report(compiler)
            (self.output_root / compiler / "native-audit.json").write_text(json.dumps(report), encoding="utf-8")
            stdout = json.dumps({"passed": True})
        record = {
            "name": name,
            "argv": list(argv),
            "cwd": str(arm64.ROOT),
            "log": f"logs/{name}.log",
            "started_at": "test",
            "duration_seconds": 0,
            "returncode": 0,
            "expected_returncodes": [0],
        }
        self.records.append(record)
        (self.log_root / f"{name}.log").write_text(stdout, encoding="utf-8")
        with self.command_log.open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(record) + "\n")
        return stdout


class Arm64NativeAuditTests(unittest.TestCase):
    def test_report_validation_accepts_bound_inputs(self):
        arm64._validate_report(make_report(), "gcc", make_completion())

    def test_report_validation_rejects_bad_tool_architecture_and_branches(self):
        cases = {
            "helper": lambda report: report["machine_code"]["_bch_native"]["dwarf_stack_cleanup"]["tool"].update(sha256="0" * 64),
            "architecture": lambda report: report["machine_code"]["_bch_native"]["architecture"].update(disassembler="i386:x86-64"),
            "branch": lambda report: report["machine_code"]["_bch_native"]["conditional_branches"].append({"classification": "unclassified_source_branch"}),
            "missing-proof": lambda report: report["machine_code"]["_bch_native"]["dwarf_stack_cleanup"].update(required=[["native_decode_block", 482, "output"]], available=True, unresolved=[]),
            "source": lambda report: report["provenance"]["modules"]["_bch_native"]["source"].update(sha256="0" * 64),
            "abi": lambda report: report["provenance"]["modules"]["_bch_native"]["target"].update(pointer_bits=32),
        }
        for case, mutate in cases.items():
            with self.subTest(case=case):
                report = make_report()
                mutate(report)
                with self.assertRaises(DiagnosticsError):
                    arm64._validate_report(report, "gcc", make_completion())

    def test_required_cleanup_rejects_empty_machine_coverage(self):
        report = make_report()
        machine = report["machine_code"]["_bch_native"]
        required = ["native_decode_block", 482, "output"]
        machine["dwarf_stack_cleanup"].update(required=[required], available=True, passed=True, unresolved=[])
        machine["secure_zero_evidence"].append({
            "function": "native_decode_block", "line": 482, "target": "output", "passed": True,
            "dwarf_stack_cleanup": {
                "passed": True, "exact_call_line_mapping": False, "type_size": 16,
                "store_addresses": [], "methods": [],
            },
        })
        machine["source_line_map"]["482"] = {"mapping": "DWARF-stack-cleanup", "exact": False}
        with self.assertRaises(DiagnosticsError):
            arm64._validate_report(report, "gcc", make_completion())

    def test_completion_cannot_be_promoted_or_self_test_removed(self):
        for key, value in (("full_baseline_orchestration_completed", True), ("functional_evidence_complete", False)):
            completion = make_completion()
            completion[key] = value
            with self.subTest(key=key):
                with self.assertRaises(DiagnosticsError):
                    arm64._validate_completion(completion)
        completion = make_completion()
        completion["independent_archive_self_tests"]["clang"] = False
        with self.assertRaises(DiagnosticsError):
            arm64._validate_completion(completion)

    def test_summary_generation_and_revalidation(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            completion_path = root / "completion.json"
            completion = make_completion()
            completion_path.write_text(json.dumps(completion), encoding="utf-8")
            baseline = root / "baseline"
            for compiler, record in completion["compilers"].items():
                target = record["target"]
                archive = baseline / compiler / "baselines" / f"{target['cache_tag']}-{target['platform']}" / record["release_id"] / "vcb-kem.pyz"
                self.assertNotIn("linux-aarch64-aarch64", archive.as_posix())
                archive.parent.mkdir(parents=True, exist_ok=True)
                archive.write_bytes(b"fixture")
            output = root / "out"
            with patch.object(arm64, "CommandRunner", FakeRunner):
                result = arm64.main(["--completion", str(completion_path), "--baseline-root", str(baseline), "--output-root", str(output)])
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text())
            self.assertTrue(summary["passed"])
            self.assertEqual(summary["status"], "completed")
            self.assertFalse(summary["release_published"])
            self.assertEqual(summary["execution"], arm64.EXECUTION)
            self.assertEqual({record["name"] for record in summary["commands"]}, {"toolchain-image-inspect", "native-audit-gcc", "native-audit-clang"})
            arm64._validate_summary(summary, output)
            summary["limitations"] = list(arm64.LEGACY_LIMITATIONS)
            summary["small_stack"] = arm64.LEGACY_SMALL_STACK
            arm64._validate_summary(summary, output)

    def test_failures_are_recorded_without_a_release(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            output = root / "out"
            completion = root / "completion.json"
            completion.write_text("not-json", encoding="utf-8")
            result = arm64.main(["--completion", str(completion), "--baseline-root", str(root / "baseline"), "--output-root", str(output)])
            self.assertEqual(result, 1)
            summary = json.loads((output / "summary.json").read_text())
            self.assertFalse(summary["passed"])
            self.assertEqual(summary["status"], "failed")
            self.assertFalse(summary["release_published"])
            self.assertIn("cannot read JSON object", summary["errors"]["message"])
            output.mkdir(exist_ok=True)
            (output / "existing.txt").write_text("keep", encoding="utf-8")
            with patch.object(arm64, "build_summary") as build:
                result = arm64.main(["--completion", str(completion), "--baseline-root", str(root / "baseline"), "--output-root", str(output)])
            self.assertEqual(result, 2)
            build.assert_not_called()
            self.assertEqual((output / "existing.txt").read_text(encoding="utf-8"), "keep")

    def test_mocked_build_failure_is_not_hidden(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            output = root / "out"
            with patch.object(arm64, "build_summary", side_effect=DiagnosticsError("forced failure")):
                result = arm64.main(["--completion", str(root / "completion.json"), "--baseline-root", str(root / "baseline"), "--output-root", str(output)])
            self.assertEqual(result, 1)
            summary = json.loads((output / "summary.json").read_text())
            self.assertEqual(summary["errors"]["message"], "forced failure")
            self.assertFalse(summary["release_published"])


if __name__ == "__main__":
    unittest.main()
