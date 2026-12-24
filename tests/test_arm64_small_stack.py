import copy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts import arm64_small_stack as arm64
from scripts.build_native import target_id
from scripts.linux_diagnostics import DiagnosticsError, REQUIRED_STACK_OPERATIONS


IMAGE = "sha256:" + "a" * 64
MODULES = ("_bch_native", "_pke_native")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value), encoding="utf-8")


def temporary_workspace():
    return tempfile.TemporaryDirectory(dir=os.environ.get("VCB_TEST_TEMP") or arm64.ROOT / ".cache")


def make_baseline(root):
    target = {
        "implementation": "cpython",
        "python_version": [3, 14, 8],
        "cache_tag": "cpython-314",
        "soabi": "cpython-314-aarch64-linux-gnu",
        "ext_suffix": ".cpython-314-aarch64-linux-gnu.so",
        "platform": "linux-aarch64",
        "machine": "aarch64",
        "pointer_bits": 64,
        "byteorder": "little",
        "debug": False,
        "gil_disabled": False,
    }
    baseline_root = root / "baseline"
    baseline_root.mkdir()
    completion_path = root / "completion.json"
    compilers = {}
    expected = {}
    for compiler in ("gcc", "clang"):
        directory = baseline_root / compiler / "baselines" / target_id(target) / "fixture"
        directory.mkdir(parents=True)
        archive = directory / "vcb-kem.pyz"
        archive.write_bytes(f"archive {compiler}".encode())
        native = {}
        documents = {}
        files = {"vcb-kem.pyz": digest(archive)}
        artifacts = {}
        for module in MODULES:
            filename = module + target["ext_suffix"]
            path = directory / filename
            path.write_bytes(f"{compiler} {module}".encode())
            artifacts[module] = digest(path)
            native[module] = {"path": path, "sha256": artifacts[module]}
            files[filename] = artifacts[module]
            documents[module] = {
                "schema": "vcb-native-build-v1",
                "module": module,
                "target": target,
                "python_sha256": "a" * 64,
                "source": {
                    "path": f"src/vcb_kem/{module}.c",
                    "name": f"{module}.c",
                    "sha256": digest(arm64.ROOT / "src" / "vcb_kem" / f"{module}.c"),
                },
                "binary": {
                    "filename": filename,
                    "sha256": artifacts[module],
                    "format": "ELF",
                    "machine": 183,
                    "type": 3,
                },
                "compiler": {"family": compiler},
            }
        checks = {
            "tests": {
                "passed": True,
                "argv": ["python", "-m", "unittest", "discover", "-s", "/tmp/stage/tests", "-v"],
                "tests": 281,
            },
            "self_test": {
                "passed": True,
                "argv": ["python", "/tmp/stage/vcb-kem.pyz", "self-test"],
            },
            "cold_load": {
                "passed": True,
                "loaded_binaries": {
                    "bch": {"sha256": artifacts["_bch_native"]},
                    "pke": {"sha256": artifacts["_pke_native"]},
                },
            },
        }
        from tests.test_linux_diagnostics import make_evidence_context

        run_id = hashlib.sha256(str(directory).encode("utf-8")).hexdigest()[:32]
        evidence_context = make_evidence_context(
            directory, target, archive, documents, run_id
        )
        manifest_path = directory / "release-manifest.json"
        build_path = baseline_root / compiler / "build-summary.json"
        archive_hash = digest(archive)
        manifest = {
            "schema": "vcb-release-manifest-v1",
            "status": "build-only-not-a-release",
            "target": target,
            "release_id": "fixture",
            "target_id": target_id(target),
            "application": "vcb-kem.pyz",
            "files": files,
            "native_manifests": documents,
            "checks": checks,
            "evidence_context": evidence_context,
        }
        write_json(manifest_path, manifest)
        write_json(build_path, {
            "schema": "vcb-build-only-summary-v1",
            "status": "build-only-not-a-release",
            "release_published": False,
            "manifest": manifest_path.relative_to(baseline_root / compiler).as_posix(),
            "manifest_sha256": digest(manifest_path),
            "target": target,
            "checks": checks,
            "native": {module: {"family": compiler} for module in MODULES},
        })
        compilers[compiler] = {
            "evidence_context": evidence_context,
            "target": target,
            "archive_sha256": archive_hash,
            "archive_path": archive,
            "native": native,
            "artifacts": artifacts,
            "checks": checks,
            "build_summary_path": build_path,
            "manifest_path": manifest_path,
            "manifest": manifest,
        }
        expected[compiler] = {
            "target": target,
            "archive_sha256": archive_hash,
            "build_summary_sha256": digest(build_path),
            "manifest_sha256": digest(manifest_path),
            "manifest_files_verified": 3,
            "release_id": "fixture",
            "tests": 281,
            "native": {
                module: {"filename": path["path"].name, "sha256": path["sha256"], "machine": 183}
                for module, path in native.items()
            },
        }
    completion = {
        "full_baseline_orchestration_completed": False,
        "functional_evidence_complete": True,
        "status": "artifacts-verified-parent-timed-out",
        "parent_summary": {"not_rewritten": True, "status_at_capture": "running"},
        "independent_archive_self_tests": {"gcc": True, "clang": True},
        "release_eligible": False,
        "release_published": False,
        "toolchain_image": {"id": IMAGE},
        "compilers": expected,
    }
    write_json(completion_path, completion)
    return {
        "root": baseline_root,
        "completion_path": completion_path,
        "completion": completion,
        "compilers": compilers,
    }


def report(baseline, compiler, platform):
    record = baseline["compilers"][compiler]
    tool = {"path": "analysis/small_stack.py", "sha256": digest(arm64.ROOT / "analysis" / "small_stack.py")}
    common = {
        "tool": tool,
        "archive_sha256": record["archive_sha256"],
        "machine": "aarch64",
        "consistent_shared_key_across_passing_sizes": True,
        "consistent_fallback_across_passing_sizes": True,
    }
    if not platform:
        evaluations = []
        for size in (53248, 65536):
            evaluations.append({
                "requested_stack_bytes": size,
                "configured_stack_bytes": size,
                "ok": False,
                "passed": False,
                "returncode": 1,
                "failure_class": "unsupported-worker-configuration",
                "runner_completed": False,
                "stack_verified": False,
                "callback": {"entered": False, "scenario_returned": False, "result_queued": False, "exception": None},
                "thread_configuration": {
                    "api": "pthread_attr_setstacksize",
                    "status": "rejected-before-thread-create",
                    "error_number": 22,
                    "errno_name": "EINVAL",
                    "error": "Invalid argument",
                    "requested_stack_bytes": size,
                    "pthread_stack_min_bytes": 131072,
                    "stack_size_applied": False,
                    "abi_scope": "glibc-aarch64",
                },
                "thread_stack": {"status": "unsupported-platform-size", "abi_scope": "glibc-aarch64"},
            })
        return common | {
            "schema": "vcb-native-small-stack-v1",
            "acceptance_scope": "original-52-64-kib-required-64",
            "required_stack_bytes": 65536,
            "passed": False,
            "evaluations": evaluations,
        }
    loaded = [
        {
            "source": "verified-per-user-copy",
            "path": f"/tmp/.cache/vcb-kem/native-v1/{module}-aaaaaaaaaaaaaaaa-"
            f"{record['artifacts'][module]}/{record['native'][module]['path'].name}",
            "sha256": record["artifacts"][module],
        }
        for module in MODULES
    ]
    evaluations = []
    for size in (131072, 196608):
        low = 0x70000000 + size
        evaluations.append({
            "requested_stack_bytes": size,
            "configured_stack_bytes": size,
            "ok": True,
            "passed": True,
            "returncode": 0,
            "runner_completed": True,
            "stack_verified": True,
            "callback": {"entered": True, "scenario_returned": True, "result_queued": True, "exception": None},
            "thread_stack": {
                "low": low,
                "high_exclusive": low + size,
                "reported_stack_bytes": size,
                "guard_bytes": 4096,
                "abi_scope": "glibc-aarch64",
                "source": "parent thread after pthread_create and before pthread_join",
                "api": "pthread_getattr_np/pthread_attr_getstack/pthread_attr_getguardsize",
            },
            "operations": sorted(REQUIRED_STACK_OPERATIONS),
            "shared_key_sha256": "a" * 64,
            "fallback_sha256": "b" * 64,
            "loaded_binaries": loaded,
            "runner": "pthread_create with explicit pthread_attr_setstacksize",
        })
    return common | {
        "schema": "vcb-native-small-stack-aarch64-v1",
        "acceptance_scope": "aarch64-glibc-128-192-kib-not-original-52-64",
        "original_52_64_kib_acceptance": "not-claimed-by-this-platform-scope",
        "required_stack_bytes": 196608,
        "passed": True,
        "python": "3.14.8 (fixture)",
        "evaluations": evaluations,
    }


class FakeRunner:
    def __init__(self, output_root, baseline, fail_platform=False):
        self.output_root = output_root
        self.baseline = baseline
        self.fail_platform = fail_platform
        self.log_root = output_root / "logs"
        self.log_root.mkdir(parents=True)
        self.command_log = output_root / "commands.jsonl"
        self.command_log.write_text("", encoding="utf-8")
        self.records = []

    def run(self, name, argv, *, expected_returncodes=None):
        expected = [0] if expected_returncodes is None else list(expected_returncodes)
        if name == "toolchain-image-inspect":
            returncode = 0
            stdout = json.dumps([{"Id": IMAGE, "Architecture": "arm64", "Os": "linux", "RepoDigests": [], "RepoTags": []}])
        else:
            compiler = name.rsplit("-", 1)[-1]
            platform = name.startswith("platform-128-192-")
            document = report(self.baseline, compiler, platform)
            returncode = 0 if platform else 1
            if platform and self.fail_platform:
                returncode = 1
                document["passed"] = False
                document["evaluations"][0]["thread_stack"]["reported_stack_bytes"] = 65536
            write_json(self.output_root / compiler / ("platform-128-192.json" if platform else "original-52-64.json"), document)
            stdout = json.dumps({"passed": document["passed"]})
        record = {
            "name": name,
            "argv": list(argv),
            "cwd": str(arm64.ROOT),
            "log": f"logs/{name}.log",
            "started_at": "fixture",
            "duration_seconds": 0,
            "returncode": returncode,
            "expected_returncodes": expected,
        }
        self.records.append(record)
        (self.log_root / f"{name}.log").write_text(stdout, encoding="utf-8")
        with self.command_log.open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(record) + "\n")
        if returncode not in expected:
            raise DiagnosticsError(f"fake command failed: {name}")
        return stdout


class Arm64SmallStackTests(unittest.TestCase):
    def test_compiler_binding_rejects_source_binary_and_manifest_tampering(self):
        with temporary_workspace() as directory:
            baseline = make_baseline(Path(directory))
            for case in ("valid", "machine", "source", "target", "file"):
                with self.subTest(case=case):
                    record = copy.deepcopy(baseline["compilers"]["gcc"])
                    if case == "machine":
                        record["manifest"]["native_manifests"]["_bch_native"]["binary"]["machine"] = 62
                    elif case == "source":
                        record["manifest"]["native_manifests"]["_bch_native"]["source"]["sha256"] = "0" * 64
                    elif case == "target":
                        record["target"]["machine"] = "x86_64"
                    elif case == "file":
                        record["native"]["_bch_native"]["path"].write_bytes(b"tampered")
                    with patch.object(arm64, "validate_build_only_compiler", return_value=record) as checked:
                        if case == "valid":
                            arm64._validate_compiler(baseline["root"] / "gcc", "gcc", baseline["completion"]["compilers"]["gcc"])
                        else:
                            with self.assertRaises(DiagnosticsError):
                                arm64._validate_compiler(baseline["root"] / "gcc", "gcc", baseline["completion"]["compilers"]["gcc"])
                    checked.assert_called_once_with(baseline["root"] / "gcc", "gcc", expected_machine="aarch64")

    def run_main(self, root, fail_platform=False):
        baseline = make_baseline(root)
        output = root / "out"
        with (
            patch.object(arm64, "_baseline", return_value=baseline),
            patch.object(arm64, "CommandRunner", lambda path: FakeRunner(path, baseline, fail_platform)),
        ):
            result = arm64.main([
                "--completion", str(baseline["completion_path"]),
                "--baseline-root", str(baseline["root"]),
                "--output-root", str(output),
            ])
        return baseline, output, result

    def test_summary_generation_and_revalidation(self):
        with temporary_workspace() as directory:
            baseline, output, result = self.run_main(Path(directory))
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertTrue(summary["passed"])
            self.assertFalse(summary["original_52_64_kib_acceptance_met"])
            self.assertTrue(summary["platform_supported_checks_passed"])
            self.assertFalse(summary["release_published"])
            self.assertFalse(summary["stack_high_water_proof"])
            self.assertEqual(len(summary["commands"]), 5)
            for record in summary["commands"]:
                if record["name"] == "toolchain-image-inspect":
                    continue
                command = record["argv"]
                self.assertIn("--platform=linux/arm64", command)
                self.assertIn("--pull=never", command)
                self.assertIn("none", command)
                self.assertNotIn("--privileged", command)
                self.assertIn(f"type=bind,source={arm64.ROOT},target=/work,readonly", command)
                self.assertIn(f"type=bind,source={baseline['root']},target=/baseline,readonly", command)
            arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])

    def test_summary_and_report_tampering_are_rejected(self):
        with temporary_workspace() as directory:
            baseline, output, result = self.run_main(Path(directory))
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            summary["original_52_64_kib_acceptance_met"] = True
            with self.assertRaises(DiagnosticsError):
                arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])
            summary["original_52_64_kib_acceptance_met"] = False
            path = output / "gcc" / "platform-128-192.json"
            report_document = json.loads(path.read_text(encoding="utf-8"))
            report_document["evaluations"][0]["callback"]["result_queued"] = False
            write_json(path, report_document)
            with self.assertRaises(DiagnosticsError):
                arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])

    def test_output_overlap_and_image_mismatch_stop_before_execution(self):
        with temporary_workspace() as directory:
            baseline = make_baseline(Path(directory))
            with (
                patch.object(arm64, "_baseline", return_value=baseline),
                patch.object(arm64, "CommandRunner") as runner,
            ):
                with self.assertRaises(DiagnosticsError):
                    arm64.build_summary(baseline["root"] / "out", baseline["completion_path"], baseline["root"])
                with self.assertRaises(DiagnosticsError):
                    arm64.build_summary(Path(directory) / "out", baseline["completion_path"], baseline["root"], "sha256:" + "b" * 64)
            runner.assert_not_called()

    def test_failure_preserves_original_rejection_and_does_not_publish(self):
        with temporary_workspace() as directory:
            baseline, output, result = self.run_main(Path(directory), fail_platform=True)
            self.assertEqual(result, 1)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertFalse(summary["passed"])
            self.assertEqual(summary["status"], "failed")
            self.assertFalse(summary["release_published"])
            self.assertFalse(summary["platform_supported_checks_passed"])
            self.assertTrue((output / "gcc" / "original-52-64.json").is_file())
            self.assertTrue((output / "gcc" / "platform-128-192.json").is_file())


if __name__ == "__main__":
    unittest.main()
