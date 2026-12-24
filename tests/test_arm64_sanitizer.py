import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from scripts import arm64_sanitizer as arm64
from scripts.linux_baseline import atomic_write_json
from scripts.linux_diagnostics import DiagnosticsError, NO_LSAN_SANITIZER_SCHEMA
from tests.test_arm64_small_stack import make_baseline as make_arm_baseline, temporary_workspace
from tests.test_linux_diagnostics import (
    CLANG_ASAN_PATH,
    IMAGE_ID,
    FakeRunner,
    file_hash,
    make_baseline as make_linux_baseline,
    make_evidence_context,
)


LIBASAN = "/usr/lib/gcc/aarch64-linux-gnu/14/libasan.so"


def bind_arm_baseline(baseline):
    for compiler, record in baseline["compilers"].items():
        manifest = record["manifest"]
        native_documents = manifest["native_manifests"]
        for document in native_documents.values():
            document["python_sha256"] = "a" * 64
        run_id = hashlib.sha256(
            f"{baseline['root']}-{compiler}".encode("utf-8")
        ).hexdigest()[:32]
        context = make_evidence_context(
            record["manifest_path"].parent,
            record["target"],
            record["archive_path"],
            native_documents,
            run_id,
        )
        manifest["evidence_context"] = context
        atomic_write_json(record["manifest_path"], manifest)
        record["evidence_context"] = context
        summary = json.loads(record["build_summary_path"].read_text(encoding="utf-8"))
        summary["manifest_sha256"] = file_hash(record["manifest_path"])
        atomic_write_json(record["build_summary_path"], summary)
        expected = baseline["completion"]["compilers"][compiler]
        expected["manifest_sha256"] = file_hash(record["manifest_path"])
        expected["build_summary_sha256"] = file_hash(record["build_summary_path"])
    atomic_write_json(baseline["completion_path"], baseline["completion"])
    return baseline


def make_lsan_failure(root, baseline, linux_fixture, compiler="gcc"):
    output = root / f"lsan-failure-{compiler}"
    output.mkdir()
    runtime_path = LIBASAN if compiler == "gcc" else CLANG_ASAN_PATH
    runner = FakeRunner(
        output,
        linux_fixture,
        image_id=IMAGE_ID,
        expected_machine="aarch64",
        image_architecture="arm64",
        libasan_path=runtime_path,
        control_markers={"lsan": False},
    )
    image = baseline["completion"]["toolchain_image"]["id"]
    runner.run("toolchain-image-inspect", ["docker", "image", "inspect", image])
    try:
        arm64._run_sanitizer(
            runner,
            image,
            baseline["root"],
            expected_machine="aarch64",
            platform="linux/arm64",
            compiler=compiler,
            baseline_record=baseline["compilers"][compiler],
        )
    except DiagnosticsError:
        pass
    else:
        raise AssertionError("the LSan failure fixture did not fail")
    command_name = f"sanitizer-{compiler}-lsan-positive-control"
    (output / "logs" / f"{command_name}.log").write_text(
        "==1==LeakSanitizer has encountered a fatal error.\n"
        "==1==HINT: LeakSanitizer does not work under ptrace (strace, gdb, etc)\n",
        encoding="utf-8",
    )
    path = output / "summary.json"
    atomic_write_json(path, arm64._failure_summary(
        output,
        DiagnosticsError("LSan fatal ptrace fixture"),
        compiler=compiler,
    ))
    arm64._validate_lsan_failure(path, baseline, compiler=compiler)
    return path


class Arm64SanitizerTests(unittest.TestCase):
    def run_main(
        self,
        root,
        positive_returncode=23,
        no_lsan=False,
        control_returncodes=None,
        control_markers=None,
        compiler="gcc",
    ):
        baseline = bind_arm_baseline(make_arm_baseline(root))
        linux_fixture = root / "linux-fixture"
        make_linux_baseline(linux_fixture, machine="aarch64")
        output = root / "out"
        arguments = [
            "--completion", str(baseline["completion_path"]),
            "--baseline-root", str(baseline["root"]),
            "--output-root", str(output),
            "--sanitizer-compiler", compiler,
        ]
        if no_lsan:
            failure = make_lsan_failure(
                root, baseline, linux_fixture, compiler=compiler
            )
            arguments.extend(["--no-lsan", "--lsan-failure-evidence", str(failure)])
        runtime_path = LIBASAN if compiler == "gcc" else CLANG_ASAN_PATH
        with patch.object(
            arm64,
            "CommandRunner",
            lambda path, **kwargs: FakeRunner(
                path,
                linux_fixture,
                expected_machine="aarch64",
                image_architecture="arm64",
                libasan_path=runtime_path,
                positive_returncode=positive_returncode,
                control_returncodes=control_returncodes,
                control_markers=control_markers,
            ),
        ):
            result = arm64.main(arguments)
        return baseline, output, result

    def _interrupt_at(self, command_name):
        with temporary_workspace() as directory:
            root = Path(directory)
            baseline = bind_arm_baseline(make_arm_baseline(root))
            linux_fixture = root / "linux-fixture"
            make_linux_baseline(linux_fixture, machine="aarch64")
            output = root / "out"
            runner = FakeRunner(
                output,
                linux_fixture,
                expected_machine="aarch64",
                image_architecture="arm64",
                libasan_path=LIBASAN,
            )
            run = runner.run

            def interrupt(name, *args, **kwargs):
                if name == command_name:
                    raise KeyboardInterrupt()
                return run(name, *args, **kwargs)

            with patch.object(runner, "run", side_effect=interrupt):
                with self.assertRaises(KeyboardInterrupt):
                    arm64._run_sanitizer(
                        runner,
                        baseline["completion"]["toolchain_image"]["id"],
                        baseline["root"],
                        expected_machine="aarch64",
                        platform="linux/arm64",
                        detect_leaks=False,
                        baseline_record=baseline["compilers"]["gcc"],
                    )
            self.assertNotIn(command_name, {record["name"] for record in runner.records})
            return json.loads((output / "sanitizer-gcc.json").read_text(encoding="utf-8"))

    def test_hard_interruption_persists_running_build_checkpoint(self):
        report = self._interrupt_at("sanitizer-gcc-build")
        self.assertEqual(report["status"], "running")
        self.assertFalse(report["passed"])
        self.assertEqual(report["build"]["status"], "running")
        self.assertFalse(report["build"]["passed"])
        self.assertNotIn("command", report["build"])
        self.assertEqual(report["build"]["environment"]["VCB_TEST_LD_PRELOAD"], LIBASAN)
        self.assertEqual(report["self_test"], {"passed": False, "status": "pending"})
        self.assertFalse(report["release_published"])

    def test_hard_interruption_persists_running_self_test_checkpoint(self):
        report = self._interrupt_at("sanitizer-gcc-archive-self-test")
        self.assertEqual(report["status"], "running")
        self.assertFalse(report["passed"])
        self.assertEqual(report["build"]["status"], "completed")
        self.assertTrue(report["build"]["passed"])
        self.assertEqual(report["self_test"]["status"], "running")
        self.assertFalse(report["self_test"]["passed"])
        self.assertNotIn("command", report["self_test"])
        self.assertNotIn("final_returncode", report["self_test"])
        self.assertFalse(report["release_published"])

    def test_summary_and_independent_readback(self):
        with temporary_workspace() as directory:
            baseline, output, result = self.run_main(Path(directory))
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertTrue(summary["passed"])
            self.assertFalse(summary["release_published"])
            self.assertFalse(summary["memory_safety_certification"])
            self.assertFalse(summary["secret_erasure_proven"])
            self.assertEqual(summary["cycle_measurements"], "not-run")
            for phase in ("asan_control", "ubsan_control", "lsan_control"):
                self.assertEqual(summary["sanitizer"][phase]["actual_returncode"], 23)
                self.assertTrue(summary["sanitizer"][phase]["passed"])
            self.assertEqual(summary["sanitizer"]["build"]["artifacts"]["target"]["machine"], "aarch64")
            self.assertEqual(
                summary["sanitizer"]["source_binary_relationship"]["release_binary_reused"],
                False,
            )
            self.assertNotIn("summary.json", summary["output_files"])
            for record in summary["commands"]:
                if record["name"] != "toolchain-image-inspect":
                    self.assertIn("--platform=linux/arm64", record["argv"])
                    self.assertNotIn("--privileged", record["argv"])
                    self.assertNotIn("--cap-add", record["argv"])
                    self.assertTrue(record["container"]["cleanup_verified"])
            arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])
            summary["sanitizer"]["lsan_control"]["actual_returncode"] = 0
            with self.assertRaises(DiagnosticsError):
                arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])

    def test_clang_summary_binds_runtime_and_rejects_gcc_failure_evidence(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            baseline, output, result = self.run_main(root, compiler="clang")
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["sanitizer_compiler"], "clang")
            runtime = summary["sanitizer"]["asan_runtime"]
            self.assertEqual(runtime["compiler"], "clang")
            self.assertEqual(runtime["target_triple"], "aarch64-linux-gnu")
            self.assertEqual(runtime["file"]["runtime_kind"], "clang-compiler-rt-asan")
            self.assertEqual(runtime["file"]["sha256"], "c" * 64)
            self.assertEqual(
                runtime["lookup_command"]["argv"][-3:],
                ["clang", "--target=aarch64-linux-gnu", "-print-file-name=libclang_rt.asan.so"],
            )
            arm64._validate_summary(
                summary, output, baseline["completion_path"], baseline["root"]
            )
            failure = make_lsan_failure(
                root, baseline, root / "linux-fixture", compiler="gcc"
            )
            with self.assertRaises(DiagnosticsError):
                arm64._validate_lsan_failure(failure, baseline, compiler="clang")

    def test_no_lsan_scope_preserves_failure_evidence_without_leak_claim(self):
        with temporary_workspace() as directory:
            baseline, output, result = self.run_main(Path(directory), no_lsan=True)
            self.assertEqual(result, 0)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["schema"], arm64.SCHEMA_NO_LSAN)
            self.assertEqual(summary["status"], "completed-asan-ubsan-only-lsan-not-covered")
            self.assertFalse(summary["lsan_covered"])
            self.assertEqual(summary["lsan_evidence"]["status"], "not-covered-fatal-ptrace")
            self.assertFalse(summary["lsan_evidence"]["leak_report_produced"])
            self.assertEqual(summary["sanitizer"]["schema"], NO_LSAN_SANITIZER_SCHEMA)
            self.assertFalse(summary["sanitizer"]["leak_detection"]["enabled"])
            for phase in ("asan_control", "ubsan_control"):
                self.assertEqual(summary["sanitizer"][phase]["actual_returncode"], 23)
                self.assertTrue(summary["sanitizer"][phase]["passed"])
            self.assertEqual(summary["sanitizer"]["lsan_control"]["status"], "not-covered-explicit-no-lsan")
            self.assertEqual(summary["sanitizer"]["build"]["process_policy"]["archive_self_test"], "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)")
            arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])
            summary["lsan_covered"] = True
            with self.assertRaises(DiagnosticsError):
                arm64._validate_summary(summary, output, baseline["completion_path"], baseline["root"])

    def test_no_lsan_control_failure_stops_before_build(self):
        with temporary_workspace() as directory:
            _, output, result = self.run_main(
                Path(directory),
                no_lsan=True,
                control_returncodes={"ubsan": 0},
            )
            self.assertEqual(result, 1)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["status"], "failed")
            self.assertEqual(summary["schema"], arm64.SCHEMA_NO_LSAN)
            self.assertFalse(summary["lsan_covered"])
            self.assertEqual(summary["sanitizer"]["asan_control"]["status"], "completed")
            self.assertEqual(summary["sanitizer"]["ubsan_control"]["status"], "failed")
            self.assertEqual(summary["sanitizer"]["ubsan_control"]["actual_returncode"], 0)
            self.assertEqual(summary["sanitizer"]["lsan_control"]["status"], "not-covered-explicit-no-lsan")
            self.assertEqual(summary["sanitizer"]["build"]["status"], "pending")
            self.assertFalse(summary["release_published"])

    def test_failed_lsan_control_never_downgrades_or_publishes(self):
        with temporary_workspace() as directory:
            _, output, result = self.run_main(
                Path(directory), control_returncodes={"lsan": 0}
            )
            self.assertEqual(result, 1)
            summary = json.loads((output / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["schema"], arm64.SCHEMA)
            self.assertEqual(summary["status"], "failed")
            self.assertFalse(summary["passed"])
            self.assertFalse(summary["lsan_covered"])
            self.assertFalse(summary["release_published"])
            self.assertEqual(summary["sanitizer"]["status"], "failed")
            self.assertEqual(summary["sanitizer"]["asan_control"]["status"], "completed")
            self.assertEqual(summary["sanitizer"]["ubsan_control"]["status"], "completed")
            self.assertFalse(summary["sanitizer"]["lsan_control"]["passed"])
            self.assertEqual(summary["sanitizer"]["lsan_control"]["actual_returncode"], 0)
            self.assertEqual(summary["sanitizer"]["build"]["status"], "pending")
            self.assertTrue((output / "sanitizer-gcc.json").is_file())
            self.assertIn("sanitizer-gcc.json", summary["output_files"])

    def test_legacy_lsan_failure_evidence_remains_readable(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            baseline = bind_arm_baseline(make_arm_baseline(root))
            linux_fixture = root / "linux-fixture"
            make_linux_baseline(linux_fixture, machine="aarch64")
            path = make_lsan_failure(root, baseline, linux_fixture)
            output = path.parent
            failure = json.loads(path.read_text(encoding="utf-8"))
            report = failure["sanitizer"]
            positive = report.pop("lsan_control")
            report.pop("asan_control")
            report.pop("ubsan_control")
            report["positive_control"] = positive
            report["schema"] = arm64.LEGACY_SANITIZER_SCHEMA
            runtime = report.pop("asan_runtime")
            for field in ("compiler", "target_triple", "target_command"):
                runtime.pop(field)
            report["libasan"] = runtime
            runtime_path = output / "sanitizer-gcc-asan-runtime.json"
            metadata = json.loads(runtime_path.read_text(encoding="utf-8"))
            for field in ("compiler", "runtime_kind", "runtime_library"):
                metadata.pop(field)
            metadata["schema"] = "vcb-kem-libasan-file-v1"
            metadata_path = output / "sanitizer-gcc-libasan.json"
            atomic_write_json(metadata_path, metadata)
            runtime["file"] = metadata
            runtime["evidence"] = arm64._file_record(metadata_path, output)
            runtime_path.unlink()
            commands = []
            renames = {
                "sanitizer-gcc-asan-runtime-path": "sanitizer-gcc-libasan-path",
                "sanitizer-gcc-asan-runtime-metadata": "sanitizer-gcc-libasan-metadata",
                "sanitizer-gcc-lsan-positive-control": "sanitizer-gcc-positive-control",
            }
            for record in failure["commands"]:
                original_name = record["name"]
                if original_name in {
                    "sanitizer-gcc-target",
                    "sanitizer-gcc-asan-positive-control",
                    "sanitizer-gcc-ubsan-positive-control",
                }:
                    (output / "logs" / f"{original_name}.log").unlink()
                    continue
                if original_name in renames:
                    record["name"] = renames[original_name]
                    record["log"] = f"logs/{record['name']}.log"
                    if record["name"] == "sanitizer-gcc-libasan-metadata":
                        record["argv"] = record["argv"][:-4]
                        runtime["metadata_command"] = record
                    elif record["name"] == "sanitizer-gcc-libasan-path":
                        runtime["lookup_command"] = record
                    else:
                        positive["command"] = record
                    (output / "logs" / f"{original_name}.log").rename(
                        output / "logs" / f"{record['name']}.log"
                    )
                commands.append(record)
            atomic_write_json(output / "sanitizer-gcc.json", report)
            (output / "commands.jsonl").write_text(
                "".join(json.dumps(record, sort_keys=True) + "\n" for record in commands),
                encoding="utf-8",
            )
            failure["schema"] = arm64.LEGACY_SCHEMA
            failure["commands"] = commands
            failure["output_files"] = arm64._output_records(output)
            atomic_write_json(path, failure)
            evidence = arm64._validate_lsan_failure(path, baseline)
            self.assertEqual(evidence["actual_returncode"], 23)
            self.assertEqual(
                evidence["positive_control_log"]["path"],
                (output / "logs" / "sanitizer-gcc-positive-control.log")
                .relative_to(arm64.ROOT)
                .as_posix(),
            )

    def test_nonempty_output_is_preserved_without_starting_a_runner(self):
        with temporary_workspace() as directory:
            root = Path(directory)
            output = root / "out"
            output.mkdir()
            marker = output / "keep.txt"
            marker.write_text("keep", encoding="utf-8")
            with patch.object(arm64, "CommandRunner") as runner:
                result = arm64.main(["--output-root", str(output)])
            self.assertEqual(result, 2)
            self.assertEqual(marker.read_text(encoding="utf-8"), "keep")
            runner.assert_not_called()


if __name__ == "__main__":
    unittest.main()
