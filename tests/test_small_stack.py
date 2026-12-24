import hashlib
import json
import os
from pathlib import Path
import queue
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
import zipfile

from analysis import small_stack


class NativeBindingTests(unittest.TestCase):
    module_name = "_bch_native"

    def setUp(self):
        self.target = {"soabi": "test-abi", "ext_suffix": ".native"}
        self.python_sources = {"bch.py": "11" * 32, "kem.py": "22" * 32}
        self.python_sha256 = "33" * 32
        self.binary_sha256 = "ab" * 32

    def document(self, path):
        return {
            "module": self.module_name,
            "target": dict(self.target),
            "python_sha256": self.python_sha256,
            "python_sources": dict(self.python_sources),
            "verified_python_sources": dict(self.python_sources),
            "binary": {
                "filename": f"{self.module_name}{self.target['ext_suffix']}",
                "sha256": self.binary_sha256,
            },
            "loaded_binary": {
                "path": str(path),
                "sha256": self.binary_sha256,
                "source": "verified-per-user-copy",
            },
        }

    def verify(self, module, document):
        with (
            patch("vcb_kem._native.runtime_target", return_value=dict(self.target)),
            patch("vcb_kem._native.python_source_id", return_value=self.python_sha256),
            patch("vcb_kem._native.python_source_hashes", return_value=dict(self.python_sources)),
        ):
            small_stack._verify_loaded_native(module, document)

    def paths(self, root):
        release = root / "release"
        protected = root / "protected" / "native"
        release.mkdir()
        protected.mkdir(parents=True)
        filename = f"{self.module_name}{self.target['ext_suffix']}"
        original = release / filename
        loaded = protected / filename
        original.write_bytes(b"release copy")
        loaded.write_bytes(b"protected copy")
        module = SimpleNamespace(
            __name__=f"vcb_kem.{self.module_name}",
            __file__=str(loaded),
        )
        return module, original, loaded

    def test_protected_per_user_path_is_accepted_outside_the_archive_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            module, original, loaded = self.paths(Path(directory))
            self.assertNotEqual(loaded.parent, original.parent)
            self.verify(module, self.document(loaded))

    def test_original_path_wrong_hash_and_wrong_source_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            module, original, loaded = self.paths(Path(directory))
            wrong_hash = self.document(loaded)
            wrong_hash["loaded_binary"]["sha256"] = "ff" * 32
            wrong_source = self.document(loaded)
            wrong_source["loaded_binary"]["source"] = "release-directory"
            for name, document, message in (
                ("original-path", self.document(original), "path metadata mismatch"),
                ("wrong-hash", wrong_hash, "loaded native binary hash mismatch"),
                ("wrong-source", wrong_source, "verified per-user copy"),
            ):
                with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, message):
                    self.verify(module, document)

    def test_filename_target_and_python_source_bindings_are_enforced(self):
        with tempfile.TemporaryDirectory() as directory:
            module, _, loaded = self.paths(Path(directory))
            wrong_filename = self.document(loaded)
            wrong_filename["binary"]["filename"] = "_other.native"
            wrong_target = self.document(loaded)
            wrong_target["target"]["soabi"] = "other-abi"
            wrong_python_id = self.document(loaded)
            wrong_python_id["python_sha256"] = "ff" * 32
            wrong_manifest_sources = self.document(loaded)
            wrong_manifest_sources["python_sources"] = {}
            wrong_verified_sources = self.document(loaded)
            wrong_verified_sources["verified_python_sources"] = {}
            for name, document, message in (
                ("filename", wrong_filename, "filename/target binding"),
                ("target", wrong_target, "filename/target binding"),
                ("python-id", wrong_python_id, "Python source binding"),
                ("manifest-sources", wrong_manifest_sources, "Python source binding"),
                ("verified-sources", wrong_verified_sources, "Python source binding"),
            ):
                with self.subTest(name=name), self.assertRaisesRegex(RuntimeError, message):
                    self.verify(module, document)


class WorkerImportTests(unittest.TestCase):
    def test_worker_bootstraps_only_the_explicit_archive_in_isolation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            archive = root / "application.pyz"
            untrusted = root / "untrusted"
            with zipfile.ZipFile(archive, "w") as package:
                package.writestr(
                    "vcb_kem/__init__.py",
                    "import json, sys\n"
                    "raise ImportError(json.dumps({'marker': 'archive-import', 'sys_path': sys.path}))\n",
                )
            environment = os.environ.copy()
            environment["PYTHONPATH"] = str(untrusted)
            environment["PYTHONDONTWRITEBYTECODE"] = "1"
            completed = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(Path(small_stack.__file__).resolve()),
                    "--worker",
                    "--archive",
                    str(archive),
                    "--stack-size",
                    "65536",
                ],
                cwd=root,
                env=environment,
                capture_output=True,
                text=True,
                errors="replace",
                timeout=30,
                check=False,
            )
            self.assertEqual(completed.returncode, 1, completed.stderr)
            outcome = json.loads(completed.stdout)
            self.assertEqual(outcome["failure_class"], "worker-harness-error")
            imported = json.loads(outcome["error"])
            self.assertEqual(imported["marker"], "archive-import")
            self.assertEqual(imported["sys_path"][0], str(archive.resolve()))
            self.assertNotIn(str(untrusted.resolve()), imported["sys_path"])
            self.assertNotIn(
                str(Path(small_stack.__file__).resolve().parent.parent),
                imported["sys_path"],
            )


class SmallStackPolicyTests(unittest.TestCase):
    def test_default_sizes_match_on_linux_and_windows(self):
        for host in ("linux", "win32"):
            with self.subTest(host=host), patch.object(small_stack.sys, "platform", host):
                self.assertEqual(small_stack._default_stack_sizes(), (53248, 65536))

    def test_required_stack_and_output_consistency_are_enforced(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "application.pyz"
            archive.write_bytes(b"fixture")
            outcomes = [
                {
                    "requested_stack_bytes": 53248,
                    "passed": True,
                    "shared_key_sha256": "shared",
                    "fallback_sha256": "fallback",
                },
                {
                    "requested_stack_bytes": 65536,
                    "passed": True,
                    "shared_key_sha256": "shared",
                    "fallback_sha256": "fallback",
                },
            ]
            with patch.object(small_stack, "_one", side_effect=outcomes):
                result = small_stack.evaluate(archive, [53248, 65536])
            self.assertTrue(result["passed"])
            self.assertTrue(result["consistent_shared_key_across_passing_sizes"])
            self.assertEqual(
                result["tool"]["sha256"],
                hashlib.sha256(Path(small_stack.__file__).read_bytes()).hexdigest(),
            )

            failing = [outcomes[0], outcomes[1] | {"passed": False}]
            with patch.object(small_stack, "_one", side_effect=failing):
                result = small_stack.evaluate(archive, [53248, 65536])
            self.assertFalse(result["passed"])

            inconsistent = [outcomes[0], outcomes[1] | {"shared_key_sha256": "different"}]
            with patch.object(small_stack, "_one", side_effect=inconsistent):
                result = small_stack.evaluate(archive, [53248, 65536])
            self.assertFalse(result["passed"])
            self.assertFalse(result["consistent_shared_key_across_passing_sizes"])

    def test_missing_required_stack_is_not_a_pass(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "application.pyz"
            archive.write_bytes(b"fixture")
            with patch.object(small_stack, "_one", return_value={
                "requested_stack_bytes": 53248,
                "passed": True,
                "shared_key_sha256": "shared",
                "fallback_sha256": "fallback",
            }):
                result = small_stack.evaluate(archive, [53248])
            self.assertFalse(result["passed"])

    def test_os_stack_size_must_match_the_request(self):
        with patch.object(small_stack.sys, "platform", "linux"):
            exact = small_stack._stack_span_document(0x70000000, 65536, 4096)
            wrong = small_stack._stack_span_document(0x70000000, 8388608, 4096)
            self.assertTrue(small_stack._stack_is_verified(exact, 65536))
            self.assertFalse(small_stack._stack_is_verified(wrong, 65536))
            self.assertFalse(small_stack._stack_is_verified(exact, 53248))
            self.assertFalse(small_stack._stack_is_verified({}, 65536))
        with patch.object(small_stack.sys, "platform", "win32"):
            self.assertTrue(small_stack._stack_is_verified({"span_bytes": 65536}, 65536))
            self.assertTrue(small_stack._stack_is_verified({"span_bytes": 65536}, 53248))
            self.assertFalse(small_stack._stack_is_verified({"span_bytes": 3014656}, 65536))
            self.assertFalse(small_stack._stack_is_verified({"span_bytes": 4096}, 65536))

    def test_stack_bounds_and_guard_invariants(self):
        document = small_stack._stack_span_document(0x10000, 53248, 4096)
        self.assertEqual(document["low"], 0x10000)
        self.assertEqual(document["high_exclusive"], 0x10000 + 53248)
        self.assertEqual(document["high_exclusive"] - document["low"], 53248)
        self.assertEqual(document["guard_bytes"], 4096)
        self.assertTrue(small_stack._stack_bounds_valid(document))
        invalid = document | {"high_exclusive": document["high_exclusive"] + 4096}
        self.assertFalse(small_stack._stack_bounds_valid(invalid))
        self.assertFalse(small_stack._stack_bounds_valid(document | {"guard_bytes": -1}))
        with patch.object(small_stack.sys, "platform", "linux"):
            self.assertFalse(small_stack._stack_is_verified(invalid, 53248))


class LinuxPlatformStackTests(unittest.TestCase):
    def test_linux_abi_is_explicitly_limited_to_64_bit_glibc_targets(self):
        for machine, expected in (
            ("x86_64", "glibc-x86-64"),
            ("amd64", "glibc-x86-64"),
            ("aarch64", "glibc-aarch64"),
            ("arm64", "glibc-aarch64"),
            ("i686", None),
        ):
            with (
                self.subTest(machine=machine),
                patch.object(small_stack.sys, "platform", "linux"),
                patch.object(small_stack.platform, "machine", return_value=machine),
                patch.object(small_stack.os, "confstr", create=True, return_value="glibc 2.41"),
                patch("ctypes.sizeof", return_value=8),
            ):
                self.assertEqual(small_stack._linux_ctypes_abi(), expected)
        with (
            patch.object(small_stack.sys, "platform", "linux"),
            patch.object(small_stack.platform, "machine", return_value="aarch64"),
            patch.object(small_stack.os, "confstr", create=True, return_value="musl 1.2"),
            patch.object(small_stack.platform, "libc_ver", return_value=("musl", "1.2")),
            patch("ctypes.sizeof", return_value=8),
        ):
            self.assertIsNone(small_stack._linux_ctypes_abi())
        for byteorder, pointer_bytes in (("big", 8), ("little", 4)):
            with (
                self.subTest(byteorder=byteorder, pointer_bytes=pointer_bytes),
                patch.object(small_stack.sys, "platform", "linux"),
                patch.object(small_stack.sys, "byteorder", byteorder),
                patch.object(small_stack.platform, "machine", return_value="aarch64"),
                patch.object(small_stack.os, "confstr", create=True, return_value="glibc 2.41"),
                patch("ctypes.sizeof", return_value=pointer_bytes),
            ):
                self.assertIsNone(small_stack._linux_ctypes_abi())

    @staticmethod
    def rejected_pthread():
        libc = Mock()
        libc.pthread_attr_init.return_value = 0
        libc.pthread_attr_setstacksize.return_value = 22
        libc.pthread_attr_destroy.return_value = 0
        return libc

    def test_below_runtime_pthread_minimum_is_structured_unsupported_configuration(self):
        libc = self.rejected_pthread()
        with (
            patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-aarch64"),
            patch.object(small_stack, "_linux_thread_stack_minimum", return_value=131072),
            patch("ctypes.CDLL", return_value=libc),
        ):
            with self.assertRaises(small_stack._UnsupportedWorkerConfiguration) as raised:
                small_stack._run_linux_thread(65536, lambda: self.fail("callback must not run"))
        error = raised.exception
        configuration = error.details["thread_configuration"]
        self.assertEqual(configuration["error_number"], 22)
        self.assertEqual(configuration["errno_name"], "EINVAL")
        self.assertEqual(configuration["pthread_stack_min_bytes"], 131072)
        self.assertFalse(configuration["stack_size_applied"])
        self.assertEqual(configuration["abi_scope"], "glibc-aarch64")
        self.assertEqual(error.details["thread_stack"]["status"], "unsupported-platform-size")
        self.assertFalse(error.details["callback"]["entered"])
        self.assertFalse(error.details["callback"]["scenario_returned"])
        self.assertFalse(error.details["callback"]["result_queued"])
        libc.pthread_create.assert_not_called()
        libc.pthread_attr_destroy.assert_called_once()

    def test_other_setstacksize_errors_are_not_reclassified_as_platform_minimum(self):
        libc = self.rejected_pthread()
        with (
            patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-aarch64"),
            patch.object(small_stack, "_linux_thread_stack_minimum", return_value=131072),
            patch("ctypes.CDLL", return_value=libc),
        ):
            with self.assertRaises(OSError) as raised:
                small_stack._run_linux_thread(131072, lambda: self.fail("callback must not run"))
        self.assertNotIsInstance(raised.exception, small_stack._UnsupportedWorkerConfiguration)
        self.assertEqual(raised.exception.errno, 22)
        libc.pthread_create.assert_not_called()

    def test_unsupported_configuration_details_survive_worker_serialization(self):
        details = {
            "callback": small_stack._callback_state(),
            "thread_configuration": {"api": "pthread_attr_setstacksize", "error_number": 22},
            "thread_stack": {"status": "unsupported-platform-size", "abi_scope": "glibc-aarch64"},
        }
        with (
            patch.object(small_stack.sys, "platform", "linux"),
            patch("vcb_kem.bch._native_module"),
            patch("vcb_kem.pke._native_module"),
            patch.object(
                small_stack,
                "_run_linux_thread",
                side_effect=small_stack._UnsupportedWorkerConfiguration("below minimum", details=details),
            ),
            patch("builtins.print") as printed,
        ):
            with self.assertRaises(SystemExit) as exited:
                small_stack._worker(Path("application.pyz"), 65536)
        self.assertEqual(exited.exception.code, 1)
        outcome = json.loads(printed.call_args.args[0])
        self.assertEqual(outcome["failure_class"], "unsupported-worker-configuration")
        self.assertEqual(outcome["thread_configuration"], details["thread_configuration"])
        self.assertEqual(outcome["thread_stack"], details["thread_stack"])
        self.assertFalse(outcome["callback"]["entered"])
        self.assertFalse(outcome["runner_completed"])
        self.assertFalse(outcome["stack_verified"])

    def platform_evaluation(self, archive, outcomes):
        with (
            patch.object(small_stack.sys, "platform", "linux"),
            patch.object(small_stack.platform, "machine", return_value="aarch64"),
            patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-aarch64"),
            patch.object(small_stack, "_linux_thread_stack_minimum", return_value=131072),
            patch.object(small_stack, "_one", side_effect=outcomes),
        ):
            return small_stack.evaluate_platform(archive, [131072, 196608])

    @staticmethod
    def passing_platform(size):
        return {
            "requested_stack_bytes": size,
            "passed": True,
            "shared_key_sha256": "shared",
            "fallback_sha256": "fallback",
        }

    def test_platform_scope_is_distinct_and_cannot_satisfy_original_gate(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "application.pyz"
            archive.write_bytes(b"fixture")
            outcomes = [self.passing_platform(size) for size in (131072, 196608)]
            report = self.platform_evaluation(archive, outcomes)
            self.assertTrue(report["passed"])
            self.assertEqual(report["schema"], "vcb-native-small-stack-aarch64-v1")
            self.assertEqual(report["required_stack_bytes"], 196608)
            self.assertEqual(report["acceptance_scope"], "aarch64-glibc-128-192-kib-not-original-52-64")
            self.assertEqual(report["original_52_64_kib_acceptance"], "not-claimed-by-this-platform-scope")
            with patch.object(small_stack, "_one", side_effect=outcomes):
                original = small_stack.evaluate(archive, [131072, 196608])
            self.assertFalse(original["passed"])
            with (
                patch.object(small_stack.sys, "platform", "linux"),
                patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-aarch64"),
            ):
                with self.assertRaises(ValueError):
                    small_stack.evaluate_platform(archive, [65536, 131072])
            with patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-x86-64"):
                with self.assertRaises(small_stack._UnsupportedWorkerConfiguration):
                    small_stack.evaluate_platform(archive, [131072, 196608])

    def test_platform_scope_requires_both_results_and_matching_outputs(self):
        with tempfile.TemporaryDirectory() as directory:
            archive = Path(directory) / "application.pyz"
            archive.write_bytes(b"fixture")
            failed = [self.passing_platform(131072), self.passing_platform(196608) | {"passed": False}]
            self.assertFalse(self.platform_evaluation(archive, failed)["passed"])
            inconsistent = [self.passing_platform(131072), self.passing_platform(196608) | {"shared_key_sha256": "different"}]
            report = self.platform_evaluation(archive, inconsistent)
            self.assertFalse(report["passed"])
            self.assertFalse(report["consistent_shared_key_across_passing_sizes"])
            with (
                patch.object(small_stack.sys, "platform", "linux"),
                patch.object(small_stack, "_linux_ctypes_abi", return_value="glibc-aarch64"),
                patch.object(small_stack, "_linux_thread_stack_minimum", return_value=None),
            ):
                with self.assertRaises(small_stack._UnsupportedWorkerConfiguration):
                    small_stack.evaluate_platform(archive, [131072, 196608])


class CallbackTests(unittest.TestCase):
    def test_successful_callback_records_entered_returned_and_queued(self):
        result = queue.SimpleQueue()
        state = small_stack._callback_state()
        entered_during_scenario = []

        def run():
            entered_during_scenario.append(state["entered"])
            return {"ok": True, "value": 42}

        small_stack._run_python_callback(run, result, state)
        outcome = small_stack._callback_outcome(result, state)
        self.assertEqual(entered_during_scenario, [True])
        self.assertTrue(state["entered"])
        self.assertTrue(state["scenario_returned"])
        self.assertTrue(state["result_queued"])
        self.assertIsNone(state["exception"])
        self.assertTrue(outcome["ok"])
        self.assertEqual(outcome["value"], 42)
        self.assertEqual(outcome["callback"], state)

    def test_native_scenario_failure_is_a_returned_callback_result(self):
        result = queue.SimpleQueue()
        state = small_stack._callback_state()
        small_stack._run_python_callback(
            lambda: {"ok": False, "failure_class": "native-scenario-failure"},
            result,
            state,
        )
        outcome = small_stack._callback_outcome(result, state)
        self.assertEqual(outcome["failure_class"], "native-scenario-failure")
        self.assertTrue(state["scenario_returned"])
        self.assertTrue(state["result_queued"])
        self.assertIsNone(state["exception"])

    def test_python_exception_survives_result_consumption_and_empty_queue(self):
        result = queue.SimpleQueue()
        state = small_stack._callback_state()

        def fail():
            raise ValueError("callback-marker")

        small_stack._run_python_callback(fail, result, state)
        outcome = small_stack._callback_outcome(result, state)
        self.assertEqual(outcome["failure_class"], "python-callback-error")
        self.assertTrue(state["entered"])
        self.assertFalse(state["scenario_returned"])
        self.assertTrue(state["result_queued"])
        self.assertEqual(state["exception"]["type"], "ValueError")
        self.assertEqual(state["exception"]["message"], "callback-marker")
        self.assertIn("ValueError: callback-marker", state["exception"]["traceback"])

        empty_result = small_stack._callback_outcome(result, state)
        self.assertEqual(empty_result["failure_class"], "python-callback-error")
        self.assertEqual(empty_result["error"], "callback-marker")
        self.assertEqual(empty_result["callback"]["exception"], state["exception"])

    def test_no_result_is_indeterminate(self):
        state = small_stack._callback_state()
        outcome = small_stack._callback_outcome(queue.SimpleQueue(), state)
        self.assertEqual(outcome["failure_class"], "callback-no-result-indeterminate")
        self.assertFalse(outcome["ok"])
        self.assertFalse(outcome["callback"]["entered"])
        self.assertFalse(outcome["callback"]["scenario_returned"])
        self.assertFalse(outcome["callback"]["result_queued"])


class WorkerFailureTests(unittest.TestCase):
    def completed(self, returncode, stdout, stderr="", host="linux", stack=53248):
        completed = subprocess.CompletedProcess(
            args=["worker"],
            returncode=returncode,
            stdout=stdout,
            stderr=stderr,
        )
        with (
            patch.object(small_stack.subprocess, "run", return_value=completed),
            patch.object(small_stack.sys, "platform", host),
        ):
            return small_stack._one(Path("application.pyz"), stack)

    def test_nonzero_failure_stdout_json_is_parsed(self):
        thread_stack = small_stack._stack_span_document(0x20000, 32768, 4096)
        worker_output = {
            "ok": False,
            "failure_class": "callback-no-result-indeterminate",
            "callback": {
                "entered": False,
                "scenario_returned": False,
                "result_queued": False,
                "exception": None,
            },
            "thread_stack": thread_stack,
            "runner_completed": False,
            "stack_verified": True,
        }
        result = self.completed(1, json.dumps(worker_output) + "\n", stack=32768)
        self.assertFalse(result["passed"])
        self.assertEqual(result["returncode"], 1)
        self.assertEqual(result["failure_class"], "callback-no-result-indeterminate")
        self.assertEqual(result["requested_stack_bytes"], 32768)
        self.assertIn("32768", result["argv"])
        self.assertEqual(result["callback"], worker_output["callback"])
        self.assertEqual(result["thread_stack"], thread_stack)
        self.assertEqual(json.loads(result["stdout"]), worker_output)

    def test_python_and_native_failure_classes_survive_nonzero_exit(self):
        for failure_class in ("python-callback-error", "native-scenario-failure"):
            with self.subTest(failure_class=failure_class):
                stdout = json.dumps({"ok": False, "failure_class": failure_class})
                result = self.completed(1, stdout)
                self.assertFalse(result["passed"])
                self.assertEqual(result["failure_class"], failure_class)

    def test_timeout_retains_normalized_partial_output(self):
        expired = subprocess.TimeoutExpired(
            cmd=["worker"],
            timeout=120,
            output=b'{"ok":false',
            stderr=b"partial\xff",
        )
        with patch.object(small_stack.subprocess, "run", side_effect=expired):
            result = small_stack._one(Path("application.pyz"), 53248)
        self.assertFalse(result["passed"])
        self.assertEqual(result["failure_class"], "worker-timeout")
        self.assertIsNone(result["returncode"])
        self.assertEqual(result["stdout"], '{"ok":false')
        self.assertEqual(result["stderr"], "partial\ufffd")

    def test_posix_signal_uses_the_real_subprocess_signal_number(self):
        result = self.completed(-9, "", host="linux")
        self.assertFalse(result["passed"])
        self.assertEqual(result["failure_class"], "worker-signal")
        self.assertEqual(result["signal_number"], 9)
        self.assertEqual(result["returncode"], -9)

    def test_windows_ntstatus_is_not_a_posix_signal(self):
        for returncode in (-0xC0000005, 0xC0000005):
            with self.subTest(returncode=returncode):
                result = self.completed(returncode, "", host="win32")
                self.assertFalse(result["passed"])
                self.assertEqual(result["failure_class"], "worker-exit-error")
                self.assertEqual(result["returncode"], returncode)
                self.assertNotIn("signal_number", result)

    def test_thread_setup_failure_is_not_a_native_scenario_failure(self):
        with (
            patch.object(small_stack.sys, "platform", "win32"),
            patch("vcb_kem.bch._native_module"),
            patch("vcb_kem.pke._native_module"),
            patch.object(
                small_stack,
                "_run_windows_thread",
                side_effect=OSError("injected thread setup failure"),
            ),
            patch("builtins.print") as printed,
        ):
            with self.assertRaises(SystemExit) as exited:
                small_stack._worker(Path("application.pyz"), 53248)
        self.assertEqual(exited.exception.code, 1)
        outcome = json.loads(printed.call_args.args[0])
        self.assertEqual(outcome["failure_class"], "worker-harness-error")
        self.assertFalse(outcome["runner_completed"])

    def test_launch_and_output_errors_are_distinct(self):
        with patch.object(small_stack.subprocess, "run", side_effect=OSError("launch failed")):
            launched = small_stack._one(Path("application.pyz"), 53248)
        self.assertEqual(launched["failure_class"], "worker-launch-error")
        self.assertFalse(launched["passed"])

        invalid = self.completed(0, "not-json")
        self.assertEqual(invalid["failure_class"], "invalid-worker-output")
        self.assertFalse(invalid["passed"])
        exited = self.completed(2, "not-json")
        self.assertEqual(exited["failure_class"], "worker-exit-error")
        self.assertFalse(exited["passed"])


if __name__ == "__main__":
    unittest.main()
