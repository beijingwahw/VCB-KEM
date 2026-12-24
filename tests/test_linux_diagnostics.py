"""Fake-runner orchestration tests; no Docker, Linux PMU, or sanitizer is executed."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from scripts import evidence
from scripts import linux_diagnostics as diagnostics


IMAGE_REFERENCE = "localhost/vcb-kem-toolchain:local"
IMAGE_ID = "sha256:" + "a" * 64
OTHER_IMAGE_ID = "sha256:" + "b" * 64
LIBASAN_PATH = "/usr/lib/gcc/x86_64-linux-gnu/14/libasan.so"
CLANG_ASAN_PATH = "/usr/lib/llvm-19/lib/clang/19/lib/linux/libclang_rt.asan.so"
NATIVE_FILENAMES = {
    "_bch_native": "_bch_native.cpython-314-x86_64-linux-gnu.so",
    "_pke_native": "_pke_native.cpython-314-x86_64-linux-gnu.so",
}


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def target(free_threaded=False):
    suffix = "t" if free_threaded else ""
    return {
        "implementation": "cpython",
        "python_version": [3, 14, 8],
        "cache_tag": f"cpython-314{suffix}",
        "soabi": f"cpython-314{suffix}-x86_64-linux-gnu",
        "ext_suffix": f".cpython-314{suffix}-x86_64-linux-gnu.so",
        "platform": "linux-x86_64",
        "machine": "x86_64",
        "pointer_bits": 64,
        "byteorder": "little",
        "debug": False,
        "gil_disabled": free_threaded,
    }


def make_evidence_context(manifest_directory, selected_target, archive, native_documents, run_id):
    tools = {}
    snapshot_files = {}
    for name, relative in evidence.TOOLS.items():
        content = (diagnostics.ROOT / relative).read_bytes()
        destination = manifest_directory / "workspace" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(content)
        digest = hashlib.sha256(content).hexdigest()
        tools[name] = {"path": relative, "sha256": digest}
        snapshot_files[relative] = digest
    native = {}
    toolchain = {}
    for module, document in native_documents.items():
        manifest_path = manifest_directory / f"{module}.json"
        write_json(manifest_path, document)
        native[module] = {
            "manifest": {"path": manifest_path.name, "sha256": file_hash(manifest_path)},
            "binary": {
                "path": document["binary"]["filename"],
                "sha256": document["binary"]["sha256"],
            },
            "python_sha256": document["python_sha256"],
            "target": document["target"],
            "compiler": document["compiler"],
        }
        toolchain[module] = document["compiler"]
    snapshot = {
        "schema": evidence.SOURCE_SNAPSHOT_SCHEMA,
        "passed": True,
        "run_id": run_id,
        "snapshot_sha256": evidence.snapshot_sha256(snapshot_files),
        "files": snapshot_files,
        "scope": "fake-runner identical source inventory",
    }
    snapshot_path = manifest_directory / evidence.SOURCE_SNAPSHOT_PATH
    write_json(snapshot_path, snapshot)
    context = {
        "schema": evidence.CONTEXT_SCHEMA,
        "run_id": run_id,
        "source_snapshot": {
            "path": evidence.SOURCE_SNAPSHOT_PATH,
            "sha256": file_hash(snapshot_path),
            "snapshot_sha256": snapshot["snapshot_sha256"],
        },
        "archive": {"path": "vcb-kem.pyz", "sha256": file_hash(archive)},
        "native": native,
        "tools": tools,
        "toolchain": toolchain,
        "abi": selected_target,
    }
    evidence.validate_context(context)
    evidence.validate_context_files(manifest_directory, context)
    return context


def make_build(
    root, compiler, *, sanitized=True, family=None, test_count=19, free_threaded=False, machine=None
):
    selected_target = target(free_threaded)
    if machine is not None:
        if machine not in {"x86_64", "aarch64"}:
            raise ValueError(f"unsupported fixture machine: {machine}")
        suffix = "t" if free_threaded else ""
        selected_target.update({
            "soabi": f"cpython-314{suffix}-{machine}-linux-gnu",
            "ext_suffix": f".cpython-314{suffix}-{machine}-linux-gnu.so",
            "platform": f"linux-{machine}",
            "machine": machine,
        })
    target_id = f"{selected_target['cache_tag']}-{selected_target['platform']}"
    native_filenames = {
        module: module + selected_target["ext_suffix"] for module in diagnostics.MODULES
    }
    root.mkdir(parents=True, exist_ok=True)
    manifest_directory = root / "baselines" / target_id / f"{root.name}-fixture"
    manifest_directory.mkdir(parents=True)
    archive = manifest_directory / "vcb-kem.pyz"
    archive.write_bytes(f"fake {root.name} archive".encode())
    artifacts = {}
    native_documents = {}
    native_summaries = {}
    for module, filename in native_filenames.items():
        binary = manifest_directory / filename
        binary.write_bytes(f"fake {root.name} {module}".encode())
        artifacts[module] = file_hash(binary)
    checks = {
        "tests": {
            "passed": True,
            "argv": [
                "python",
                "-m",
                "unittest",
                "discover",
                "-s",
                "/tmp/stage/tests",
                "-v",
            ],
            "tests": test_count,
            "log": "logs/unit-tests.txt",
        },
        "self_test": {
            "passed": True,
            "argv": ["python", "/tmp/stage/vcb-kem.pyz", "self-test"],
            "tests": None,
            "log": "logs/self-test.txt",
        },
        "cold_load": {
            "passed": True,
            "log": "logs/cold-load.txt",
            "loaded_binaries": {
                "bch": {
                    "path": f"/tmp/stage/{native_filenames['_bch_native']}",
                    "sha256": artifacts["_bch_native"],
                },
                "pke": {
                    "path": f"/tmp/stage/{native_filenames['_pke_native']}",
                    "sha256": artifacts["_pke_native"],
                },
            },
        },
    }
    files = {"vcb-kem.pyz": file_hash(archive)}
    for module in diagnostics.MODULES:
        filename = native_filenames[module]
        files[filename] = artifacts[module]
        if sanitized:
            compiler_argv = [
                compiler,
                diagnostics.SANITIZER_FLAG,
                "-fno-sanitize-recover=all",
                f"{module}.c",
                "-shared",
                "-o",
                filename,
                diagnostics.SANITIZER_FLAG,
            ]
        else:
            compiler_argv = [compiler, f"{module}.c", "-shared", "-o", filename]
        native_documents[module] = {
            "schema": "vcb-native-build-v1",
            "module": module,
            "target": selected_target,
            "python_sha256": "a" * 64,
            "binary": {"filename": filename, "sha256": artifacts[module]},
            "compiler": {"family": family or compiler, "argv": compiler_argv},
        }
        native_summaries[module] = {"family": family or compiler}
    run_id = hashlib.sha256(str(root).encode("utf-8")).hexdigest()[:32]
    evidence_context = make_evidence_context(
        manifest_directory, selected_target, archive, native_documents, run_id
    )
    manifest = {
        "schema": "vcb-release-manifest-v1",
        "status": "build-only-not-a-release",
        "target": selected_target,
        "target_id": target_id,
        "application": "vcb-kem.pyz",
        "native_manifests": native_documents,
        "checks": checks,
        "files": files,
        "release_id": "fixture",
        "evidence_context": evidence_context,
    }
    manifest_path = manifest_directory / "release-manifest.json"
    write_json(manifest_path, manifest)
    summary = {
        "schema": "vcb-build-only-summary-v1",
        "status": "build-only-not-a-release",
        "release_published": False,
        "manifest": manifest_path.relative_to(root).as_posix(),
        "manifest_sha256": file_hash(manifest_path),
        "target": selected_target,
        "checks": checks,
        "native": native_summaries,
    }
    write_json(root / "build-summary.json", summary)
    return {
        "root": root,
        "manifest_directory": manifest_directory,
        "manifest_path": manifest_path,
        "archive": archive,
        "artifacts": artifacts,
        "evidence_context": evidence_context,
    }


def make_baseline(root, free_threaded=False, machine=None):
    for compiler in diagnostics.COMPILERS:
        make_build(
            root / compiler,
            compiler,
            sanitized=False,
            free_threaded=free_threaded,
            machine=machine,
        )
    configure_flags = "--disable-gil" if free_threaded else ""
    write_json(root / "summary.json", {
        "schema_version": 1,
        "kind": "cpython-3.14-linux-native-build-baseline",
        "status": "passed",
        "mode": "cpython-source-free-threaded" if free_threaded else "cpython-source-fallback",
        "scope": {
            "build_only": True,
            "release_checks": "not_run",
            "free_threaded": free_threaded,
        },
        "source_fallback": {"configure_flags": configure_flags},
        "toolchain_image": {
            "reference": IMAGE_REFERENCE,
            "id": IMAGE_ID,
            "python": {
                "implementation": "CPython",
                "system": "Linux",
                "machine": machine or "x86_64",
                "gil_disabled": free_threaded,
                "libc": ["glibc", "2.36"],
                "version_info": [3, 14, 8],
            },
        },
    })


class FakeRunner:
    def __init__(
        self,
        output_root,
        baseline_root,
        *,
        image_id=IMAGE_ID,
        pmu_blocked=False,
        positive_returncode=23,
        positive_markers=True,
        sanitized_flags=True,
        small_stack_52_pass=False,
        small_stack_64_pass=True,
        audit_hash_mismatch=False,
        expected_gil_disabled=False,
        expected_machine="x86_64",
        image_architecture="amd64",
        libasan_path=None,
        target_triple=None,
        control_returncodes=None,
        control_markers=None,
    ):
        self.output_root = output_root
        self.baseline_root = baseline_root
        self.expected_gil_disabled = expected_gil_disabled
        self.expected_machine = expected_machine
        self.image_architecture = image_architecture
        self.libasan_path = libasan_path
        self.target_triple = target_triple or (
            "aarch64-linux-gnu" if expected_machine == "aarch64" else "x86_64-linux-gnu"
        )
        if expected_machine == "aarch64":
            self.baseline = {
                "root": baseline_root,
                "compilers": {
                    compiler: diagnostics.validate_build_only_compiler(
                        baseline_root / compiler,
                        compiler,
                        expected_gil_disabled,
                        expected_machine,
                    )
                    for compiler in diagnostics.COMPILERS
                },
            }
        else:
            self.baseline = diagnostics.validate_baseline(
                baseline_root, expected_gil_disabled=expected_gil_disabled
            )
        self.image_id = image_id
        self.pmu_blocked = pmu_blocked
        self.positive_returncode = positive_returncode
        self.positive_markers = positive_markers
        self.control_returncodes = dict(control_returncodes or {})
        self.control_markers = dict(control_markers or {})
        self.sanitized_flags = sanitized_flags
        self.small_stack_52_pass = small_stack_52_pass
        self.small_stack_64_pass = small_stack_64_pass
        self.audit_hash_mismatch = audit_hash_mismatch
        self.calls = []
        self.records = []
        self.log_root = output_root / "logs"
        self.command_log = output_root / "commands.jsonl"

    def _loaded_binaries(self, compiler):
        record = self.baseline["compilers"][compiler]
        return [
            {
                "source": "verified-per-user-copy",
                "path": f"/tmp/.cache/vcb-kem/native-v1/{module}-aaaaaaaaaaaaaaaa-"
                f"{record['artifacts'][module]}/{record['native'][module]['path'].name}",
                "sha256": record["artifacts"][module],
            }
            for module in diagnostics.MODULES
        ]

    def _native_audit(self, compiler):
        record = self.baseline["compilers"][compiler]
        artifacts = dict(record["artifacts"])
        if self.audit_hash_mismatch:
            artifacts["_bch_native"] = "0" * 64
        write_json(self.output_root / compiler / "native-audit.json", {
            "schema": "vcb-native-audit-v1",
            "passed": True,
            "tool": {
                "path": "analysis/native_audit.py",
                "sha256": file_hash(diagnostics.ROOT / "analysis" / "native_audit.py"),
            },
            "artifacts": artifacts,
            "provenance": {
                "passed": True,
                "archive": {
                    "path": "/baseline/archive/vcb-kem.pyz",
                    "sha256": record["archive_sha256"],
                },
            },
        })

    def _small_stack(self, compiler):
        record = self.baseline["compilers"][compiler]
        loaded = self._loaded_binaries(compiler)
        operations = sorted(diagnostics.REQUIRED_STACK_OPERATIONS)

        def passing(size):
            return {
                "requested_stack_bytes": size,
                "passed": True,
                "returncode": 0,
                "runner_completed": True,
                "stack_verified": True,
                "callback": {
                    "entered": True,
                    "scenario_returned": True,
                    "result_queued": True,
                    "exception": None,
                },
                "thread_stack": {
                    "low": 0x70000000,
                    "high_exclusive": 0x70000000 + size,
                    "reported_stack_bytes": size,
                    "guard_bytes": 4096,
                },
                "operations": operations,
                "loaded_binaries": loaded,
            }

        if self.small_stack_52_pass:
            secondary = passing(diagnostics.STACK_52_KIB)
        else:
            secondary = {
                "requested_stack_bytes": diagnostics.STACK_52_KIB,
                "passed": False,
                "status": "not-covered",
                "unsupported": {
                    "reason": "fake unsupported 52 KiB worker detail",
                    "operation": "keygen",
                },
                "operations": [],
            }
        required = passing(diagnostics.STACK_64_KIB)
        required["passed"] = self.small_stack_64_pass
        required["runner_completed"] = self.small_stack_64_pass
        write_json(self.output_root / compiler / "small-stack.json", {
            "schema": "vcb-native-small-stack-v1",
            "passed": self.small_stack_64_pass,
            "required_stack_bytes": diagnostics.STACK_64_KIB,
            "tool": {
                "path": "analysis/small_stack.py",
                "sha256": file_hash(diagnostics.ROOT / "analysis" / "small_stack.py"),
            },
            "archive_sha256": record["archive_sha256"],
            "consistent_shared_key_across_passing_sizes": True,
            "consistent_fallback_across_passing_sizes": True,
            "evaluations": [secondary, required],
        })

    def _pmu(self):
        counter = {
            "units": "core_cycles",
            "raw_unscaled": True,
            "tsc_substitute": False,
        }
        if self.pmu_blocked:
            document = {
                "diagnostic_schema": "vcb-kem-pmu-capability-probe-v1",
                "status": "environment-blocked",
                "passed": False,
                "probe_completed": False,
                "release_published": False,
                "release_eligible": False,
                "counter": counter,
                "counter_state": "closed",
                "counter_closed": True,
                "affinity_before": [2, 3],
                "affinity_restored": True,
                "os_parameters": {
                    "perf_event_open": {"errno": 1, "errno_name": "EPERM"}
                },
                "error": {
                    "type": "UnsupportedCycleCounter",
                    "message": "perf_event_open failed with errno 1 (Operation not permitted) [EPERM]",
                },
            }
        else:
            document = {
                "diagnostic_schema": "vcb-kem-pmu-capability-probe-v1",
                "status": "completed",
                "passed": True,
                "probe_completed": True,
                "release_published": False,
                "release_eligible": False,
                "counter": counter,
                "counter_state": "closed",
                "counter_closed": True,
                "affinity_restored": True,
                "actual_target_cpu": {"cpu": 3},
                "validation": {
                    "nondecreasing_observed": True,
                    "successful_reads": 65,
                },
            }
        write_json(self.output_root / "pmu-probe.json", document)

    def run(self, name, argv, expected_returncodes=None, timeout=None):
        self.log_root.mkdir(parents=True, exist_ok=True)
        self.command_log.touch(exist_ok=True)
        command = [str(value) for value in argv]
        expected = [0] if expected_returncodes is None else list(expected_returncodes)
        self.calls.append((name, command, expected))
        returncode = 0
        output = ""
        selected_compiler = next(
            (
                compiler
                for compiler in diagnostics.SANITIZER_RUNTIMES
                if name.startswith(f"sanitizer-{compiler}-")
            ),
            None,
        )
        control_names = {
            f"sanitizer-{compiler}-{control}-positive-control": control
            for compiler in diagnostics.SANITIZER_RUNTIMES
            for control in ("asan", "ubsan", "lsan")
        }
        control_names["sanitizer-gcc-positive-control"] = "lsan"
        control = control_names.get(name)
        runtime_path = self.libasan_path or (
            CLANG_ASAN_PATH
            if selected_compiler == "clang"
            else "/usr/lib/gcc/aarch64-linux-gnu/14/libasan.so"
            if self.expected_machine == "aarch64"
            else LIBASAN_PATH
        )
        if name == "toolchain-image-inspect":
            output = json.dumps([{
                "Id": self.image_id,
                "RepoTags": [IMAGE_REFERENCE],
                "Os": "linux",
                "Architecture": self.image_architecture,
            }])
        elif name.startswith("native-audit-"):
            self._native_audit(name.removeprefix("native-audit-"))
        elif name.startswith("small-stack-"):
            self._small_stack(name.removeprefix("small-stack-"))
        elif name == "pmu-probe":
            self._pmu()
        elif selected_compiler is not None and name == f"sanitizer-{selected_compiler}-target":
            output = self.target_triple + "\n"
        elif selected_compiler is not None and name == f"sanitizer-{selected_compiler}-asan-runtime-path":
            output = runtime_path + "\n"
        elif selected_compiler is not None and name == f"sanitizer-{selected_compiler}-asan-runtime-metadata":
            runtime = diagnostics.SANITIZER_RUNTIMES[selected_compiler]
            write_json(self.output_root / f"sanitizer-{selected_compiler}-asan-runtime.json", {
                "schema": "vcb-kem-asan-runtime-file-v1",
                "compiler": selected_compiler,
                "runtime_kind": runtime["kind"],
                "runtime_library": runtime["library"],
                "path": runtime_path,
                "resolved_path": runtime_path,
                "sha256": "c" * 64,
                "size_bytes": 4096,
            })
        elif control is not None:
            returncode = self.control_returncodes.get(control, self.positive_returncode)
            markers = self.control_markers.get(control, self.positive_markers)
            if markers and control == "asan":
                output = "ERROR: AddressSanitizer: heap-buffer-overflow\nWRITE of size 16\n"
            elif markers and control == "ubsan":
                output = (
                    "<stdin>:1:64: runtime error: signed integer overflow: 2147483647 + 1 cannot be represented in type 'int'\n"
                    "    #0 0x0 in main (/tmp/vcb-ubsan-control+0x0)\n"
                )
            elif markers:
                output = (
                    "LeakSanitizer: detected memory leaks\n"
                    "SUMMARY: AddressSanitizer: 123456 byte(s) leaked in 1 allocation(s).\n"
                )
            else:
                output = f"fake {control.upper()} run without its required diagnostic\n"
        elif selected_compiler is not None and name == f"sanitizer-{selected_compiler}-build":
            make_build(
                self.output_root / f"sanitized-{selected_compiler}",
                selected_compiler,
                sanitized=self.sanitized_flags,
                free_threaded=self.expected_gil_disabled,
                machine=self.expected_machine,
            )
        elif selected_compiler is not None and name == f"sanitizer-{selected_compiler}-archive-self-test":
            output = "fake archive self-test output is not used as proof\n"
        log_path = self.output_root / "logs" / f"{name}.log"
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(output, encoding="utf-8")
        relative_log = log_path.relative_to(self.output_root).as_posix()
        record = {
            "name": name,
            "argv": command,
            "cwd": "fake-runner",
            "log": relative_log,
            "returncode": returncode,
            "expected_returncodes": expected,
            "timeout_seconds": 3600.0 if timeout is None else float(timeout),
            "timed_out": False,
            "terminal_state": "exited",
        }
        if command[:2] == ["docker", "run"]:
            container_name = (
                command[command.index("--name") + 1]
                if "--name" in command
                else f"fake-{name}"
            )
            record["container"] = {
                "name": container_name,
                "auto_remove_requested": True,
                "forced_removal": False,
                "cleanup_verified": True,
                "status": "verified-absent",
                "commands": [],
            }
        self.records.append(record)
        with self.command_log.open("a", encoding="utf-8", newline="\n") as stream:
            stream.write(json.dumps(record) + "\n")
        if returncode not in expected:
            raise diagnostics.DiagnosticsError(f"fake {name} failed with exit {returncode}")
        return output


def mounts(command):
    return [
        command[index + 1]
        for index, value in enumerate(command[:-1])
        if value == "--mount"
    ]


def environment(command):
    return dict(
        command[index + 1].split("=", 1)
        for index, value in enumerate(command[:-1])
        if value == "--env"
    )


def sanitizer_validation(runner, compiler="gcc"):
    record = runner.baseline["compilers"][compiler]
    return {
        "compiler": compiler,
        "release_context": record["evidence_context"],
        "baseline_stage": record["manifest_path"].parent,
    }


class BuildValidationTests(unittest.TestCase):
    def test_schema_compiler_and_all_artifact_hash_mismatches_are_rejected(self):
        cases = (
            "summary-schema",
            "manifest-schema",
            "compiler",
            "archive",
            "_bch_native",
            "_pke_native",
        )
        for case in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "gcc"
                build = make_build(root, "gcc", family="clang" if case == "compiler" else None)
                if case == "summary-schema":
                    path = root / "build-summary.json"
                    value = json.loads(path.read_text(encoding="utf-8"))
                    value["schema"] = "wrong-schema"
                    write_json(path, value)
                elif case == "manifest-schema":
                    value = json.loads(build["manifest_path"].read_text(encoding="utf-8"))
                    value["schema"] = "wrong-schema"
                    write_json(build["manifest_path"], value)
                elif case == "archive":
                    build["archive"].write_bytes(b"tampered archive")
                elif case in diagnostics.MODULES:
                    path = build["manifest_directory"] / NATIVE_FILENAMES[case]
                    path.write_bytes(b"tampered native")
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics.validate_build_only_compiler(root, "gcc")

    def test_manifest_path_escape_and_empty_test_discovery_are_rejected(self):
        for case in ("path-escape", "zero-tests", "not-discover"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "gcc"
                make_build(root, "gcc", test_count=0 if case == "zero-tests" else 19)
                path = root / "build-summary.json"
                value = json.loads(path.read_text(encoding="utf-8"))
                if case == "path-escape":
                    value["manifest"] = "../outside/release-manifest.json"
                elif case == "not-discover":
                    value["checks"]["tests"]["argv"] = ["python", "-m", "unittest", "tests.test_codec"]
                    manifest_path = root / value["manifest"]
                    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
                    manifest["checks"]["tests"]["argv"] = value["checks"]["tests"]["argv"]
                    write_json(manifest_path, manifest)
                    value["manifest_sha256"] = file_hash(manifest_path)
                write_json(path, value)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics.validate_build_only_compiler(root, "gcc")

    def test_baseline_status_and_linux_glibc_scope_are_mandatory(self):
        for case in ("status", "libc", "architecture"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "baseline"
                make_baseline(root)
                path = root / "summary.json"
                value = json.loads(path.read_text(encoding="utf-8"))
                if case == "status":
                    value["status"] = "failed"
                elif case == "libc":
                    value["toolchain_image"]["python"]["libc"] = ["musl", "1.2"]
                else:
                    value["toolchain_image"]["python"]["machine"] = "aarch64"
                write_json(path, value)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics.validate_baseline(root)

    def test_missing_legacy_gil_metadata_is_only_accepted_for_ordinary_baselines(self):
        for free_threaded in (False, True):
            with self.subTest(free_threaded=free_threaded), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "baseline"
                make_baseline(root, free_threaded=free_threaded)
                path = root / "summary.json"
                summary = json.loads(path.read_text(encoding="utf-8"))
                python = summary["toolchain_image"]["python"]
                del python["gil_disabled"]
                write_json(path, summary)
                if free_threaded:
                    with self.assertRaises(diagnostics.DiagnosticsError):
                        diagnostics.validate_baseline(root, expected_gil_disabled=True)
                else:
                    baseline = diagnostics.validate_baseline(root)
                    self.assertFalse(baseline["compilers"]["gcc"]["target"]["gil_disabled"])
                    with self.assertRaises(diagnostics.DiagnosticsError):
                        diagnostics.validate_baseline(root, expected_gil_disabled=True)
                    python["gil_disabled"] = None
                    write_json(path, summary)
                    with self.assertRaises(diagnostics.DiagnosticsError):
                        diagnostics.validate_baseline(root)


class Arm64StackValidationTests(unittest.TestCase):
    def fixture(self, directory):
        root = Path(directory)
        build = make_build(root / "gcc", "gcc", sanitized=False)
        selected_target = target() | {"platform": "linux-aarch64", "machine": "aarch64"}
        native = {
            module: {
                "path": build["manifest_directory"] / NATIVE_FILENAMES[module],
                "sha256": build["artifacts"][module],
            }
            for module in diagnostics.MODULES
        }
        record = {
            "target": selected_target,
            "archive_sha256": file_hash(build["archive"]),
            "evidence_context": build["evidence_context"],
            "native": native,
            "artifacts": build["artifacts"],
        }
        baseline = {"root": root, "compilers": {"gcc": record}}
        tool = {
            "path": "analysis/small_stack.py",
            "sha256": file_hash(diagnostics.ROOT / "analysis" / "small_stack.py"),
        }
        loaded = [
            {
                "source": "verified-per-user-copy",
                "path": f"/tmp/.cache/vcb-kem/native-v1/{module}-aaaaaaaaaaaaaaaa-"
                f"{native[module]['sha256']}/{NATIVE_FILENAMES[module]}",
                "sha256": native[module]["sha256"],
            }
            for module in diagnostics.MODULES
        ]
        evaluations = []
        for size in diagnostics.AARCH64_PLATFORM_STACK_SIZES:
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
                "operations": sorted(diagnostics.REQUIRED_STACK_OPERATIONS),
                "shared_key_sha256": "a" * 64,
                "fallback_sha256": "b" * 64,
                "loaded_binaries": loaded,
                "runner": "pthread_create with explicit pthread_attr_setstacksize",
            })
        platform_path = root / "platform.json"
        write_json(platform_path, {
            "schema": diagnostics.AARCH64_SMALL_STACK_SCHEMA,
            "acceptance_scope": diagnostics.AARCH64_SMALL_STACK_SCOPE,
            "original_52_64_kib_acceptance": "not-claimed-by-this-platform-scope",
            "required_stack_bytes": 196608,
            "passed": True,
            "machine": "aarch64",
            "python": "3.14.8 (fixture)",
            "tool": tool,
            "archive_sha256": record["archive_sha256"],
            "consistent_shared_key_across_passing_sizes": True,
            "consistent_fallback_across_passing_sizes": True,
            "evaluations": evaluations,
        })
        rejected = []
        for size in (diagnostics.STACK_52_KIB, diagnostics.STACK_64_KIB):
            rejected.append({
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
        original_path = root / "original.json"
        write_json(original_path, {
            "schema": "vcb-native-small-stack-v1",
            "acceptance_scope": "original-52-64-kib-required-64",
            "required_stack_bytes": 65536,
            "passed": False,
            "machine": "aarch64",
            "tool": tool,
            "archive_sha256": record["archive_sha256"],
            "consistent_shared_key_across_passing_sizes": True,
            "consistent_fallback_across_passing_sizes": True,
            "evaluations": rejected,
        })
        return baseline, platform_path, original_path

    def test_accepts_supported_scope_and_preserves_original_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            baseline, platform_path, original_path = self.fixture(directory)
            diagnostics._validate_arm64_small_stack(platform_path, baseline, "gcc")
            diagnostics._validate_arm64_unsupported_small_stack(original_path, baseline, "gcc")
            with self.assertRaises(diagnostics.DiagnosticsError):
                diagnostics._validate_small_stack(platform_path, baseline, "gcc")

    def test_platform_rejects_forged_scope_callback_stack_outputs_and_binaries(self):
        for case in ("scope", "stack", "abi", "callback", "operations", "native", "source",
                     "duplicate", "swapped", "path", "outputs", "tool", "archive", "python", "missing-size"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                baseline, path, _ = self.fixture(directory)
                report = json.loads(path.read_text(encoding="utf-8"))
                if case == "scope":
                    report["acceptance_scope"] = "original-52-64-kib-required-64"
                elif case == "stack":
                    report["evaluations"][0]["thread_stack"]["reported_stack_bytes"] = 65536
                elif case == "abi":
                    report["evaluations"][0]["thread_stack"]["abi_scope"] = "glibc-x86-64"
                elif case == "callback":
                    report["evaluations"][0]["callback"]["scenario_returned"] = False
                elif case == "operations":
                    report["evaluations"][0]["operations"].pop()
                elif case == "native":
                    report["evaluations"][0]["loaded_binaries"][0]["sha256"] = "0" * 64
                elif case in ("source", "duplicate", "swapped", "path"):
                    pair = report["evaluations"][0]["loaded_binaries"]
                    if case == "source":
                        pair[0]["source"] = "unverified"
                    elif case == "duplicate":
                        pair[1] = pair[0]
                    elif case == "swapped":
                        pair[0]["sha256"], pair[1]["sha256"] = pair[1]["sha256"], pair[0]["sha256"]
                    else:
                        pair[0]["path"] = pair[0]["path"].replace("/tmp/", "/baseline/")
                elif case == "outputs":
                    report["evaluations"][0]["shared_key_sha256"] = "c" * 64
                elif case == "tool":
                    report["tool"]["sha256"] = "0" * 64
                elif case == "archive":
                    report["archive_sha256"] = "0" * 64
                elif case == "python":
                    report["python"] = "3.14.7 (wrong)"
                else:
                    report["evaluations"].pop()
                write_json(path, report)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics._validate_arm64_small_stack(path, baseline, "gcc")

    def test_original_rejection_requires_real_pthread_error_and_no_callback(self):
        for case in ("minimum", "callback", "errno", "status", "pass", "abi"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                baseline, _, path = self.fixture(directory)
                report = json.loads(path.read_text(encoding="utf-8"))
                if case == "minimum":
                    report["evaluations"][1]["thread_configuration"]["pthread_stack_min_bytes"] = 65536
                elif case == "callback":
                    report["evaluations"][1]["callback"]["entered"] = True
                elif case == "errno":
                    report["evaluations"][1]["thread_configuration"]["error_number"] = 0
                elif case == "status":
                    report["evaluations"][1]["thread_configuration"]["status"] = "thread-created"
                elif case == "pass":
                    report["evaluations"][1]["passed"] = True
                else:
                    report["evaluations"][1]["thread_configuration"]["abi_scope"] = "glibc-x86-64"
                write_json(path, report)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics._validate_arm64_unsupported_small_stack(path, baseline, "gcc")

    def test_platform_validation_requires_aarch64_baseline_target(self):
        with tempfile.TemporaryDirectory() as directory:
            baseline, path, _ = self.fixture(directory)
            baseline["compilers"]["gcc"]["target"]["machine"] = "x86_64"
            with self.assertRaises(diagnostics.DiagnosticsError):
                diagnostics._validate_arm64_small_stack(path, baseline, "gcc")


class DiagnosticsOrchestrationTests(unittest.TestCase):
    def fixture(self, free_threaded=False, **runner_options):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        baseline_root = root / "baseline"
        output_root = root / "output"
        make_baseline(baseline_root, free_threaded=free_threaded)
        output_root.mkdir()
        runner_options.setdefault("expected_gil_disabled", free_threaded)
        runner = FakeRunner(output_root, baseline_root, **runner_options)
        return baseline_root, output_root, runner

    def test_fake_full_orchestration_binds_image_mounts_environment_and_52_kib_detail(self):
        baseline_root, output_root, runner = self.fixture()
        result = diagnostics.run_diagnostics(runner, baseline_root)
        docker_calls = [call for call in runner.calls if call[1][:2] == ["docker", "run"]]
        self.assertEqual(len(docker_calls), 13)
        for name, command, _ in docker_calls:
            with self.subTest(command=name):
                self.assertIn(IMAGE_ID, command)
                self.assertNotIn(IMAGE_REFERENCE, command)
                self.assertEqual(command[command.index("--network") + 1], "none")
                self.assertEqual(
                    mounts(command),
                    [
                        f"type=bind,source={diagnostics.ROOT},target=/work,readonly",
                        f"type=bind,source={baseline_root},target=/baseline,readonly",
                        f"type=bind,source={output_root},target=/out",
                    ],
                )
                variables = environment(command)
                self.assertEqual(variables["PYTHONDONTWRITEBYTECODE"], "1")
                self.assertEqual(variables["HOME"], "/tmp")
                if name.startswith("small-stack-"):
                    self.assertEqual(command[command.index("--workdir") + 1], "/work")
                    start = command.index(IMAGE_ID) + 1
                    self.assertEqual(command[start:start + 3], ["python", "-m", "analysis.small_stack"])
        self.assertEqual(runner.calls[0][1][-1], IMAGE_REFERENCE)
        self.assertEqual(result["toolchain_image"]["id"], IMAGE_ID)
        commands_by_name = {name: command for name, command, _ in runner.calls}
        for compiler in diagnostics.COMPILERS:
            self.assertEqual(
                commands_by_name[f"small-stack-{compiler}"][-2:],
                ["--sizes", "53248,65536"],
            )
            secondary = result["compilers"][compiler]["small_stack"]["secondary_52_kib"]
            self.assertEqual(secondary["status"], "not-covered")
            self.assertFalse(secondary["evaluation"]["passed"])
            self.assertEqual(
                secondary["evaluation"]["unsupported"]["reason"],
                "fake unsupported 52 KiB worker detail",
            )
        calls = {name: (command, expected) for name, command, expected in runner.calls}
        for name in (
            "sanitizer-gcc-asan-positive-control",
            "sanitizer-gcc-lsan-positive-control",
            "sanitizer-gcc-build",
            "sanitizer-gcc-archive-self-test",
        ):
            variables = environment(calls[name][0])
            self.assertEqual(variables["LD_PRELOAD"], LIBASAN_PATH)
            self.assertEqual(variables["UBSAN_OPTIONS"], "halt_on_error=1:print_stacktrace=1")
        for name in (
            "sanitizer-gcc-asan-positive-control",
            "sanitizer-gcc-ubsan-positive-control",
            "sanitizer-gcc-lsan-positive-control",
            "sanitizer-gcc-build",
            "sanitizer-gcc-archive-self-test",
        ):
            variables = environment(calls[name][0])
            self.assertEqual(variables["CFLAGS"], "-fsanitize=address,undefined -fno-sanitize-recover=all")
            self.assertEqual(variables["LDFLAGS"], "-fsanitize=address,undefined")
        ubsan_command, ubsan_expected = calls["sanitizer-gcc-ubsan-positive-control"]
        self.assertEqual(ubsan_expected, [23])
        self.assertNotIn("LD_PRELOAD", environment(ubsan_command))
        self.assertEqual(
            environment(ubsan_command)["UBSAN_OPTIONS"],
            "halt_on_error=1:print_stacktrace=1:exitcode=23",
        )
        for name in (
            "sanitizer-gcc-asan-positive-control",
            "sanitizer-gcc-lsan-positive-control",
        ):
            control_command, control_expected = calls[name]
            self.assertEqual(control_expected, [23])
            self.assertEqual(
                environment(control_command)["ASAN_OPTIONS"],
                "detect_leaks=1:halt_on_error=1:exitcode=23",
            )
        build_command, _ = calls["sanitizer-gcc-build"]
        self.assertEqual(
            build_command[-7:],
            [
                "python",
                "/work/scripts/build.py",
                "--output-root",
                "/out/sanitized-gcc",
                "--compiler",
                "gcc",
                "--build-only",
            ],
        )
        self.assertEqual(
            environment(build_command)["ASAN_OPTIONS"],
            "detect_leaks=0:halt_on_error=1",
        )
        self.assertEqual(
            environment(build_command)["VCB_TEST_ASAN_OPTIONS"],
            "detect_leaks=1:halt_on_error=1",
        )
        self_test_command, self_test_expected = calls["sanitizer-gcc-archive-self-test"]
        self.assertEqual(
            environment(self_test_command)["ASAN_OPTIONS"],
            "detect_leaks=1:halt_on_error=1",
        )
        self.assertEqual(self_test_expected, [0])
        self.assertEqual(self_test_command[-1], "self-test")
        self.assertTrue(self_test_command[-2].startswith("/out/sanitized-gcc/"))
        self.assertTrue(self_test_command[-2].endswith("/vcb-kem.pyz"))
        sanitizer = json.loads(
            (output_root / "sanitizer-gcc.json").read_text(encoding="utf-8")
        )
        self.assertEqual(sanitizer["kind"], "diagnostic-not-a-release")
        self.assertEqual(sanitizer["status"], "completed")
        self.assertTrue(sanitizer["passed"])
        self.assertFalse(sanitizer["release_published"])
        self.assertFalse(sanitizer["release_eligible"])
        self.assertFalse(sanitizer["timing_eligible"])
        self.assertEqual(sanitizer["suppressions"], [])
        self.assertEqual(
            sanitizer["source_binary_relationship"],
            diagnostics.SOURCE_BINARY_RELATIONSHIP,
        )
        for phase in ("asan_control", "ubsan_control", "lsan_control"):
            self.assertEqual(sanitizer[phase]["actual_returncode"], 23)
            self.assertTrue(all(sanitizer[phase]["log_markers"].values()))
            self.assertFalse(sanitizer[phase]["timed_out"])
        self.assertEqual(sanitizer["self_test"]["final_returncode"], 0)
        self.assertEqual(sanitizer["limitations"], diagnostics.SANITIZER_LIMITATIONS)
        self.assertIn("pmu-probe.json", result["pmu_probe"]["report"]["path"])

    def test_free_threaded_cli_preserves_abi_scope_through_sanitized_build(self):
        baseline_root, output_root, runner = self.fixture(
            free_threaded=True, pmu_blocked=True
        )
        with (
            mock.patch.object(diagnostics, "CommandRunner", return_value=runner),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(output_root),
                "--free-threaded",
            ])
        self.assertEqual(returncode, 0)
        summary = json.loads((output_root / "summary.json").read_text(encoding="utf-8"))
        self.assertTrue(summary["scope"]["free_threaded"])
        self.assertEqual(summary["status"], "completed")
        self.assertFalse(summary["release_eligible"])
        self.assertFalse(summary["release_published"])
        for compiler in diagnostics.COMPILERS:
            target = summary["inputs"]["compilers"][compiler]["target"]
            self.assertIs(target["gil_disabled"], True)
            self.assertTrue(target["cache_tag"].endswith("t"))
        sanitized = summary["sanitizer"]["build"]["artifacts"]["target"]
        self.assertIs(sanitized["gil_disabled"], True)
        self.assertTrue(sanitized["cache_tag"].endswith("t"))

    def test_gil_abi_mixups_are_rejected(self):
        for case in (
            "default-rejects-free",
            "free-rejects-default",
            "toolchain-mismatch",
            "configure-mismatch",
        ):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                root = Path(directory) / "baseline"
                free = case in {"default-rejects-free", "toolchain-mismatch", "configure-mismatch"}
                make_baseline(root, free_threaded=free)
                expected = case != "default-rejects-free"
                path = root / "summary.json"
                summary = json.loads(path.read_text(encoding="utf-8"))
                if case == "toolchain-mismatch":
                    summary["toolchain_image"]["python"]["gil_disabled"] = False
                    write_json(path, summary)
                elif case == "configure-mismatch":
                    summary["source_fallback"]["configure_flags"] = ""
                    write_json(path, summary)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics.validate_baseline(
                        root, expected_gil_disabled=expected
                    )

    def test_fake_pmu_block_completes_functional_diagnostics_without_release_eligibility(self):
        baseline_root, output_root, runner = self.fixture(pmu_blocked=True)
        with (
            mock.patch.object(diagnostics, "CommandRunner", return_value=runner),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(output_root),
            ])
        self.assertEqual(returncode, 0)
        summary = json.loads((output_root / "summary.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["status"], "completed")
        self.assertNotIn("passed", summary)
        self.assertFalse(summary["release_published"])
        self.assertFalse(summary["release_eligible"])
        self.assertIn("environment-blocked", summary["release_blocker"])
        self.assertIn("perf_event_open", summary["release_blocker"])
        self.assertEqual(summary["pmu_probe"]["status"], "environment-blocked")
        self.assertFalse(summary["pmu_probe"]["document"]["passed"])
        self.assertEqual(summary["sanitizer"]["status"], "completed")
        self.assertIn("pmu-probe.json", summary["output_files"])
        self.assertNotIn("summary.json", summary["output_files"])

    def test_each_positive_control_requires_exit_23_and_all_markers_without_downgrade(self):
        phases = {
            "asan": "asan_control",
            "ubsan": "ubsan_control",
            "lsan": "lsan_control",
        }
        for detect_leaks in (True, False):
            for control, phase in phases.items():
                if not detect_leaks and control == "lsan":
                    continue
                for case in ("exit-zero", "missing-markers"):
                    with self.subTest(
                        detect_leaks=detect_leaks, control=control, case=case
                    ):
                        baseline_root, output_root, runner = self.fixture(
                            control_returncodes={
                                control: 0 if case == "exit-zero" else 23
                            },
                            control_markers={control: case != "missing-markers"},
                        )
                        with self.assertRaises(diagnostics.DiagnosticsError):
                            diagnostics._run_sanitizer(
                                runner,
                                IMAGE_ID,
                                baseline_root,
                                detect_leaks=detect_leaks,
                            )
                        report = json.loads(
                            (output_root / "sanitizer-gcc.json").read_text(encoding="utf-8")
                        )
                        self.assertEqual(report["status"], "failed")
                        self.assertFalse(report["passed"])
                        self.assertFalse(report[phase]["passed"])
                        self.assertEqual(report[phase]["status"], "failed")
                        self.assertFalse(report["release_eligible"])
                        self.assertEqual(report["leak_detection"]["enabled"], detect_leaks)
                        if case == "exit-zero":
                            self.assertEqual(report[phase]["actual_returncode"], 0)
                            self.assertEqual(
                                report[phase]["command"]["expected_returncodes"],
                                [23],
                            )
                        else:
                            self.assertFalse(all(report[phase]["log_markers"].values()))
                        names = [name for name, _, _ in runner.calls]
                        self.assertNotIn("sanitizer-gcc-build", names)
                        self.assertTrue(
                            (
                                output_root
                                / "logs"
                                / f"sanitizer-gcc-{control}-positive-control.log"
                            ).is_file()
                        )

    def test_positive_control_cannot_pass_with_a_forged_timeout_terminal_state(self):
        baseline_root, output_root, runner = self.fixture()
        run = runner.run

        def timed_out(name, *args, **kwargs):
            output = run(name, *args, **kwargs)
            if name == "sanitizer-gcc-asan-positive-control":
                runner.records[-1]["timed_out"] = True
            return output

        with mock.patch.object(runner, "run", side_effect=timed_out):
            with self.assertRaisesRegex(diagnostics.DiagnosticsError, "without timeout"):
                diagnostics._run_sanitizer(runner, IMAGE_ID, baseline_root)
        report = json.loads((output_root / "sanitizer-gcc.json").read_text(encoding="utf-8"))
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["asan_control"]["status"], "failed")
        self.assertTrue(report["asan_control"]["timed_out"])
        self.assertNotIn("sanitizer-gcc-build", [name for name, _, _ in runner.calls])

    def test_sanitizer_compile_and_link_flags_are_mandatory(self):
        baseline_root, output_root, runner = self.fixture(sanitized_flags=False)
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "compile/link argv"):
            diagnostics._run_sanitizer(runner, IMAGE_ID, baseline_root)
        report = json.loads((output_root / "sanitizer-gcc.json").read_text(encoding="utf-8"))
        self.assertEqual(report["status"], "failed")
        self.assertFalse(report["build"]["passed"])
        self.assertNotIn("sanitizer-gcc-archive-self-test", [name for name, _, _ in runner.calls])

    def test_clang_sanitizer_uses_matching_runtime_argv_target_and_evidence(self):
        arguments = diagnostics.parse_arguments([
            "--baseline-root", "baseline",
            "--output-root", "output",
            "--sanitizer-compiler", "clang",
        ])
        self.assertEqual(arguments.sanitizer_compiler, "clang")
        baseline_root, output_root, runner = self.fixture(libasan_path=CLANG_ASAN_PATH)
        report = diagnostics._run_sanitizer(
            runner, IMAGE_ID, baseline_root, compiler="clang"
        )
        self.assertTrue(report["passed"])
        self.assertEqual(report["compiler"], "clang")
        self.assertEqual(report["environment"]["CC"], "clang")
        self.assertEqual(report["environment"]["LD_PRELOAD"], CLANG_ASAN_PATH)
        self.assertEqual(report["ubsan_control"]["environment"]["CC"], "clang")
        self.assertEqual(report["asan_runtime"]["target_triple"], "x86_64-linux-gnu")
        self.assertEqual(
            report["asan_runtime"]["file"]["runtime_kind"],
            "clang-compiler-rt-asan",
        )
        for module in diagnostics.MODULES:
            toolchain = report["evidence_context"]["toolchain"][module]
            self.assertEqual(toolchain["family"], "clang")
            self.assertEqual(toolchain["argv"][0], "clang")
        self.assertEqual(
            report["baseline_evidence_context"],
            runner.baseline["compilers"]["clang"]["evidence_context"],
        )
        self.assertEqual(
            report["evidence_context"]["artifact_relationship"],
            "same-source/different-binary",
        )
        self.assertFalse(report["evidence_context"]["release_acceptance"])
        self.assertFalse(report["evidence_context"]["release_binary_substitute"])
        path = output_root / "sanitizer-clang.json"
        diagnostics._validate_sanitizer_report(
            path,
            output_root,
            commands=runner.records,
            **sanitizer_validation(runner, "clang"),
        )
        with self.assertRaisesRegex(RuntimeError, "cannot be bound"):
            evidence.bind_report(path, report["baseline_evidence_context"])

    def test_clang_target_mismatch_and_lsan_failure_are_fatal(self):
        for case in ("target", "lsan"):
            with self.subTest(case=case):
                baseline_root, output_root, runner = self.fixture(
                    libasan_path=CLANG_ASAN_PATH,
                    target_triple="aarch64-linux-gnu" if case == "target" else None,
                    control_returncodes={"lsan": 0} if case == "lsan" else None,
                )
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics._run_sanitizer(
                        runner, IMAGE_ID, baseline_root, compiler="clang"
                    )
                report = json.loads(
                    (output_root / "sanitizer-clang.json").read_text(encoding="utf-8")
                )
                self.assertEqual(report["status"], "failed")
                self.assertFalse(report["passed"])
                self.assertEqual(report["build"]["status"], "pending")
                if case == "target":
                    self.assertEqual(
                        [name for name, _, _ in runner.calls],
                        ["sanitizer-clang-target"],
                    )
                else:
                    self.assertEqual(report["asan_control"]["status"], "completed")
                    self.assertEqual(report["ubsan_control"]["status"], "completed")
                    self.assertEqual(report["lsan_control"]["status"], "failed")
                    self.assertEqual(report["schema"], diagnostics.SANITIZER_SCHEMA)

    def test_clang_cannot_use_gcc_runtime_or_target(self):
        baseline_root, output_root, runner = self.fixture(libasan_path=LIBASAN_PATH)
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "matching absolute runtime"):
            diagnostics._run_sanitizer(
                runner, IMAGE_ID, baseline_root, compiler="clang"
            )
        self.assertNotIn(
            "sanitizer-clang-build", [name for name, _, _ in runner.calls]
        )

    def test_image_id_mismatch_stops_before_any_docker_run(self):
        baseline_root, _, runner = self.fixture(image_id=OTHER_IMAGE_ID)
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "image ID"):
            diagnostics.run_diagnostics(runner, baseline_root)
        self.assertEqual([name for name, _, _ in runner.calls], ["toolchain-image-inspect"])

    def test_native_audit_artifact_hash_mismatch_is_rejected(self):
        baseline_root, _, runner = self.fixture(audit_hash_mismatch=True)
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "binding failed"):
            diagnostics.run_diagnostics(runner, baseline_root)
        self.assertEqual(
            [name for name, _, _ in runner.calls],
            ["toolchain-image-inspect", "native-audit-gcc"],
        )

    def test_64_kib_failure_is_fatal_and_52_kib_failure_is_preserved(self):
        baseline_root, output_root, runner = self.fixture(small_stack_64_pass=False)
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "64 KiB"):
            diagnostics.run_diagnostics(runner, baseline_root)
        report = json.loads(
            (output_root / "gcc" / "small-stack.json").read_text(encoding="utf-8")
        )
        secondary = next(
            item for item in report["evaluations"]
            if item["requested_stack_bytes"] == diagnostics.STACK_52_KIB
        )
        self.assertFalse(secondary["passed"])
        self.assertEqual(secondary["status"], "not-covered")
        self.assertIn("unsupported", secondary)
        self.assertNotIn("pmu-probe", [name for name, _, _ in runner.calls])

    def test_passing_stack_sizes_require_os_configuration_not_only_passed_flag(self):
        for size in (diagnostics.STACK_52_KIB, diagnostics.STACK_64_KIB):
            with self.subTest(size=size):
                _, output_root, runner = self.fixture(small_stack_52_pass=True)
                runner._small_stack("gcc")
                path = output_root / "gcc" / "small-stack.json"
                report = json.loads(path.read_text(encoding="utf-8"))
                evaluation = next(
                    item for item in report["evaluations"]
                    if item["requested_stack_bytes"] == size
                )
                evaluation["thread_stack"]["high_exclusive"] += 4096
                write_json(path, report)
                with self.assertRaisesRegex(diagnostics.DiagnosticsError, "OS stack configuration"):
                    diagnostics._validate_small_stack(path, runner.baseline, "gcc")

    def test_blocked_pmu_requires_a_closed_unscaled_core_cycle_counter(self):
        _, output_root, runner = self.fixture(pmu_blocked=True)
        runner._pmu()
        document = json.loads((output_root / "pmu-probe.json").read_text(encoding="utf-8"))
        document["counter_closed"] = False
        with self.assertRaisesRegex(diagnostics.DiagnosticsError, "diagnostic/release scope"):
            diagnostics._validate_pmu_report(document)

    def test_main_failure_is_atomic_and_preserves_successful_command_logs(self):
        baseline_root, output_root, runner = self.fixture(positive_markers=False)
        with (
            mock.patch.object(diagnostics, "CommandRunner", return_value=runner),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(output_root),
            ])
        self.assertEqual(returncode, 1)
        summary = json.loads((output_root / "summary.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["status"], "failed")
        self.assertFalse(summary["release_published"])
        self.assertFalse(summary["release_eligible"])
        self.assertIn("positive control", summary["error"]["message"])
        self.assertTrue(summary["commands"])
        self.assertIn("logs/native-audit-gcc.log", summary["output_files"])
        self.assertTrue((output_root / "logs" / "native-audit-gcc.log").is_file())
        self.assertEqual(list(output_root.glob(".summary.json.*.tmp")), [])

    def test_nonempty_equal_or_nested_output_is_rejected_without_overwriting_evidence(self):
        baseline_root, output_root, _ = self.fixture()
        sentinel = output_root / "keep.txt"
        sentinel.write_text("old evidence", encoding="utf-8")
        with (
            mock.patch.object(diagnostics, "CommandRunner") as runner_class,
            contextlib.redirect_stderr(io.StringIO()),
        ):
            returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(output_root),
            ])
        self.assertEqual(returncode, 1)
        self.assertEqual(sentinel.read_text(encoding="utf-8"), "old evidence")
        self.assertFalse((output_root / "summary.json").exists())
        runner_class.assert_not_called()
        nested = baseline_root / "new-diagnostics"
        with contextlib.redirect_stderr(io.StringIO()):
            nested_returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(nested),
            ])
        self.assertEqual(nested_returncode, 1)
        self.assertFalse(nested.exists())
        with contextlib.redirect_stderr(io.StringIO()):
            equal_returncode = diagnostics.main([
                "--baseline-root",
                str(baseline_root),
                "--output-root",
                str(baseline_root),
            ])
        self.assertEqual(equal_returncode, 1)


class Arm64SanitizerValidationTests(unittest.TestCase):
    def fixture(self, **options):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        baseline_root = root / "baseline"
        output_root = root / "output"
        make_baseline(baseline_root, machine=options.get("expected_machine"))
        output_root.mkdir()
        return baseline_root, output_root, FakeRunner(output_root, baseline_root, **options)

    def test_arm64_platform_and_report_readback_are_explicit(self):
        baseline_root, output_root, runner = self.fixture(expected_machine="aarch64")
        report = diagnostics._run_sanitizer(
            runner,
            IMAGE_ID,
            baseline_root,
            expected_machine="aarch64",
            platform="linux/arm64",
        )
        self.assertTrue(report["passed"])
        self.assertEqual(report["build"]["artifacts"]["target"]["machine"], "aarch64")
        for _, command, _ in runner.calls:
            self.assertIn("--platform=linux/arm64", command)
        diagnostics._validate_sanitizer_report(
            output_root / "sanitizer-gcc.json",
            output_root,
            expected_machine="aarch64",
            commands=runner.records,
            platform="linux/arm64",
            **sanitizer_validation(runner),
        )

    def test_no_lsan_scope_requires_both_controls_and_explicit_no_leak_coverage(self):
        baseline_root, output_root, runner = self.fixture(expected_machine="aarch64")
        report = diagnostics._run_sanitizer(
            runner,
            IMAGE_ID,
            baseline_root,
            expected_machine="aarch64",
            platform="linux/arm64",
            detect_leaks=False,
        )
        self.assertTrue(report["passed"])
        self.assertEqual(report["schema"], diagnostics.NO_LSAN_SANITIZER_SCHEMA)
        self.assertFalse(report["leak_detection"]["enabled"])
        self.assertEqual(report["limitations"], diagnostics.NO_LSAN_LIMITATIONS)
        for phase in ("asan_control", "ubsan_control"):
            self.assertEqual(report[phase]["actual_returncode"], 23)
            self.assertTrue(all(report[phase]["log_markers"].values()))
        self.assertEqual(report["lsan_control"]["status"], "not-covered-explicit-no-lsan")
        self.assertNotIn("command", report["lsan_control"])
        self.assertNotIn(
            "sanitizer-gcc-lsan-positive-control",
            [name for name, _, _ in runner.calls],
        )
        self.assertEqual(report["build"]["process_policy"]["archive_self_test"], "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)")
        self.assertNotIn("LD_PRELOAD", report["build"]["environment"])
        self.assertEqual(report["build"]["environment"]["VCB_TEST_LD_PRELOAD"], report["environment"]["LD_PRELOAD"])
        for record in runner.records:
            if record["name"] == "sanitizer-gcc-ubsan-positive-control":
                self.assertFalse(any(value.startswith("LD_PRELOAD=") for value in record["argv"]))
        diagnostics._validate_sanitizer_report(
            output_root / "sanitizer-gcc.json",
            output_root,
            expected_machine="aarch64",
            commands=runner.records,
            platform="linux/arm64",
            detect_leaks=False,
            **sanitizer_validation(runner),
        )

    def test_readback_rejects_control_environment_metadata_and_hash_tampering(self):
        baseline_root, output_root, runner = self.fixture()
        diagnostics._run_sanitizer(runner, IMAGE_ID, baseline_root)
        diagnostics._validate_sanitizer_report(
            output_root / "sanitizer-gcc.json",
            output_root,
            commands=runner.records,
            **sanitizer_validation(runner),
        )
        for case in (
            "asan-control",
            "ubsan-control",
            "lsan-control",
            "control-timeout",
            "container-cleanup",
            "source-binary-relationship",
            "build-environment",
            "self-test-environment",
            "libasan",
            "control-log",
            "self-test-hash",
        ):
            with self.subTest(case=case):
                baseline_root, output_root, runner = self.fixture()
                diagnostics._run_sanitizer(runner, IMAGE_ID, baseline_root)
                path = output_root / "sanitizer-gcc.json"
                report = json.loads(path.read_text(encoding="utf-8"))
                if case in {"asan-control", "ubsan-control", "lsan-control"}:
                    report[case.replace("-", "_")]["actual_returncode"] = 0
                elif case == "control-timeout":
                    report["asan_control"]["timed_out"] = True
                elif case == "container-cleanup":
                    report["build"]["command"]["container"]["cleanup_verified"] = False
                elif case == "source-binary-relationship":
                    report["source_binary_relationship"]["release_binary_reused"] = True
                elif case == "build-environment":
                    report["build"]["environment"]["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
                elif case == "self-test-environment":
                    report["self_test"]["command"]["argv"] = [
                        value.replace("detect_leaks=1", "detect_leaks=0")
                        for value in report["self_test"]["command"]["argv"]
                    ]
                elif case == "libasan":
                    report["asan_runtime"]["file"]["sha256"] = "0" * 64
                elif case == "control-log":
                    (output_root / "logs" / "sanitizer-gcc-lsan-positive-control.log").write_text("", encoding="utf-8")
                else:
                    report["self_test"]["archive_sha256"] = "0" * 64
                write_json(path, report)
                with self.assertRaises(diagnostics.DiagnosticsError):
                    diagnostics._validate_sanitizer_report(
                        path,
                        output_root,
                        commands=runner.records,
                        **sanitizer_validation(runner),
                    )


if __name__ == "__main__":
    unittest.main()
