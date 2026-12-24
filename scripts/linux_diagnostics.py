from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
from typing import Any, Sequence

try:
    from . import evidence
    from .linux_baseline import (
        COMPILERS,
        DEFAULT_COMMAND_TIMEOUT,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        bind_output_user,
        validate_command_timeout,
        docker_run_arguments,
        image_id,
        image_summary,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )
except ImportError:
    import evidence
    from linux_baseline import (
        COMPILERS,
        DEFAULT_COMMAND_TIMEOUT,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        bind_output_user,
        validate_command_timeout,
        docker_run_arguments,
        image_id,
        image_summary,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )

MODULES = ("_bch_native", "_pke_native")
STACK_52_KIB = 52 * 1024
STACK_64_KIB = 64 * 1024
AARCH64_PLATFORM_STACK_SIZES = (128 * 1024, 192 * 1024)
AARCH64_SMALL_STACK_SCHEMA = "vcb-native-small-stack-aarch64-v1"
AARCH64_SMALL_STACK_SCOPE = "aarch64-glibc-128-192-kib-not-original-52-64"
REQUIRED_STACK_OPERATIONS = {
    "bch_encode_decode_syndromes",
    "keygen",
    "encapsulate",
    "decrypt",
    "derive_key",
    "valid_decapsulate",
    "tampered_decapsulate",
    "implicit_reject_reference",
    "finish_reject",
}
BASE_ENVIRONMENT = {"PYTHONDONTWRITEBYTECODE": "1", "HOME": "/tmp"}
SANITIZER_FLAG = "-fsanitize=address,undefined"
SANITIZER_ENVIRONMENT = {
    "CFLAGS": f"{SANITIZER_FLAG} -fno-sanitize-recover=all",
    "LDFLAGS": SANITIZER_FLAG,
    "ASAN_OPTIONS": "detect_leaks=1:halt_on_error=1",
    "UBSAN_OPTIONS": "halt_on_error=1:print_stacktrace=1",
}
POSITIVE_CONTROL_BYTES = 123456
POSITIVE_CONTROL_CODE = (
    f"import ctypes; ctypes.CDLL(None).malloc({POSITIVE_CONTROL_BYTES})"
)
LEAK_MARKERS = ("LeakSanitizer: detected memory leaks", "byte(s) leaked")
SANITIZER_SCHEMA = "vcb-kem-sanitizer-diagnostics-v3"
NO_LSAN_SANITIZER_SCHEMA = "vcb-kem-sanitizer-diagnostics-no-lsan-v3"
V2_SANITIZER_SCHEMA = "vcb-kem-sanitizer-diagnostics-v2"
LEGACY_SANITIZER_SCHEMA = "vcb-kem-sanitizer-diagnostics-v1"
SANITIZER_RUNTIMES = {
    "gcc": {"library": "libasan.so", "kind": "gcc-libasan"},
    "clang": {"library": "libclang_rt.asan.so", "kind": "clang-compiler-rt-asan"},
}
SOURCE_BINARY_RELATIONSHIP = {
    "source": "same-worktree-source-as-the-release-baseline",
    "binaries": "independently-built-sanitized-binaries-not-release-binaries",
    "release_binary_reused": False,
    "release_binary_certified": False,
}
SANITIZER_LIMITATIONS = [
    "Independent ASan, UBSan and LSan positive controls validate diagnostic activation, not complete memory safety or constant-time behavior.",
    "LSan does not prove the absence of CPython reference-count leaks or other Python-level lifetime bugs; sanitizers do not prove secret erasure.",
    "Sanitized and release builds use the same source snapshot but different archives and native binaries; this sanitized build is not a release artifact or timing evidence.",
    "Only the explicitly selected GCC or Clang toolchain is covered; no result is inferred for the other compiler or runtime.",
]
NO_LSAN_LIMITATIONS = [
    "LSan is not run and no leak-detection coverage is claimed in this explicit no-LSan scope; no automatic downgrade is permitted.",
    "ASan/UBSan positive controls do not prove complete memory safety, secret erasure, constant-time behavior, or absence of CPython leaks.",
    "Sanitized and release builds use the same source snapshot but different archives and native binaries; this sanitized build is not a release artifact or timing evidence.",
    "Only the explicitly selected GCC or Clang toolchain is covered; no result is inferred for the other compiler or runtime.",
]
ADDRESS_CONTROL_BYTES = 8
ADDRESS_OVERFLOW_BYTES = 16
ADDRESS_CONTROL_CODE = "import ctypes; libc = ctypes.CDLL(None); libc.malloc.argtypes = [ctypes.c_size_t]; libc.malloc.restype = ctypes.c_void_p; libc.memset.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_size_t]; libc.memset.restype = ctypes.c_void_p; pointer = libc.malloc(8); assert pointer; libc.memset(pointer, 65, 16)"
ADDRESS_CONTROL_MARKERS = ("AddressSanitizer: heap-buffer-overflow", "WRITE of size 16")
UBSAN_CONTROL_MARKERS = ("runtime error: signed integer overflow", "cannot be represented in type 'int'", " in main ")
UBSAN_CONTROL_CODE = """\
import os
import resource
import subprocess
import sys

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
source = "int main(void) { volatile int value = 2147483647; return value + 1; }"
environment = os.environ.copy()
environment.pop("LD_PRELOAD", None)
environment["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1:exitcode=23"
compiled = subprocess.run(
    [environment["CC"], "-O0", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-x", "c", "-", "-o", "/tmp/vcb-ubsan-control"],
    input=source,
    text=True,
    capture_output=True,
    env=environment,
)
sys.stdout.write(compiled.stdout)
sys.stderr.write(compiled.stderr)
if compiled.returncode:
    raise SystemExit(compiled.returncode)
try:
    result = subprocess.run(
        ["/tmp/vcb-ubsan-control"],
        env=environment,
        capture_output=True,
        text=True,
        timeout=30,
    )
except subprocess.TimeoutExpired as error:
    sys.stdout.write(str(error.stdout))
    sys.stderr.write(str(error.stderr))
    raise SystemExit(124)
sys.stdout.write(result.stdout)
sys.stderr.write(result.stderr)
raise SystemExit(result.returncode)
"""
SHA256_PATTERN = re.compile(r"[0-9a-f]{64}")
PMU_PROBE_CODE = """\
import sys
from pathlib import Path
sys.path.insert(0, "/work")
from analysis.cpu_cycles import diagnose_cycles
from scripts.linux_baseline import atomic_write_json
atomic_write_json(Path("/out/pmu-probe.json"), diagnose_cycles())
"""
LIBASAN_METADATA_CODE = """\
import hashlib
import sys
from pathlib import Path
sys.path.insert(0, "/work")
from scripts.linux_baseline import atomic_write_json
path = Path(sys.argv[1])
if not path.is_file():
    raise RuntimeError(f"ASan runtime is not a file: {path}")
content = path.read_bytes()
if path.stat().st_size != len(content):
    raise RuntimeError("ASan runtime changed while it was being hashed")
atomic_write_json(Path(sys.argv[2]), {
    "schema": "vcb-kem-asan-runtime-file-v1",
    "compiler": sys.argv[3],
    "runtime_kind": sys.argv[4],
    "runtime_library": sys.argv[5],
    "path": str(path),
    "resolved_path": str(path.resolve()),
    "sha256": hashlib.sha256(content).hexdigest(),
    "size_bytes": len(content),
})
"""


class DiagnosticsError(BaselineError):
    pass


def _read_json_object(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exception:
        raise DiagnosticsError(f"cannot read JSON object {path}: {exception}") from exception
    if not isinstance(value, dict):
        raise DiagnosticsError(f"JSON evidence must be an object: {path}")
    return value


def _sha256_and_size(path: Path) -> tuple[str, int]:
    if not path.is_file():
        raise DiagnosticsError(f"evidence file is missing: {path}")
    digest = hashlib.sha256()
    size = 0
    try:
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
                size += len(chunk)
    except OSError as exception:
        raise DiagnosticsError(f"cannot hash evidence file {path}: {exception}") from exception
    return digest.hexdigest(), size


def _file_record(path: Path, root: Path) -> dict[str, Any]:
    resolved = path.resolve()
    root = root.resolve()
    if not resolved.is_relative_to(root):
        raise DiagnosticsError(f"evidence path escapes {root}: {path}")
    sha256, size = _sha256_and_size(resolved)
    return {
        "path": resolved.relative_to(root).as_posix(),
        "sha256": sha256,
        "size_bytes": size,
    }


def _safe_relative(root: Path, value: Any, description: str) -> Path:
    root = root.resolve()
    if not isinstance(value, str) or not value or "\\" in value or "\0" in value:
        raise DiagnosticsError(f"unsafe {description} path: {value!r}")
    relative = PurePosixPath(value)
    if relative.is_absolute() or ".." in relative.parts or not relative.parts:
        raise DiagnosticsError(f"unsafe {description} path: {value!r}")
    result = root.joinpath(*relative.parts).resolve()
    if not result.is_relative_to(root):
        raise DiagnosticsError(f"{description} path escapes its root: {value!r}")
    return result


def _valid_sha256(value: Any) -> bool:
    return isinstance(value, str) and SHA256_PATTERN.fullmatch(value) is not None


def _container_path(mount: str, host_root: Path, path: Path) -> str:
    try:
        relative = path.resolve().relative_to(host_root.resolve())
    except ValueError as exception:
        raise DiagnosticsError(f"cannot map {path} into {mount}") from exception
    return mount if not relative.parts else f"{mount}/{relative.as_posix()}"


def _worktree_input_records() -> dict[str, dict[str, Any]]:
    paths: set[Path] = set()
    for directory in (ROOT / "src", ROOT / "tests"):
        if not directory.is_dir():
            raise DiagnosticsError(f"required worktree input is missing: {directory}")
        paths.update(path for path in directory.rglob("*") if path.is_file())
    for directory in (ROOT / "analysis", ROOT / "scripts"):
        paths.update(directory.glob("*.py"))
    records = {}
    for path in sorted(paths):
        if "__pycache__" in path.parts or path.suffix == ".pyc":
            continue
        if path.is_symlink():
            raise DiagnosticsError(f"worktree input symlinks are unsupported: {path}")
        record = _file_record(path, ROOT)
        records[record["path"]] = {
            "sha256": record["sha256"],
            "size_bytes": record["size_bytes"],
        }
    return records


def _validate_target(
    target: Any,
    description: str,
    expected_gil_disabled: bool = False,
    expected_machine: str = "x86_64",
) -> dict[str, Any]:
    if expected_machine not in {"x86_64", "aarch64"}:
        raise DiagnosticsError(f"unsupported Linux diagnostic architecture: {expected_machine}")
    if not isinstance(target, dict):
        raise DiagnosticsError(f"{description} target is not an object")
    version = target.get("python_version")
    if (
        target.get("implementation") != "cpython"
        or not isinstance(version, list)
        or version[:2] != [3, 14]
        or target.get("platform") != f"linux-{expected_machine}"
        or str(target.get("machine", "")).lower() != expected_machine
        or target.get("pointer_bits") != 64
        or target.get("gil_disabled") is not expected_gil_disabled
    ):
        raise DiagnosticsError(
            f"{description} is outside the requested CPython 3.14 Linux {expected_machine}/GIL scope"
        )
    return target


def _validate_functional_checks(
    checks: Any, artifacts: dict[str, str], description: str
) -> dict[str, Any]:
    if not isinstance(checks, dict):
        raise DiagnosticsError(f"{description} checks are not an object")
    for name in ("tests", "self_test", "cold_load"):
        if not isinstance(checks.get(name), dict) or checks[name].get("passed") is not True:
            raise DiagnosticsError(f"{description} did not pass required check {name}")
    tests = checks["tests"]
    test_count = tests.get("tests")
    if isinstance(test_count, bool) or not isinstance(test_count, int) or test_count <= 0:
        raise DiagnosticsError(f"{description} did not discover any unit tests")
    argv = tests.get("argv")
    if (
        not isinstance(argv, list)
        or len(argv) != 7
        or argv[1:5] != ["-m", "unittest", "discover", "-s"]
        or argv[6] != "-v"
    ):
        raise DiagnosticsError(f"{description} tests were not a full unittest discover run")
    self_test_argv = checks["self_test"].get("argv")
    if (
        not isinstance(self_test_argv, list)
        or len(self_test_argv) != 3
        or self_test_argv[2] != "self-test"
        or not isinstance(self_test_argv[1], str)
        or PurePosixPath(self_test_argv[1]).name != "vcb-kem.pyz"
    ):
        raise DiagnosticsError(f"{description} archive self-test binding is invalid")
    loaded = checks["cold_load"].get("loaded_binaries")
    if not isinstance(loaded, dict) or set(loaded) != {"bch", "pke"}:
        raise DiagnosticsError(f"{description} cold-load did not cover both native modules")
    for alias, module in (("bch", "_bch_native"), ("pke", "_pke_native")):
        binary = loaded[alias]
        if not isinstance(binary, dict) or binary.get("sha256") != artifacts[module]:
            raise DiagnosticsError(f"{description} cold-load loaded an unbound {module}")
    return checks


def validate_build_only_compiler(
    root: Path,
    compiler: str,
    expected_gil_disabled: bool = False,
    expected_machine: str = "x86_64",
) -> dict[str, Any]:
    if compiler not in COMPILERS:
        raise DiagnosticsError(f"unsupported compiler family: {compiler}")
    root = root.resolve()
    summary_path = root / "build-summary.json"
    summary = _read_json_object(summary_path)
    if (
        summary.get("schema") != "vcb-build-only-summary-v1"
        or summary.get("status") != "build-only-not-a-release"
        or summary.get("release_published") is not False
    ):
        raise DiagnosticsError(f"invalid {compiler} build-only summary: {summary_path}")
    target = _validate_target(
        summary.get("target"), compiler, expected_gil_disabled, expected_machine
    )
    manifest_path = _safe_relative(root, summary.get("manifest"), f"{compiler} manifest")
    manifest = _read_json_object(manifest_path)
    manifest_sha256, _ = _sha256_and_size(manifest_path)
    if summary.get("manifest_sha256") != manifest_sha256:
        raise DiagnosticsError(f"{compiler} manifest SHA256 does not match its build summary")
    if (
        manifest.get("schema") != "vcb-release-manifest-v1"
        or manifest.get("status") != "build-only-not-a-release"
        or manifest.get("target") != target
    ):
        raise DiagnosticsError(f"invalid or mismatched {compiler} release manifest")
    files = manifest.get("files")
    native_summaries = summary.get("native")
    native_documents = manifest.get("native_manifests")
    if (
        not isinstance(files, dict)
        or not isinstance(native_summaries, dict)
        or not isinstance(native_documents, dict)
        or set(native_summaries) != set(MODULES)
        or set(native_documents) != set(MODULES)
    ):
        raise DiagnosticsError(f"{compiler} manifest does not contain both native modules")

    def manifest_file(path: Path, description: str) -> tuple[str, dict[str, Any]]:
        relative = path.relative_to(manifest_path.parent).as_posix()
        expected = files.get(relative)
        if not _valid_sha256(expected):
            raise DiagnosticsError(f"{compiler} manifest does not bind {description}")
        actual, size = _sha256_and_size(path)
        if actual != expected:
            raise DiagnosticsError(f"{compiler} {description} SHA256 mismatch")
        return actual, {
            "path": path,
            "filename": path.name,
            "sha256": actual,
            "size_bytes": size,
            "manifest_entry": relative,
        }

    if manifest.get("application") != "vcb-kem.pyz":
        raise DiagnosticsError(f"{compiler} manifest application is not vcb-kem.pyz")
    archive_path = _safe_relative(
        manifest_path.parent, manifest["application"], f"{compiler} archive"
    )
    archive_hash, archive = manifest_file(archive_path, "archive")
    natives = {}
    artifacts = {}
    for module in MODULES:
        native_summary = native_summaries[module]
        document = native_documents[module]
        if not isinstance(native_summary, dict) or not isinstance(document, dict):
            raise DiagnosticsError(f"{compiler} native metadata is invalid for {module}")
        if (
            native_summary.get("family") != compiler
            or document.get("schema") != "vcb-native-build-v1"
            or document.get("module") != module
            or document.get("target") != target
        ):
            raise DiagnosticsError(f"{compiler} compiler/target mismatch for {module}")
        compiler_document = document.get("compiler")
        if not isinstance(compiler_document, dict) or compiler_document.get("family") != compiler:
            raise DiagnosticsError(f"{compiler} compiler family mismatch for {module}")
        binary = document.get("binary")
        if not isinstance(binary, dict) or not _valid_sha256(binary.get("sha256")):
            raise DiagnosticsError(f"{compiler} native binary metadata is invalid for {module}")
        filename = binary.get("filename")
        if not isinstance(filename, str) or PurePosixPath(filename).name != filename:
            raise DiagnosticsError(f"{compiler} native binary must be beside the manifest")
        binary_path = _safe_relative(manifest_path.parent, filename, module)
        actual, record = manifest_file(binary_path, module)
        if actual != binary["sha256"]:
            raise DiagnosticsError(f"{compiler} {module} binary and manifest hashes differ")
        record["compiler"] = compiler_document
        natives[module] = record
        artifacts[module] = actual
    checks = manifest.get("checks")
    if summary.get("checks") != checks:
        raise DiagnosticsError(f"{compiler} build summary and manifest checks differ")
    _validate_functional_checks(checks, artifacts, compiler)
    try:
        evidence_context = evidence.validate_context(manifest.get("evidence_context"))
        evidence.validate_context_files(manifest_path.parent, evidence_context)
    except (OSError, RuntimeError) as exception:
        raise DiagnosticsError(f"{compiler} baseline evidence context is invalid: {exception}") from exception
    if (
        evidence_context["abi"] != target
        or evidence_context["archive"]["sha256"] != archive_hash
        or {
            module: evidence_context["native"][module]["binary"]["sha256"]
            for module in MODULES
        } != artifacts
    ):
        raise DiagnosticsError(f"{compiler} baseline evidence context differs from its build manifest")
    return {
        "root": root,
        "evidence_context": evidence_context,
        "build_summary_path": summary_path,
        "build_summary": summary,
        "manifest_path": manifest_path,
        "manifest": manifest,
        "archive_path": archive_path,
        "archive": archive,
        "archive_sha256": archive_hash,
        "native": natives,
        "artifacts": artifacts,
        "target": target,
        "checks": checks,
    }


def validate_baseline(
    baseline_root: Path, expected_gil_disabled: bool = False
) -> dict[str, Any]:
    baseline_root = baseline_root.expanduser().resolve()
    if not baseline_root.is_dir() or not any(baseline_root.iterdir()):
        raise DiagnosticsError(f"baseline is empty or missing: {baseline_root}")
    summary_path = baseline_root / "summary.json"
    summary = _read_json_object(summary_path)
    scope = summary.get("scope")
    if (
        summary.get("schema_version") != 1
        or summary.get("kind") != "cpython-3.14-linux-native-build-baseline"
        or summary.get("status") != "passed"
        or not isinstance(scope, dict)
        or scope.get("build_only") is not True
    ):
        raise DiagnosticsError("baseline summary is not a passed build-only baseline")
    source_fallback = summary.get("source_fallback")
    if expected_gil_disabled and (
        summary.get("mode") != "cpython-source-free-threaded"
        or not isinstance(source_fallback, dict)
        or source_fallback.get("configure_flags") != "--disable-gil"
    ):
        raise DiagnosticsError(
            "free-threaded diagnostics require an explicit --disable-gil source baseline"
        )
    toolchain = summary.get("toolchain_image")
    if not isinstance(toolchain, dict):
        raise DiagnosticsError("baseline has no toolchain image binding")
    reference = toolchain.get("reference")
    identifier = toolchain.get("id")
    if not isinstance(reference, str) or not reference or not isinstance(identifier, str) or not identifier:
        raise DiagnosticsError("baseline toolchain reference and image ID are required")
    python = toolchain.get("python")
    libc = python.get("libc") if isinstance(python, dict) else None
    version = python.get("version_info") if isinstance(python, dict) else None
    if (
        not isinstance(python, dict)
        or python.get("implementation") != "CPython"
        or python.get("system") != "Linux"
        or str(python.get("machine", "")).lower() != "x86_64"
        or python.get("gil_disabled", False) is not expected_gil_disabled
        or not isinstance(libc, (list, tuple))
        or not libc
        or libc[0] != "glibc"
        or not isinstance(version, list)
        or version[:2] != [3, 14]
    ):
        raise DiagnosticsError("baseline is outside the requested Linux x86_64/glibc/GIL scope")
    compilers = {}
    for compiler in COMPILERS:
        record = validate_build_only_compiler(
            baseline_root / compiler, compiler, expected_gil_disabled
        )
        if record["target"].get("python_version") != version:
            raise DiagnosticsError(f"{compiler} target Python does not match the toolchain")
        compilers[compiler] = record
    if compilers["gcc"]["target"] != compilers["clang"]["target"]:
        raise DiagnosticsError("GCC and Clang baselines have different targets")
    return {
        "root": baseline_root,
        "summary_path": summary_path,
        "summary": summary,
        "toolchain_reference": reference,
        "toolchain_id": identifier,
        "compilers": compilers,
    }


def diagnostic_docker_arguments(
    image: str,
    baseline_root: Path,
    output_root: Path,
    command: Sequence[str],
    environment: dict[str, str] | None = None,
    platform: str | None = None,
) -> list[str]:
    arguments = docker_run_arguments(image, command, platform=platform)
    image_index = len(arguments) - len(command) - 1
    additions = [
        *bind_output_user(),
        "--workdir",
        "/work",
        "--mount",
        f"type=bind,source={ROOT},target=/work,readonly",
        "--mount",
        f"type=bind,source={baseline_root.resolve()},target=/baseline,readonly",
        "--mount",
        f"type=bind,source={output_root.resolve()},target=/out",
    ]
    for name, value in (environment or {}).items():
        additions.extend(["--env", f"{name}={value}"])
    return arguments[:image_index] + additions + arguments[image_index:]


def _command_record(runner: CommandRunner, name: str) -> dict[str, Any]:
    for record in reversed(runner.records):
        if record.get("name") == name:
            return dict(record)
    raise DiagnosticsError(f"command record is missing: {name}")


def _build_evidence(record: dict[str, Any], root: Path) -> dict[str, Any]:
    return {
        "build_summary": _file_record(record["build_summary_path"], root),
        "manifest": _file_record(record["manifest_path"], root),
        "archive": _file_record(record["archive_path"], root),
        "native": {
            module: _file_record(record["native"][module]["path"], root)
            for module in MODULES
        },
        "target": record["target"],
        "tests": record["checks"]["tests"]["tests"],
    }


def _validate_native_audit(
    path: Path, baseline: dict[str, Any], compiler: str
) -> dict[str, Any]:
    report = _read_json_object(path)
    tool_hash, _ = _sha256_and_size(ROOT / "analysis" / "native_audit.py")
    expected_tool = {"path": "analysis/native_audit.py", "sha256": tool_hash}
    artifacts = baseline["compilers"][compiler]["artifacts"]
    archive_hash = baseline["compilers"][compiler]["archive_sha256"]
    if report.get("schema") != "vcb-native-audit-v1" or report.get("passed") is not True:
        raise DiagnosticsError(f"{compiler} native audit did not pass")
    if report.get("tool") != expected_tool:
        raise DiagnosticsError(f"{compiler} native audit used a different tool source")
    provenance = report.get("provenance")
    if (
        not isinstance(provenance, dict)
        or provenance.get("passed") is not True
        or not isinstance(provenance.get("archive"), dict)
        or provenance["archive"].get("sha256") != archive_hash
        or report.get("artifacts") != artifacts
    ):
        raise DiagnosticsError(f"{compiler} native audit archive/artifact binding failed")
    return report


def _validate_loaded_binaries(
    evaluation: dict[str, Any], baseline: dict[str, Any], compiler: str, size: int
) -> None:
    loaded = evaluation.get("loaded_binaries")
    if not isinstance(loaded, list) or len(loaded) != 2:
        raise DiagnosticsError(f"{compiler} {size}-byte stack run did not load both native libraries")
    record = baseline["compilers"][compiler]
    expected = {}
    for module in MODULES:
        native = record["evidence_context"]["native"][module]
        digest = record["artifacts"][module]
        directory = f"{module}-{native['python_sha256'][:16]}-{digest}"
        expected[f"/tmp/.cache/vcb-kem/native-v1/{directory}/{native['binary']['path']}"] = digest
    for binary in loaded:
        if (
            not isinstance(binary, dict)
            or binary.get("source") != "verified-per-user-copy"
            or not isinstance(binary.get("path"), str)
            or binary["path"] not in expected
            or binary.get("sha256") != expected.pop(binary["path"])
        ):
            raise DiagnosticsError(f"{compiler} {size}-byte stack run loaded unbound native libraries")


def _validate_stack_configuration(
    evaluation: dict[str, Any], size: int, compiler: str
) -> None:
    stack = evaluation.get("thread_stack")
    callback = evaluation.get("callback")
    operations = evaluation.get("operations")
    if (
        evaluation.get("returncode") != 0
        or evaluation.get("runner_completed") is not True
        or evaluation.get("stack_verified") is not True
        or not isinstance(operations, list)
        or len(operations) != len(REQUIRED_STACK_OPERATIONS)
        or set(operations) != REQUIRED_STACK_OPERATIONS
        or not isinstance(callback, dict)
        or any(
            callback.get(name) is not True
            for name in ("entered", "scenario_returned", "result_queued")
        )
    ):
        raise DiagnosticsError(f"{compiler} {size}-byte stack scenario is incomplete")
    if not isinstance(stack, dict):
        raise DiagnosticsError(f"{compiler} {size}-byte stack configuration is missing")
    low = stack.get("low")
    high = stack.get("high_exclusive")
    guard = stack.get("guard_bytes")
    if (
        stack.get("reported_stack_bytes") != size
        or type(low) is not int
        or type(high) is not int
        or type(guard) is not int
        or low < 0
        or guard < 0
        or high - low != size
    ):
        raise DiagnosticsError(f"{compiler} {size}-byte OS stack configuration is invalid")


def _validate_small_stack(
    path: Path, baseline: dict[str, Any], compiler: str
) -> tuple[dict[str, Any], dict[str, Any]]:
    report = _read_json_object(path)
    tool = report.get("tool")
    tool_hash, _ = _sha256_and_size(ROOT / "analysis" / "small_stack.py")
    if (
        report.get("schema") != "vcb-native-small-stack-v1"
        or report.get("required_stack_bytes") != STACK_64_KIB
        or not isinstance(tool, dict)
        or tool.get("sha256") != tool_hash
        or tool.get("path") != "analysis/small_stack.py"
        or report.get("archive_sha256")
        != baseline["compilers"][compiler]["archive_sha256"]
        or report.get("consistent_shared_key_across_passing_sizes") is not True
        or report.get("consistent_fallback_across_passing_sizes") is not True
    ):
        raise DiagnosticsError(f"{compiler} small-stack tool/archive/consistency validation failed")
    evaluations = report.get("evaluations")
    if not isinstance(evaluations, list) or len(evaluations) != 2:
        raise DiagnosticsError(f"{compiler} small-stack must contain exactly 52/64 KiB evaluations")
    by_size = {}
    for evaluation in evaluations:
        if not isinstance(evaluation, dict):
            raise DiagnosticsError(f"{compiler} small-stack evaluation is invalid")
        size = evaluation.get("requested_stack_bytes")
        if size not in (STACK_52_KIB, STACK_64_KIB) or size in by_size:
            raise DiagnosticsError(f"{compiler} small-stack evaluations are duplicated or out of scope")
        by_size[size] = evaluation
    if set(by_size) != {STACK_52_KIB, STACK_64_KIB}:
        raise DiagnosticsError(f"{compiler} small-stack lacks a required size")
    required = by_size[STACK_64_KIB]
    if required.get("passed") is not True:
        raise DiagnosticsError(f"{compiler} 64 KiB small-stack diagnostic failed")
    if report.get("passed") is not True:
        raise DiagnosticsError(f"{compiler} small-stack report did not pass")
    for size, evaluation in by_size.items():
        if evaluation.get("passed") is True:
            _validate_stack_configuration(evaluation, size, compiler)
            _validate_loaded_binaries(evaluation, baseline, compiler, size)
    secondary = {
        "requested_stack_bytes": STACK_52_KIB,
        "required": False,
        "status": "passed" if by_size[STACK_52_KIB].get("passed") is True else "not-covered",
        "evaluation": by_size[STACK_52_KIB],
    }
    return report, secondary


def _arm64_stack_compiler(baseline: dict[str, Any], compiler: str) -> dict[str, Any]:
    record = baseline.get("compilers", {}).get(compiler)
    target = record.get("target") if isinstance(record, dict) else None
    version = target.get("python_version") if isinstance(target, dict) else None
    if (
        not isinstance(record, dict)
        or not isinstance(target, dict)
        or target.get("platform") != "linux-aarch64"
        or target.get("machine") != "aarch64"
        or target.get("pointer_bits") != 64
        or target.get("byteorder") != "little"
        or target.get("cache_tag") != "cpython-314"
        or target.get("gil_disabled") is not False
        or not isinstance(version, list)
        or len(version) != 3
        or any(type(item) is not int for item in version)
        or version[:2] != [3, 14]
    ):
        raise DiagnosticsError(f"{compiler} small-stack input is outside the AArch64 CPython scope")
    return record


def _validate_arm64_unsupported_small_stack(
    path: Path, baseline: dict[str, Any], compiler: str
) -> dict[str, Any]:
    _arm64_stack_compiler(baseline, compiler)
    report = _read_json_object(path)
    tool_hash, _ = _sha256_and_size(ROOT / "analysis" / "small_stack.py")
    if (
        report.get("schema") != "vcb-native-small-stack-v1"
        or report.get("acceptance_scope") != "original-52-64-kib-required-64"
        or report.get("required_stack_bytes") != STACK_64_KIB
        or report.get("passed") is not False
        or report.get("machine") != "aarch64"
        or report.get("tool")
        != {"path": "analysis/small_stack.py", "sha256": tool_hash}
        or report.get("archive_sha256")
        != baseline["compilers"][compiler]["archive_sha256"]
    ):
        raise DiagnosticsError(f"{compiler} original small-stack rejection evidence is unbound")
    evaluations = report.get("evaluations")
    if not isinstance(evaluations, list) or len(evaluations) != 2:
        raise DiagnosticsError(f"{compiler} original small-stack evaluations are incomplete")
    minimums = set()
    for evaluation, size in zip(evaluations, (STACK_52_KIB, STACK_64_KIB), strict=True):
        if not isinstance(evaluation, dict):
            raise DiagnosticsError(f"{compiler} original small-stack evaluation is invalid")
        configuration = evaluation.get("thread_configuration")
        callback = evaluation.get("callback")
        stack = evaluation.get("thread_stack")
        if (
            evaluation.get("requested_stack_bytes") != size
            or evaluation.get("configured_stack_bytes") != size
            or evaluation.get("ok") is not False
            or evaluation.get("passed") is not False
            or evaluation.get("returncode") != 1
            or evaluation.get("failure_class") != "unsupported-worker-configuration"
            or evaluation.get("runner_completed") is not False
            or evaluation.get("stack_verified") is not False
            or not isinstance(configuration, dict)
            or configuration.get("api") != "pthread_attr_setstacksize"
            or configuration.get("status") != "rejected-before-thread-create"
            or configuration.get("error_number") != 22
            or configuration.get("errno_name") != "EINVAL"
            or not isinstance(configuration.get("error"), str)
            or not configuration["error"]
            or configuration.get("requested_stack_bytes") != size
            or configuration.get("stack_size_applied") is not False
            or configuration.get("abi_scope") != "glibc-aarch64"
            or not isinstance(callback, dict)
            or any(
                callback.get(name) is not False
                for name in ("entered", "scenario_returned", "result_queued")
            )
            or not isinstance(stack, dict)
            or stack.get("status") != "unsupported-platform-size"
            or stack.get("abi_scope") != "glibc-aarch64"
        ):
            raise DiagnosticsError(f"{compiler} {size}-byte pthread rejection is not supported evidence")
        minimum = configuration.get("pthread_stack_min_bytes")
        if type(minimum) is not int or minimum <= size:
            raise DiagnosticsError(f"{compiler} {size}-byte pthread minimum is invalid")
        minimums.add(minimum)
    if len(minimums) != 1:
        raise DiagnosticsError(f"{compiler} original small-stack pthread minimum changed between runs")
    try:
        _validate_small_stack(path, baseline, compiler)
    except DiagnosticsError as error:
        if str(error) != f"{compiler} 64 KiB small-stack diagnostic failed":
            raise DiagnosticsError(f"{compiler} original small-stack failed validation for the wrong reason") from error
    else:
        raise DiagnosticsError(f"{compiler} original 52/64 KiB acceptance unexpectedly passed")
    return report


def _validate_arm64_small_stack(
    path: Path, baseline: dict[str, Any], compiler: str
) -> dict[str, Any]:
    record = _arm64_stack_compiler(baseline, compiler)
    report = _read_json_object(path)
    tool_hash, _ = _sha256_and_size(ROOT / "analysis" / "small_stack.py")
    if (
        report.get("schema") != AARCH64_SMALL_STACK_SCHEMA
        or report.get("acceptance_scope") != AARCH64_SMALL_STACK_SCOPE
        or report.get("original_52_64_kib_acceptance") != "not-claimed-by-this-platform-scope"
        or report.get("required_stack_bytes") != AARCH64_PLATFORM_STACK_SIZES[-1]
        or report.get("passed") is not True
        or report.get("machine") != "aarch64"
        or report.get("tool")
        != {"path": "analysis/small_stack.py", "sha256": tool_hash}
        or report.get("archive_sha256") != record["archive_sha256"]
        or report.get("consistent_shared_key_across_passing_sizes") is not True
        or report.get("consistent_fallback_across_passing_sizes") is not True
    ):
        raise DiagnosticsError(f"{compiler} AArch64 small-stack tool/scope/archive validation failed")
    version = ".".join(str(item) for item in record["target"]["python_version"])
    if not isinstance(report.get("python"), str) or not report["python"].startswith(version + " "):
        raise DiagnosticsError(f"{compiler} AArch64 small-stack Python differs from the baseline")
    evaluations = report.get("evaluations")
    if not isinstance(evaluations, list) or len(evaluations) != len(AARCH64_PLATFORM_STACK_SIZES):
        raise DiagnosticsError(f"{compiler} AArch64 small-stack must contain exactly two platform evaluations")
    by_size = {}
    for evaluation in evaluations:
        if not isinstance(evaluation, dict):
            raise DiagnosticsError(f"{compiler} AArch64 small-stack evaluation is invalid")
        size = evaluation.get("requested_stack_bytes")
        if size not in AARCH64_PLATFORM_STACK_SIZES or size in by_size:
            raise DiagnosticsError(f"{compiler} AArch64 small-stack evaluations are duplicated or out of scope")
        if evaluation.get("passed") is not True or evaluation.get("configured_stack_bytes") != size:
            raise DiagnosticsError(f"{compiler} {size}-byte AArch64 small-stack scenario failed")
        _validate_stack_configuration(evaluation, size, compiler)
        _validate_loaded_binaries(evaluation, baseline, compiler, size)
        stack = evaluation["thread_stack"]
        callback = evaluation["callback"]
        if (
            stack.get("abi_scope") != "glibc-aarch64"
            or stack.get("source") != "parent thread after pthread_create and before pthread_join"
            or stack.get("api") != "pthread_getattr_np/pthread_attr_getstack/pthread_attr_getguardsize"
            or callback.get("exception") is not None
            or evaluation.get("runner") != "pthread_create with explicit pthread_attr_setstacksize"
            or not _valid_sha256(evaluation.get("shared_key_sha256"))
            or not _valid_sha256(evaluation.get("fallback_sha256"))
        ):
            raise DiagnosticsError(f"{compiler} {size}-byte AArch64 stack evidence is incomplete")
        by_size[size] = evaluation
    if set(by_size) != set(AARCH64_PLATFORM_STACK_SIZES):
        raise DiagnosticsError(f"{compiler} AArch64 small-stack lacks a required platform size")
    if (
        len({item["shared_key_sha256"] for item in evaluations}) != 1
        or len({item["fallback_sha256"] for item in evaluations}) != 1
    ):
        raise DiagnosticsError(f"{compiler} AArch64 small-stack outputs differ between sizes")
    return report


def _run_functional_compiler(
    runner: CommandRunner, image: str, baseline: dict[str, Any], compiler: str
) -> dict[str, Any]:
    output_root = runner.output_root.resolve()
    compiler_output = output_root / compiler
    compiler_output.mkdir(parents=True, exist_ok=True)
    record = baseline["compilers"][compiler]
    archive = _container_path("/baseline", baseline["root"], record["archive_path"])
    audit_path = compiler_output / "native-audit.json"
    audit_command = diagnostic_docker_arguments(
        image,
        baseline["root"],
        output_root,
        [
            "python",
            "/work/analysis/native_audit.py",
            "--archive",
            archive,
            "--output",
            f"/out/{compiler}/native-audit.json",
            "--disassembly-dir",
            f"/out/{compiler}/disassembly",
        ],
    )
    runner.run(f"native-audit-{compiler}", audit_command)
    _validate_native_audit(audit_path, baseline, compiler)
    stack_path = compiler_output / "small-stack.json"
    stack_command = diagnostic_docker_arguments(
        image,
        baseline["root"],
        output_root,
        [
            "python",
            "-m",
            "analysis.small_stack",
            "--archive",
            archive,
            "--output",
            f"/out/{compiler}/small-stack.json",
            "--sizes",
            f"{STACK_52_KIB},{STACK_64_KIB}",
        ],
    )
    runner.run(f"small-stack-{compiler}", stack_command)
    _, secondary = _validate_small_stack(stack_path, baseline, compiler)
    return {
        "native_audit": {
            "status": "completed",
            "report": _file_record(audit_path, output_root),
            "command": _command_record(runner, f"native-audit-{compiler}"),
        },
        "small_stack": {
            "status": "completed",
            "required_stack_bytes": STACK_64_KIB,
            "report": _file_record(stack_path, output_root),
            "command": _command_record(runner, f"small-stack-{compiler}"),
            "secondary_52_kib": secondary,
            "limitations": [
                "A passing 64 KiB scenario is a fixed-threshold diagnostic, not a stack high-water-mark proof.",
                "A failed 52 KiB scenario remains not-covered evidence and is never converted into a pass.",
            ],
        },
    }


def _validate_pmu_report(document: dict[str, Any]) -> None:
    if (
        document.get("diagnostic_schema") != "vcb-kem-pmu-capability-probe-v1"
        or document.get("release_published") is not False
        or document.get("release_eligible") is not False
        or not isinstance(document.get("counter"), dict)
        or document["counter"].get("units") != "core_cycles"
        or document["counter"].get("raw_unscaled") is not True
        or document["counter"].get("tsc_substitute") is not False
        or document.get("counter_state") != "closed"
        or document.get("counter_closed") is not True
    ):
        raise DiagnosticsError("PMU probe has an invalid diagnostic/release scope")
    status = document.get("status")
    if status == "environment-blocked":
        error = document.get("error")
        if (
            document.get("passed") is not False
            or document.get("probe_completed") is not False
            or not isinstance(error, dict)
            or error.get("type") != "UnsupportedCycleCounter"
            or not isinstance(error.get("message"), str)
            or not error["message"]
        ):
            raise DiagnosticsError("PMU environment-blocked evidence is incomplete")
        parameters = document.get("os_parameters", {}).get("perf_event_open", {})
        if "errno" in parameters:
            if type(parameters["errno"]) is not int or "errno_name" not in parameters:
                raise DiagnosticsError("PMU errno evidence is not structured")
            if parameters["errno_name"] == "EPERM" and parameters["errno"] != 1:
                raise DiagnosticsError("PMU EPERM errno name/value mismatch")
        if document.get("affinity_before") is not None and document.get("affinity_restored") is not True:
            raise DiagnosticsError("PMU probe did not restore affinity")
        return
    if status != "completed":
        raise DiagnosticsError(f"unknown PMU probe status: {status!r}")
    validation = document.get("validation")
    if (
        document.get("passed") is not True
        or document.get("probe_completed") is not True
        or document.get("affinity_restored") is not True
        or document.get("actual_target_cpu") is None
        or not isinstance(validation, dict)
        or validation.get("nondecreasing_observed") is not True
        or type(validation.get("successful_reads")) is not int
        or validation["successful_reads"] <= 0
    ):
        raise DiagnosticsError("PMU successful probe metadata is incomplete")


def _run_pmu_probe(
    runner: CommandRunner, image: str, baseline_root: Path
) -> dict[str, Any]:
    output_root = runner.output_root.resolve()
    command = diagnostic_docker_arguments(
        image,
        baseline_root,
        output_root,
        ["python", "-c", PMU_PROBE_CODE],
    )
    runner.run("pmu-probe", command)
    path = output_root / "pmu-probe.json"
    document = _read_json_object(path)
    _validate_pmu_report(document)
    result = {
        "status": document["status"],
        "release_published": False,
        "release_eligible": False,
        "report": _file_record(path, output_root),
        "command": _command_record(runner, "pmu-probe"),
        "document": document,
    }
    if document["status"] == "environment-blocked":
        result["release_blocker"] = (
            "PMU capability probe is environment-blocked: "
            + document["error"]["message"]
        )
    return result


def _sanitizer_environment(
    runtime_path: str, detect_leaks: bool = True, compiler: str = "gcc"
) -> dict[str, str]:
    if compiler not in SANITIZER_RUNTIMES:
        raise DiagnosticsError(f"unsupported sanitizer compiler: {compiler}")
    environment = {
        **BASE_ENVIRONMENT,
        **SANITIZER_ENVIRONMENT,
        "CC": compiler,
        "LD_PRELOAD": runtime_path,
    }
    if not detect_leaks:
        environment["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
    return environment


def _lookup_asan_runtime(
    runner: CommandRunner,
    image: str,
    baseline_root: Path,
    compiler: str = "gcc",
    expected_machine: str = "x86_64",
    platform: str | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    if compiler not in SANITIZER_RUNTIMES:
        raise DiagnosticsError(f"unsupported sanitizer compiler: {compiler}")
    output_root = runner.output_root.resolve()
    prefix = f"sanitizer-{compiler}"
    target_name = f"{prefix}-target"
    target_command = diagnostic_docker_arguments(
        image,
        baseline_root,
        output_root,
        [compiler, "-dumpmachine"],
        platform=platform,
    )
    target_output = runner.run(target_name, target_command)
    target_lines = target_output.splitlines()
    if len(target_lines) != 1 or not target_lines[0].strip():
        raise DiagnosticsError(f"{compiler} -dumpmachine did not return one target triple")
    triple = target_lines[0].strip()
    prefixes = {"x86_64": ("x86_64",), "aarch64": ("aarch64", "arm64")}.get(
        expected_machine, ()
    )
    if not prefixes or not triple.lower().startswith(tuple(prefix + "-" for prefix in prefixes)):
        raise DiagnosticsError(
            f"{compiler} target triple {triple!r} does not match {expected_machine}"
        )
    runtime = SANITIZER_RUNTIMES[compiler]
    query = [compiler]
    if compiler == "clang":
        query.append(f"--target={triple}")
    query.append(f"-print-file-name={runtime['library']}")
    lookup_name = f"{prefix}-asan-runtime-path"
    lookup_command = diagnostic_docker_arguments(
        image, baseline_root, output_root, query, platform=platform
    )
    output = runner.run(lookup_name, lookup_command)
    lines = output.splitlines()
    if len(lines) != 1 or not lines[0].strip():
        raise DiagnosticsError(f"{compiler} ASan runtime lookup did not return one path")
    path = lines[0].strip()
    if (
        not PurePosixPath(path).is_absolute()
        or PurePosixPath(path).name != runtime["library"]
        or "\0" in path
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime path is not its matching absolute runtime: {path!r}")
    metadata_filename = f"{prefix}-asan-runtime.json"
    metadata_name = f"{prefix}-asan-runtime-metadata"
    metadata_command = diagnostic_docker_arguments(
        image,
        baseline_root,
        output_root,
        [
            "python",
            "-c",
            LIBASAN_METADATA_CODE,
            path,
            f"/out/{metadata_filename}",
            compiler,
            runtime["kind"],
            runtime["library"],
        ],
        platform=platform,
    )
    runner.run(metadata_name, metadata_command)
    metadata_path = output_root / metadata_filename
    document = _read_json_object(metadata_path)
    if (
        document.get("schema") != "vcb-kem-asan-runtime-file-v1"
        or document.get("compiler") != compiler
        or document.get("runtime_kind") != runtime["kind"]
        or document.get("runtime_library") != runtime["library"]
        or document.get("path") != path
        or not _valid_sha256(document.get("sha256"))
        or type(document.get("size_bytes")) is not int
        or document["size_bytes"] <= 0
        or not isinstance(document.get("resolved_path"), str)
        or not document["resolved_path"]
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime metadata is incomplete or mismatched")
    runtime_report = {
        "status": "verified-file",
        "passed": True,
        "compiler": compiler,
        "target_triple": triple,
        "file": document,
        "evidence": _file_record(metadata_path, output_root),
        "target_command": _command_record(runner, target_name),
        "lookup_command": _command_record(runner, lookup_name),
        "metadata_command": _command_record(runner, metadata_name),
    }
    return runtime_report, runtime_report["evidence"]


def _validate_sanitizer_flags(build: dict[str, Any], compiler: str = "gcc") -> None:
    for module in MODULES:
        compiler_document = build["manifest"]["native_manifests"][module]["compiler"]
        argv = compiler_document.get("argv")
        if (
            compiler_document.get("family") != compiler
            or not isinstance(argv, list)
            or not argv
            or PurePosixPath(str(argv[0])).name != compiler
            or argv.count(SANITIZER_FLAG) != 2
            or argv[-1] != SANITIZER_FLAG
        ):
            raise DiagnosticsError(
                f"sanitized {compiler} {module} compile/link argv lacks the selected compiler or required flags"
            )
        compile_flag = argv.index(SANITIZER_FLAG)
        if (
            argv[compile_flag + 1] != "-fno-sanitize-recover=all"
            or "-shared" not in argv
            or compile_flag > argv.index("-shared")
        ):
            raise DiagnosticsError(
                f"sanitized {compiler} {module} compile/link argv lacks required flags"
            )


def _run_sanitizer(
    runner: CommandRunner,
    image: str,
    baseline_root: Path,
    expected_gil_disabled: bool = False,
    expected_machine: str = "x86_64",
    platform: str | None = None,
    detect_leaks: bool = True,
    compiler: str = "gcc",
    baseline_record: dict[str, Any] | None = None,
) -> dict[str, Any]:
    if compiler not in SANITIZER_RUNTIMES:
        raise DiagnosticsError(f"unsupported sanitizer compiler: {compiler}")
    if baseline_record is None:
        baseline_record = validate_build_only_compiler(
            baseline_root / compiler,
            compiler,
            expected_gil_disabled,
            expected_machine,
        )
    target = _validate_target(
        baseline_record.get("target"), f"{compiler} sanitizer baseline",
        expected_gil_disabled,
        expected_machine,
    )
    try:
        release_context = evidence.validate_context(
            baseline_record.get("evidence_context")
            or baseline_record["manifest"].get("evidence_context")
        )
        evidence.validate_context_files(
            baseline_record["manifest_path"].parent, release_context
        )
    except (OSError, RuntimeError) as exception:
        raise DiagnosticsError(f"{compiler} sanitizer baseline evidence is invalid: {exception}") from exception
    if (
        release_context["abi"] != target
        or release_context["archive"]["sha256"] != baseline_record["archive_sha256"]
        or {
            module: release_context["native"][module]["binary"]["sha256"]
            for module in MODULES
        } != baseline_record["artifacts"]
    ):
        raise DiagnosticsError(f"{compiler} sanitizer baseline evidence differs from its artifacts")
    output_root = runner.output_root.resolve()
    build_root = output_root / f"sanitized-{compiler}"
    build_root.mkdir(parents=True, exist_ok=True)
    report_path = output_root / f"sanitizer-{compiler}.json"
    prefix = f"sanitizer-{compiler}"
    report: dict[str, Any] = {
        "schema": SANITIZER_SCHEMA if detect_leaks else NO_LSAN_SANITIZER_SCHEMA,
        "kind": "diagnostic-not-a-release",
        "status": "running",
        "passed": False,
        "release_published": False,
        "release_eligible": False,
        "compiler": compiler,
        "compiler_coverage": {
            "selected": compiler,
            "supported": list(SANITIZER_RUNTIMES),
            "cross_compiler_inference": False,
        },
        "build_only": True,
        "timing_eligible": False,
        "source_binary_relationship": dict(SOURCE_BINARY_RELATIONSHIP),
        "baseline_evidence_context": release_context,
        "evidence_binding": {"status": "pending", "passed": False},
        "environment": dict(BASE_ENVIRONMENT),
        "suppressions": [],
        "asan_runtime": {"status": "pending", "passed": False},
        "asan_control": {
            "status": "pending",
            "passed": False,
            "kind": "asan-heap-buffer-overflow",
            "allocation_bytes": ADDRESS_CONTROL_BYTES,
            "overwrite_bytes": ADDRESS_OVERFLOW_BYTES,
            "code": ADDRESS_CONTROL_CODE,
            "expected_returncodes": [23],
            "required_log_markers": list(ADDRESS_CONTROL_MARKERS),
        },
        "ubsan_control": {
            "status": "pending",
            "passed": False,
            "kind": "ubsan-signed-integer-overflow",
            "code": UBSAN_CONTROL_CODE,
            "expected_returncodes": [23],
            "required_log_markers": list(UBSAN_CONTROL_MARKERS),
            "libasan_preloaded": False,
            "core_limit": 0,
        },
        "lsan_control": {
            "status": "pending" if detect_leaks else "not-covered-explicit-no-lsan",
            "passed": False,
            "kind": "lsan-unreleased-allocation",
            "allocation_bytes": POSITIVE_CONTROL_BYTES,
            "code": POSITIVE_CONTROL_CODE,
            "expected_returncodes": [23],
            "required_log_markers": list(LEAK_MARKERS),
        },
        "leak_detection": {
            "enabled": detect_leaks,
            "status": "required" if detect_leaks else "not-covered-explicit-no-lsan",
            "reason": (
                "LSan capability is mandatory in this mode; unavailable or failing LSan evidence fails the run"
                if detect_leaks
                else "Explicit no-LSan scope; no leak-detection coverage is claimed"
            ),
        },
        "build": {"status": "pending", "passed": False},
        "self_test": {"status": "pending", "passed": False},
        "limitations": list(SANITIZER_LIMITATIONS if detect_leaks else NO_LSAN_LIMITATIONS),
    }
    atomic_write_json(report_path, report)
    phase = "asan_runtime"
    try:
        report[phase]["status"] = "running"
        runtime, _ = _lookup_asan_runtime(
            runner,
            image,
            baseline_root,
            compiler=compiler,
            expected_machine=expected_machine,
            platform=platform,
        )
        environment = _sanitizer_environment(
            runtime["file"]["path"], detect_leaks=detect_leaks, compiler=compiler
        )
        report["environment"] = environment
        report[phase] = runtime
        atomic_write_json(report_path, report)

        asan_environment = dict(environment)
        asan_environment["ASAN_OPTIONS"] = environment["ASAN_OPTIONS"] + ":exitcode=23"
        ubsan_environment = dict(environment)
        ubsan_environment.pop("LD_PRELOAD", None)
        ubsan_environment["UBSAN_OPTIONS"] = environment["UBSAN_OPTIONS"] + ":exitcode=23"
        controls = [
            (
                "asan_control",
                f"{prefix}-asan-positive-control",
                "ASan",
                ADDRESS_CONTROL_CODE,
                ADDRESS_CONTROL_MARKERS,
                asan_environment,
            ),
            (
                "ubsan_control",
                f"{prefix}-ubsan-positive-control",
                "UBSan",
                UBSAN_CONTROL_CODE,
                UBSAN_CONTROL_MARKERS,
                ubsan_environment,
            ),
        ]
        if detect_leaks:
            controls.append((
                "lsan_control",
                f"{prefix}-lsan-positive-control",
                "LSan",
                POSITIVE_CONTROL_CODE,
                LEAK_MARKERS,
                dict(asan_environment),
            ))
        for phase, command_name, description, code, required_markers, control_environment in controls:
            report[phase]["status"] = "running"
            report[phase]["environment"] = control_environment
            control_command = diagnostic_docker_arguments(
                image,
                baseline_root,
                output_root,
                ["python", "-c", code],
                control_environment,
                platform=platform,
            )
            atomic_write_json(report_path, report)
            control_log = runner.run(
                command_name,
                control_command,
                expected_returncodes=[23],
            )
            control_record = _command_record(runner, command_name)
            markers = {marker: marker in control_log for marker in required_markers}
            report[phase].update({
                "command": control_record,
                "actual_returncode": control_record.get("returncode"),
                "timed_out": control_record.get("timed_out", False),
                "log_markers": markers,
            })
            if (
                control_record.get("returncode") != 23
                or control_record.get("timed_out", False)
                or control_record.get("terminal_state") != "exited"
                or not all(markers.values())
            ):
                raise DiagnosticsError(
                    f"{description} positive control is invalid: expected terminal exit 23 without timeout and all diagnostic markers"
                )
            report[phase]["status"] = "completed"
            report[phase]["passed"] = True
            atomic_write_json(report_path, report)

        phase = "build"
        report[phase]["status"] = "running"
        build_environment = dict(environment)
        build_environment["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
        if not detect_leaks:
            build_environment.pop("LD_PRELOAD", None)
            build_environment["VCB_TEST_LD_PRELOAD"] = environment["LD_PRELOAD"]
        build_environment["VCB_TEST_ASAN_OPTIONS"] = environment["ASAN_OPTIONS"]
        report[phase]["environment"] = build_environment
        if detect_leaks:
            report[phase]["process_policy"] = {
                "compiler_driver": "LD_PRELOAD retained; detect_leaks=0 only during the build stage",
                "python_tests_and_cold_load": "detect_leaks=1",
                "archive_self_test": "detect_leaks=1",
                "suppressions": [],
            }
        else:
            report[phase]["process_policy"] = {
                "compiler_driver": "LD_PRELOAD omitted; VCB_TEST_LD_PRELOAD is applied only to Python test processes",
                "python_tests_and_cold_load": "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)",
                "archive_self_test": "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)",
                "suppressions": [],
            }
        build_command = diagnostic_docker_arguments(
            image,
            baseline_root,
            output_root,
            [
                "python",
                "/work/scripts/build.py",
                "--output-root",
                f"/out/sanitized-{compiler}",
                "--compiler",
                compiler,
                "--build-only",
            ],
            build_environment,
            platform=platform,
        )
        atomic_write_json(report_path, report)
        runner.run(f"{prefix}-build", build_command)
        build_record = _command_record(runner, f"{prefix}-build")
        if (
            build_record.get("returncode") != 0
            or build_record.get("timed_out", False)
            or build_record.get("terminal_state") != "exited"
        ):
            raise DiagnosticsError("sanitized build did not reach a successful terminal exit")
        build = validate_build_only_compiler(
            build_root, compiler, expected_gil_disabled, expected_machine
        )
        _validate_sanitizer_flags(build, compiler)
        report[phase].update({
            "status": "completed",
            "passed": True,
            "command": build_record,
            "artifacts": _build_evidence(build, output_root),
            "checks": build["checks"],
        })
        atomic_write_json(report_path, report)

        phase = "self_test"
        report[phase]["status"] = "running"
        archive = _container_path("/out", output_root, build["archive_path"])
        archive_hash_before, _ = _sha256_and_size(build["archive_path"])
        manifest_hash_before, _ = _sha256_and_size(build["manifest_path"])
        self_test_command = diagnostic_docker_arguments(
            image,
            baseline_root,
            output_root,
            ["python", archive, "self-test"],
            environment,
            platform=platform,
        )
        atomic_write_json(report_path, report)
        runner.run(f"{prefix}-archive-self-test", self_test_command)
        self_test_record = _command_record(runner, f"{prefix}-archive-self-test")
        archive_hash_after, _ = _sha256_and_size(build["archive_path"])
        manifest_hash_after, _ = _sha256_and_size(build["manifest_path"])
        if (
            self_test_record.get("returncode") != 0
            or self_test_record.get("timed_out", False)
            or self_test_record.get("terminal_state") != "exited"
            or archive_hash_after != archive_hash_before
            or manifest_hash_after != manifest_hash_before
        ):
            raise DiagnosticsError("sanitized archive self-test/process binding failed")
        report[phase].update({
            "status": "completed",
            "passed": True,
            "command": self_test_record,
            "archive_sha256": archive_hash_after,
            "manifest_sha256": manifest_hash_after,
            "final_returncode": self_test_record["returncode"],
            "timed_out": self_test_record.get("timed_out", False),
        })
        atomic_write_json(report_path, report)
        phase = "evidence_binding"
        report[phase]["status"] = "running"
        sanitized_context = evidence.bind_sanitized_context(
            baseline_record["manifest_path"].parent,
            release_context,
            build["manifest_path"].parent,
            build["evidence_context"],
        )
        report["evidence_context"] = sanitized_context
        report[phase].update({
            "status": "completed",
            "passed": True,
            "artifact_relationship": "same-source/different-binary",
            "release_acceptance": False,
            "release_binary_substitute": False,
        })
        report["status"] = "completed"
        report["passed"] = True
        evidence.validate_sanitized_report(report, release_context)
        atomic_write_json(report_path, report)
        return report
    except Exception as exception:
        report[phase]["status"] = "failed"
        report[phase]["passed"] = False
        if runner.records and "command" not in report[phase]:
            command = dict(runner.records[-1])
            report[phase]["command"] = command
            if phase in ("asan_control", "ubsan_control", "lsan_control"):
                report[phase]["actual_returncode"] = command.get("returncode")
                report[phase]["timed_out"] = command.get("timed_out", False)
            elif phase == "self_test":
                report[phase]["final_returncode"] = command.get("returncode")
                report[phase]["timed_out"] = command.get("timed_out", False)
        report["status"] = "failed"
        report["passed"] = False
        report["release_published"] = False
        report["release_eligible"] = False
        report["error"] = {"type": type(exception).__name__, "message": str(exception)}
        atomic_write_json(report_path, report)
        raise


def _validate_sanitizer_report(
    path: Path,
    output_root: Path,
    expected_gil_disabled: bool = False,
    expected_machine: str = "x86_64",
    commands: list[dict[str, Any]] | None = None,
    platform: str | None = None,
    detect_leaks: bool = True,
    compiler: str = "gcc",
    release_context: dict[str, object] | None = None,
    baseline_stage: Path | None = None,
) -> dict[str, Any]:
    if compiler not in SANITIZER_RUNTIMES:
        raise DiagnosticsError(f"unsupported sanitizer compiler: {compiler}")
    output_root = output_root.resolve()
    prefix = f"sanitizer-{compiler}"
    if path.resolve() != output_root / f"{prefix}.json":
        raise DiagnosticsError("sanitizer report is outside the expected output location")
    report = _read_json_object(path)
    expected_schema = SANITIZER_SCHEMA if detect_leaks else NO_LSAN_SANITIZER_SCHEMA
    expected_limitations = SANITIZER_LIMITATIONS if detect_leaks else NO_LSAN_LIMITATIONS
    try:
        release_context = evidence.validate_context(release_context)
    except RuntimeError as exception:
        raise DiagnosticsError(f"sanitizer baseline evidence context is required: {exception}") from exception
    if baseline_stage is None:
        raise DiagnosticsError("sanitizer baseline stage is required for independent evidence binding")
    if (
        report.get("schema") != expected_schema
        or report.get("kind") != "diagnostic-not-a-release"
        or report.get("status") != "completed"
        or report.get("passed") is not True
        or report.get("release_published") is not False
        or report.get("release_eligible") is not False
        or report.get("compiler") != compiler
        or report.get("compiler_coverage")
        != {
            "selected": compiler,
            "supported": list(SANITIZER_RUNTIMES),
            "cross_compiler_inference": False,
        }
        or report.get("build_only") is not True
        or report.get("timing_eligible") is not False
        or report.get("source_binary_relationship") != SOURCE_BINARY_RELATIONSHIP
        or report.get("baseline_evidence_context") != release_context
        or report.get("evidence_binding")
        != {
            "status": "completed",
            "passed": True,
            "artifact_relationship": "same-source/different-binary",
            "release_acceptance": False,
            "release_binary_substitute": False,
        }
        or report.get("suppressions") != []
        or report.get("limitations") != expected_limitations
    ):
        raise DiagnosticsError("sanitizer report has an invalid completion or diagnostic scope")
    leak_detection = report.get("leak_detection")
    if (
        not isinstance(leak_detection, dict)
        or leak_detection.get("enabled") is not detect_leaks
        or leak_detection.get("status") != ("required" if detect_leaks else "not-covered-explicit-no-lsan")
        or not isinstance(leak_detection.get("reason"), str)
        or not leak_detection["reason"]
    ):
        raise DiagnosticsError("sanitizer leak-detection scope differs")
    runtime = report.get("asan_runtime")
    build_report = report.get("build")
    self_test = report.get("self_test")
    controls = {
        phase: report.get(phase)
        for phase in ("asan_control", "ubsan_control", "lsan_control")
    }
    if any(
        not isinstance(item, dict)
        for item in (runtime, build_report, self_test, *controls.values())
    ):
        raise DiagnosticsError("sanitizer report is missing a phase")

    def bound_command(document: Any, name: str, returncode: int) -> list[str]:
        if (
            not isinstance(document, dict)
            or document.get("name") != name
            or document.get("returncode") != returncode
            or document.get("expected_returncodes") != [returncode]
            or document.get("timed_out") is not False
            or document.get("terminal_state") != "exited"
        ):
            raise DiagnosticsError(f"sanitizer command binding failed: {name}")
        if commands is not None:
            matches = [item for item in commands if item.get("name") == name]
            if len(matches) != 1 or matches[0] != document:
                raise DiagnosticsError(f"sanitizer raw command binding failed: {name}")
        argv = document.get("argv")
        if not isinstance(argv, list) or any(not isinstance(item, str) for item in argv):
            raise DiagnosticsError(f"sanitizer command argv is invalid: {name}")
        if argv[:2] == ["docker", "run"]:
            container = document.get("container")
            if (
                not isinstance(container, dict)
                or not isinstance(container.get("name"), str)
                or not container["name"]
                or container.get("cleanup_verified") is not True
                or container.get("status") != "verified-absent"
            ):
                raise DiagnosticsError(f"sanitizer container cleanup is unverified: {name}")
        if platform is not None and f"--platform={platform}" not in argv:
            raise DiagnosticsError(f"sanitizer command platform differs: {name}")
        return argv

    def command_environment(argv: list[str]) -> dict[str, str]:
        environment = {}
        for index, value in enumerate(argv[:-1]):
            if value != "--env":
                continue
            name, separator, content = argv[index + 1].partition("=")
            if not separator or not name or (name in environment and environment[name] != content):
                raise DiagnosticsError("sanitizer command environment is invalid")
            environment[name] = content
        return environment

    def command_log(command: dict[str, Any]) -> str:
        log_path = _safe_relative(output_root, command.get("log"), "sanitizer command log")
        return log_path.read_text(encoding="utf-8", errors="replace")

    if (
        runtime.get("status") != "verified-file"
        or runtime.get("passed") is not True
        or runtime.get("compiler") != compiler
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime was not verified")
    metadata_path = output_root / f"{prefix}-asan-runtime.json"
    metadata = _read_json_object(metadata_path)
    runtime_definition = SANITIZER_RUNTIMES[compiler]
    if (
        runtime.get("file") != metadata
        or runtime.get("evidence") != _file_record(metadata_path, output_root)
        or metadata.get("schema") != "vcb-kem-asan-runtime-file-v1"
        or metadata.get("compiler") != compiler
        or metadata.get("runtime_kind") != runtime_definition["kind"]
        or metadata.get("runtime_library") != runtime_definition["library"]
        or not _valid_sha256(metadata.get("sha256"))
        or type(metadata.get("size_bytes")) is not int
        or metadata["size_bytes"] <= 0
        or not isinstance(metadata.get("resolved_path"), str)
        or not metadata["resolved_path"]
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime metadata or evidence binding failed")
    path_value = metadata.get("path")
    if (
        not isinstance(path_value, str)
        or not PurePosixPath(path_value).is_absolute()
        or PurePosixPath(path_value).name != runtime_definition["library"]
        or "\0" in path_value
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime path is invalid")
    triple = runtime.get("target_triple")
    prefixes = {"x86_64": ("x86_64",), "aarch64": ("aarch64", "arm64")}[expected_machine]
    if (
        not isinstance(triple, str)
        or not triple.lower().startswith(tuple(prefix + "-" for prefix in prefixes))
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime target triple differs")
    target_argv = bound_command(runtime.get("target_command"), f"{prefix}-target", 0)
    lookup = bound_command(runtime.get("lookup_command"), f"{prefix}-asan-runtime-path", 0)
    metadata_argv = bound_command(runtime.get("metadata_command"), f"{prefix}-asan-runtime-metadata", 0)
    expected_query = [compiler]
    if compiler == "clang":
        expected_query.append(f"--target={triple}")
    expected_query.append(f"-print-file-name={runtime_definition['library']}")
    if (
        target_argv[-2:] != [compiler, "-dumpmachine"]
        or lookup[-len(expected_query):] != expected_query
        or metadata_argv[-5:]
        != [
            path_value,
            f"/out/{prefix}-asan-runtime.json",
            compiler,
            runtime_definition["kind"],
            runtime_definition["library"],
        ]
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime lookup argv does not identify its target and file")
    target_log = _safe_relative(output_root, runtime["target_command"].get("log"), "compiler target log")
    lookup_log = _safe_relative(output_root, runtime["lookup_command"].get("log"), "ASan runtime lookup log")
    if (
        target_log.read_text(encoding="utf-8", errors="replace").splitlines() != [triple]
        or lookup_log.read_text(encoding="utf-8", errors="replace").splitlines() != [path_value]
    ):
        raise DiagnosticsError(f"{compiler} ASan runtime logs do not match its target and path")
    environment = _sanitizer_environment(
        path_value, detect_leaks=detect_leaks, compiler=compiler
    )
    if report.get("environment") != environment:
        raise DiagnosticsError("sanitizer runtime environment differs from the selected compiler runtime")
    asan_environment = environment | {
        "ASAN_OPTIONS": environment["ASAN_OPTIONS"] + ":exitcode=23"
    }
    ubsan_environment = dict(environment)
    ubsan_environment.pop("LD_PRELOAD", None)
    ubsan_environment["UBSAN_OPTIONS"] = environment["UBSAN_OPTIONS"] + ":exitcode=23"
    control_specs = [
        (
            "asan_control",
            f"{prefix}-asan-positive-control",
            "ASan",
            "asan-heap-buffer-overflow",
            ADDRESS_CONTROL_CODE,
            ADDRESS_CONTROL_MARKERS,
            asan_environment,
        ),
        (
            "ubsan_control",
            f"{prefix}-ubsan-positive-control",
            "UBSan",
            "ubsan-signed-integer-overflow",
            UBSAN_CONTROL_CODE,
            UBSAN_CONTROL_MARKERS,
            ubsan_environment,
        ),
    ]
    if detect_leaks:
        control_specs.append((
            "lsan_control",
            f"{prefix}-lsan-positive-control",
            "LSan",
            "lsan-unreleased-allocation",
            POSITIVE_CONTROL_CODE,
            LEAK_MARKERS,
            dict(asan_environment),
        ))
    else:
        lsan = controls["lsan_control"]
        if (
            lsan.get("status") != "not-covered-explicit-no-lsan"
            or lsan.get("passed") is not False
            or lsan.get("kind") != "lsan-unreleased-allocation"
            or lsan.get("allocation_bytes") != POSITIVE_CONTROL_BYTES
            or lsan.get("code") != POSITIVE_CONTROL_CODE
            or lsan.get("expected_returncodes") != [23]
            or lsan.get("required_log_markers") != list(LEAK_MARKERS)
            or "command" in lsan
            or "actual_returncode" in lsan
        ):
            raise DiagnosticsError("no-LSan scope contains a leak-control claim")
    for phase, command_name, description, kind, code, markers, expected_environment in control_specs:
        control = controls[phase]
        if (
            control.get("status") != "completed"
            or control.get("passed") is not True
            or control.get("kind") != kind
            or control.get("code") != code
            or control.get("expected_returncodes") != [23]
            or control.get("required_log_markers") != list(markers)
            or control.get("actual_returncode") != 23
            or control.get("timed_out") is not False
            or control.get("log_markers") != {marker: True for marker in markers}
            or control.get("environment") != expected_environment
        ):
            raise DiagnosticsError(f"{description} positive-control evidence is incomplete")
        if phase == "asan_control" and (
            control.get("allocation_bytes") != ADDRESS_CONTROL_BYTES
            or control.get("overwrite_bytes") != ADDRESS_OVERFLOW_BYTES
        ):
            raise DiagnosticsError("ASan positive-control scope is invalid")
        if phase == "lsan_control" and control.get("allocation_bytes") != POSITIVE_CONTROL_BYTES:
            raise DiagnosticsError("LSan positive-control scope is invalid")
        if phase == "ubsan_control" and (
            control.get("libasan_preloaded") is not False
            or type(control.get("core_limit")) is not int
            or control["core_limit"] != 0
        ):
            raise DiagnosticsError("UBSan positive-control process scope is invalid")
        control_argv = bound_command(control.get("command"), command_name, 23)
        if (
            control_argv[-3:] != ["python", "-c", code]
            or command_environment(control_argv) != expected_environment
            or any(marker not in command_log(control["command"]) for marker in markers)
        ):
            raise DiagnosticsError(f"{description} positive-control command or log is invalid")
    build_environment = environment | {
        "ASAN_OPTIONS": "detect_leaks=0:halt_on_error=1",
        "VCB_TEST_ASAN_OPTIONS": environment["ASAN_OPTIONS"],
    }
    if not detect_leaks:
        build_environment.pop("LD_PRELOAD", None)
        build_environment["VCB_TEST_LD_PRELOAD"] = environment["LD_PRELOAD"]
    if detect_leaks:
        process_policy = {
            "compiler_driver": "LD_PRELOAD retained; detect_leaks=0 only during the build stage",
            "python_tests_and_cold_load": "detect_leaks=1",
            "archive_self_test": "detect_leaks=1",
            "suppressions": [],
        }
    else:
        process_policy = {
            "compiler_driver": "LD_PRELOAD omitted; VCB_TEST_LD_PRELOAD is applied only to Python test processes",
            "python_tests_and_cold_load": "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)",
            "archive_self_test": "LD_PRELOAD applied; detect_leaks=0 (explicit no-LSan scope)",
            "suppressions": [],
        }
    if (
        build_report.get("status") != "completed"
        or build_report.get("passed") is not True
        or build_report.get("environment") != build_environment
        or build_report.get("process_policy") != process_policy
    ):
        raise DiagnosticsError("sanitizer build environment or process policy differs")
    build_argv = bound_command(build_report.get("command"), f"{prefix}-build", 0)
    if (
        "/work/scripts/build.py" not in build_argv
        or "--build-only" not in build_argv
        or f"/out/sanitized-{compiler}" not in build_argv
        or "--compiler" not in build_argv
        or build_argv[build_argv.index("--compiler") + 1] != compiler
    ):
        raise DiagnosticsError("sanitizer build is not a build-only execution for the selected compiler")
    if command_environment(build_argv) != build_environment:
        raise DiagnosticsError("sanitizer build command environment differs")
    build = validate_build_only_compiler(
        output_root / f"sanitized-{compiler}", compiler, expected_gil_disabled, expected_machine
    )
    _validate_sanitizer_flags(build, compiler)
    if build_report.get("artifacts") != _build_evidence(build, output_root) or build_report.get("checks") != build["checks"]:
        raise DiagnosticsError("sanitizer build artifacts or checks differ")
    if (
        self_test.get("status") != "completed"
        or self_test.get("passed") is not True
        or self_test.get("final_returncode") != 0
        or self_test.get("timed_out") is not False
        or self_test.get("archive_sha256") != build["archive_sha256"]
        or self_test.get("manifest_sha256") != _sha256_and_size(build["manifest_path"])[0]
    ):
        raise DiagnosticsError("sanitizer self-test artifact binding failed")
    self_test_argv = bound_command(self_test.get("command"), f"{prefix}-archive-self-test", 0)
    archive = _container_path("/out", output_root, build["archive_path"])
    if self_test_argv[-3:] != ["python", archive, "self-test"]:
        raise DiagnosticsError("sanitizer self-test command does not use the verified archive")
    if command_environment(self_test_argv) != environment:
        raise DiagnosticsError("sanitizer self-test environment differs")
    try:
        sanitized_context = evidence.bind_sanitized_context(
            baseline_stage,
            release_context,
            build["manifest_path"].parent,
            build["evidence_context"],
        )
        evidence.validate_sanitized_report(report, release_context)
    except RuntimeError as exception:
        raise DiagnosticsError(f"sanitized evidence context validation failed: {exception}") from exception
    if report.get("evidence_context") != sanitized_context:
        raise DiagnosticsError("sanitized evidence context differs from the actual build artifacts")
    return report


def _output_records(output_root: Path) -> dict[str, dict[str, Any]]:
    records = {}
    for path in sorted(output_root.rglob("*")):
        if path.is_symlink():
            raise DiagnosticsError(f"output evidence symlinks are unsupported: {path}")
        if not path.is_file() or path == output_root / "summary.json":
            continue
        record = _file_record(path, output_root)
        records[record["path"]] = {
            "sha256": record["sha256"],
            "size_bytes": record["size_bytes"],
        }
    return records


def run_diagnostics(
    runner: CommandRunner,
    baseline_root: Path,
    toolchain_image: str | None = None,
    expected_gil_disabled: bool = False,
    sanitizer_compiler: str = "gcc",
) -> dict[str, Any]:
    if sanitizer_compiler not in SANITIZER_RUNTIMES:
        raise DiagnosticsError(f"unsupported sanitizer compiler: {sanitizer_compiler}")
    baseline = validate_baseline(baseline_root, expected_gil_disabled)
    reference = toolchain_image if toolchain_image is not None else baseline["toolchain_reference"]
    if not isinstance(reference, str) or not reference:
        raise DiagnosticsError("toolchain image reference must not be empty")
    worktree_inputs = _worktree_input_records()
    inspect = one_inspected_image(
        parse_json_output(
            runner.run(
                "toolchain-image-inspect",
                ["docker", "image", "inspect", reference],
            ),
            "toolchain image inspect",
        )
    )
    actual_id = image_id(inspect, "diagnostics toolchain")
    if actual_id != baseline["toolchain_id"]:
        raise DiagnosticsError(
            f"inspected toolchain image ID {actual_id} != baseline {baseline['toolchain_id']}"
        )
    if inspect.get("Os") != "linux" or inspect.get("Architecture") != "amd64":
        raise DiagnosticsError("toolchain image must be Linux/amd64")

    compilers = {
        compiler: _run_functional_compiler(runner, actual_id, baseline, compiler)
        for compiler in COMPILERS
    }
    pmu = _run_pmu_probe(runner, actual_id, baseline["root"])
    sanitizer = _run_sanitizer(
        runner,
        actual_id,
        baseline["root"],
        expected_gil_disabled,
        compiler=sanitizer_compiler,
        baseline_record=baseline["compilers"][sanitizer_compiler],
    )
    if _worktree_input_records() != worktree_inputs:
        raise DiagnosticsError("worktree inputs changed while diagnostics were running")
    return {
        "inputs": {
            "baseline_summary": _file_record(baseline["summary_path"], baseline["root"]),
            "compilers": {
                compiler: _build_evidence(record, baseline["root"])
                for compiler, record in baseline["compilers"].items()
            },
            "worktree": worktree_inputs,
        },
        "toolchain_image": {
            "requested_reference": reference,
            "baseline_reference": baseline["toolchain_reference"],
            "id": actual_id,
            "inspect": image_summary(inspect),
        },
        "environment": {"base": dict(BASE_ENVIRONMENT)},
        "compilers": compilers,
        "pmu_probe": pmu,
        "sanitizer": sanitizer,
    }


def parse_arguments(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Run full Linux x86_64/glibc diagnostics from an existing build-only baseline. "
            "This does not publish a release and does not claim macOS, Arm, or musl support."
        )
    )
    parser.add_argument("--baseline-root", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, required=True)
    parser.add_argument(
        "--command-timeout",
        type=validate_command_timeout,
        default=DEFAULT_COMMAND_TIMEOUT,
        metavar="SECONDS",
        help="per-command timeout; Docker cleanup and absence verification remain mandatory",
    )
    parser.add_argument(
        "--toolchain-image",
        help="explicit local image reference; its inspected ID must equal the baseline binding",
    )
    parser.add_argument(
        "--sanitizer-compiler",
        choices=tuple(SANITIZER_RUNTIMES),
        default="gcc",
        help="compiler and matching ASan runtime for sanitized diagnostics (default: gcc)",
    )
    parser.add_argument(
        "--free-threaded",
        action="store_true",
        help="require a verified --disable-gil source baseline and matching native ABI",
    )
    return parser.parse_args(argv)


def _prepare_output_root(baseline_root: Path, output_root: Path) -> None:
    if output_root == baseline_root or output_root.is_relative_to(baseline_root) or baseline_root.is_relative_to(output_root):
        raise DiagnosticsError("baseline and output directories must not be equal or nested")
    if output_root.exists():
        if not output_root.is_dir():
            raise DiagnosticsError(f"output root is not a directory: {output_root}")
        if any(output_root.iterdir()):
            raise DiagnosticsError(f"output root must be empty: {output_root}")


def main(argv: Sequence[str] | None = None) -> int:
    arguments = parse_arguments(argv)
    baseline_root = arguments.baseline_root.expanduser().resolve()
    output_root = arguments.output_root.expanduser().resolve()
    try:
        _prepare_output_root(baseline_root, output_root)
        output_root.mkdir(parents=True, exist_ok=True)
    except Exception as exception:
        print(f"[linux-diagnostics] failed: {exception}", file=sys.stderr)
        return 1
    summary_path = output_root / "summary.json"
    summary: dict[str, Any] = {
        "schema": "vcb-kem-linux-extended-diagnostics-v1",
        "kind": "diagnostic-not-a-release",
        "status": "running",
        "started_at": utc_now(),
        "root": str(ROOT),
        "baseline_root": str(baseline_root),
        "output_root": str(output_root),
        "scope": {
            "platform": "linux-x86_64",
            "libc": "glibc",
            "free_threaded": arguments.free_threaded,
            "sanitizer_compiler": arguments.sanitizer_compiler,
            "selected_extended_diagnostics": True,
            "build_only": True,
            "release_checks": "extended-diagnostics-not-a-release",
            "stack_high_water_mark_proof": False,
            "macos_arm_musl_supported": False,
        },
        "release_published": False,
        "release_eligible": False,
        "release_blocker": "Extended diagnostics are not a complete release verification.",
    }
    atomic_write_json(summary_path, summary)
    runner = CommandRunner(output_root, timeout=arguments.command_timeout)
    summary["commands"] = runner.records
    try:
        summary.update(
            run_diagnostics(
                runner,
                baseline_root,
                arguments.toolchain_image,
                expected_gil_disabled=arguments.free_threaded,
                sanitizer_compiler=arguments.sanitizer_compiler,
            )
        )
        if summary["pmu_probe"]["status"] == "environment-blocked":
            summary["release_blocker"] = summary["pmu_probe"]["release_blocker"]
        summary["output_files"] = _output_records(output_root)
        summary["status"] = "completed"
        summary["finished_at"] = utc_now()
        atomic_write_json(summary_path, summary)
    except Exception as exception:
        summary["status"] = "failed"
        summary["release_published"] = False
        summary["release_eligible"] = False
        summary["release_blocker"] = f"Diagnostic failure: {exception}"
        summary["error"] = {"type": type(exception).__name__, "message": str(exception)}
        summary["finished_at"] = utc_now()
        try:
            summary["output_files"] = _output_records(output_root)
        except Exception as output_exception:
            summary["output_hash_error"] = str(output_exception)
        try:
            atomic_write_json(summary_path, summary)
        except Exception as summary_exception:
            print(
                f"[linux-diagnostics] failed: {exception}; also could not write summary: {summary_exception}",
                file=sys.stderr,
            )
            return 1
        print(f"[linux-diagnostics] failed: {exception}", file=sys.stderr)
        print(f"[linux-diagnostics] failure summary: {summary_path}", file=sys.stderr)
        return 1
    print(f"[linux-diagnostics] completed; summary: {summary_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
