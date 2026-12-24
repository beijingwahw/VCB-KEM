"""Run bounded Arm64 sanitizer diagnostics without publishing a release."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

try:
    from .arm64_native_audit import EXECUTION, _command_records, _output_root, _require
    from .arm64_small_stack import _baseline, _command, _inside_workspace
    from .linux_baseline import (
        COMPILERS,
        DEFAULT_COMMAND_TIMEOUT,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        validate_command_timeout,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )
    from .linux_diagnostics import (
        DiagnosticsError,
        LEGACY_SANITIZER_SCHEMA,
        LEAK_MARKERS,
        POSITIVE_CONTROL_BYTES,
        POSITIVE_CONTROL_CODE,
        SANITIZER_RUNTIMES,
        SANITIZER_SCHEMA,
        V2_SANITIZER_SCHEMA,
        _valid_sha256,
        _build_evidence,
        _file_record,
        _output_records,
        _read_json_object,
        _run_sanitizer,
        _sha256_and_size,
        _validate_sanitizer_report,
        _worktree_input_records,
    )
except ImportError:
    from arm64_native_audit import EXECUTION, _command_records, _output_root, _require
    from arm64_small_stack import _baseline, _command, _inside_workspace
    from linux_baseline import (
        COMPILERS,
        DEFAULT_COMMAND_TIMEOUT,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        validate_command_timeout,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )
    from linux_diagnostics import (
        DiagnosticsError,
        LEGACY_SANITIZER_SCHEMA,
        LEAK_MARKERS,
        POSITIVE_CONTROL_BYTES,
        POSITIVE_CONTROL_CODE,
        SANITIZER_RUNTIMES,
        SANITIZER_SCHEMA,
        V2_SANITIZER_SCHEMA,
        _valid_sha256,
        _build_evidence,
        _file_record,
        _output_records,
        _read_json_object,
        _run_sanitizer,
        _sha256_and_size,
        _validate_sanitizer_report,
        _worktree_input_records,
    )

SCHEMA = "vcb-kem-arm64-sanitizer-verification-v3"
V2_SCHEMA = "vcb-kem-arm64-sanitizer-verification-v2"
LEGACY_SCHEMA = "vcb-kem-arm64-sanitizer-verification-v1"
LIMITATIONS = [
    "QEMU sanitizer execution is functional evidence, not native hardware or microarchitecture validation.",
    "ASan/UBSan/LSan do not prove complete memory safety, secret erasure, constant-time behavior, or absence of CPython reference-count leaks.",
    "Leak detection is disabled only for the compiler driver; tests, cold load and archive self-test retain detect_leaks=1.",
    "Sanitized and release builds use the same source snapshot but different archives and native binaries; sanitized evidence is not a release or native audit substitute.",
    "Only the explicitly selected GCC or Clang compiler/runtime is covered; no result is inferred for the other compiler.",
    "The parent baseline orchestration timed out and is not completed by this diagnostic.",
    "No Linux PMU result, macOS run, remote CI run, or additional privilege is claimed.",
]
SCHEMA_NO_LSAN = "vcb-kem-arm64-asan-ubsan-no-lsan-verification-v3"
NO_LSAN_SUMMARY_LIMITATIONS = [
    "QEMU ASan/UBSan execution is functional evidence, not native hardware or microarchitecture validation.",
    "LSan is not run in this explicit no-LSan scope; no leak-detection coverage is claimed and automatic downgrade is forbidden.",
    "ASan/UBSan do not prove complete memory safety, secret erasure, constant-time behavior, or absence of CPython reference-count leaks.",
    "Sanitized and release builds use the same source snapshot but different archives and native binaries; sanitized evidence is not a release or native audit substitute.",
    "Only the explicitly selected GCC or Clang compiler/runtime is covered; no result is inferred for the other compiler.",
    "The parent baseline orchestration timed out and is not completed by this diagnostic.",
    "No Linux PMU result, macOS run, remote CI run, or additional privilege is claimed.",
]


def _expected_commands(compiler: str, no_lsan: bool = False) -> dict[str, int]:
    prefix = f"sanitizer-{compiler}"
    commands = {
        "toolchain-image-inspect": 0,
        f"{prefix}-target": 0,
        f"{prefix}-asan-runtime-path": 0,
        f"{prefix}-asan-runtime-metadata": 0,
        f"{prefix}-asan-positive-control": 23,
        f"{prefix}-ubsan-positive-control": 23,
        f"{prefix}-build": 0,
        f"{prefix}-archive-self-test": 0,
    }
    if not no_lsan:
        commands[f"{prefix}-lsan-positive-control"] = 23
    return commands


EXPECTED_COMMANDS = _expected_commands("gcc")
NO_LSAN_COMMANDS = _expected_commands("gcc", no_lsan=True)


def _tools() -> dict[str, dict[str, str]]:
    return {
        "orchestrator": {"path": "scripts/arm64_sanitizer.py", "sha256": _sha256_and_size(Path(__file__))[0]},
        "diagnostics": {"path": "scripts/linux_diagnostics.py", "sha256": _sha256_and_size(ROOT / "scripts" / "linux_diagnostics.py")[0]},
    }


def _baseline_document(baseline: dict[str, object]) -> dict[str, object]:
    completion = baseline["completion"]
    return {
        "root": baseline["root"].relative_to(ROOT).as_posix(),
        "completion": _file_record(baseline["completion_path"], ROOT),
        "full_orchestration_completed": False,
        "status": completion["status"],
        "parent_summary_not_rewritten": completion["parent_summary"]["not_rewritten"],
    }


def _inputs(baseline: dict[str, object]) -> dict[str, object]:
    return {
        "compilers": {
            compiler: _build_evidence(baseline["compilers"][compiler], baseline["root"])
            for compiler in COMPILERS
        },
        "worktree": _worktree_input_records(),
    }


def _validate_lsan_failure(
    path: Path, baseline: dict[str, object], compiler: str = "gcc"
) -> dict[str, object]:
    _require(compiler in COMPILERS, "unsupported sanitizer compiler for LSan failure evidence")
    path = _inside_workspace(path, "LSan failure evidence")
    _require(path.name == "summary.json", "LSan failure evidence must be a summary.json")
    failure = _read_json_object(path)
    output_root = path.parent
    failure_schema = failure.get("schema")
    v1 = failure_schema == LEGACY_SCHEMA
    legacy = failure_schema in {LEGACY_SCHEMA, V2_SCHEMA}
    _require(not legacy or compiler == "gcc", "legacy LSan failure evidence is GCC-only")
    _require(
        (legacy or failure_schema == SCHEMA)
        and (legacy or failure.get("sanitizer_compiler") == compiler)
        and failure.get("status") == "failed"
        and failure.get("passed") is False
        and failure.get("kind") == "diagnostic-not-a-release"
        and failure.get("release_eligible") is False
        and failure.get("release_published") is False
        and failure.get("memory_safety_certification") is False
        and failure.get("secret_erasure_proven") is False
        and failure.get("cycle_measurements") == "not-run",
        "LSan failure scope is invalid",
    )
    prefix = f"sanitizer-{compiler}"
    report = _read_json_object(output_root / f"{prefix}.json")
    _require(failure.get("sanitizer") == report, "LSan failure report differs")
    expected_report_schema = (
        LEGACY_SANITIZER_SCHEMA
        if failure_schema == LEGACY_SCHEMA
        else V2_SANITIZER_SCHEMA
        if failure_schema == V2_SCHEMA
        else SANITIZER_SCHEMA
    )
    _require(
        report.get("schema") == expected_report_schema
        and report.get("status") == "failed"
        and report.get("passed") is False
        and (legacy or report.get("compiler") == compiler),
        "LSan report is not a failed full-sanitizer run for the selected compiler",
    )
    libasan = report.get("libasan" if legacy else "asan_runtime")
    control_phase = "positive_control" if v1 else "lsan_control"
    command_name = (
        "sanitizer-gcc-positive-control"
        if v1
        else f"{prefix}-lsan-positive-control"
    )
    positive = report.get(control_phase)
    build = report.get("build")
    self_test = report.get("self_test")
    _require(isinstance(libasan, dict) and libasan.get("status") == "verified-file" and libasan.get("passed") is True, "LSan libasan evidence is missing")
    _require(isinstance(build, dict) and build.get("status") == "pending" and build.get("passed") is False, "LSan failure occurred after the build started")
    _require(isinstance(self_test, dict) and self_test.get("status") == "pending" and self_test.get("passed") is False, "LSan failure occurred after self-test started")
    if not v1:
        for phase in ("asan_control", "ubsan_control"):
            control = report.get(phase)
            _require(
                isinstance(control, dict)
                and control.get("status") == "completed"
                and control.get("passed") is True
                and control.get("actual_returncode") == 23
                and control.get("timed_out") is False
                and isinstance(control.get("log_markers"), dict)
                and all(control["log_markers"].values()),
                f"LSan failure lacks a passing independent {phase}",
            )
    _require(
        isinstance(positive, dict)
        and positive.get("status") == "failed"
        and positive.get("passed") is False
        and positive.get("allocation_bytes") == POSITIVE_CONTROL_BYTES
        and positive.get("code") == POSITIVE_CONTROL_CODE
        and positive.get("expected_returncodes") == [23]
        and positive.get("actual_returncode") == 23
        and (v1 or positive.get("timed_out") is False)
        and positive.get("required_log_markers") == list(LEAK_MARKERS)
        and positive.get("log_markers") == {marker: False for marker in LEAK_MARKERS}
        and isinstance(positive.get("environment"), dict)
        and positive["environment"].get("ASAN_OPTIONS") == "detect_leaks=1:halt_on_error=1:exitcode=23",
        "LSan positive control was not attempted with leak detection",
    )
    log_path = output_root / "logs" / f"{command_name}.log"
    log = log_path.read_text(encoding="utf-8", errors="replace")
    _require("LeakSanitizer has encountered a fatal error." in log and "LeakSanitizer does not work under ptrace" in log, "LSan failure is not the expected ptrace runtime failure")
    commands = failure.get("commands")
    _require(commands == _command_records(output_root / "commands.jsonl"), "LSan failure command log differs")
    runtime_names = (
        {"sanitizer-gcc-libasan-path", "sanitizer-gcc-libasan-metadata"}
        if legacy
        else {
            f"{prefix}-target",
            f"{prefix}-asan-runtime-path",
            f"{prefix}-asan-runtime-metadata",
        }
    )
    names = {"toolchain-image-inspect", command_name, *runtime_names}
    if not v1:
        names.update({
            f"{prefix}-asan-positive-control",
            f"{prefix}-ubsan-positive-control",
        })
    _require(isinstance(commands, list) and len(commands) == len(names) and {record.get("name") for record in commands} == names, "LSan failure command set differs")
    image = baseline["completion"]["toolchain_image"]["id"]
    mounts = {
        f"type=bind,source={ROOT},target=/work,readonly",
        f"type=bind,source={baseline['root']},target=/baseline,readonly",
        f"type=bind,source={output_root},target=/out",
    }
    control_names = {command_name}
    if not v1:
        control_names.update({
            f"{prefix}-asan-positive-control",
            f"{prefix}-ubsan-positive-control",
        })
    for record in commands:
        expected = 23 if record["name"] in control_names else 0
        argv = record.get("argv", [])
        _require(record.get("returncode") == expected and record.get("expected_returncodes") == [expected], "LSan failure command return code differs")
        if not v1:
            _require(record.get("timed_out") is False and record.get("terminal_state") == "exited", "LSan failure command is not terminal exit evidence")
        _require(isinstance(argv, list) and argv and argv[0] == "docker", "LSan failure command is not Docker")
        if record["name"] == "toolchain-image-inspect":
            _require(argv == ["docker", "image", "inspect", image], "LSan failure image differs")
            continue
        _require("--platform=linux/arm64" in argv and "--pull=never" in argv, "LSan failure platform differs")
        _require("--network" in argv and "none" in argv, "LSan failure network policy differs")
        _require("--privileged" not in argv and "--cap-add" not in argv, "LSan failure used elevated privileges")
        _require(image in argv and mounts.issubset(set(argv)), "LSan failure image or mount binding differs")
        if not v1:
            container = record.get("container")
            _require(isinstance(container, dict) and container.get("cleanup_verified") is True and container.get("status") == "verified-absent", "LSan failure container cleanup is unverified")
    _require(positive.get("command") == _command(commands, command_name), "LSan positive-control command differs")
    _require(positive["command"].get("log") == f"logs/{command_name}.log", "LSan positive-control log binding differs")
    metadata_name = "sanitizer-gcc-libasan.json" if legacy else f"{prefix}-asan-runtime.json"
    metadata_path = output_root / metadata_name
    metadata = _read_json_object(metadata_path)
    _require(libasan.get("file") == metadata and libasan.get("evidence") == _file_record(metadata_path, output_root), "LSan ASan runtime metadata differs")
    _require(isinstance(metadata.get("path"), str) and metadata["path"].startswith("/"), "LSan ASan runtime path is invalid")
    if legacy:
        _require(metadata["path"].startswith("/usr/lib/gcc/aarch64-linux-gnu/"), "legacy LSan libasan is not AArch64 GCC")
    _require(_valid_sha256(metadata.get("sha256")) and type(metadata.get("size_bytes")) is int and metadata["size_bytes"] > 0, "LSan ASan runtime file evidence is invalid")
    if not legacy:
        triple = libasan.get("target_triple")
        runtime_definition = SANITIZER_RUNTIMES[compiler]
        _require(
            libasan.get("compiler") == compiler
            and isinstance(triple, str)
            and triple.startswith("aarch64-")
            and metadata.get("schema") == "vcb-kem-asan-runtime-file-v1"
            and metadata.get("compiler") == compiler
            and metadata.get("runtime_kind") == runtime_definition["kind"]
            and metadata.get("runtime_library") == runtime_definition["library"]
            and metadata["path"].endswith("/" + runtime_definition["library"])
            and report.get("baseline_evidence_context")
            == baseline["compilers"][compiler]["manifest"]["evidence_context"],
            "LSan ASan runtime or baseline identity differs",
        )
        for field, name, expected_log in (
            ("target_command", f"{prefix}-target", triple),
            ("lookup_command", f"{prefix}-asan-runtime-path", metadata["path"]),
            ("metadata_command", f"{prefix}-asan-runtime-metadata", None),
        ):
            command = _command(commands, name)
            _require(libasan.get(field) == command, f"LSan runtime command differs: {name}")
            _require(command.get("log") == f"logs/{name}.log", f"LSan runtime log binding differs: {name}")
            if expected_log is not None:
                log_lines = (output_root / "logs" / f"{name}.log").read_text(
                    encoding="utf-8", errors="replace"
                ).splitlines()
                _require(log_lines == [expected_log], f"LSan runtime log differs: {name}")
    elif failure_schema == V2_SCHEMA:
        _require(metadata.get("schema") == "vcb-kem-libasan-file-v1", "v2 LSan runtime metadata differs")
        for field, name in (
            ("lookup_command", "sanitizer-gcc-libasan-path"),
            ("metadata_command", "sanitizer-gcc-libasan-metadata"),
        ):
            command = _command(commands, name)
            _require(libasan.get(field) == command, f"v2 LSan runtime command differs: {name}")
            _require(command.get("log") == f"logs/{name}.log", f"v2 LSan runtime log binding differs: {name}")
    _require(failure.get("output_files") == _output_records(output_root), "LSan failure output files differ")
    tools = failure.get("tools")
    _require(isinstance(tools, dict), "LSan failure tool sources are missing")
    for name, source in (("orchestrator", "scripts/arm64_sanitizer.py"), ("diagnostics", "scripts/linux_diagnostics.py")):
        tool = tools.get(name)
        _require(isinstance(tool, dict) and tool.get("path") == source and _valid_sha256(tool.get("sha256")), f"LSan failure {name} source is invalid")
    return {
        "status": "not-covered-fatal-ptrace",
        "summary": _file_record(path, ROOT),
        "positive_control_log": _file_record(log_path, ROOT),
        "libasan_sha256": metadata["sha256"],
        "compiler": compiler,
        "actual_returncode": 23,
        "leak_report_produced": False,
        "tool_sources": tools,
    }


def _summary(
    baseline: dict[str, object],
    output_root: Path,
    commands: list[dict[str, object]],
    image: dict[str, object],
    report: dict[str, object],
    no_lsan: bool = False,
    lsan_evidence: dict[str, object] | None = None,
    compiler: str = "gcc",
) -> dict[str, object]:
    _require(not no_lsan or lsan_evidence is not None, "no-LSan mode requires validated LSan failure evidence")
    _require(no_lsan or lsan_evidence is None, "LSan failure evidence is only valid in no-LSan mode")
    return {
        "schema": SCHEMA_NO_LSAN if no_lsan else SCHEMA,
        "kind": "diagnostic-not-a-release",
        "created_utc": utc_now(),
        "status": "completed-asan-ubsan-only-lsan-not-covered" if no_lsan else "completed",
        "passed": True,
        "sanitizer_compiler": compiler,
        "lsan_covered": not no_lsan,
        "lsan_evidence": lsan_evidence,
        "release_eligible": False,
        "release_published": False,
        "memory_safety_certification": False,
        "secret_erasure_proven": False,
        "cycle_measurements": "not-run",
        "execution": dict(EXECUTION),
        "limitations": list(NO_LSAN_SUMMARY_LIMITATIONS if no_lsan else LIMITATIONS),
        "tools": _tools(),
        "baseline": _baseline_document(baseline),
        "toolchain_image": {
            "id": image["Id"],
            "Architecture": image["Architecture"],
            "Os": image["Os"],
            "RepoDigests": image.get("RepoDigests", []),
            "RepoTags": image.get("RepoTags", []),
        },
        "inputs": _inputs(baseline),
        "sanitizer": report,
        "sanitizer_report": _file_record(output_root / f"sanitizer-{compiler}.json", ROOT),
        "commands": list(commands),
        "output_files": _output_records(output_root),
    }


def _validate_summary(
    summary: dict[str, object], output_root: Path, completion_path: Path, baseline_root: Path
) -> None:
    no_lsan = summary.get("schema") == SCHEMA_NO_LSAN
    _require(no_lsan or summary.get("schema") == SCHEMA, "sanitizer summary schema differs")
    compiler = summary.get("sanitizer_compiler")
    _require(compiler in COMPILERS, "sanitizer summary compiler differs")
    expected_status = "completed-asan-ubsan-only-lsan-not-covered" if no_lsan else "completed"
    _require(summary.get("status") == expected_status, "sanitizer summary status differs")
    _require(summary.get("lsan_covered") is (not no_lsan), "sanitizer LSan coverage claim differs")
    _require(summary.get("passed") is True and summary.get("kind") == "diagnostic-not-a-release", "sanitizer summary is not a passing diagnostic")
    _require(summary.get("release_eligible") is False and summary.get("release_published") is False, "sanitizer evidence claims a release")
    _require(summary.get("memory_safety_certification") is False and summary.get("secret_erasure_proven") is False, "sanitizer claims a security proof")
    _require(summary.get("cycle_measurements") == "not-run", "sanitizer claims cycle measurements")
    _require(summary.get("execution") == EXECUTION, "sanitizer execution scope differs")
    _require(summary.get("limitations") == (NO_LSAN_SUMMARY_LIMITATIONS if no_lsan else LIMITATIONS), "sanitizer limitations differ")
    _require(summary.get("tools") == _tools(), "sanitizer tool source differs")
    baseline = _baseline(completion_path, baseline_root)
    _require(summary.get("baseline") == _baseline_document(baseline), "sanitizer baseline differs")
    image = summary.get("toolchain_image", {})
    _require(image.get("id") == baseline["completion"]["toolchain_image"]["id"], "sanitizer image differs")
    _require(image.get("Architecture") == "arm64" and image.get("Os") == "linux", "sanitizer image is not Linux Arm64")
    _require(summary.get("inputs") == _inputs(baseline), "sanitizer inputs or worktree differ")
    commands = summary.get("commands")
    _require(commands == _command_records(output_root / "commands.jsonl"), "sanitizer command log differs")
    expected_commands = _expected_commands(compiler, no_lsan=no_lsan)
    _require(isinstance(commands, list) and len(commands) == len(expected_commands), "sanitizer command count differs")
    _require({record.get("name") for record in commands} == set(expected_commands), "sanitizer command set differs")
    expected_mounts = {
        f"type=bind,source={ROOT},target=/work,readonly",
        f"type=bind,source={baseline['root']},target=/baseline,readonly",
        f"type=bind,source={output_root},target=/out",
    }
    for record in commands:
        expected = expected_commands[record["name"]]
        argv = record.get("argv", [])
        _require(record.get("returncode") == expected and record.get("expected_returncodes") == [expected], f"sanitizer command result differs: {record['name']}")
        _require(record.get("timed_out") is False and record.get("terminal_state") == "exited", f"sanitizer command is not terminal exit evidence: {record['name']}")
        _require(isinstance(argv, list) and argv and argv[0] == "docker", "sanitizer command is not Docker")
        if record["name"] == "toolchain-image-inspect":
            _require(argv[1:] == ["image", "inspect", image["id"]], "sanitizer image inspect differs")
            continue
        _require("--platform=linux/arm64" in argv and "--pull=never" in argv, "sanitizer platform or pull policy differs")
        _require("--network" in argv and "none" in argv, "sanitizer network policy differs")
        _require("--privileged" not in argv and "--cap-add" not in argv, "sanitizer command adds privileges")
        _require(image["id"] in argv, "sanitizer command image differs")
        _require(expected_mounts.issubset(set(argv)), "sanitizer mount policy differs")
        container = record.get("container")
        _require(isinstance(container, dict) and container.get("cleanup_verified") is True and container.get("status") == "verified-absent", f"sanitizer container cleanup is unverified: {record['name']}")
    release_record = baseline["compilers"][compiler]
    report = _validate_sanitizer_report(
        output_root / f"sanitizer-{compiler}.json",
        output_root,
        expected_machine="aarch64",
        commands=commands,
        platform="linux/arm64",
        detect_leaks=not no_lsan,
        compiler=compiler,
        release_context=release_record["evidence_context"],
        baseline_stage=release_record["manifest_path"].parent,
    )
    _require(summary.get("sanitizer") == report, "sanitizer report differs from its evidence")
    if no_lsan:
        evidence = summary.get("lsan_evidence")
        _require(
            isinstance(evidence, dict)
            and isinstance(evidence.get("summary"), dict)
            and isinstance(evidence["summary"].get("path"), str),
            "no-LSan failure evidence is missing",
        )
        expected_evidence = _validate_lsan_failure(
            ROOT / evidence["summary"]["path"], baseline, compiler=compiler
        )
        _require(evidence == expected_evidence, "no-LSan failure evidence differs")
        _require(report["asan_runtime"]["file"]["sha256"] == expected_evidence["libasan_sha256"], "no-LSan ASan runtime input differs from the LSan failure")
    else:
        _require(summary.get("lsan_evidence") is None, "full LSan summary has an unexpected failure reference")
    _require(summary.get("sanitizer_report") == _file_record(output_root / f"sanitizer-{compiler}.json", ROOT), "sanitizer report hash differs")
    _require(summary.get("output_files") == _output_records(output_root), "sanitizer output files differ")


def build_summary(
    output_root: Path,
    completion_path: Path,
    baseline_root: Path,
    image: str | None = None,
    no_lsan: bool = False,
    lsan_failure_evidence: Path | None = None,
    command_timeout: float = CommandRunner.DEFAULT_TIMEOUT_SECONDS,
    compiler: str = "gcc",
) -> dict[str, object]:
    _require(compiler in COMPILERS, "unsupported sanitizer compiler")
    output_root = _output_root(output_root)
    baseline = _baseline(completion_path, baseline_root)
    _require(
        not output_root.is_relative_to(baseline["root"])
        and not baseline["root"].is_relative_to(output_root),
        "sanitizer output root overlaps the baseline",
    )
    lsan_evidence = None
    if no_lsan:
        _require(lsan_failure_evidence is not None, "no-LSan mode requires LSan failure evidence")
        lsan_evidence = _validate_lsan_failure(
            lsan_failure_evidence, baseline, compiler=compiler
        )
    else:
        _require(lsan_failure_evidence is None, "LSan failure evidence requires explicit no-LSan mode")
    image = image or baseline["completion"]["toolchain_image"]["id"]
    _require(image == baseline["completion"]["toolchain_image"]["id"], "sanitizer image differs from the completion record")
    runner = CommandRunner(output_root, timeout=command_timeout)
    inspected = one_inspected_image(parse_json_output(
        runner.run("toolchain-image-inspect", ["docker", "image", "inspect", image]),
        "toolchain image inspect",
    ))
    _require(inspected.get("Id") == image and inspected.get("Architecture") == "arm64" and inspected.get("Os") == "linux", "toolchain is not the bound Linux Arm64 image")
    worktree = _worktree_input_records()
    report = _run_sanitizer(
        runner,
        image,
        baseline["root"],
        expected_machine="aarch64",
        platform="linux/arm64",
        detect_leaks=not no_lsan,
        compiler=compiler,
        baseline_record=baseline["compilers"][compiler],
    )
    if no_lsan:
        _require(report["asan_runtime"]["file"]["sha256"] == lsan_evidence["libasan_sha256"], "no-LSan ASan runtime input differs from the LSan failure")
    _require(_worktree_input_records() == worktree, "worktree inputs changed during sanitizer execution")
    return _summary(
        baseline,
        output_root,
        runner.records,
        inspected,
        report,
        no_lsan=no_lsan,
        lsan_evidence=lsan_evidence,
        compiler=compiler,
    )


def _failure_summary(
    output_root: Path,
    error: Exception,
    no_lsan: bool = False,
    compiler: str = "gcc",
) -> dict[str, object]:
    _require(compiler in COMPILERS, "unsupported sanitizer compiler")
    summary = {
        "schema": SCHEMA_NO_LSAN if no_lsan else SCHEMA,
        "kind": "diagnostic-not-a-release",
        "created_utc": utc_now(),
        "status": "failed",
        "passed": False,
        "sanitizer_compiler": compiler,
        "lsan_covered": False,
        "release_eligible": False,
        "release_published": False,
        "memory_safety_certification": False,
        "secret_erasure_proven": False,
        "cycle_measurements": "not-run",
        "execution": dict(EXECUTION),
        "limitations": list(NO_LSAN_SUMMARY_LIMITATIONS if no_lsan else LIMITATIONS),
        "tools": _tools(),
        "error": {"type": type(error).__name__, "message": str(error)},
        "commands": _command_records(output_root / "commands.jsonl"),
        "output_files": _output_records(output_root),
    }
    report_path = output_root / f"sanitizer-{compiler}.json"
    if report_path.is_file():
        summary["sanitizer"] = _read_json_object(report_path)
    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--completion", type=Path, default=ROOT / ".cache/linux-314-arm64-trixie-baseline-completion.json")
    parser.add_argument("--baseline-root", type=Path, default=ROOT / ".cache/linux-314-arm64-trixie-baseline")
    parser.add_argument("--output-root", type=Path)
    parser.add_argument(
        "--command-timeout",
        type=validate_command_timeout,
        default=DEFAULT_COMMAND_TIMEOUT,
        metavar="SECONDS",
        help="per-command timeout; Docker cleanup and absence verification remain mandatory",
    )
    parser.add_argument("--image")
    parser.add_argument("--sanitizer-compiler", choices=COMPILERS, default="gcc")
    parser.add_argument("--no-lsan", action="store_true", help="explicit ASan/UBSan-only scope with detect_leaks=0; requires prior LSan failure evidence and is never an automatic fallback")
    parser.add_argument("--lsan-failure-evidence", type=Path, help="summary.json from the failed full-LSan run for the selected compiler; required and validated with --no-lsan")
    arguments = parser.parse_args(argv)
    output_argument = arguments.output_root or ROOT / (
        f".cache/linux-314-arm64-{arguments.sanitizer_compiler}-asan-ubsan-no-lsan-verification-v3"
        if arguments.no_lsan
        else f".cache/linux-314-arm64-{arguments.sanitizer_compiler}-sanitizer-verification-v3"
    )
    try:
        output_root = _output_root(output_argument)
    except (BaselineError, DiagnosticsError) as error:
        print(str(error), file=sys.stderr)
        return 2
    if os.name == "nt":
        os.environ["MSYS2_ARG_CONV_EXCL"] = "*"
    try:
        summary = build_summary(
            output_root,
            arguments.completion,
            arguments.baseline_root,
            arguments.image,
            no_lsan=arguments.no_lsan,
            lsan_failure_evidence=(
                arguments.lsan_failure_evidence
                or ROOT / f".cache/linux-314-arm64-{arguments.sanitizer_compiler}-sanitizer-verification-v3/summary.json"
            ) if arguments.no_lsan else None,
            command_timeout=arguments.command_timeout,
            compiler=arguments.sanitizer_compiler,
        )
        path = output_root / "summary.json"
        atomic_write_json(path, summary)
        _validate_summary(_read_json_object(path), output_root, arguments.completion, arguments.baseline_root)
    except Exception as error:
        atomic_write_json(output_root / "summary.json", _failure_summary(output_root, error, no_lsan=arguments.no_lsan, compiler=arguments.sanitizer_compiler))
        print(f"Arm64 sanitizer verification failed: {error}; see {output_root / 'summary.json'}", file=sys.stderr)
        return 1
    print(json.dumps({"passed": True, "lsan_covered": not arguments.no_lsan, "summary": str(path)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
