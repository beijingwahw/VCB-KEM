from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import sys

try:
    from .linux_baseline import (
        COMPILERS,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )
    from .build_native import target_id
    from .linux_diagnostics import (
        DiagnosticsError,
        _container_path,
        _file_record,
        _read_json_object,
        _sha256_and_size,
        _validate_native_audit,
    )
except ImportError:
    from linux_baseline import (
        COMPILERS,
        ROOT,
        BaselineError,
        CommandRunner,
        atomic_write_json,
        one_inspected_image,
        parse_json_output,
        utc_now,
    )
    from build_native import target_id
    from linux_diagnostics import (
        DiagnosticsError,
        _container_path,
        _file_record,
        _read_json_object,
        _sha256_and_size,
        _validate_native_audit,
    )

MODULES = ("_bch_native", "_pke_native")
SCHEMA = "vcb-kem-arm64-native-audit-verification-v1"
LEGACY_SMALL_STACK = "not-run-arm64-ctypes-abi-unsupported"
SMALL_STACK = "not-run-in-this-audit-slice"
LEGACY_LIMITATIONS = [
    "QEMU functional audit only; not native hardware timing or microarchitecture validation.",
    "Parent build orchestration timed out; this audit does not rewrite or complete that record.",
    "Small-stack ABI remains x86-64 only in this slice.",
    "DWARF and source-line correlation is not a complete machine information-flow proof.",
    "Merged cleanups may lack exact call-line or inline-frame evidence; no-return paths are not erase-on-abort evidence.",
    "Local source and machine diagnostics are not constant-time, complete memory-safety or production certification.",
    "Remote CI, macOS, other microarchitectures and native Arm64 hardware are not covered by this summary.",
]
LIMITATIONS = [
    "QEMU functional audit only; not native hardware timing or microarchitecture validation.",
    "Parent build orchestration timed out; this audit does not rewrite or complete that record.",
    "Small-stack verification is a separate diagnostic and is not run by this audit slice.",
    "DWARF and source-line correlation is not a complete machine information-flow proof.",
    "Merged cleanups may lack exact call-line or inline-frame evidence; no-return paths are not erase-on-abort evidence.",
    "Local source and machine diagnostics are not constant-time, complete memory-safety or production certification.",
    "Remote CI, macOS, other microarchitectures and native Arm64 hardware are not covered by this summary.",
]
EXECUTION = {
    "functional_evidence_only": True,
    "microarchitecture_validation": False,
    "mode": "qemu-emulation-on-x86_64",
    "native_hardware": False,
    "native_timing": False,
    "platform": "linux/arm64",
}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise DiagnosticsError(message)


def _output_root(path: Path) -> Path:
    resolved = path.resolve()
    try:
        resolved.relative_to(ROOT)
    except ValueError as exception:
        raise DiagnosticsError(f"output root escapes the workspace: {path}") from exception
    if resolved.exists() and any(resolved.iterdir()):
        raise DiagnosticsError(f"output root must be empty or absent: {resolved}")
    return resolved


def _validate_completion(completion: dict[str, object]) -> None:
    _require(completion.get("full_baseline_orchestration_completed") is False, "parent orchestration must remain incomplete")
    _require(completion.get("functional_evidence_complete") is True, "functional evidence is incomplete")
    _require(completion.get("status") == "artifacts-verified-parent-timed-out", "unexpected parent completion status")
    _require(completion.get("parent_summary", {}).get("not_rewritten") is True, "parent summary was rewritten")
    _require(completion.get("parent_summary", {}).get("status_at_capture") == "running", "parent was not still running")
    _require(completion.get("independent_archive_self_tests") == {"gcc": True, "clang": True}, "archive self-tests are incomplete")
    _require(completion.get("release_eligible") is False and completion.get("release_published") is False, "completion record claims a release")
    _require(isinstance(completion.get("compilers"), dict), "compiler inputs are missing")
    _require(set(completion["compilers"]) == set(COMPILERS), "unexpected compiler set")
    for compiler in COMPILERS:
        record = completion["compilers"][compiler]
        target = record["target"]
        _require(target["platform"] == "linux-aarch64" and target["machine"] == "aarch64", "target is not AArch64")
        _require(target["pointer_bits"] == 64 and target["byteorder"] == "little", "target ABI is not little-endian 64-bit")
        _require(target["cache_tag"] == "cpython-314" and target["gil_disabled"] is False, "unexpected target runtime")
        _require(set(record["native"]) == set(MODULES), f"{compiler} native inputs are incomplete")
        for module in MODULES:
            _require(record["native"][module]["machine"] == 183, f"{compiler} {module} is not AArch64 ELF")


def _validate_report(report: dict[str, object], compiler: str, completion: dict[str, object]) -> None:
    expected_tool = {"path": "analysis/native_dwarf.py", "sha256": _sha256_and_size(ROOT / "analysis" / "native_dwarf.py")[0]}
    expected_target = completion["compilers"][compiler]["target"]
    expected_artifacts = {module: completion["compilers"][compiler]["native"][module]["sha256"] for module in MODULES}
    _require(report.get("artifacts") == expected_artifacts, f"{compiler} artifact hashes differ")
    _require(set(report.get("machine_code", {})) == set(MODULES), f"{compiler} machine report is incomplete")
    for module in MODULES:
        metadata = report["provenance"]["modules"][module]
        machine = report["machine_code"][module]
        artifact = expected_artifacts[module]
        _require(metadata["target"] == expected_target, f"{compiler} {module} target ABI differs")
        _require(metadata["source"]["path"] == f"src/vcb_kem/{module}.c", f"{compiler} {module} source path differs")
        _require(metadata["source"]["sha256"] == _sha256_and_size(ROOT / "src" / "vcb_kem" / f"{module}.c")[0], f"{compiler} {module} source differs")
        _require(metadata["binary"]["machine"] == 183 and metadata["binary"]["sha256"] == artifact, f"{compiler} {module} ELF binding failed")
        _require(metadata["loaded_binary"]["sha256"] == artifact, f"{compiler} {module} loaded binary differs")
        _require(machine["passed"] is True, f"{compiler} {module} machine audit failed")
        _require(machine["binary"]["sha256"] == artifact, f"{compiler} {module} disassembled binary differs")
        _require(machine["architecture"] == {"passed": True, "expected": "aarch64", "disassembler": "aarch64"}, f"{compiler} {module} architecture differs")
        _require(report["source_analysis"][module]["violations"] == [], f"{compiler} {module} source violations remain")
        _require(machine["violations"] == [], f"{compiler} {module} machine violations remain")
        forbidden = {"unmapped", "unclassified_external_line", "unclassified_source_branch", "branch_on_secret_data_line", "secret_source_control"}
        _require(all(branch.get("classification") not in forbidden for branch in machine["conditional_branches"]), f"{compiler} {module} has an unclassified or secret branch")
        dwarf = machine["dwarf_stack_cleanup"]
        _require(dwarf["tool"] == expected_tool, f"{compiler} {module} DWARF tool differs")
        required = {tuple(item) for item in dwarf["required"]}
        if required:
            _require(dwarf["available"] is True and dwarf["passed"] is True, f"{compiler} {module} DWARF audit is incomplete")
            _require(dwarf.get("unresolved") == [], f"{compiler} {module} DWARF evidence is unresolved")
        evidence = {
            (item["function"], item["line"], item["target"])
            for item in machine["secure_zero_evidence"]
            if item.get("dwarf_stack_cleanup") is not None
        }
        _require(evidence == required, f"{compiler} {module} cleanup evidence set differs")
        for item in machine["secure_zero_evidence"]:
            _require(item["passed"] is True, f"{compiler} {module} cleanup is unconfirmed")
        for function, line, target in required:
            proof = next(item["dwarf_stack_cleanup"] for item in machine["secure_zero_evidence"] if (item["function"], item["line"], item["target"]) == (function, line, target))
            _require(proof["passed"] is True and proof["exact_call_line_mapping"] is False, f"{compiler} {module} cleanup attribution is invalid")
            _require(proof["type_size"] > 0 and proof["store_addresses"] and proof["methods"], f"{compiler} {module} cleanup coverage is incomplete")
            mapped = machine["source_line_map"][str(line)]
            _require(mapped["mapping"] == "DWARF-stack-cleanup" and mapped["exact"] is False, f"{compiler} {module} cleanup line mapping is invalid")
            if "shared_path" in proof:
                shared = proof["shared_path"]
                _require(shared["normal_return_paths_reach_cleanup"] is True, f"{compiler} {module} normal cleanup path is unproven")
                _require(shared["noreturn_paths"] == "excluded-only-exact-assert-and-stack-fail", f"{compiler} {module} no-return path scope differs")


def _command_records(path: Path) -> list[dict[str, object]]:
    if not path.is_file():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def _output_files(output_root: Path) -> dict[str, dict[str, object]]:
    return {
        path.relative_to(output_root).as_posix(): _file_record(path, ROOT)
        for path in sorted(output_root.rglob("*"))
        if path.is_file() and path.name != "summary.json"
    }


def _validate_summary(summary: dict[str, object], output_root: Path) -> None:
    _require(summary.get("schema") == SCHEMA and summary.get("status") == "completed" and summary.get("passed") is True, "summary is not a passing verification")
    _require(summary.get("kind") == "diagnostic-not-a-release", "summary kind is not diagnostic")
    _require(summary.get("release_eligible") is False and summary.get("release_published") is False, "summary claims a release")
    _require(summary.get("cycle_measurements") == "not-run" and summary.get("security_certification") is False, "summary claims timing or certification")
    _require(summary.get("execution") == EXECUTION, "execution scope differs")
    _require(
        (summary.get("limitations"), summary.get("small_stack"))
        in ((LIMITATIONS, SMALL_STACK), (LEGACY_LIMITATIONS, LEGACY_SMALL_STACK)),
        "summary limitations or small-stack scope differs",
    )
    commands = summary.get("commands", [])
    _require({record["name"] for record in commands} == {"toolchain-image-inspect", "native-audit-gcc", "native-audit-clang"}, "command evidence is incomplete")
    _require(all(record["returncode"] == 0 for record in commands), "a verification command failed")
    _require(summary["baseline"]["full_orchestration_completed"] is False, "summary completes the timed-out parent")
    completion_path = ROOT / summary["baseline"]["completion"]["path"]
    completion = _read_json_object(completion_path)
    _validate_completion(completion)
    _require(summary["baseline"]["completion"] == _file_record(completion_path, ROOT), "completion input differs")
    _require(summary["toolchain_image"]["id"] == completion["toolchain_image"]["id"], "toolchain image differs")
    _require(set(summary["compilers"]) == set(COMPILERS), "summary compiler set differs")
    for compiler in COMPILERS:
        record = summary["compilers"][compiler]
        report_path = output_root / compiler / "native-audit.json"
        _require(record["report"] == _file_record(report_path, ROOT), f"{compiler} report binding differs")
        _require(record["target"] == completion["compilers"][compiler]["target"], f"{compiler} summary target differs")
        _require(record["archive_sha256"] == completion["compilers"][compiler]["archive_sha256"], f"{compiler} archive input differs")
        expected_artifacts = {module: completion["compilers"][compiler]["native"][module]["sha256"] for module in MODULES}
        _require(record["artifacts"] == expected_artifacts, f"{compiler} summary artifacts differ")
        report = _validate_native_audit(report_path, {"compilers": {compiler: {"artifacts": expected_artifacts, "archive_sha256": record["archive_sha256"]}}}, compiler)
        _validate_report(report, compiler, completion)
    output_files = summary.get("output_files", {})
    _require(output_files == _output_files(output_root), "summary output file set or hashes differ")


def _audit_arguments(output_root: Path, baseline_root: Path, archive: Path, image: str, compiler: str) -> list[str]:
    return [
        "docker", "run", "--rm", "--pull=never", "--platform=linux/arm64", "--network", "none",
        "--env", "PYTHONDONTWRITEBYTECODE=1", "--env", "HOME=/tmp", "--workdir", "/work",
        "--mount", f"type=bind,source={ROOT},target=/work,readonly",
        "--mount", f"type=bind,source={baseline_root},target=/baseline,readonly",
        "--mount", f"type=bind,source={output_root},target=/out",
        image, "python", "/work/analysis/native_audit.py",
        "--archive", _container_path("/baseline", baseline_root, archive),
        "--output", f"/out/{compiler}/native-audit.json",
        "--disassembly-dir", f"/out/{compiler}/disassembly",
    ]


def build_summary(output_root: Path, completion_path: Path, baseline_root: Path, image: str | None = None) -> dict[str, object]:
    output_root = _output_root(output_root)
    baseline_root = baseline_root.resolve()
    try:
        baseline_root.relative_to(ROOT)
    except ValueError as exception:
        raise DiagnosticsError(f"baseline root escapes the workspace: {baseline_root}") from exception
    completion = _read_json_object(completion_path)
    _validate_completion(completion)
    expected_image = completion["toolchain_image"]["id"]
    if image is not None and image != expected_image:
        raise DiagnosticsError("toolchain image differs from the functional completion record")
    image = expected_image
    runner = CommandRunner(output_root)
    inspect = one_inspected_image(parse_json_output(
        runner.run("toolchain-image-inspect", ["docker", "image", "inspect", image]),
        "toolchain image inspect",
    ))
    _require(inspect.get("Id") == image, "inspected image ID differs")
    _require(inspect.get("Architecture") == "arm64" and inspect.get("Os") == "linux", "toolchain is not Linux Arm64")
    summaries = {}
    for compiler in COMPILERS:
        record = completion["compilers"][compiler]
        target = record["target"]
        native_target_id = target_id(target)
        archive = baseline_root / compiler / "baselines" / native_target_id / record["release_id"] / "vcb-kem.pyz"
        _require(archive.is_file(), f"{compiler} archive is missing: {archive}")
        artifacts = {module: record["native"][module]["sha256"] for module in MODULES}
        baseline = {"compilers": {compiler: {"artifacts": artifacts, "archive_sha256": record["archive_sha256"]}}}
        runner.run(f"native-audit-{compiler}", _audit_arguments(output_root, baseline_root, archive, image, compiler))
        report_path = output_root / compiler / "native-audit.json"
        _validate_native_audit(report_path, baseline, compiler)
        report = _read_json_object(report_path)
        _validate_report(report, compiler, completion)
        summaries[compiler] = {
            "target": target,
            "release_id": record["release_id"],
            "archive_sha256": record["archive_sha256"],
            "artifacts": artifacts,
            "report": _file_record(report_path, ROOT),
            "source_violations": {module: len(report["source_analysis"][module]["violations"]) for module in MODULES},
            "machine_violations": {module: len(report["machine_code"][module]["violations"]) for module in MODULES},
            "conditional_branches": {
                module: dict(Counter(branch["classification"] for branch in report["machine_code"][module]["conditional_branches"]))
                for module in MODULES
            },
            "dwarf_required": {
                module: len(report["machine_code"][module]["dwarf_stack_cleanup"]["required"])
                for module in MODULES
            },
        }
    summary = {
        "schema": SCHEMA,
        "kind": "diagnostic-not-a-release",
        "created_utc": utc_now(),
        "status": "completed",
        "passed": True,
        "release_eligible": False,
        "release_published": False,
        "security_certification": False,
        "cycle_measurements": "not-run",
        "small_stack": SMALL_STACK,
        "execution": dict(EXECUTION),
        "limitations": list(LIMITATIONS),
        "baseline": {
            "completion": _file_record(completion_path, ROOT),
            "full_orchestration_completed": completion["full_baseline_orchestration_completed"],
            "status": completion["status"],
            "parent_summary": completion["parent_summary"],
        },
        "toolchain_image": {
            "id": image,
            "Architecture": inspect["Architecture"],
            "Os": inspect["Os"],
            "RepoDigests": inspect.get("RepoDigests", []),
            "RepoTags": inspect.get("RepoTags", []),
        },
        "inputs": {
            compiler: {
                "target": completion["compilers"][compiler]["target"],
                "release_id": completion["compilers"][compiler]["release_id"],
                "archive_sha256": completion["compilers"][compiler]["archive_sha256"],
                "artifacts": summaries[compiler]["artifacts"],
            }
            for compiler in COMPILERS
        },
        "compilers": summaries,
        "commands": list(runner.records),
        "output_files": _output_files(output_root),
    }
    _validate_summary(summary, output_root)
    return summary


def _failure_summary(output_root: Path, completion_path: Path, error: Exception) -> dict[str, object]:
    failure = {
        "schema": SCHEMA,
        "kind": "diagnostic-not-a-release",
        "created_utc": utc_now(),
        "status": "failed",
        "passed": False,
        "release_eligible": False,
        "release_published": False,
        "security_certification": False,
        "cycle_measurements": "not-run",
        "small_stack": SMALL_STACK,
        "execution": dict(EXECUTION),
        "limitations": list(LIMITATIONS),
        "errors": {"type": type(error).__name__, "message": str(error)},
        "commands": _command_records(output_root / "commands.jsonl"),
        "output_files": _output_files(output_root),
    }
    if completion_path.is_file():
        try:
            completion = _read_json_object(completion_path)
        except (OSError, UnicodeError, json.JSONDecodeError, DiagnosticsError):
            completion = None
        if completion is None:
            return failure
        failure["baseline"] = {
            "completion": _file_record(completion_path, ROOT),
            "full_orchestration_completed": completion.get("full_orchestration_completed"),
            "status": completion.get("status"),
            "parent_summary": completion.get("parent_summary"),
        }
    return failure


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Arm64 native audits without producing a release")
    parser.add_argument("--completion", type=Path, default=ROOT / ".cache" / "linux-314-arm64-trixie-baseline-completion.json")
    parser.add_argument("--baseline-root", type=Path, default=ROOT / ".cache" / "linux-314-arm64-trixie-baseline")
    parser.add_argument("--output-root", type=Path, default=ROOT / ".cache" / "linux-314-arm64-native-audit-verification-v1")
    parser.add_argument("--image", help="optional expected toolchain image ID; must match the completion record")
    args = parser.parse_args(argv)
    try:
        output_root = _output_root(args.output_root)
    except (BaselineError, DiagnosticsError) as error:
        print(str(error), file=sys.stderr)
        return 2
    if os.name == "nt":
        os.environ["MSYS2_ARG_CONV_EXCL"] = "*"
    try:
        summary = build_summary(output_root, args.completion, args.baseline_root, args.image)
        summary_path = output_root / "summary.json"
        atomic_write_json(summary_path, summary)
        actual = _read_json_object(summary_path)
        _validate_summary(actual, output_root)
    except Exception as error:
        failure = _failure_summary(output_root, args.completion, error)
        atomic_write_json(output_root / "summary.json", failure)
        print(f"Arm64 audit verification failed: {error}; see {output_root / 'summary.json'}", file=sys.stderr)
        return 1
    print(json.dumps({"passed": True, "summary": str(summary_path)}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
