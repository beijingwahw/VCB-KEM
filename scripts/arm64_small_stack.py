from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

try:
    from .arm64_native_audit import (
        EXECUTION,
        _command_records,
        _output_files,
        _output_root,
        _require,
        _validate_completion,
    )
    from .build_native import target_id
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
    from .linux_diagnostics import (
        AARCH64_SMALL_STACK_SCOPE,
        DiagnosticsError,
        _container_path,
        _file_record,
        _read_json_object,
        _safe_relative,
        _sha256_and_size,
        _validate_arm64_small_stack,
        _validate_arm64_unsupported_small_stack,
        validate_build_only_compiler,
    )
except ImportError:
    from arm64_native_audit import (
        EXECUTION,
        _command_records,
        _output_files,
        _output_root,
        _require,
        _validate_completion,
    )
    from build_native import target_id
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
    from linux_diagnostics import (
        AARCH64_SMALL_STACK_SCOPE,
        DiagnosticsError,
        _container_path,
        _file_record,
        _read_json_object,
        _safe_relative,
        _sha256_and_size,
        _validate_arm64_small_stack,
        _validate_arm64_unsupported_small_stack,
        validate_build_only_compiler,
    )

SCHEMA = "vcb-kem-arm64-small-stack-verification-v1"
LIMITATIONS = [
    "The original 52/64 KiB contract is not met on this glibc AArch64 runtime; both sizes are rejected before thread creation.",
    "The separate 128/192 KiB scenarios are explicit platform diagnostics, not a substituted original threshold or a minimum-safe-stack result.",
    "PTHREAD_STACK_MIN is a configuration constraint, not stack high-water or worst-case usage evidence.",
    "QEMU execution is functional evidence only, not native hardware, timing or microarchitecture validation.",
    "Native loading occurs on the parent thread; register spills, CPython temporary objects and immutable bytes are not completely wiped.",
    "The parent baseline orchestration timed out and is not completed by this diagnostic.",
    "No Linux PMU result, sanitizer result, release, macOS run, remote CI run or production security certification is claimed.",
]


def _inside_workspace(path: Path, description: str) -> Path:
    resolved = path.expanduser().resolve()
    try:
        resolved.relative_to(ROOT)
    except ValueError as error:
        raise DiagnosticsError(f"{description} escapes the workspace: {path}") from error
    return resolved


def _validate_compiler(root: Path, compiler: str, expected: dict[str, object]) -> dict[str, object]:
    record = validate_build_only_compiler(root, compiler, expected_machine="aarch64")
    target = record["target"]
    _require(target == expected["target"], f"{compiler} target differs from the completion record")
    _require(target["soabi"] == "cpython-314-aarch64-linux-gnu", f"{compiler} SOABI differs")
    _require(target["ext_suffix"] == ".cpython-314-aarch64-linux-gnu.so", f"{compiler} extension suffix differs")
    _require(_sha256_and_size(record["manifest_path"])[0] == expected["manifest_sha256"], f"{compiler} manifest differs")
    _require(_sha256_and_size(record["build_summary_path"])[0] == expected["build_summary_sha256"], f"{compiler} build summary differs")
    _require(record["archive_sha256"] == expected["archive_sha256"], f"{compiler} archive differs")
    _require(record["checks"]["tests"]["tests"] == expected["tests"], f"{compiler} functional test count differs")
    manifest = record["manifest"]
    _require(manifest["release_id"] == expected["release_id"], f"{compiler} release input differs")
    _require(manifest["target_id"] == target_id(target), f"{compiler} target ID differs")
    _require(record["manifest_path"].parent.name == expected["release_id"], f"{compiler} manifest directory differs")
    _require(len(manifest["files"]) == expected["manifest_files_verified"], f"{compiler} manifest file count differs")
    for relative, digest in manifest["files"].items():
        path = _safe_relative(record["manifest_path"].parent, relative, f"{compiler} manifest input")
        _require(_sha256_and_size(path)[0] == digest, f"{compiler} manifest input differs: {relative}")
    expected_artifacts = {module: expected["native"][module]["sha256"] for module in expected["native"]}
    _require(record["artifacts"] == expected_artifacts, f"{compiler} native artifacts differ")
    for module in ("_bch_native", "_pke_native"):
        native = manifest["native_manifests"][module]
        binary = native["binary"]
        _require(native["target"] == target, f"{compiler} {module} target differs")
        _require(native["source"]["path"] == f"src/vcb_kem/{module}.c", f"{compiler} {module} source path differs")
        _require(native["source"]["sha256"] == _sha256_and_size(ROOT / "src" / "vcb_kem" / f"{module}.c")[0], f"{compiler} {module} source differs")
        _require(binary["filename"] == module + target["ext_suffix"], f"{compiler} {module} filename differs")
        _require(binary["filename"] == expected["native"][module]["filename"], f"{compiler} {module} filename binding differs")
        _require(binary["format"] == "ELF" and binary["machine"] == 183 and binary["type"] == 3, f"{compiler} {module} is not AArch64 ELF")
    return record


def _baseline(completion_path: Path, baseline_root: Path) -> dict[str, object]:
    completion_path = _inside_workspace(completion_path, "completion record")
    baseline_root = _inside_workspace(baseline_root, "baseline root")
    completion = _read_json_object(completion_path)
    _validate_completion(completion)
    return {
        "root": baseline_root,
        "completion_path": completion_path,
        "completion": completion,
        "compilers": {
            compiler: _validate_compiler(baseline_root / compiler, compiler, completion["compilers"][compiler])
            for compiler in COMPILERS
        },
    }


def _docker_arguments(output_root: Path, baseline_root: Path, image: str, archive: Path, compiler: str, platform_sizes: bool) -> list[str]:
    report = "platform-128-192.json" if platform_sizes else "original-52-64.json"
    command = [
        "python", "/work/analysis/small_stack.py", "--archive",
        _container_path("/baseline", baseline_root, archive), "--output", f"/out/{compiler}/{report}",
    ]
    if platform_sizes:
        command.append("--platform-sizes")
    return [
        "docker", "run", "--rm", "--pull=never", "--platform=linux/arm64", "--network", "none",
        "--env", "PYTHONDONTWRITEBYTECODE=1", "--env", "HOME=/tmp", "--workdir", "/work",
        "--mount", f"type=bind,source={ROOT},target=/work,readonly",
        "--mount", f"type=bind,source={baseline_root},target=/baseline,readonly",
        "--mount", f"type=bind,source={output_root},target=/out",
        image, *command,
    ]


def _command(commands: list[dict[str, object]], name: str) -> dict[str, object]:
    matches = [record for record in commands if record.get("name") == name]
    _require(len(matches) == 1, f"command evidence is missing or duplicated: {name}")
    return dict(matches[0])


def _compiler_evidence(baseline: dict[str, object], output_root: Path, commands: list[dict[str, object]], compiler: str) -> dict[str, object]:
    original_path = output_root / compiler / "original-52-64.json"
    platform_path = output_root / compiler / "platform-128-192.json"
    _validate_arm64_unsupported_small_stack(original_path, baseline, compiler)
    _validate_arm64_small_stack(platform_path, baseline, compiler)
    record = baseline["compilers"][compiler]
    return {
        "target": record["target"],
        "archive_sha256": record["archive_sha256"],
        "artifacts": record["artifacts"],
        "original_52_64_kib": {
            "status": "not-covered-pthread-minimum",
            "acceptance_met": False,
            "report": _file_record(original_path, ROOT),
            "command": _command(commands, f"original-52-64-{compiler}"),
        },
        "platform_128_192_kib": {
            "status": "completed",
            "acceptance_scope": AARCH64_SMALL_STACK_SCOPE,
            "report": _file_record(platform_path, ROOT),
            "command": _command(commands, f"platform-128-192-{compiler}"),
        },
    }


def _summary(baseline: dict[str, object], output_root: Path, commands: list[dict[str, object]], image: dict[str, object]) -> dict[str, object]:
    completion_path = baseline["completion_path"]
    completion = baseline["completion"]
    return {
        "schema": SCHEMA,
        "kind": "diagnostic-not-a-release",
        "created_utc": utc_now(),
        "status": "completed-supported-scope-original-sizes-unsupported",
        "passed": True,
        "original_52_64_kib_acceptance_met": False,
        "platform_supported_checks_passed": True,
        "release_eligible": False,
        "release_published": False,
        "security_certification": False,
        "cycle_measurements": "not-run",
        "stack_high_water_proof": False,
        "execution": dict(EXECUTION),
        "limitations": list(LIMITATIONS),
        "tool": {"path": "scripts/arm64_small_stack.py", "sha256": _sha256_and_size(Path(__file__))[0]},
        "baseline": {
            "root": baseline["root"].relative_to(ROOT).as_posix(),
            "completion": _file_record(completion_path, ROOT),
            "full_orchestration_completed": False,
            "status": completion["status"],
        },
        "toolchain_image": {
            "id": image["Id"], "Architecture": image["Architecture"], "Os": image["Os"],
            "RepoDigests": image.get("RepoDigests", []), "RepoTags": image.get("RepoTags", []),
        },
        "inputs": {
            compiler: {
                "archive": _file_record(baseline["compilers"][compiler]["archive_path"], ROOT),
                "native": {
                    module: _file_record(baseline["compilers"][compiler]["native"][module]["path"], ROOT)
                    for module in ("_bch_native", "_pke_native")
                },
            }
            for compiler in COMPILERS
        },
        "compilers": {
            compiler: _compiler_evidence(baseline, output_root, commands, compiler)
            for compiler in COMPILERS
        },
        "commands": list(commands),
        "output_files": _output_files(output_root),
    }


def _validate_summary(summary: dict[str, object], output_root: Path, completion_path: Path, baseline_root: Path) -> None:
    _require(summary.get("schema") == SCHEMA and summary.get("passed") is True, "small-stack verification did not pass")
    _require(summary.get("status") == "completed-supported-scope-original-sizes-unsupported", "small-stack status differs")
    _require(summary.get("kind") == "diagnostic-not-a-release", "small-stack kind is not diagnostic")
    _require(summary.get("original_52_64_kib_acceptance_met") is False, "original stack acceptance was promoted")
    _require(summary.get("platform_supported_checks_passed") is True, "platform scenarios are incomplete")
    _require(summary.get("release_eligible") is False and summary.get("release_published") is False, "small-stack evidence claims a release")
    _require(summary.get("security_certification") is False and summary.get("stack_high_water_proof") is False, "small-stack claims safety proof")
    _require(summary.get("cycle_measurements") == "not-run", "small-stack claims cycle measurements")
    _require(summary.get("execution") == EXECUTION and summary.get("limitations") == LIMITATIONS, "small-stack limitations differ")
    _require(summary.get("tool") == {"path": "scripts/arm64_small_stack.py", "sha256": _sha256_and_size(Path(__file__))[0]}, "small-stack orchestrator differs")
    baseline = _baseline(completion_path, baseline_root)
    completion = baseline["completion"]
    _require(summary["baseline"] == {
        "root": baseline["root"].relative_to(ROOT).as_posix(),
        "completion": _file_record(completion_path, ROOT),
        "full_orchestration_completed": False,
        "status": completion["status"],
    }, "small-stack baseline binding differs")
    _require(summary["toolchain_image"]["id"] == completion["toolchain_image"]["id"], "small-stack toolchain differs")
    _require(summary["toolchain_image"]["Architecture"] == "arm64" and summary["toolchain_image"]["Os"] == "linux", "small-stack image is not Linux Arm64")
    commands = summary.get("commands")
    _require(commands == _command_records(output_root / "commands.jsonl"), "small-stack command records differ")
    names = {"toolchain-image-inspect"} | {f"{scope}-{compiler}" for compiler in COMPILERS for scope in ("original-52-64", "platform-128-192")}
    _require(len(commands) == len(names) and {record["name"] for record in commands} == names, "small-stack command set differs")
    for record in commands:
        expected = 1 if record["name"].startswith("original-52-64-") else 0
        _require(record["returncode"] == expected and record["expected_returncodes"] == [expected], f"unexpected command result: {record['name']}")
    _require(summary["compilers"] == {compiler: _compiler_evidence(baseline, output_root, commands, compiler) for compiler in COMPILERS}, "small-stack compiler evidence differs")
    expected_inputs = {
        compiler: {
            "archive": _file_record(baseline["compilers"][compiler]["archive_path"], ROOT),
            "native": {module: _file_record(baseline["compilers"][compiler]["native"][module]["path"], ROOT) for module in ("_bch_native", "_pke_native")},
        }
        for compiler in COMPILERS
    }
    _require(summary["inputs"] == expected_inputs, "small-stack inputs differ")
    _require(summary["output_files"] == _output_files(output_root), "small-stack output files differ")


def build_summary(output_root: Path, completion_path: Path, baseline_root: Path, image: str | None = None) -> dict[str, object]:
    output_root = _output_root(output_root)
    baseline = _baseline(completion_path, baseline_root)
    _require(
        not output_root.is_relative_to(baseline["root"])
        and not baseline["root"].is_relative_to(output_root),
        "small-stack output root overlaps the baseline",
    )
    image = image or baseline["completion"]["toolchain_image"]["id"]
    _require(image == baseline["completion"]["toolchain_image"]["id"], "toolchain differs from the completion record")
    runner = CommandRunner(output_root)
    inspected = one_inspected_image(parse_json_output(runner.run("toolchain-image-inspect", ["docker", "image", "inspect", image]), "toolchain image inspect"))
    _require(inspected.get("Id") == image and inspected.get("Architecture") == "arm64" and inspected.get("Os") == "linux", "toolchain is not the bound Linux Arm64 image")
    for compiler in COMPILERS:
        archive = baseline["compilers"][compiler]["archive_path"]
        for platform_sizes, expected in ((False, (1,)), (True, (0,))):
            name = f"{'platform-128-192' if platform_sizes else 'original-52-64'}-{compiler}"
            runner.run(name, _docker_arguments(output_root, baseline["root"], image, archive, compiler, platform_sizes), expected_returncodes=expected)
    return _summary(baseline, output_root, runner.records, inspected)


def _failure_summary(output_root: Path, error: Exception) -> dict[str, object]:
    return {
        "schema": SCHEMA, "kind": "diagnostic-not-a-release", "created_utc": utc_now(),
        "status": "failed", "passed": False, "original_52_64_kib_acceptance_met": False,
        "platform_supported_checks_passed": False, "release_eligible": False, "release_published": False,
        "security_certification": False, "cycle_measurements": "not-run", "stack_high_water_proof": False,
        "execution": dict(EXECUTION), "limitations": list(LIMITATIONS),
        "tool": {"path": "scripts/arm64_small_stack.py", "sha256": _sha256_and_size(Path(__file__))[0]},
        "errors": {"type": type(error).__name__, "message": str(error)},
        "commands": _command_records(output_root / "commands.jsonl"),
        "output_files": _output_files(output_root),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--completion", type=Path, default=ROOT / ".cache/linux-314-arm64-trixie-baseline-completion.json")
    parser.add_argument("--baseline-root", type=Path, default=ROOT / ".cache/linux-314-arm64-trixie-baseline")
    parser.add_argument("--output-root", type=Path, default=ROOT / ".cache/linux-314-arm64-small-stack-verification-v1")
    parser.add_argument("--image")
    arguments = parser.parse_args(argv)
    try:
        output_root = _output_root(arguments.output_root)
    except (BaselineError, DiagnosticsError) as error:
        print(str(error), file=sys.stderr)
        return 2
    if os.name == "nt":
        os.environ["MSYS2_ARG_CONV_EXCL"] = "*"
    try:
        summary = build_summary(output_root, arguments.completion, arguments.baseline_root, arguments.image)
        path = output_root / "summary.json"
        atomic_write_json(path, summary)
        _validate_summary(_read_json_object(path), output_root, arguments.completion, arguments.baseline_root)
    except Exception as error:
        atomic_write_json(output_root / "summary.json", _failure_summary(output_root, error))
        print(f"Arm64 small-stack verification failed: {error}; see {output_root / 'summary.json'}", file=sys.stderr)
        return 1
    print(json.dumps({"passed": True, "original_52_64_kib_acceptance_met": False, "summary": str(path)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
