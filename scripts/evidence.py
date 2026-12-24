from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import tempfile

CONTEXT_SCHEMA = "vcb-release-evidence-context-v2"
LEGACY_CONTEXT_SCHEMA = "vcb-release-evidence-context-v1"
SOURCE_SNAPSHOT_SCHEMA = "vcb-build-source-snapshot-v2"
LEGACY_SOURCE_SNAPSHOT_SCHEMA = "vcb-build-source-snapshot-v1"
CONTEXT_PATH = "evidence/context.json"
SOURCE_SNAPSHOT_PATH = "evidence/source-snapshot.json"
SANITIZED_ARCHIVE_PATH = "sanitized/vcb-kem.pyz"
MODULES = ("_bch_native", "_pke_native")
TOOLS = {
    "native_audit": "analysis/native_audit.py",
    "small_stack": "analysis/small_stack.py",
    "release_timing": "analysis/release_timing.py",
}
REPORT_PATHS = {
    "native_audit": "evidence/native-audit.json",
    "cycle_measurements": "evidence/cpu-cycles.json",
    "small_stack": "evidence/small-stack.json",
}
FUNCTIONAL_CHECKS = ("tests", "self_test", "cold_load")
RELEASE_CHECKS = (*FUNCTIONAL_CHECKS, *REPORT_PATHS)
CONTEXT_FIELDS = {
    "schema", "run_id", "source_snapshot", "archive", "native",
    "tools", "toolchain", "abi",
}
SANITIZED_CONTEXT_FIELDS = CONTEXT_FIELDS | {
    "artifact_relationship", "release_context_sha256", "release_acceptance",
    "release_binary_substitute", "memory_safety_certification",
    "constant_time_certification",
}


def sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def _canonical(document: object) -> bytes:
    return json.dumps(
        document, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def context_sha256(context: dict[str, object]) -> str:
    return sha256(_canonical(context))


def snapshot_sha256(files: dict[str, str]) -> str:
    return context_sha256(files)  # type: ignore[arg-type]


def _object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = {}
    for name, value in pairs:
        if name in result:
            raise RuntimeError(f"duplicate JSON object key in evidence: {name}")
        result[name] = value
    return result


def read_json(path: Path) -> tuple[dict[str, object], bytes]:
    raw = path.read_bytes()
    try:
        document = json.loads(
            raw,
            object_pairs_hook=_object,
            parse_constant=lambda value: (_ for _ in ()).throw(
                ValueError(f"invalid JSON number: {value}")
            ),
        )
    except (UnicodeDecodeError, ValueError) as error:
        raise RuntimeError(f"invalid evidence JSON: {path}: {error}") from error
    if not isinstance(document, dict):
        raise RuntimeError(f"evidence JSON must be an object: {path}")
    return document, raw


def _atomic_json(path: Path, document: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{path.name}-", dir=path.parent)
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(json.dumps(
                document, indent=2, ensure_ascii=False, allow_nan=False,
            ).encode("utf-8") + b"\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def _hash(value: object, description: str) -> str:
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value):
        raise RuntimeError(f"{description} must be a lowercase SHA-256 digest")
    return value


def _relative(value: object, description: str) -> str:
    if not isinstance(value, str) or "\\" in value or "\0" in value:
        raise RuntimeError(f"unsafe {description}")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or not path.parts or value != path.as_posix():
        raise RuntimeError(f"unsafe {description}")
    return value


def _file(root: Path, value: str, description: str) -> Path:
    relative = _relative(value, description)
    candidate = root.joinpath(*PurePosixPath(relative).parts)
    if candidate.is_symlink() or not candidate.is_file():
        raise RuntimeError(f"{description} is not a regular file: {value}")
    resolved = candidate.resolve(strict=True)
    if not resolved.is_relative_to(root.resolve(strict=True)):
        raise RuntimeError(f"{description} escapes the candidate: {value}")
    return resolved


def _record(value: object, description: str) -> dict[str, object]:
    if not isinstance(value, dict) or set(value) != {"path", "sha256"}:
        raise RuntimeError(f"invalid {description} file binding")
    _relative(value["path"], f"{description} path")
    _hash(value["sha256"], f"{description} SHA-256")
    return value


def _validate_abi(value: object) -> dict[str, object]:
    if not isinstance(value, dict):
        raise RuntimeError("evidence ABI must be an object")
    for name in ("implementation", "cache_tag", "soabi", "ext_suffix", "platform", "machine", "byteorder"):
        if not isinstance(value.get(name), str) or not value[name]:
            raise RuntimeError(f"evidence ABI is missing {name}")
    if type(value.get("pointer_bits")) is not int or value["pointer_bits"] <= 0:
        raise RuntimeError("evidence ABI has an invalid pointer width")
    if type(value.get("python_version")) is not list or not value["python_version"]:
        raise RuntimeError("evidence ABI has an invalid Python version")
    for name in ("debug", "gil_disabled"):
        if type(value.get(name)) is not bool:
            raise RuntimeError(f"evidence ABI is missing {name}")
    return value


def _validate_context(context: object, archive_path: str) -> dict[str, object]:
    if isinstance(context, dict) and context.get("schema") == LEGACY_CONTEXT_SCHEMA:
        raise RuntimeError("v1 evidence is historical-only and cannot satisfy v2 acceptance")
    if not isinstance(context, dict) or set(context) != CONTEXT_FIELDS:
        raise RuntimeError("new acceptance requires the complete v2 evidence context")
    if context.get("schema") != CONTEXT_SCHEMA:
        raise RuntimeError("unsupported evidence context; new acceptance requires v2")
    run_id = context.get("run_id")
    if not isinstance(run_id, str) or not re.fullmatch(r"[0-9a-f]{32}", run_id):
        raise RuntimeError("evidence context has an invalid run_id")
    source = context.get("source_snapshot")
    if not isinstance(source, dict) or set(source) != {"path", "sha256", "snapshot_sha256"}:
        raise RuntimeError("evidence context has an invalid source snapshot binding")
    if source.get("path") != SOURCE_SNAPSHOT_PATH:
        raise RuntimeError("evidence source snapshot has an unexpected location")
    _hash(source.get("sha256"), "source snapshot file SHA-256")
    _hash(source.get("snapshot_sha256"), "source snapshot content SHA-256")
    archive = _record(context.get("archive"), "release archive")
    if archive["path"] != archive_path:
        raise RuntimeError("evidence archive has an unexpected location")
    abi = _validate_abi(context.get("abi"))
    native = context.get("native")
    toolchain = context.get("toolchain")
    tools = context.get("tools")
    if not isinstance(native, dict) or set(native) != set(MODULES):
        raise RuntimeError("evidence context must bind exactly both native modules")
    if not isinstance(toolchain, dict) or set(toolchain) != set(MODULES):
        raise RuntimeError("evidence context must bind exactly both native toolchains")
    if not isinstance(tools, dict) or set(tools) != set(TOOLS):
        raise RuntimeError("evidence context must bind every release analysis tool")
    python_ids = set()
    for module in MODULES:
        record = native[module]
        fields = {"manifest", "binary", "python_sha256", "target", "compiler"}
        if not isinstance(record, dict) or set(record) != fields:
            raise RuntimeError(f"invalid native evidence binding: {module}")
        manifest = _record(record["manifest"], f"{module} manifest")
        binary = _record(record["binary"], f"{module} binary")
        if manifest["path"] != f"{module}.json" or PurePosixPath(binary["path"]).name != binary["path"]:
            raise RuntimeError(f"native evidence has an unexpected location: {module}")
        python_ids.add(_hash(record["python_sha256"], f"{module} Python source binding"))
        if record["target"] != abi or not isinstance(record["compiler"], dict) or not record["compiler"]:
            raise RuntimeError(f"native ABI/toolchain binding is incomplete: {module}")
        if toolchain[module] != record["compiler"]:
            raise RuntimeError(f"native toolchain context differs: {module}")
    if len(python_ids) != 1:
        raise RuntimeError("native modules have different Python source bindings")
    for name, path in TOOLS.items():
        tool = _record(tools[name], name)
        if tool["path"] != path:
            raise RuntimeError(f"analysis tool has an unexpected location: {name}")
    return context


def validate_context(context: object) -> dict[str, object]:
    return _validate_context(context, "vcb-kem.pyz")


def context_reference(context: dict[str, object]) -> dict[str, str]:
    validate_context(context)
    return {
        "schema": CONTEXT_SCHEMA,
        "run_id": context["run_id"],
        "sha256": context_sha256(context),
    }


def bind_check(check: dict[str, object], context: dict[str, object]) -> dict[str, object]:
    return dict(check) | {"evidence_context": context_reference(context)}


def write_source_snapshot(
    stage: Path,
    run_id: str,
    files: dict[str, str],
    scope: str,
) -> dict[str, object]:
    if not re.fullmatch(r"[0-9a-f]{32}", run_id):
        raise RuntimeError("invalid candidate run_id")
    if not files:
        raise RuntimeError("a new candidate source snapshot must not be empty")
    for name, digest in files.items():
        _relative(name, "source snapshot path")
        _hash(digest, f"source snapshot hash for {name}")
    document = {
        "schema": SOURCE_SNAPSHOT_SCHEMA,
        "passed": True,
        "run_id": run_id,
        "snapshot_sha256": snapshot_sha256(files),
        "files": files,
        "scope": scope,
    }
    path = stage / SOURCE_SNAPSHOT_PATH
    if path.exists():
        raise RuntimeError("refusing to overwrite an existing candidate source snapshot")
    _atomic_json(path, document)
    return document


def create_context(stage: Path, workspace: Path, run_id: str) -> dict[str, object]:
    snapshot, snapshot_raw = read_json(stage / SOURCE_SNAPSHOT_PATH)
    if snapshot.get("run_id") != run_id:
        raise RuntimeError("source snapshot and candidate run_id differ")
    native = {}
    toolchain = {}
    abi = None
    for module in MODULES:
        manifest_path = stage / f"{module}.json"
        manifest, manifest_raw = read_json(manifest_path)
        if manifest.get("schema") != "vcb-native-build-v1" or manifest.get("module") != module:
            raise RuntimeError(f"invalid native manifest for evidence context: {module}")
        binary = manifest.get("binary")
        if not isinstance(binary, dict):
            raise RuntimeError(f"native manifest has no binary binding: {module}")
        filename = binary.get("filename")
        if not isinstance(filename, str) or filename != f"{module}{manifest.get('target', {}).get('ext_suffix', '')}":
            raise RuntimeError(f"native manifest has an invalid binary filename: {module}")
        binary_path = stage / filename
        binary_hash = sha256(binary_path.read_bytes())
        if binary.get("sha256") != binary_hash:
            raise RuntimeError(f"native binary differs from its manifest: {module}")
        if abi is None:
            abi = manifest.get("target")
        elif abi != manifest.get("target"):
            raise RuntimeError("native modules have different ABI targets")
        compiler = manifest.get("compiler")
        native[module] = {
            "manifest": {"path": f"{module}.json", "sha256": sha256(manifest_raw)},
            "binary": {"path": filename, "sha256": binary_hash},
            "python_sha256": manifest.get("python_sha256"),
            "target": manifest.get("target"),
            "compiler": compiler,
        }
        toolchain[module] = compiler
    tools = {}
    snapshot_files = snapshot.get("files")
    if not isinstance(snapshot_files, dict):
        raise RuntimeError("source snapshot has no file inventory")
    for name, relative in TOOLS.items():
        raw = _file(workspace, relative, f"{name} tool").read_bytes()
        digest = sha256(raw)
        if snapshot_files.get(relative) != digest:
            raise RuntimeError(f"analysis tool is outside the candidate source snapshot: {name}")
        tools[name] = {"path": relative, "sha256": digest}
    context = {
        "schema": CONTEXT_SCHEMA,
        "run_id": run_id,
        "source_snapshot": {
            "path": SOURCE_SNAPSHOT_PATH,
            "sha256": sha256(snapshot_raw),
            "snapshot_sha256": snapshot.get("snapshot_sha256"),
        },
        "archive": {
            "path": "vcb-kem.pyz",
            "sha256": sha256((stage / "vcb-kem.pyz").read_bytes()),
        },
        "native": native,
        "tools": tools,
        "toolchain": toolchain,
        "abi": abi,
    }
    validate_context(context)
    path = stage / CONTEXT_PATH
    if path.exists():
        raise RuntimeError("refusing to overwrite an existing candidate evidence context")
    _atomic_json(path, context)
    return context


def read_context(stage: Path) -> dict[str, object]:
    context, _ = read_json(stage / CONTEXT_PATH)
    return validate_context(context)


def _validate_source_snapshot(
    stage: Path,
    context: dict[str, object],
) -> tuple[dict[str, object], bytes]:
    document, raw = read_json(stage / SOURCE_SNAPSHOT_PATH)
    fields = {"schema", "passed", "run_id", "snapshot_sha256", "files", "scope"}
    if set(document) != fields or document.get("schema") != SOURCE_SNAPSHOT_SCHEMA:
        raise RuntimeError("new acceptance requires a v2 source snapshot")
    if document.get("passed") is not True or document.get("run_id") != context["run_id"]:
        raise RuntimeError("source snapshot does not belong to this candidate")
    files = document.get("files")
    if not isinstance(files, dict) or not files or not isinstance(document.get("scope"), str):
        raise RuntimeError("source snapshot inventory or scope is missing")
    for name, digest in files.items():
        _relative(name, "source snapshot path")
        _hash(digest, f"source snapshot hash for {name}")
    if document.get("snapshot_sha256") != snapshot_sha256(files):
        raise RuntimeError("source snapshot content digest mismatch")
    binding = context["source_snapshot"]
    if binding["sha256"] != sha256(raw) or binding["snapshot_sha256"] != document["snapshot_sha256"]:
        raise RuntimeError("source snapshot differs from the candidate context")
    return document, raw


def validate_context_files(stage: Path, context: dict[str, object]) -> None:
    validate_context(context)
    snapshot, _ = _validate_source_snapshot(stage, context)
    archive = _file(stage, context["archive"]["path"], "release archive")
    if sha256(archive.read_bytes()) != context["archive"]["sha256"]:
        raise RuntimeError("release archive differs from the evidence context")
    for module in MODULES:
        record = context["native"][module]
        manifest_path = _file(stage, record["manifest"]["path"], f"{module} manifest")
        manifest_raw = manifest_path.read_bytes()
        if sha256(manifest_raw) != record["manifest"]["sha256"]:
            raise RuntimeError(f"native manifest differs from the evidence context: {module}")
        manifest, _ = read_json(manifest_path)
        binary_path = _file(stage, record["binary"]["path"], f"{module} binary")
        if (
            manifest.get("module") != module
            or manifest.get("schema") != "vcb-native-build-v1"
            or manifest.get("target") != context["abi"]
            or manifest.get("compiler") != context["toolchain"][module]
            or manifest.get("python_sha256") != record["python_sha256"]
            or manifest.get("binary", {}).get("filename") != record["binary"]["path"]
            or manifest.get("binary", {}).get("sha256") != record["binary"]["sha256"]
            or sha256(binary_path.read_bytes()) != record["binary"]["sha256"]
        ):
            raise RuntimeError(f"native artifact binding differs from the evidence context: {module}")
    for name, tool in context["tools"].items():
        if snapshot["files"].get(tool["path"]) != tool["sha256"]:
            raise RuntimeError(f"analysis tool differs from the source snapshot: {name}")


def _is_sanitized_document(document: dict[str, object]) -> bool:
    schema = document.get("schema")
    context = document.get("evidence_context")
    return (
        document.get("kind") == "diagnostic-not-a-release"
        or (isinstance(schema, str) and "sanitizer" in schema)
        or "baseline_evidence_context" in document
        or (
            isinstance(context, dict)
            and any(
                name in context
                for name in (
                    "artifact_relationship",
                    "release_acceptance",
                    "release_binary_substitute",
                )
            )
        )
    )


def bind_report(path: Path, context: dict[str, object]) -> None:
    validate_context(context)
    document, _ = read_json(path)
    if _is_sanitized_document(document):
        raise RuntimeError("sanitized diagnostics cannot be bound as release-binary evidence")
    existing = document.get("evidence_context")
    if existing is not None:
        if existing != context:
            raise RuntimeError("report belongs to a different candidate evidence context")
        return
    document["evidence_context"] = context
    _atomic_json(path, document)


def validate_report(
    path: Path,
    context: dict[str, object],
) -> tuple[dict[str, object], bytes]:
    document, raw = read_json(path)
    if document.get("passed") is not True:
        raise RuntimeError(f"verification report did not pass: {path}")
    if _is_sanitized_document(document):
        raise RuntimeError("same-source/different-binary sanitized evidence cannot replace release-binary evidence")
    if document.get("evidence_context") != context:
        raise RuntimeError(f"report evidence context is missing, stale, or cross-candidate: {path}")
    validate_context(document["evidence_context"])
    return document, raw


def _validate_check_reference(check: object, context: dict[str, object], name: str) -> dict[str, object]:
    if not isinstance(check, dict) or check.get("evidence_context") != context_reference(context):
        raise RuntimeError(
            f"check is not bound to this candidate evidence context: {name.replace('_', ' ')}"
        )
    return check


def validate_candidate(
    stage: Path,
    checks: object,
    build_only: bool,
    expected_context: dict[str, object] | None = None,
) -> dict[str, object]:
    context = read_context(stage)
    if expected_context is not None and context != expected_context:
        raise RuntimeError("manifest and candidate evidence contexts differ")
    validate_context_files(stage, context)
    if not isinstance(checks, dict):
        raise RuntimeError("release checks must be an object")
    for name in FUNCTIONAL_CHECKS:
        check = _validate_check_reference(checks.get(name), context, name)
        if check.get("passed") is not True:
            raise RuntimeError(f"required candidate check did not pass: {name}")
    source = _validate_check_reference(checks.get("source_snapshot"), context, "source_snapshot")
    _, source_raw = _validate_source_snapshot(stage, context)
    if (
        source.get("passed") is not True
        or source.get("path") != SOURCE_SNAPSHOT_PATH
        or source.get("sha256") != sha256(source_raw)
    ):
        raise RuntimeError("new acceptance requires the bound source snapshot report")
    for name in REPORT_PATHS:
        check = checks.get(name)
        if build_only:
            if not isinstance(check, dict) or check.get("passed") is not False or check.get("status") != "not-run-build-only":
                raise RuntimeError(f"build-only check has an invalid scope: {name}")
            _validate_check_reference(check, context, name)
            continue
        check = _validate_check_reference(check, context, name)
        expected_path = REPORT_PATHS[name]
        if check.get("passed") is not True or check.get("path") != expected_path:
            raise RuntimeError(f"release report check has an invalid binding: {name}")
        path = _file(stage, expected_path, f"{name} report")
        _, raw = validate_report(path, context)
        if check.get("sha256") != sha256(raw):
            raise RuntimeError(f"release report digest differs from its check: {name}")
    return context


def sanitized_context(
    release_context: dict[str, object],
    *,
    archive: dict[str, object],
    native: dict[str, object],
    tools: dict[str, object],
    toolchain: dict[str, object],
    abi: dict[str, object],
) -> dict[str, object]:
    release_context = validate_context(release_context)
    candidate = {
        "schema": CONTEXT_SCHEMA,
        "run_id": release_context["run_id"],
        "source_snapshot": release_context["source_snapshot"],
        "archive": archive,
        "native": native,
        "tools": tools,
        "toolchain": toolchain,
        "abi": abi,
    }
    _validate_context(candidate, SANITIZED_ARCHIVE_PATH)
    if archive.get("sha256") == release_context["archive"]["sha256"]:
        raise RuntimeError("sanitized evidence must bind a different archive")
    if abi != release_context["abi"]:
        raise RuntimeError("sanitized and release ABI contexts differ")
    if tools != release_context["tools"]:
        raise RuntimeError("sanitized and release analysis tools differ")
    for module in MODULES:
        record = native[module]
        release_record = release_context["native"][module]
        if record["binary"]["sha256"] == release_record["binary"]["sha256"]:
            raise RuntimeError(f"sanitized evidence must explicitly bind a different binary: {module}")
        if record["python_sha256"] != release_record["python_sha256"]:
            raise RuntimeError(f"sanitized and release Python sources differ: {module}")
    context = candidate | {
        "artifact_relationship": "same-source/different-binary",
        "release_context_sha256": context_sha256(release_context),
        "release_acceptance": False,
        "release_binary_substitute": False,
        "memory_safety_certification": False,
        "constant_time_certification": False,
    }
    if set(context) != SANITIZED_CONTEXT_FIELDS:
        raise RuntimeError("invalid sanitized evidence context")
    return context


def bind_sanitized_context(
    release_stage: Path,
    release_context: dict[str, object],
    sanitized_stage: Path,
    sanitized_candidate_context: dict[str, object],
) -> dict[str, object]:
    validate_context_files(release_stage, release_context)
    validate_context_files(sanitized_stage, sanitized_candidate_context)
    release_snapshot, _ = _validate_source_snapshot(release_stage, release_context)
    sanitized_snapshot, _ = _validate_source_snapshot(sanitized_stage, sanitized_candidate_context)
    if (
        release_snapshot["files"] != sanitized_snapshot["files"]
        or release_snapshot["snapshot_sha256"] != sanitized_snapshot["snapshot_sha256"]
    ):
        raise RuntimeError("sanitized and release builds do not have the same source snapshot")
    return sanitized_context(
        release_context,
        archive=sanitized_candidate_context["archive"] | {
            "path": SANITIZED_ARCHIVE_PATH,
        },
        native=sanitized_candidate_context["native"],
        tools=sanitized_candidate_context["tools"],
        toolchain=sanitized_candidate_context["toolchain"],
        abi=sanitized_candidate_context["abi"],
    )


def validate_sanitized_report(
    document: object,
    release_context: dict[str, object],
) -> dict[str, object]:
    release_context = validate_context(release_context)
    if not isinstance(document, dict) or document.get("kind") != "diagnostic-not-a-release":
        raise RuntimeError("sanitized evidence must be explicitly diagnostic-only")
    if (
        document.get("passed") is not True
        or document.get("release_eligible") is not False
        or document.get("release_published") is not False
        or document.get("timing_eligible") is not False
    ):
        raise RuntimeError("sanitized evidence has an invalid completion or release/timing scope")
    if document.get("baseline_evidence_context") != release_context:
        raise RuntimeError("sanitized evidence is not bound to the baseline evidence context")
    context = document.get("evidence_context")
    if not isinstance(context, dict) or set(context) != SANITIZED_CONTEXT_FIELDS:
        raise RuntimeError("sanitized evidence lacks its same-source/different-binary context")
    if context != sanitized_context(
        release_context,
        archive=context.get("archive"),
        native=context.get("native"),
        tools=context.get("tools"),
        toolchain=context.get("toolchain"),
        abi=context.get("abi"),
    ):
        raise RuntimeError("sanitized evidence context is inconsistent with the release source")
    return document
