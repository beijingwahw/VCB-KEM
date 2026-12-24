from __future__ import annotations

import argparse
import compileall
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
import uuid
import zipapp

try:
    from .build_native import _atomic_json, sha256
    from . import evidence
    from . import release_signing as signing
    from .release import (
        LAUNCHER_SOURCE,
        SIGNATURE_NAME,
        launcher_bytes,
        make_manifest,
        pointer_bytes,
        pointer_document,
        pointer_path,
        publish,
        verify_release,
    )
except ImportError:
    from build_native import _atomic_json, sha256
    import evidence
    import release_signing as signing
    from release import (
        LAUNCHER_SOURCE,
        SIGNATURE_NAME,
        launcher_bytes,
        make_manifest,
        pointer_bytes,
        pointer_document,
        pointer_path,
        publish,
        verify_release,
    )

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "src"
DEFAULT_OUTPUT = ROOT / "dist"
_SIGNING_VARIABLES = (
    "VCB_RELEASE_SIGNING_KEY",
    "VCB_RELEASE_SIGNING_KEY_ID",
    "VCB_RELEASE_TRUST_ANCHOR",
    "VCB_RELEASE_OPENSSL",
)


def _release_configuration(output_root: Path, build_only: bool) -> dict[str, str] | None:
    if build_only:
        return None
    values = {name: os.environ.get(name) for name in _SIGNING_VARIABLES[:3]}
    missing = [name for name, value in values.items() if not value or not value.strip()]
    if missing:
        raise signing.ReleaseSigningError(
            "required release signing configuration is missing: " + ", ".join(missing)
        )
    private_key = Path(values["VCB_RELEASE_SIGNING_KEY"]).resolve(strict=True)
    trust_anchor = Path(values["VCB_RELEASE_TRUST_ANCHOR"]).resolve(strict=True)
    if not private_key.is_file():
        raise signing.ReleaseSigningError("release signing private key is not a file")
    for description, path in (("private key", private_key), ("trust anchor", trust_anchor)):
        if path.is_relative_to(output_root):
            raise signing.ReleaseSigningError(
                f"release signing {description} must be outside the release root"
            )
    key_id = values["VCB_RELEASE_SIGNING_KEY_ID"]
    trusted_keys = signing.load_trust_anchor(trust_anchor, release_root=output_root)
    if key_id not in trusted_keys:
        raise signing.ReleaseSigningError("release signing key ID is not trusted")
    openssl = os.environ.get("VCB_RELEASE_OPENSSL", "openssl")
    if not openssl.strip():
        raise signing.ReleaseSigningError("VCB_RELEASE_OPENSSL must not be empty")
    return {
        "private_key": str(private_key),
        "key_id": key_id,
        "trust_anchor": str(trust_anchor),
        "openssl": openssl,
    }


def _scrub_signing_environment(environment: dict[str, str]) -> dict[str, str]:
    for name in _SIGNING_VARIABLES:
        environment.pop(name, None)
    return environment


def _signing_environment(configuration: dict[str, str]) -> dict[str, str]:
    environment = os.environ.copy()
    environment.pop("VCB_SOURCE_ROOT", None)
    environment.pop("VCB_RELEASE_ARCHIVE", None)
    environment["VCB_RELEASE_SIGNING_KEY"] = configuration["private_key"]
    environment["VCB_RELEASE_SIGNING_KEY_ID"] = configuration["key_id"]
    environment["VCB_RELEASE_TRUST_ANCHOR"] = configuration["trust_anchor"]
    environment["VCB_RELEASE_OPENSSL"] = configuration["openssl"]
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONNOUSERSITE"] = "1"
    environment["PYTHONPATH"] = str(ROOT)
    return environment


def _verification_environment(configuration: dict[str, str]) -> dict[str, str]:
    environment = _scrub_signing_environment(os.environ.copy())
    environment["VCB_RELEASE_TRUST_ANCHOR"] = configuration["trust_anchor"]
    return environment


def _verify_with_trust(
    pointer: Path,
    output_root: Path,
    configuration: dict[str, str],
) -> tuple[Path, dict[str, object]]:
    previous = {name: os.environ.get(name) for name in _SIGNING_VARIABLES}
    try:
        _scrub_signing_environment(os.environ)
        os.environ["VCB_RELEASE_TRUST_ANCHOR"] = configuration["trust_anchor"]
        return verify_release(pointer, output_root)
    finally:
        for name, value in previous.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value


def _run(
    command: list[str],
    log: Path,
    environment: dict[str, str],
    *,
    cwd: Path = ROOT,
) -> dict[str, object]:
    completed = subprocess.run(
        command,
        cwd=cwd,
        env=environment,
        capture_output=True,
        text=True,
        errors="replace",
    )
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(
        f"argv: {json.dumps(command, ensure_ascii=False)}\n"
        f"cwd: {cwd}\n"
        f"returncode: {completed.returncode}\n"
        f"stdout:\n{completed.stdout}\nstderr:\n{completed.stderr}",
        encoding="utf-8",
    )
    if completed.returncode:
        raise RuntimeError(f"command failed ({completed.returncode}): {command}; see {log}")
    count = re.search(r"^Ran (\d+) tests?", completed.stderr, re.MULTILINE)
    return {
        "passed": True,
        "argv": command,
        "log": log.name,
        "tests": int(count.group(1)) if count else None,
        "stdout": completed.stdout,
    }


def _report(
    path: Path,
    context: dict[str, object] | None = None,
    *,
    source_snapshot: bool = False,
) -> dict[str, object]:
    if context is None:
        raw = path.read_bytes()
        document = json.loads(raw)
        if document.get("passed") is not True:
            raise RuntimeError(f"verification report did not pass: {path}")
    elif source_snapshot:
        document, raw = evidence.read_json(path)
        if (
            document.get("schema") != evidence.SOURCE_SNAPSHOT_SCHEMA
            or document.get("passed") is not True
            or document.get("run_id") != context["run_id"]
        ):
            raise RuntimeError(f"source snapshot does not belong to this candidate: {path}")
    else:
        document, raw = evidence.validate_report(path, context)
    check = {
        "passed": True,
        "path": path.name,
        "sha256": sha256(raw),
    }
    return check if context is None else evidence.bind_check(check, context)


def _source_snapshot(stage: Path) -> dict[str, object]:
    workspace = stage / "workspace"
    files = {}
    for path in sorted(workspace.rglob("*")):
        if path.is_symlink():
            raise RuntimeError(f"source snapshot symlinks are unsupported: {path}")
        if not path.is_file():
            continue
        relative = path.relative_to(workspace)
        if "__pycache__" in relative.parts or path.suffix == ".pyc":
            continue
        files[relative.as_posix()] = sha256(path.read_bytes())
    run_id = uuid.uuid4().hex
    evidence.write_source_snapshot(
        stage,
        run_id,
        files,
        "Staged source, tests and verification tools; historical releases are not build inputs.",
    )
    return evidence.create_context(stage, workspace, run_id)


def _prepare(stage: Path, compiler: str | None) -> None:
    workspace = stage / "workspace"
    workspace.mkdir()
    ignored = shutil.ignore_patterns(
        ".lake",
        "__pycache__",
        "*.pyc",
        "*.pyd",
        "*.so",
        "*.pdb",
        "*.lib",
        "*.exp",
        "_bch_native.json",
        "_pke_native.json",
    )
    shutil.copytree(SOURCE, workspace / "src", ignore=ignored)
    for name in ("analysis", "scripts", "tests", "docs", "formal", ".github"):
        shutil.copytree(ROOT / name, workspace / name, ignore=ignored)
    for name in ("README.md", ".dockerignore"):
        shutil.copy2(ROOT / name, workspace / name)
    environment = _scrub_signing_environment(os.environ.copy())
    environment.pop("VCB_SOURCE_ROOT", None)
    environment.pop("VCB_RELEASE_ARCHIVE", None)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONNOUSERSITE"] = "1"
    environment["PYTHONPATH"] = str(workspace)
    command = [
        sys.executable,
        str(workspace / "scripts" / "build_native.py"),
        "--output-dir",
        str(stage),
    ]
    if compiler is not None:
        command.extend(("--compiler", compiler))
    _run(command, stage / "logs" / "native-build.txt", environment, cwd=workspace)
    for name in ("src", "analysis", "scripts", "tests", "docs", "formal", ".github"):
        shutil.copytree(workspace / name, stage / name)
    shutil.copytree(stage / "src", stage / "source")
    for name in ("README.md", ".dockerignore"):
        shutil.copy2(workspace / name, stage / name)
    estimator = ROOT / ".cache" / "lattice-estimator"
    if estimator.is_dir():
        shutil.copytree(estimator, stage / ".cache" / "lattice-estimator")
    sage_image = ROOT / ".cache" / "sage-image-fetch.json"
    if sage_image.is_file():
        shutil.copy2(sage_image, stage / ".cache" / sage_image.name)
    for path in stage.iterdir():
        if path.suffix in (".pyd", ".so", ".json"):
            shutil.copy2(path, stage / "source" / "vcb_kem" / path.name)
    if not compileall.compile_dir(str(stage / "source"), quiet=1, force=True):
        raise RuntimeError("source compilation failed")
    if not compileall.compile_dir(str(stage / "tests"), quiet=1, force=True):
        raise RuntimeError("test compilation failed")
    zipapp.create_archive(
        str(stage / "source"),
        target=str(stage / "vcb-kem.pyz"),
        main="vcb_kem.cli:main",
        filter=lambda path: (
            "__pycache__" not in path.parts
            and path.suffix not in {".pyc", ".pyd", ".so", ".pdb", ".lib", ".exp"}
        ),
    )
    (stage / "launcher.py").write_bytes(LAUNCHER_SOURCE.encode("utf-8"))
    _source_snapshot(stage)


def _environment(stage: Path) -> dict[str, str]:
    environment = _scrub_signing_environment(os.environ.copy())
    environment.pop("VCB_SOURCE_ROOT", None)
    environment.pop("VCB_RELEASE_ARCHIVE", None)
    test_asan_options = environment.pop("VCB_TEST_ASAN_OPTIONS", None)
    if test_asan_options is not None:
        if not test_asan_options.strip():
            raise RuntimeError("VCB_TEST_ASAN_OPTIONS must not be empty")
        environment["ASAN_OPTIONS"] = test_asan_options
    test_preload = environment.pop("VCB_TEST_LD_PRELOAD", None)
    if test_preload is not None:
        if not sys.platform.startswith("linux"):
            raise RuntimeError("VCB_TEST_LD_PRELOAD is supported only for Linux test processes")
        if not test_preload.strip() or not PurePosixPath(test_preload).is_absolute() or "\0" in test_preload:
            raise RuntimeError("VCB_TEST_LD_PRELOAD must name an absolute library file")
        if not Path(test_preload).is_file():
            raise RuntimeError(f"VCB_TEST_LD_PRELOAD library does not exist: {test_preload}")
        inherited_preload = environment.get("LD_PRELOAD")
        if inherited_preload and inherited_preload != test_preload:
            raise RuntimeError("LD_PRELOAD and VCB_TEST_LD_PRELOAD must match when both are set")
        environment["LD_PRELOAD"] = test_preload
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONNOUSERSITE"] = "1"
    environment["PYTHONPATH"] = os.pathsep.join((str(stage / "source"), str(stage)))
    environment["VCB_TEST_TEMP"] = str(stage / "test-temp")
    return environment


def _tool_environment(stage: Path) -> dict[str, str]:
    environment = _environment(stage)
    environment["PYTHONPATH"] = str(stage / "workspace")
    return environment


def _check_loaded_binary(
    module: str,
    metadata: dict[str, object],
    expected: dict[str, object],
) -> None:
    loaded = metadata["loaded_binary"]
    path = Path(loaded["path"]).resolve()
    expected_directory = (
        f"{module}-{expected['python_sha256'][:16]}-{expected['binary']['sha256']}"
    )
    if (
        loaded.get("source") != "verified-per-user-copy"
        or path.name != expected["binary"]["filename"]
        or path.parent.name != expected_directory
    ):
        raise RuntimeError(f"{module} was not loaded from its bound protected native copy")
    if loaded["sha256"] != expected["binary"]["sha256"]:
        raise RuntimeError(f"loaded an unbound {module} binary")


def _validate_cycle_sample_set(cycle_document: dict[str, object]) -> None:
    from analysis.release_timing import validate_report

    parameters = cycle_document["parameters"]
    if (
        cycle_document.get("schema") != "vcb-release-cpu-cycles-v2"
        or parameters["iterations_per_bch_and_decaps_category"] != 128
        or parameters["lifecycle_iterations_per_operation"] != 16
        or parameters["permutations_per_comparison"] < 4000
        or parameters["bootstrap_resamples_per_comparison"] < 2000
    ):
        raise RuntimeError("cycle evidence does not use the required v2 measurement contract")
    validate_report(cycle_document)


def _verify(stage: Path, build_only: bool) -> dict[str, dict[str, object]]:
    context = evidence.read_context(stage)
    evidence.validate_context_files(stage, context)
    (stage / "test-temp").mkdir(parents=True, exist_ok=True)
    environment = _environment(stage)
    logs = stage / "logs"
    tests = _run(
        [
            sys.executable,
            "-m",
            "unittest",
            "discover",
            "-s",
            str(stage / "tests"),
            "-v",
        ],
        logs / "unit-tests.txt",
        environment,
        cwd=stage,
    )
    if not tests["tests"]:
        raise RuntimeError("the release unit-test run did not discover any tests")
    tests["log"] = "logs/unit-tests.txt"
    del tests["stdout"]
    self_test = _run(
        [sys.executable, str(stage / "vcb-kem.pyz"), "self-test"],
        logs / "self-test.txt",
        environment,
        cwd=stage,
    )
    self_test["log"] = "logs/self-test.txt"
    del self_test["stdout"]
    cold_code = (
        "import json,sys;sys.path.insert(0,sys.argv[1]);"
        "from vcb_kem import bch,pke;"
        "from vcb_kem._native import native_metadata;"
        "b=bch._native_module();p=pke._native_module();"
        "assert len(b.encode_block(bytes(16))) == 252;"
        "assert len(p.derive_key(bytes(32),bytes(1576))) == 32;"
        "print(json.dumps({'bch':native_metadata(b),'pke':native_metadata(p)}))"
    )
    cold = _run(
        [sys.executable, "-c", cold_code, str(stage / "vcb-kem.pyz")],
        logs / "cold-load.txt",
        environment,
        cwd=stage,
    )
    loaded = json.loads(str(cold["stdout"]))
    for module in ("_bch_native", "_pke_native"):
        key = "bch" if module == "_bch_native" else "pke"
        expected = json.loads((stage / f"{module}.json").read_text(encoding="utf-8"))
        _check_loaded_binary(module, loaded[key], expected)
    cold = {
        "passed": True,
        "log": "logs/cold-load.txt",
        "loaded_binaries": {
            name: value["loaded_binary"] for name, value in loaded.items()
        },
    }
    snapshot = _report(
        stage / evidence.SOURCE_SNAPSHOT_PATH, context, source_snapshot=True
    )
    snapshot["path"] = evidence.SOURCE_SNAPSHOT_PATH
    checks = {
        "tests": evidence.bind_check(tests, context),
        "self_test": evidence.bind_check(self_test, context),
        "cold_load": evidence.bind_check(cold, context),
        "source_snapshot": snapshot,
    }
    if build_only:
        checks.update({
            name: evidence.bind_check(
                {"passed": False, "status": "not-run-build-only"}, context
            )
            for name in evidence.REPORT_PATHS
        })
        return checks
    evidence_dir = stage / "evidence"
    workspace = stage / "workspace"
    tool_environment = _tool_environment(stage)
    audit = evidence_dir / "native-audit.json"
    _run(
        [
            sys.executable,
            str(workspace / "analysis" / "native_audit.py"),
            "--archive",
            str(stage / "vcb-kem.pyz"),
            "--output",
            str(audit),
            "--disassembly-dir",
            str(evidence_dir / "disassembly"),
        ],
        logs / "native-audit.txt",
        tool_environment,
        cwd=workspace,
    )
    evidence.bind_report(audit, context)
    small_stack = evidence_dir / "small-stack.json"
    _run(
        [
            sys.executable,
            str(workspace / "analysis" / "small_stack.py"),
            "--archive",
            str(stage / "vcb-kem.pyz"),
            "--output",
            str(small_stack),
        ],
        logs / "small-stack.txt",
        tool_environment,
        cwd=workspace,
    )
    evidence.bind_report(small_stack, context)
    cycles = evidence_dir / "cpu-cycles.json"
    _run(
        [
            sys.executable,
            str(workspace / "analysis" / "release_timing.py"),
            "--archive",
            str(stage / "vcb-kem.pyz"),
            "--output",
            str(cycles),
        ],
        logs / "cpu-cycles.txt",
        tool_environment,
        cwd=workspace,
    )
    evidence.bind_report(cycles, context)
    checks.update({
        "native_audit": _report(audit, context),
        "cycle_measurements": _report(cycles, context),
        "small_stack": _report(small_stack, context),
    })
    for name in evidence.REPORT_PATHS:
        checks[name]["path"] = f"evidence/{checks[name]['path']}"

    expected_documents = {
        module: json.loads((stage / f"{module}.json").read_text(encoding="utf-8"))
        for module in ("_bch_native", "_pke_native")
    }
    expected_hashes = {
        module: document["binary"]["sha256"]
        for module, document in expected_documents.items()
    }
    audit_document = json.loads(audit.read_text(encoding="utf-8"))
    if audit_document.get("artifacts") != expected_hashes:
        raise RuntimeError("native audit artifacts do not match the staged binaries")
    archive = (stage / "vcb-kem.pyz").resolve()
    expected_tool = {
        "path": "analysis/native_audit.py",
        "sha256": sha256((workspace / "analysis" / "native_audit.py").read_bytes()),
    }
    if audit_document.get("tool") != expected_tool:
        raise RuntimeError("native audit evidence was produced by a different tool source")
    audit_archive = audit_document.get("provenance", {}).get("archive", {})
    if (
        audit_archive.get("sha256") != sha256(archive.read_bytes())
        or Path(audit_archive.get("path", "")).resolve() != archive
    ):
        raise RuntimeError("native audit evidence belongs to a different archive or layout")
    for module, document in expected_documents.items():
        provenance = audit_document.get("provenance", {}).get("modules", {}).get(module, {})
        if provenance.get("manifest_sha256") != sha256((stage / f"{module}.json").read_bytes()):
            raise RuntimeError(f"native audit evidence has an unbound manifest for {module}")
        _check_loaded_binary(module, provenance, document)
        source = audit_document.get("source_analysis", {}).get(module, {})
        if source.get("sha256") != document["source"]["sha256"]:
            raise RuntimeError(f"native audit evidence has an unbound C source for {module}")

    cycle_document = json.loads(cycles.read_text(encoding="utf-8"))
    if (
        cycle_document["archive"]["sha256"] != sha256(archive.read_bytes())
        or Path(cycle_document["archive"].get("path", "")).resolve() != archive
    ):
        raise RuntimeError("cycle evidence measured a different archive or layout")
    for alias, module in (("bch", "_bch_native"), ("pke", "_pke_native")):
        metadata = cycle_document["native"][alias]
        _check_loaded_binary(module, metadata, expected_documents[module])
        if metadata["compiler"] != expected_documents[module]["compiler"]:
            raise RuntimeError(f"cycle evidence has a different compiler record for {module}")
    _validate_cycle_sample_set(cycle_document)
    counter = cycle_document["counter"]
    if (
        counter["counter"].get("units") != "core_cycles"
        or counter["counter"].get("tsc_substitute") is not False
        or not counter["affinity_restored"]
        or not counter["counter_closed"]
        or not counter["validation"]["nondecreasing_observed"]
        or counter["actual_target_cpu"] is None
        or counter["platform"]["machine"].lower() != expected_documents["_pke_native"]["target"]["machine"]
    ):
        raise RuntimeError("cycle evidence does not have a valid target-CPU counter")
    for path, expected_hash in cycle_document["source_sha256"].items():
        if sha256((workspace / path).read_bytes()) != expected_hash:
            raise RuntimeError(f"cycle evidence is bound to a different analysis source: {path}")

    stack_document = json.loads(small_stack.read_text(encoding="utf-8"))
    expected_stack_tool = {
        "path": "analysis/small_stack.py",
        "sha256": sha256((workspace / "analysis" / "small_stack.py").read_bytes()),
    }
    if stack_document.get("tool") != expected_stack_tool:
        raise RuntimeError("small-stack evidence was produced by a different tool source")
    if (
        stack_document["archive_sha256"] != sha256(archive.read_bytes())
        or Path(stack_document.get("archive", "")).resolve() != archive
        or not stack_document["consistent_shared_key_across_passing_sizes"]
        or not stack_document["consistent_fallback_across_passing_sizes"]
    ):
        raise RuntimeError("small-stack evidence is inconsistent or belongs to another archive or layout")
    required = [
        item for item in stack_document["evaluations"]
        if item["requested_stack_bytes"] == 65536 and item.get("passed") is True
    ]
    if len(required) != 1:
        raise RuntimeError("small-stack evidence lacks a passing 64 KiB scenario")
    required_operations = {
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
    if set(required[0].get("operations", [])) != required_operations:
        raise RuntimeError("small-stack evidence does not cover every required operation")
    for item in stack_document["evaluations"]:
        if not item.get("passed"):
            continue
        loaded = item.get("loaded_binaries", [])
        if len(loaded) != 2:
            raise RuntimeError("small-stack worker did not load both native modules")
        identified = set()
        for binary in loaded:
            matches = [
                module
                for module, document in expected_documents.items()
                if binary.get("sha256") == document["binary"]["sha256"]
                and Path(binary.get("path", "")).name == document["binary"]["filename"]
            ]
            if len(matches) != 1:
                raise RuntimeError("small-stack worker loaded an unbound binary")
            module = matches[0]
            _check_loaded_binary(
                module,
                {"loaded_binary": binary},
                expected_documents[module],
            )
            identified.add(module)
        if identified != set(expected_documents):
            raise RuntimeError("small-stack worker loaded duplicate or incomplete native modules")
    return checks


def _retire_legacy(output: Path) -> list[str]:
    legacy = [
        path
        for path in output.iterdir()
        if path.is_file()
        and path.suffix in (".pyd", ".so")
        and path.name.startswith(("_bch_native", "_pke_native"))
    ]
    if not legacy:
        return []
    destination = output / "legacy" / uuid.uuid4().hex
    destination.mkdir(parents=True)
    retired = []
    for path in legacy:
        os.replace(path, destination / path.name)
        retired.append(str(destination / path.name))
    return retired


def _destination(output_root: Path, manifest: dict[str, object], build_only: bool) -> Path:
    category = "baselines" if build_only else "releases"
    return output_root / category / manifest["target_id"] / manifest["release_id"]


def _sign_publication(
    manifest_file: Path,
    pointer_manifest_file: Path,
    output_root: Path,
    signature_file: Path,
    log: Path,
    environment: dict[str, str],
) -> dict[str, object]:
    code = (
        "import json,sys;from pathlib import Path;"
        "from scripts import release;"
        "manifest=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'));"
        "document=release.pointer_document("
        "manifest,Path(sys.argv[2]),Path(sys.argv[3]),"
        "_manifest_source=Path(sys.argv[1]));"
        "assert Path(sys.argv[4]) == Path(sys.argv[1]).parent / release.SIGNATURE_NAME;"
        "print(json.dumps(document,ensure_ascii=False,allow_nan=False))"
    )
    result = _run(
        [
            sys.executable,
            "-c",
            code,
            str(manifest_file),
            str(pointer_manifest_file),
            str(output_root),
            str(signature_file),
        ],
        log,
        environment,
        cwd=ROOT,
    )
    document = json.loads(str(result["stdout"]))
    if not signature_file.is_file():
        raise RuntimeError("release signing did not produce a signature")
    return document


def _stage_candidate(
    stage: Path,
    transaction: Path,
    manifest: dict[str, object],
    expected_pointer: dict[str, object],
    environment: dict[str, str],
) -> tuple[Path, Path, Path]:
    validation = transaction / "validated-publication"
    candidate = _destination(validation, manifest, False)
    candidate.parent.mkdir(parents=True)
    os.rename(stage, candidate)
    launcher = validation / "vcb-kem.pyz"
    launcher.write_bytes(launcher_bytes())
    with launcher.open("ab") as stream:
        os.fsync(stream.fileno())
    pointer = pointer_path(validation, manifest["target"])
    document = _sign_publication(
        candidate / "release-manifest.json",
        candidate / "release-manifest.json",
        validation,
        candidate / SIGNATURE_NAME,
        transaction / "signing-logs" / "pointer-signature.txt",
        environment,
    )
    if pointer_bytes(document) != pointer_bytes(expected_pointer):
        raise RuntimeError("candidate and final publication pointer bytes differ")
    _atomic_json(pointer, document)
    if pointer.read_bytes() != pointer_bytes(expected_pointer):
        raise RuntimeError("candidate pointer serialization differs from signed bytes")
    return candidate, validation, pointer


def _preserve_failure(
    candidate: Path,
    destination: Path | None,
    output_root: Path,
    pointer: Path,
    pointer_before: bytes | None,
    build_only: bool,
    phase: str,
    error: BaseException,
    launcher_log: Path | None,
    signing_logs: Path | None = None,
) -> Path:
    failure = output_root / "failures" / uuid.uuid4().hex
    source = candidate if candidate.is_dir() else destination
    if source is not None and source.is_dir():
        shutil.copytree(source, failure / "candidate")
    if launcher_log is not None and launcher_log.is_file():
        (failure / "launcher").mkdir(parents=True, exist_ok=True)
        shutil.copy2(launcher_log, failure / "launcher" / launcher_log.name)
    preserved_signing = failure / "signing"
    if signing_logs is not None and signing_logs.is_dir():
        shutil.copytree(signing_logs, preserved_signing)
    pointer_after = pointer.read_bytes() if pointer.is_file() else None
    preserved = failure / "candidate"
    artifacts = {
        path.relative_to(preserved).as_posix(): sha256(path.read_bytes())
        for path in sorted(preserved.rglob("*"))
        if path.is_file()
    } if preserved.is_dir() else {}
    signing_artifacts = {
        path.relative_to(preserved_signing).as_posix(): sha256(path.read_bytes())
        for path in sorted(preserved_signing.rglob("*"))
        if path.is_file()
    } if preserved_signing.is_dir() else {}
    _atomic_json(failure / "failure.json", {
        "schema": "vcb-build-failure-v1",
        "passed": False,
        "build_only": build_only,
        "phase": phase,
        "error": {"type": type(error).__name__, "message": str(error)},
        "pointer_path": str(pointer),
        "pointer_sha256_before": None if pointer_before is None else sha256(pointer_before),
        "pointer_sha256_after": None if pointer_after is None else sha256(pointer_after),
        "pointer_unchanged": pointer_before == pointer_after,
        "candidate_preserved": preserved.is_dir(),
        "candidate": "candidate" if preserved.is_dir() else None,
        "original_candidate_path": str(source) if source is not None else None,
        "artifacts": artifacts,
        "signing_logs": "signing" if preserved_signing.is_dir() else None,
        "signing_artifacts": signing_artifacts,
    })
    return failure


def build(output_root: Path, compiler: str | None, build_only: bool) -> dict[str, object]:
    output_root = output_root.resolve()
    pointer = pointer_path(output_root)
    pointer_before = pointer.read_bytes() if pointer.is_file() else None
    staging_root = output_root / ".staging"
    staging_root.mkdir(parents=True, exist_ok=True)
    transaction = Path(tempfile.mkdtemp(prefix=".release-", dir=staging_root))
    candidate = transaction / "payload"
    candidate.mkdir()
    destination = None
    launcher_log = None
    phase = "prepare" if build_only else "signing-configuration"
    try:
        configuration = _release_configuration(output_root, build_only)
        signing_environment = (
            _signing_environment(configuration) if configuration is not None else None
        )
        phase = "prepare"
        _prepare(candidate, compiler)
        phase = "verification"
        checks = _verify(candidate, build_only)
        for directory in (
            "workspace",
            "source",
            "src",
            "analysis",
            "scripts",
            "tests",
            "docs",
            "formal",
            ".github",
            ".cache",
            "test-temp",
        ):
            path = candidate / directory
            if path.exists():
                shutil.rmtree(path)
        for name in ("README.md", ".dockerignore"):
            (candidate / name).unlink(missing_ok=True)
        phase = "manifest"
        manifest = make_manifest(candidate, checks, build_only)
        _atomic_json(candidate / "release-manifest.json", manifest)
        destination = _destination(output_root, manifest, build_only)
        expected_pointer = None
        if not build_only:
            phase = "manifest-signature"
            expected_pointer = _sign_publication(
                candidate / "release-manifest.json",
                destination / "release-manifest.json",
                output_root,
                candidate / SIGNATURE_NAME,
                transaction / "signing-logs" / "manifest-signature.txt",
                signing_environment,
            )
        summary = {
            "schema": "vcb-build-result-v1",
            "build_only": build_only,
            "release_published": not build_only,
            "run_id": manifest["evidence_context"]["run_id"],
            "evidence_context_sha256": evidence.context_sha256(
                manifest["evidence_context"]
            ),
            "release_directory": str(destination),
            "manifest": str(destination / "release-manifest.json"),
            "manifest_sha256": sha256((candidate / "release-manifest.json").read_bytes()),
            "pointer": str(output_root / "build-summary.json") if build_only else str(pointer),
            "archive": str(destination / "vcb-kem.pyz"),
            "application_sha256": sha256((candidate / "vcb-kem.pyz").read_bytes()),
            "native": {
                name: {
                    "filename": document["binary"]["filename"],
                    "sha256": document["binary"]["sha256"],
                    "compiler": document["compiler"]["family"],
                    "argv": document["compiler"]["argv"],
                }
                for name, document in manifest["native_manifests"].items()
            },
            "checks": checks,
        }
        if not build_only:
            summary.update({
                "manifest_signature": str(destination / SIGNATURE_NAME),
                "manifest_signature_sha256": sha256((candidate / SIGNATURE_NAME).read_bytes()),
            })
            phase = "candidate-layout"
            candidate, validation, candidate_pointer = _stage_candidate(
                candidate,
                transaction,
                manifest,
                expected_pointer,
                signing_environment,
            )
            launcher_log = output_root / f"launcher-self-test-{manifest['release_id']}.txt"
            phase = "candidate-launcher-self-test"
            environment = _verification_environment(configuration)
            environment.pop("PYTHONPATH", None)
            environment.pop("VCB_SOURCE_ROOT", None)
            environment.pop("VCB_RELEASE_ARCHIVE", None)
            environment["PYTHONDONTWRITEBYTECODE"] = "1"
            environment["PYTHONNOUSERSITE"] = "1"
            launcher_result = _run(
                [sys.executable, str(validation / "vcb-kem.pyz"), "self-test"],
                launcher_log,
                environment,
                cwd=validation,
            )
            phase = "candidate-release-verification"
            verified_archive, _ = _verify_with_trust(
                candidate_pointer, validation, configuration
            )
            if verified_archive != candidate / "vcb-kem.pyz":
                raise RuntimeError("candidate verification selected a different application")
            phase = "retire-legacy"
            retired = _retire_legacy(output_root)
            summary.update({
                "launcher": str(output_root / "vcb-kem.pyz"),
                "launcher_sha256": sha256(launcher_bytes()),
                "launcher_self_test": launcher_result["passed"],
                "retired_legacy": retired,
            })
        if not build_only:
            phase = "publish-pointer-guard"
            pointer_after = pointer.read_bytes() if pointer.is_file() else None
            if pointer_after != pointer_before:
                raise RuntimeError("the current release pointer changed during verification; refusing to overwrite it")
        phase = "publish"
        publish(candidate, output_root, manifest, build_only)
        return summary
    except BaseException as error:
        try:
            failure = _preserve_failure(
                candidate,
                destination,
                output_root,
                pointer,
                pointer_before,
                build_only,
                phase,
                error,
                launcher_log,
                transaction / "signing-logs",
            )
            error.add_note(f"failure evidence: {failure}")
        except BaseException as preservation_error:
            error.add_note(f"could not preserve failure evidence: {preservation_error}")
        raise
    finally:
        shutil.rmtree(transaction, ignore_errors=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="Build, verify, and atomically publish VCB-KEM")
    parser.add_argument("--output-root", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--compiler", choices=("msvc", "gcc", "clang"))
    parser.add_argument(
        "--build-only",
        action="store_true",
        help="run functional baseline checks without publishing or claiming release verification",
    )
    arguments = parser.parse_args()
    try:
        summary = build(arguments.output_root, arguments.compiler, arguments.build_only)
    except BaseException as error:
        parser.exit(1, f"build failed: {error}\n")
    print(json.dumps(summary, indent=2, ensure_ascii=False, allow_nan=False))


if __name__ == "__main__":
    main()
