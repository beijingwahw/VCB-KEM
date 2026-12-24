from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import tempfile
import zipfile

try:
    from .build_native import _atomic_json, runtime_target, sha256, target_id
    from . import evidence
    from . import release_evidence
    from . import release_signing as signing
except ImportError:
    from build_native import _atomic_json, runtime_target, sha256, target_id
    import evidence
    import release_evidence
    import release_signing as signing

SCHEMA = "vcb-release-manifest-v1"
POINTER_SCHEMA = "vcb-release-pointer-v1"
SIGNATURE_NAME = "release-manifest.sig.json"
INVENTORY_EXCEPTIONS = frozenset({"release-manifest.json", SIGNATURE_NAME})
REQUIRED_CHECKS = (
    "tests",
    "self_test",
    "cold_load",
    "native_audit",
    "cycle_measurements",
    "small_stack",
)
LAUNCHER_SOURCE = '''from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import runpy
import stat
import sys
import sysconfig
import tempfile

root = Path(sys.path[0]).resolve()
output = root.parent
target = f"{sys.implementation.cache_tag}-{sysconfig.get_platform()}"
pointer_path = output / f"current-{target}.json"
pointer_raw = pointer_path.read_bytes()
preview = json.loads(pointer_raw)
if preview.get("launcher_sha256") != hashlib.sha256(root.read_bytes()).hexdigest():
    raise RuntimeError("release launcher and pointer are from different publications")

import _trusted_directory as trusted
import release_signing as signing

pointer = signing.decode_json(pointer_raw, "release pointer")
if not isinstance(pointer, dict) or set(pointer) != {"schema", "target_id", "manifest", "manifest_sha256", "launcher_sha256"}:
    raise RuntimeError("invalid release pointer fields")
if pointer["schema"] != "vcb-release-pointer-v1" or pointer["target_id"] != target:
    raise RuntimeError("native release pointer does not match this interpreter")

def safe_relative(base, value):
    if not isinstance(value, str) or "\\\\" in value or "\\0" in value:
        raise RuntimeError("unsafe release path")
    relative = PurePosixPath(value)
    if relative.is_absolute() or ".." in relative.parts or not relative.parts:
        raise RuntimeError("unsafe release path")
    result = base.joinpath(*relative.parts).resolve(strict=True)
    if not result.is_relative_to(base):
        raise RuntimeError("release path escapes its output root")
    return result

manifest_path = safe_relative(output, pointer["manifest"])
trust_anchor = os.environ.get("VCB_RELEASE_TRUST_ANCHOR")
if not trust_anchor:
    raise RuntimeError("VCB_RELEASE_TRUST_ANCHOR is required")
authenticated = signing.verify_release_publication(
    pointer_path,
    manifest_path,
    manifest_path.parent / "release-manifest.sig.json",
    trust_anchor,
    output,
    pointer_bytes=pointer_raw,
)
manifest = signing.decode_json(authenticated["manifest_bytes"], "release manifest")
if not isinstance(manifest, dict):
    raise RuntimeError("release manifest must be an object")
if hashlib.sha256(authenticated["manifest_bytes"]).hexdigest() != pointer["manifest_sha256"]:
    raise RuntimeError("release manifest hash mismatch")
if manifest.get("schema") != "vcb-release-manifest-v1" or manifest.get("status") != "verified-local-build":
    raise RuntimeError("the selected artifact is not a verified release")
if manifest.get("target", {}).get("cache_tag") != sys.implementation.cache_tag:
    raise RuntimeError("release Python ABI mismatch")
if manifest.get("target", {}).get("platform") != sysconfig.get_platform():
    raise RuntimeError("release architecture mismatch")
if manifest.get("application") != "vcb-kem.pyz":
    raise RuntimeError("unexpected release application")
files = manifest.get("files")
native = manifest.get("native_manifests")
if not isinstance(files, dict) or not isinstance(native, dict) or set(native) != {"_bch_native", "_pke_native"}:
    raise RuntimeError("release execution inventory is missing")
expected = {"vcb-kem.pyz": files.get("vcb-kem.pyz")}
for module, document in native.items():
    binary = document.get("binary") if isinstance(document, dict) else None
    filename = f"{module}{manifest['target']['ext_suffix']}"
    if not isinstance(binary, dict) or binary.get("filename") != filename:
        raise RuntimeError(f"release native filename mismatch: {module}")
    if document.get("target") != manifest["target"] or files.get(filename) != binary.get("sha256"):
        raise RuntimeError(f"release native binding mismatch: {module}")
    expected[filename] = binary.get("sha256")

sources = []
for name, expected_hash in expected.items():
    path = safe_relative(manifest_path.parent, name)
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or stat.S_ISLNK(info.st_mode):
        raise RuntimeError(f"release execution file is not regular: {name}")
    content = path.read_bytes()
    if not isinstance(expected_hash, str) or hashlib.sha256(content).hexdigest() != expected_hash:
        raise RuntimeError(f"release execution file hash mismatch: {name}")
    sources.append((name, content, expected_hash))

if os.name == "nt":
    base = Path(os.environ.get("LOCALAPPDATA") or (Path.home() / "AppData" / "Local"))
else:
    base = Path.home() / ".cache"
if not base.is_absolute():
    raise RuntimeError("the per-user release snapshot base must be absolute")

def ensure_directory(path):
    try:
        return trusted.verify_trusted_directory(path)
    except trusted.TrustedDirectoryError:
        if path.exists():
            raise
    try:
        return trusted.create_trusted_directory(path)
    except trusted.TrustedDirectoryError:
        if not path.exists():
            raise
        return trusted.verify_trusted_directory(path)

if not base.exists():
    ensure_directory(base)
application_root = ensure_directory(base / "vcb-kem")
release_root = ensure_directory(application_root / "release-v1")
snapshot = ensure_directory(release_root / authenticated["payload"]["manifest_sha256"])

def install(name, content, expected_hash):
    destination = snapshot / name
    if destination.exists():
        if not destination.is_file() or hashlib.sha256(destination.read_bytes()).hexdigest() != expected_hash:
            raise RuntimeError(f"trusted release snapshot hash mismatch: {name}")
        return destination
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{name}-", dir=snapshot)
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(content)
            stream.flush()
            os.fsync(stream.fileno())
        if hashlib.sha256(temporary.read_bytes()).hexdigest() != expected_hash:
            raise RuntimeError(f"staged release snapshot hash mismatch: {name}")
        try:
            os.link(temporary, destination)
        except FileExistsError:
            pass
        if hashlib.sha256(destination.read_bytes()).hexdigest() != expected_hash:
            raise RuntimeError(f"trusted release snapshot hash mismatch: {name}")
    finally:
        temporary.unlink(missing_ok=True)
    return destination

copies = {name: install(name, content, expected_hash) for name, content, expected_hash in sources}
for name, content, expected_hash in sources:
    trusted.verify_trusted_file(copies[name])
    if hashlib.sha256(copies[name].read_bytes()).hexdigest() != expected_hash:
        raise RuntimeError(f"trusted release snapshot revalidation failed: {name}")
archive = copies["vcb-kem.pyz"]
sys.path.insert(0, str(archive))
runpy.run_path(str(archive), run_name="__main__")
'''


def pointer_path(output_root: Path, target: dict[str, object] | None = None) -> Path:
    return output_root / f"current-{target_id(target)}.json"


LEGACY_LAUNCHER_SOURCE = LAUNCHER_SOURCE
LAUNCHER_SOURCE = LAUNCHER_SOURCE.replace(
    'target = f"{sys.implementation.cache_tag}-{sysconfig.get_platform()}"',
    "cache_tag = sys.implementation.cache_tag\n"
    "if sysconfig.get_config_var(\"Py_GIL_DISABLED\") and not cache_tag.endswith(\"t\"):\n"
    "    cache_tag += \"t\"\n"
    "target = f\"{cache_tag}-{sysconfig.get_platform()}\"",
)


def launcher_bytes(source: str = LAUNCHER_SOURCE) -> bytes:
    import io

    entries = {
        "__main__.py": source.encode("utf-8"),
        "release_signing.py": Path(__file__).with_name("release_signing.py").read_bytes(),
        "_trusted_directory.py": (
            Path(__file__).resolve().parent.parent / "src" / "vcb_kem" / "_trusted_directory.py"
        ).read_bytes(),
    }
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, content in entries.items():
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o600 << 16
            archive.writestr(info, content)
    return stream.getvalue()


def _directory_files(directory: Path) -> dict[str, str]:
    result = {}
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            raise RuntimeError(f"release symlinks are unsupported: {path}")
        if path.is_file():
            result[path.relative_to(directory).as_posix()] = sha256(path.read_bytes())
    return result


def _validate_v2_candidate(
    stage: Path,
    checks: object,
    expected_context: dict[str, object] | None = None,
) -> dict[str, object]:
    context = evidence.validate_candidate(
        stage, checks, False, expected_context=expected_context
    )
    release_evidence.validate_candidate_reports(stage, context)
    return context


def make_manifest(
    stage: Path,
    checks: dict[str, dict[str, object]],
    build_only: bool,
) -> dict[str, object]:
    from datetime import datetime, timezone

    native = {}
    for module in ("_bch_native", "_pke_native"):
        path = stage / f"{module}.json"
        raw = path.read_bytes()
        document = json.loads(raw)
        if document.get("schema") != "vcb-native-build-v1":
            raise RuntimeError(f"invalid native manifest: {path}")
        if sha256(path.read_bytes()) != sha256(raw):
            raise RuntimeError(f"native manifest changed while reading: {path}")
        native[module] = document
    targets = [document["target"] for document in native.values()]
    if targets[0] != targets[1]:
        raise RuntimeError("native modules target different interpreters")
    if len({document["python_sha256"] for document in native.values()}) != 1:
        raise RuntimeError("native modules have different Python source bindings")
    if not (stage / "vcb-kem.pyz").is_file():
        raise RuntimeError("release application was not produced")
    document = {
        "schema": SCHEMA,
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "status": "build-only-not-a-release" if build_only else "verified-local-build",
        "target": targets[0],
        "target_id": target_id(targets[0]),
        "application": "vcb-kem.pyz",
        "native_manifests": native,
        "checks": checks,
        "security_scope": "Research-only local build evidence; not a security certification.",
    }
    if not build_only:
        for name in REQUIRED_CHECKS:
            if not checks.get(name, {}).get("passed"):
                raise RuntimeError(f"required release check did not pass: {name}")
        if (stage / "launcher.py").read_bytes() != LAUNCHER_SOURCE.encode("utf-8"):
            raise RuntimeError("release launcher source does not match the publishing implementation")
    document["evidence_context"] = (
        evidence.validate_candidate(stage, checks, True)
        if build_only
        else _validate_v2_candidate(stage, checks)
    )
    files = _directory_files(stage)
    for name in INVENTORY_EXCEPTIONS:
        files.pop(name, None)
    files["vcb-kem.pyz"] = sha256((stage / "vcb-kem.pyz").read_bytes())
    document["files"] = files
    document["release_id"] = sha256(
        json.dumps(document, sort_keys=True, separators=(",", ":")).encode("utf-8")
    )[:32]
    return document


def pointer_bytes(document: dict[str, object]) -> bytes:
    return json.dumps(
        document, indent=2, ensure_ascii=False, allow_nan=False
    ).encode("utf-8") + b"\n"


def pointer_document(
    manifest: dict[str, object],
    manifest_file: Path,
    output_root: Path,
    *,
    _manifest_source: Path | None = None,
) -> dict[str, object]:
    launcher = launcher_bytes()
    source = manifest_file if _manifest_source is None else _manifest_source
    if source.is_file():
        manifest_raw = source.read_bytes()
    elif manifest.get("status") != "verified-local-build":
        manifest_raw = pointer_bytes(manifest)
    else:
        raise signing.ReleaseSigningError("release manifest is missing before signing")
    document = {
        "schema": POINTER_SCHEMA,
        "target_id": manifest["target_id"],
        "manifest": manifest_file.relative_to(output_root).as_posix(),
        "manifest_sha256": sha256(manifest_raw),
        "launcher_sha256": sha256(launcher),
    }
    if manifest.get("status") == "verified-local-build":
        private_key = os.environ.get("VCB_RELEASE_SIGNING_KEY")
        key_id = os.environ.get("VCB_RELEASE_SIGNING_KEY_ID")
        if not private_key or not key_id:
            raise signing.ReleaseSigningError(
                "VCB_RELEASE_SIGNING_KEY and VCB_RELEASE_SIGNING_KEY_ID are required"
            )
        if Path(private_key).resolve().is_relative_to(output_root.resolve()):
            raise signing.ReleaseSigningError("release signing private key must be outside the release root")
        signing.sign_release_publication(
            source,
            pointer_bytes(document),
            private_key,
            key_id,
            source.parent / SIGNATURE_NAME,
            openssl=os.environ.get("VCB_RELEASE_OPENSSL", "openssl"),
        )
    return document


def _replace_bytes(path: Path, content: bytes) -> None:
    descriptor, temporary_name = tempfile.mkstemp(
        dir=path.parent, prefix=f".{path.name}-", suffix=".tmp"
    )
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(content)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def publish(
    stage: Path,
    output_root: Path,
    manifest: dict[str, object],
    build_only: bool,
) -> tuple[Path, Path]:
    if not build_only and manifest.get("status") != "verified-local-build":
        raise signing.ReleaseSigningError("a non-build publication requires a verified manifest and signature")
    if not build_only:
        context = manifest.get("evidence_context")
        if not isinstance(context, dict) or context.get("schema") != evidence.CONTEXT_SCHEMA:
            raise signing.ReleaseSigningError(
                "new release publication requires a v2 evidence context"
            )
        _validate_v2_candidate(
            stage, manifest.get("checks"), expected_context=context
        )
    output_root = output_root.resolve()
    category = "baselines" if build_only else "releases"
    destination = (
        output_root
        / category
        / manifest["target_id"]
        / manifest["release_id"]
    )
    publication = None
    if not build_only:
        publication = pointer_document(
            manifest,
            destination / "release-manifest.json",
            output_root,
            _manifest_source=stage / "release-manifest.json",
        )
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        expected_inventory = manifest["files"] | {
            "release-manifest.json": sha256(
                json.dumps(manifest, indent=2, ensure_ascii=False).encode("utf-8") + b"\n"
            )
        }
        staged_signature = stage / SIGNATURE_NAME
        if staged_signature.is_file():
            expected_inventory[SIGNATURE_NAME] = sha256(staged_signature.read_bytes())
        if _directory_files(destination) != expected_inventory:
            raise RuntimeError(f"release identifier collision with different content: {destination}")
        shutil.rmtree(stage)
    else:
        os.rename(stage, destination)
    manifest_file = destination / "release-manifest.json"
    if not build_only:
        launcher = launcher_bytes()
        launcher_path = output_root / "vcb-kem.pyz"
        previous_launcher = launcher_path.read_bytes() if launcher_path.is_file() else None
        launcher_changed = previous_launcher != launcher
        try:
            if launcher_changed:
                _replace_bytes(launcher_path, launcher)
            _atomic_json(
                pointer_path(output_root, manifest["target"]),
                publication,
            )
        except BaseException as error:
            if launcher_changed:
                try:
                    if previous_launcher is None:
                        launcher_path.unlink(missing_ok=True)
                    else:
                        _replace_bytes(launcher_path, previous_launcher)
                except BaseException as restore_error:
                    error.add_note(f"could not restore the previous launcher: {restore_error}")
            raise
        current = pointer_path(output_root, manifest["target"])
    else:
        summary = output_root / "build-summary.json"
        _atomic_json(summary, {
            "schema": "vcb-build-only-summary-v1",
            "status": "build-only-not-a-release",
            "release_published": False,
            "manifest": manifest_file.relative_to(output_root).as_posix(),
            "manifest_sha256": sha256(manifest_file.read_bytes()),
            "application": str(destination / "vcb-kem.pyz"),
            "target": manifest["target"],
            "checks": manifest["checks"],
            "native": {
                name: document["compiler"]
                for name, document in manifest["native_manifests"].items()
            },
        })
        current = summary
    return destination, current


def _safe_relative(root: Path, value: object) -> Path:
    if not isinstance(value, str) or "\\" in value or "\0" in value:
        raise RuntimeError("unsafe release path")
    relative = PurePosixPath(value)
    if relative.is_absolute() or ".." in relative.parts or not relative.parts:
        raise RuntimeError("unsafe release path")
    result = root.joinpath(*relative.parts).resolve()
    if not result.is_relative_to(root.resolve()):
        raise RuntimeError("release path escapes its output root")
    return result


def _verify_release(pointer: Path, output_root: Path) -> dict[str, object]:
    output_root = output_root.resolve(strict=True)
    pointer = pointer.resolve(strict=True)
    pointer_raw = pointer.read_bytes()
    document = signing.decode_json(pointer_raw, "release pointer")
    fields = {"schema", "target_id", "manifest", "manifest_sha256", "launcher_sha256"}
    if not isinstance(document, dict) or set(document) != fields:
        raise RuntimeError("invalid release pointer fields")
    if document["schema"] != POINTER_SCHEMA:
        raise RuntimeError("unsupported release pointer")
    target = runtime_target()
    launcher_archives = {sha256(launcher_bytes())}
    launcher_sources = {sha256(LAUNCHER_SOURCE.encode("utf-8"))}
    if not target["gil_disabled"]:
        launcher_archives.add(sha256(launcher_bytes(LEGACY_LAUNCHER_SOURCE)))
        launcher_sources.add(sha256(LEGACY_LAUNCHER_SOURCE.encode("utf-8")))
    if document["launcher_sha256"] not in launcher_archives:
        raise RuntimeError("release pointer is bound to a different launcher")
    expected_target = target_id(target)
    if document["target_id"] != expected_target:
        raise RuntimeError("release pointer does not match the current interpreter")
    manifest_path = _safe_relative(output_root, document["manifest"])
    trust_anchor = os.environ.get("VCB_RELEASE_TRUST_ANCHOR")
    if not trust_anchor:
        raise signing.ReleaseSigningError("VCB_RELEASE_TRUST_ANCHOR is required")
    authenticated = signing.verify_release_publication(
        pointer,
        manifest_path,
        manifest_path.parent / SIGNATURE_NAME,
        trust_anchor,
        output_root,
        pointer_bytes=pointer_raw,
    )
    raw = authenticated["manifest_bytes"]
    if sha256(raw) != document["manifest_sha256"]:
        raise RuntimeError("release manifest hash mismatch")
    manifest = signing.decode_json(raw, "release manifest")
    if not isinstance(manifest, dict):
        raise RuntimeError("release manifest must be an object")
    if manifest.get("schema") != SCHEMA or manifest.get("status") != "verified-local-build":
        raise RuntimeError("the selected artifact is not a verified release")
    if manifest.get("target") != target or manifest.get("target_id") != expected_target:
        raise RuntimeError("release ABI/architecture does not match this interpreter")
    for name in REQUIRED_CHECKS:
        if not manifest.get("checks", {}).get(name, {}).get("passed"):
            raise RuntimeError(f"release check is missing or failed: {name}")
    directory = manifest_path.parent
    files = manifest.get("files")
    actual_files = set(_directory_files(directory)) - INVENTORY_EXCEPTIONS
    if not isinstance(files, dict) or set(files) != actual_files:
        raise RuntimeError("release file inventory differs from its manifest")
    for name, expected_hash in files.items():
        path = _safe_relative(directory, name)
        if sha256(path.read_bytes()) != expected_hash:
            raise RuntimeError(f"release file hash mismatch: {name}")
    published_context = manifest.get("evidence_context")
    if isinstance(published_context, dict) and published_context.get("schema") == evidence.LEGACY_CONTEXT_SCHEMA:
        published_context = None
    if published_context is not None:
        _validate_v2_candidate(
            directory, manifest.get("checks"), expected_context=published_context
        )
    if files.get("launcher.py") not in launcher_sources:
        raise RuntimeError("release launcher source is missing or changed")
    native = manifest.get("native_manifests")
    if not isinstance(native, dict) or set(native) != {"_bch_native", "_pke_native"}:
        raise RuntimeError("release does not contain exactly the required native modules")
    python_ids = set()
    for module, native_document in native.items():
        if native_document.get("module") != module or native_document.get("target") != manifest["target"]:
            raise RuntimeError(f"release native target mismatch: {module}")
        python_ids.add(native_document.get("python_sha256"))
        binary = native_document.get("binary")
        expected_name = f"{module}{manifest['target']['ext_suffix']}"
        if not isinstance(binary, dict) or binary.get("filename") != expected_name:
            raise RuntimeError(f"release native filename mismatch: {module}")
        if files.get(expected_name) != binary.get("sha256"):
            raise RuntimeError(f"release native binary binding mismatch: {module}")
    if len(python_ids) != 1:
        raise RuntimeError("release native modules have different Python source bindings")
    if manifest.get("application") != "vcb-kem.pyz":
        raise RuntimeError("unexpected release application")
    application = _safe_relative(directory, manifest["application"])
    if not application.is_file():
        raise RuntimeError("release application is missing")
    return authenticated | {
        "application": application,
        "manifest": manifest,
        "manifest_path": manifest_path,
        "pointer": pointer,
        "pointer_document": document,
        "release_root": output_root,
    }


def verify_release(pointer: Path, output_root: Path) -> tuple[Path, dict[str, object]]:
    authenticated = _verify_release(pointer, output_root)
    return authenticated["application"], authenticated["manifest"]


def prepare_release(
    pointer: Path,
    output_root: Path,
    *,
    _after_verify=None,
) -> tuple[Path, dict[str, object]]:
    from vcb_kem import _trusted_directory as trusted

    authenticated = _verify_release(pointer, output_root)
    manifest = authenticated["manifest"]
    directory = authenticated["manifest_path"].parent
    files = manifest["files"]
    expected = {"vcb-kem.pyz": files["vcb-kem.pyz"]}
    for module, native_document in manifest["native_manifests"].items():
        filename = native_document["binary"]["filename"]
        expected[filename] = native_document["binary"]["sha256"]
    sources = []
    for name, expected_hash in expected.items():
        content = _safe_relative(directory, name).read_bytes()
        if sha256(content) != expected_hash:
            raise RuntimeError(f"release execution file hash mismatch: {name}")
        sources.append((name, content, expected_hash))
    if _after_verify is not None:
        _after_verify()

    if os.name == "nt":
        base = Path(os.environ.get("LOCALAPPDATA") or (Path.home() / "AppData" / "Local"))
    else:
        base = Path.home() / ".cache"
    if not base.is_absolute():
        raise RuntimeError("the per-user release snapshot base must be absolute")

    def ensure(path: Path) -> Path:
        try:
            return trusted.verify_trusted_directory(path)
        except trusted.TrustedDirectoryError:
            if path.exists():
                raise
        try:
            return trusted.create_trusted_directory(path)
        except trusted.TrustedDirectoryError:
            if not path.exists():
                raise
            return trusted.verify_trusted_directory(path)

    if not base.exists():
        ensure(base)
    root = ensure(base / "vcb-kem")
    releases = ensure(root / "release-v1")
    snapshot = ensure(releases / authenticated["payload"]["manifest_sha256"])
    copies = {}
    for name, content, expected_hash in sources:
        destination = snapshot / name
        if destination.exists():
            if not destination.is_file() or sha256(destination.read_bytes()) != expected_hash:
                raise RuntimeError(f"trusted release snapshot hash mismatch: {name}")
        else:
            descriptor, temporary_name = tempfile.mkstemp(prefix=f".{name}-", dir=snapshot)
            temporary = Path(temporary_name)
            try:
                with os.fdopen(descriptor, "wb") as stream:
                    stream.write(content)
                    stream.flush()
                    os.fsync(stream.fileno())
                if sha256(temporary.read_bytes()) != expected_hash:
                    raise RuntimeError(f"staged release snapshot hash mismatch: {name}")
                try:
                    os.link(temporary, destination)
                except FileExistsError:
                    pass
            finally:
                temporary.unlink(missing_ok=True)
        trusted.verify_trusted_file(destination)
        if sha256(destination.read_bytes()) != expected_hash:
            raise RuntimeError(f"trusted release snapshot revalidation failed: {name}")
        copies[name] = destination
    return copies["vcb-kem.pyz"], manifest
