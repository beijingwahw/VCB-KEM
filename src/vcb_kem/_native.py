from __future__ import annotations

import hashlib
import importlib.resources
from importlib.machinery import EXTENSION_SUFFIXES
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import platform
import re
import stat
import struct
import sys
import sysconfig
import tempfile
import threading
import time


_NATIVE_LOAD_LOCK = threading.RLock()
_STALE_STAGING_SECONDS = 24 * 60 * 60
NATIVE_LOAD_BOUNDARY = (
    "CPython extension loaders accept paths rather than verified open handles. "
    "The per-user native directory and its access controls are the trust boundary; "
    "same-user or administrative attackers who can modify that directory or its parents "
    "are not defeated. Copying changes dependent-DLL search locations; companion native "
    "dependencies are not authenticated and require a separate trusted search policy. "
    "Platforms without trusted-directory support fail closed."
)


SUPPORTED_PLATFORMS = {
    "win-amd64",
    "win32",
    "win-arm64",
    "linux-x86_64",
    "linux-aarch64",
}
MACOS_PLATFORM_PATTERN = re.compile(r"macosx-\d+(?:\.\d+)*-(?:x86_64|arm64)")


def sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def runtime_target() -> dict[str, object]:
    return {
        "implementation": sys.implementation.name,
        "python_version": list(sys.version_info[:3]),
        "cache_tag": sys.implementation.cache_tag,
        "soabi": sysconfig.get_config_var("SOABI"),
        "ext_suffix": sysconfig.get_config_var("EXT_SUFFIX"),
        "platform": sysconfig.get_platform(),
        "machine": platform.machine().lower(),
        "pointer_bits": struct.calcsize("P") * 8,
        "byteorder": sys.byteorder,
        "debug": bool(sysconfig.get_config_var("Py_DEBUG")),
        "gil_disabled": bool(sysconfig.get_config_var("Py_GIL_DISABLED")),
    }


def check_runtime_target(target: dict[str, object]) -> None:
    if target["implementation"] != "cpython" or target["python_version"][:2] != [3, 14]:
        raise RuntimeError("unsupported native target: CPython 3.14 is required")
    if (
        target["platform"] not in SUPPORTED_PLATFORMS
        and not MACOS_PLATFORM_PATTERN.fullmatch(target["platform"])
    ):
        raise RuntimeError(f"unsupported native target platform: {target['platform']}")
    if target["pointer_bits"] not in (32, 64):
        raise RuntimeError(f"unsupported native pointer width: {target['pointer_bits']}")
    if not target["soabi"] or not target["ext_suffix"]:
        raise RuntimeError("Python does not provide a native extension ABI")


def python_source_hashes(package: str = "vcb_kem") -> dict[str, str]:
    root = importlib.resources.files(package)
    return {
        item.name: sha256(item.read_bytes())
        for item in sorted(root.iterdir(), key=lambda item: item.name)
        if item.name.endswith(".py") and item.is_file()
    }


def python_source_id(package: str = "vcb_kem") -> str:
    digest = hashlib.sha256()
    for name, content_hash in sorted(python_source_hashes(package).items()):
        digest.update(name.encode("utf-8"))
        digest.update(b"\0")
        digest.update(bytes.fromhex(content_hash))
        digest.update(b"\0")
    return digest.hexdigest()


def _read_manifest(module: str) -> tuple[dict[str, object], bytes]:
    resource = importlib.resources.files("vcb_kem").joinpath(f"{module}.json")
    try:
        raw = resource.read_bytes()
    except FileNotFoundError as error:
        raise RuntimeError(
            f"native build manifest for {module} is missing; run "
            "'python scripts/build_native.py' or use a complete release"
        ) from error
    document = json.loads(raw)
    if not isinstance(document, dict) or document.get("schema") != "vcb-native-build-v1":
        raise RuntimeError(f"unsupported native build manifest for {module}")
    if document.get("module") != module:
        raise RuntimeError(f"native module identity mismatch for {module}")
    return document, raw


def _binary_directory() -> Path:
    package = sys.modules["vcb_kem"]
    archive = getattr(package.__loader__, "archive", None)
    if archive is not None:
        return Path(archive).resolve().parent
    package_file = getattr(package, "__file__", None)
    if package_file is not None and Path(package_file).is_file():
        return Path(package_file).resolve().parent
    raise RuntimeError("cannot locate native extensions for this Python package loader")


def _verify_manifest(module: str) -> tuple[dict[str, object], bytes, Path]:
    document, raw = _read_manifest(module)
    target = runtime_target()
    check_runtime_target(target)
    if document.get("target") != target:
        raise RuntimeError(f"native interpreter/ABI mismatch for {module}")
    python_id = python_source_id()
    if document.get("python_sha256") != python_id:
        raise RuntimeError(f"native Python source binding mismatch for {module}")
    source = document.get("source")
    if not isinstance(source, dict) or source.get("name") != f"{module}.c":
        raise RuntimeError(f"invalid native source binding for {module}")
    source_resource = importlib.resources.files("vcb_kem").joinpath(source["name"])
    if sha256(source_resource.read_bytes()) != source.get("sha256"):
        raise RuntimeError(f"native C source binding mismatch for {module}")
    binary = document.get("binary")
    if not isinstance(binary, dict):
        raise RuntimeError(f"invalid native binary binding for {module}")
    filename = binary.get("filename")
    if filename != f"{module}{target['ext_suffix']}" or Path(filename).name != filename:
        raise RuntimeError(f"native filename/ABI mismatch for {module}")
    path = _binary_directory() / filename
    if not path.is_file() or sha256(path.read_bytes()) != binary.get("sha256"):
        raise RuntimeError(f"native binary hash mismatch for {module}: {path}")
    return document, raw, path


def _ensure_private_directory(path: Path) -> Path:
    api = importlib.import_module("vcb_kem._trusted_directory")
    try:
        return api.verify_trusted_directory(path)
    except api.TrustedDirectoryError:
        if path.exists():
            raise
    try:
        return api.create_trusted_directory(path)
    except api.TrustedDirectoryError:
        if not path.exists():
            raise
        return api.verify_trusted_directory(path)


def _trusted_native_root() -> Path:
    if os.name == "nt":
        base = Path(os.environ.get("LOCALAPPDATA") or (Path.home() / "AppData" / "Local"))
    else:
        base = Path.home() / ".cache"
    if not base.is_absolute():
        raise RuntimeError("the per-user native cache base must be an absolute path")
    if not base.exists():
        _ensure_private_directory(base)
    application = _ensure_private_directory(base / "vcb-kem")
    return _ensure_private_directory(application / "native-v1")


def _protected_binary_path(module: str, document: dict[str, object]) -> Path:
    python_id = document["python_sha256"]
    binary_hash = document["binary"]["sha256"]
    directory = _ensure_private_directory(
        _trusted_native_root() / f"{module}-{python_id[:16]}-{binary_hash}"
    )
    return directory / document["binary"]["filename"]


def _read_regular_file(path: Path) -> bytes:
    initial = path.lstat()
    attributes = getattr(initial, "st_file_attributes", 0)
    if (
        not stat.S_ISREG(initial.st_mode)
        or stat.S_ISLNK(initial.st_mode)
        or attributes & getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0)
    ):
        raise RuntimeError(f"native binary is not a regular file: {path}")
    flags = os.O_RDONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0)
    descriptor = os.open(path, flags)
    with os.fdopen(descriptor, "rb") as stream:
        opened = os.fstat(stream.fileno())
        if not stat.S_ISREG(opened.st_mode):
            raise RuntimeError(f"native binary is not a regular file: {path}")
        if (initial.st_dev, initial.st_ino) != (opened.st_dev, opened.st_ino):
            raise RuntimeError(f"native binary changed while being opened: {path}")
        content = stream.read()
    final = path.lstat()
    if (final.st_dev, final.st_ino) != (opened.st_dev, opened.st_ino):
        raise RuntimeError(f"native binary changed while being read: {path}")
    return content


def _verify_protected_binary(module: str, path: Path, expected_hash: str) -> None:
    if sha256(_read_regular_file(path)) != expected_hash:
        raise RuntimeError(f"trusted native binary hash mismatch for {module}: {path}")


def _remove_stale_staging(directory: Path, module: str) -> None:
    cutoff = time.time() - _STALE_STAGING_SECONDS
    for candidate in directory.glob(f".{module}-*.tmp"):
        try:
            info = candidate.lstat()
            if stat.S_ISREG(info.st_mode) and info.st_mtime < cutoff:
                candidate.unlink()
        except OSError:
            continue


def _prepare_native_binary(
    module: str, document: dict[str, object], source: Path
) -> Path:
    expected_hash = document["binary"]["sha256"]
    protected = _protected_binary_path(module, document)
    _remove_stale_staging(protected.parent, module)
    try:
        _verify_protected_binary(module, protected, expected_hash)
        return protected
    except FileNotFoundError:
        pass

    content = source.read_bytes()
    if sha256(content) != expected_hash:
        raise RuntimeError(f"native binary hash mismatch before protected copy: {source}")
    descriptor, staging_name = tempfile.mkstemp(
        prefix=f".{module}-", suffix=".tmp", dir=protected.parent
    )
    staging = Path(staging_name)
    try:
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(content)
            stream.flush()
            os.fsync(stream.fileno())
        if sha256(_read_regular_file(staging)) != expected_hash:
            raise RuntimeError(f"staged native binary hash mismatch for {module}")
        try:
            os.link(staging, protected)
        except FileExistsError:
            pass
        _verify_protected_binary(module, protected, expected_hash)
    finally:
        try:
            staging.unlink()
        except OSError:
            pass
    return protected


def load_native(module: str):
    with _NATIVE_LOAD_LOCK:
        return _load_native(module)


def _validate_loaded_native(
    module: str, loaded, document: dict[str, object], protected: Path
):
    info = loaded._vcb_build_info()
    expected = {
        "source_sha256": document["source"]["sha256"],
        "python_sha256": document["python_sha256"],
        "abi": document["target"]["soabi"],
        "pointer_bits": document["target"]["pointer_bits"],
        "byteorder": document["target"]["byteorder"],
    }
    if info != expected:
        raise RuntimeError(f"embedded native build identity mismatch for {module}")
    if Path(loaded.__file__).resolve() != protected.resolve():
        raise RuntimeError(f"actual native module path mismatch for {module}")
    _verify_protected_binary(module, protected, document["binary"]["sha256"])
    return loaded


def _load_native(module: str):
    if module not in ("_bch_native", "_pke_native"):
        raise ValueError(f"unknown native module: {module}")
    document, _, source_path = _verify_manifest(module)
    fullname = f"vcb_kem.{module}"
    existing = sys.modules.get(fullname)
    protected = _protected_binary_path(module, document)
    if existing is not None:
        if Path(existing.__file__).resolve() != protected.resolve():
            raise RuntimeError(f"native module already loaded from another path: {fullname}")
        _verify_protected_binary(module, protected, document["binary"]["sha256"])
        return _validate_loaded_native(module, existing, document, protected)

    protected = _prepare_native_binary(module, document, source_path)
    spec = spec_from_file_location(fullname, protected)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot create native extension loader: {protected}")
    try:
        loaded = module_from_spec(spec)
        sys.modules[fullname] = loaded
        spec.loader.exec_module(loaded)
        return _validate_loaded_native(module, loaded, document, protected)
    except BaseException:
        sys.modules.pop(fullname, None)
        raise


def native_metadata(module) -> dict[str, object]:
    name = module.__name__.rsplit(".", 1)[-1]
    document, raw, _ = _verify_manifest(name)
    if load_native(name) is not module:
        raise RuntimeError(f"native metadata requested for a different module: {name}")
    path = Path(module.__file__).resolve()
    loaded_hash = sha256(_read_regular_file(path))
    if loaded_hash != document["binary"]["sha256"]:
        raise RuntimeError(f"native metadata loaded hash mismatch for {name}")
    return {
        **document,
        "manifest_sha256": sha256(raw),
        "loaded_binary": {
            "path": str(path),
            "sha256": loaded_hash,
            "python_sha256": document["python_sha256"],
            "suffixes": EXTENSION_SUFFIXES,
            "source": "verified-per-user-copy",
            "trust_boundary": NATIVE_LOAD_BOUNDARY,
        },
        "verified_python_sources": python_source_hashes(),
        "os_name": os.name,
    }
