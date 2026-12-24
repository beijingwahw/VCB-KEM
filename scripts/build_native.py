from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import struct
import subprocess
import sys
import sysconfig
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "src" / "vcb_kem"
_NATIVE_CONTRACT = runpy.run_path(str(PACKAGE / "_native.py"))
check_runtime_target = _NATIVE_CONTRACT["check_runtime_target"]
runtime_target = _NATIVE_CONTRACT["runtime_target"]
sha256 = _NATIVE_CONTRACT["sha256"]


def python_source_hashes() -> dict[str, str]:
    return {
        path.name: sha256(path.read_bytes())
        for path in sorted(PACKAGE.iterdir(), key=lambda path: path.name)
        if path.name.endswith(".py") and path.is_file()
    }


def python_source_id() -> str:
    digest = hashlib.sha256()
    for name, content_hash in sorted(python_source_hashes().items()):
        digest.update(name.encode("utf-8"))
        digest.update(b"\0")
        digest.update(bytes.fromhex(content_hash))
        digest.update(b"\0")
    return digest.hexdigest()


MODULES = ("_bch_native", "_pke_native")
ALLOCATION_FAILPOINT_ENVIRONMENT = "VCB_NATIVE_ALLOCATION_FAILPOINT"
ALLOCATION_FAILPOINT_HEADER = r"""#ifndef VCB_ALLOCATION_FAILPOINTS
#error "allocation failpoints require the explicit diagnostic build macro"
#endif
#define _CRT_SECURE_NO_WARNINGS
#ifndef PY_SSIZE_T_CLEAN
#define PY_SSIZE_T_CLEAN
#endif
#include <Python.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int vcb_allocation_failpoint(const char *api, const char *function)
{
    static char previous[160];
    static unsigned long calls;
    const char *configured = getenv("VCB_NATIVE_ALLOCATION_FAILPOINT");
    char prefix[112];
    char *end;
    char *index;
    int prefix_length;
    unsigned long expected;

    if (configured == NULL) {
        configured = "";
    }
    if (strlen(configured) >= sizeof(previous)) {
        previous[0] = 0;
        calls = 0;
        return 0;
    }
    if (strcmp(configured, previous) != 0) {
        memcpy(previous, configured, strlen(configured) + 1u);
        calls = 0;
    }
    if (configured[0] == 0) {
        return 0;
    }
    prefix_length = snprintf(prefix, sizeof(prefix), "%s:%s:", api, function);
    if (prefix_length < 0 || (size_t)prefix_length >= sizeof(prefix)) {
        return 0;
    }
    if (strncmp(configured, prefix, (size_t)prefix_length) != 0) {
        return 0;
    }
    index = configured + prefix_length;
    expected = strtoul(index, &end, 10);
    if (end == index || *end != 0 || expected == 0) {
        return 0;
    }
    calls++;
    return calls == expected;
}

static PyObject *vcb_diagnostic_bytes(
    const char *function, const char *data, Py_ssize_t size
)
{
    if (vcb_allocation_failpoint("PyBytes_FromStringAndSize", function)) {
        PyErr_SetString(PyExc_MemoryError, "VCB diagnostic allocation failure");
        return NULL;
    }
    return (PyBytes_FromStringAndSize)(data, size);
}

static PyObject *vcb_diagnostic_bool(const char *function, long value)
{
    if (vcb_allocation_failpoint("PyBool_FromLong", function)) {
        PyErr_SetString(PyExc_MemoryError, "VCB diagnostic allocation failure");
        return NULL;
    }
    return (PyBool_FromLong)(value);
}

static PyObject *vcb_diagnostic_tuple(
    const char *function, Py_ssize_t count, PyObject *left, PyObject *right
)
{
    if (vcb_allocation_failpoint("PyTuple_Pack", function)) {
        PyErr_SetString(PyExc_MemoryError, "VCB diagnostic allocation failure");
        return NULL;
    }
    if (count != 2) {
        PyErr_SetString(PyExc_RuntimeError, "diagnostic tuple wrapper requires two items");
        return NULL;
    }
    return (PyTuple_Pack)(count, left, right);
}

static PyObject *vcb_diagnostic_build_value(const char *function, const char *format, ...)
{
    PyObject *result;
    va_list arguments;

    if (vcb_allocation_failpoint("Py_BuildValue", function)) {
        PyErr_SetString(PyExc_MemoryError, "VCB diagnostic allocation failure");
        return NULL;
    }
    va_start(arguments, format);
    result = Py_VaBuildValue(format, arguments);
    va_end(arguments);
    return result;
}

static PyObject *vcb_diagnostic_module_create(const char *function, PyModuleDef *module)
{
    if (vcb_allocation_failpoint("PyModule_Create", function)) {
        PyErr_SetString(PyExc_MemoryError, "VCB diagnostic allocation failure");
        return NULL;
    }
    return PyModule_Create2(module, PYTHON_API_VERSION);
}

#define PyBytes_FromStringAndSize(data, size) \
    vcb_diagnostic_bytes(__func__, (data), (size))
#define PyBool_FromLong(value) vcb_diagnostic_bool(__func__, (value))
#define PyTuple_Pack(count, left, right) \
    vcb_diagnostic_tuple(__func__, (count), (left), (right))
#undef Py_BuildValue
#define Py_BuildValue(...) vcb_diagnostic_build_value(__func__, __VA_ARGS__)
#undef PyModule_Create
#define PyModule_Create(module) vcb_diagnostic_module_create(__func__, (module))
"""
WINDOWS_ARCHITECTURES = {"win-amd64": "x64", "win32": "x86", "win-arm64": "arm64"}
PE_MACHINES = {"win-amd64": 0x8664, "win32": 0x014C, "win-arm64": 0xAA64}
ELF_MACHINES = {"linux-x86_64": 62, "linux-aarch64": 183}
MACHO_CPU_TYPES = {"x86_64": 0x01000007, "arm64": 0x0100000C}
MACHO_CPU_SUBTYPES = {"x86_64": {0x3, 0x8}, "arm64": {0x0, 0x1}}
MACHO_CPU_SUBTYPE_CAPABILITY_MASK = 0xFF000000
INHERITED_ENVIRONMENT = (
    "CPATH",
    "C_INCLUDE_PATH",
    "COMPILER_PATH",
    "LIBRARY_PATH",
    "GCC_EXEC_PREFIX",
    "GCC_SPECS",
    "DEPENDENCIES_OUTPUT",
    "SUNPRO_DEPENDENCIES",
    "SOURCE_DATE_EPOCH",
    "SDKROOT",
    "MACOSX_DEPLOYMENT_TARGET",
    "LD_RUN_PATH",
    "ZERO_AR_DATE",
)


def extension_filename(module: str = "_bch_native") -> str:
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not suffix:
        raise RuntimeError("Python does not provide an extension suffix")
    return f"{module}{suffix}"


def manifest_path(output_directory: Path, module: str) -> Path:
    return output_directory / f"{module}.json"


def target_id(target: dict[str, object] | None = None) -> str:
    selected = runtime_target() if target is None else target
    cache_tag = str(selected["cache_tag"])
    if selected.get("gil_disabled") and not cache_tag.endswith("t"):
        cache_tag += "t"
    value = f"{cache_tag}-{selected['platform']}"
    if not re.fullmatch(r"[A-Za-z0-9_.-]+", value):
        raise RuntimeError(f"unsafe native target identifier: {value}")
    return value


def _windows_environment_key(environment: dict[str, str], name: str) -> str:
    for key in environment:
        if key.lower() == name.lower():
            return key
    return name


def _path(environment: dict[str, str]) -> str | None:
    return environment.get(_windows_environment_key(environment, "PATH"))


def _vs_environment(target: dict[str, object]) -> dict[str, str]:
    if os.name != "nt":
        raise RuntimeError("MSVC builds require a Windows host and interpreter")
    architecture = WINDOWS_ARCHITECTURES[target["platform"]]
    environment = os.environ.copy()
    configured = environment.get("VSCMD_ARG_TGT_ARCH")
    if configured and configured.lower() != architecture:
        raise RuntimeError(
            f"configured MSVC target {configured} does not match interpreter target {architecture}"
        )
    if shutil.which("cl", path=_path(environment)):
        return environment

    vswhere = (
        Path(os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"))
        / "Microsoft Visual Studio"
        / "Installer"
        / "vswhere.exe"
    )
    if not vswhere.is_file():
        raise RuntimeError("MSVC is required; cl.exe and vswhere.exe were not found")
    installation = subprocess.check_output(
        [
            str(vswhere),
            "-latest",
            "-products",
            "*",
            "-requires",
            "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
            "-property",
            "installationPath",
        ],
        encoding=("mbcs" if os.name == "nt" else "utf-8"),
    ).strip()
    scripts = {
        "x64": "vcvars64.bat",
        "x86": "vcvars32.bat",
        "arm64": "vcvarsarm64.bat",
    }
    vcvars = (
        Path(installation)
        / "VC"
        / "Auxiliary"
        / "Build"
        / scripts[architecture]
    )
    if not vcvars.is_file():
        raise RuntimeError(
            f"MSVC environment for interpreter target {architecture} not found: {vcvars}"
        )
    command = f'cmd.exe /d /s /c ""{vcvars}" 1>nul && set"'
    variables = subprocess.check_output(command, encoding=("mbcs" if os.name == "nt" else "utf-8"), errors="replace")
    for line in variables.splitlines():
        if "=" in line and not line.startswith("="):
            name, value = line.split("=", 1)
            environment[_windows_environment_key(environment, name)] = value
    if not shutil.which("cl", path=_path(environment)):
        raise RuntimeError(f"{vcvars.name} did not provide cl.exe for {architecture}")
    return environment


def _split_environment_flags(environment: dict[str, str]) -> dict[str, list[str]]:
    if os.name != "nt":
        return {
            name: shlex.split(environment.get(name, ""))
            for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS")
        }
    if not any(environment.get(name) for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS")):
        return {name: [] for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS")}

    import ctypes

    convert = ctypes.windll.shell32.CommandLineToArgvW
    convert.argtypes = [ctypes.c_wchar_p, ctypes.POINTER(ctypes.c_int)]
    convert.restype = ctypes.POINTER(ctypes.c_wchar_p)
    ctypes.windll.kernel32.LocalFree.argtypes = [ctypes.c_void_p]
    ctypes.windll.kernel32.LocalFree.restype = ctypes.c_void_p
    result = {}
    for name in ("CPPFLAGS", "CFLAGS", "LDFLAGS"):
        count = ctypes.c_int()
        pointer = convert(environment.get(name, ""), ctypes.byref(count))
        if not pointer:
            raise RuntimeError(f"cannot parse {name}")
        try:
            result[name] = [pointer[index] for index in range(count.value)]
        finally:
            ctypes.windll.kernel32.LocalFree(pointer)
    return result


def _environment_record(environment: dict[str, str]) -> dict[str, str]:
    names = INHERITED_ENVIRONMENT + (
        "CL",
        "_CL_",
        "LINK",
        "_LINK_",
        "INCLUDE",
        "LIB",
        "LIBPATH",
    )
    for name in ("CL", "_CL_", "LINK", "_LINK_", "CCC_OVERRIDE_OPTIONS", "GCC_SPECS"):
        if environment.get(name):
            raise RuntimeError(
                f"implicit compiler option variable {name} is unsupported; use explicit flags"
            )
    return {name: environment[name] for name in names if environment.get(name)}


def _macro_arguments(source: Path, target: dict[str, object]) -> tuple[list[str], str, str]:
    source_hash = sha256(source.read_bytes())
    python_hash = python_source_id()
    definitions = {
        "VCB_SOURCE_SHA256": f'"{source_hash}"',
        "VCB_PYTHON_SHA256": f'"{python_hash}"',
        "VCB_BUILD_ABI": f'"{target["soabi"]}"',
        "VCB_POINTER_BITS": str(target["pointer_bits"]),
        "VCB_LITTLE_ENDIAN": "1" if target["byteorder"] == "little" else "0",
    }
    if target["gil_disabled"]:
        definitions["Py_GIL_DISABLED"] = "1"
    if os.name == "nt":
        arguments = [f"/D{name}={value}" for name, value in definitions.items()]
    else:
        arguments = [f"-D{name}={value}" for name, value in definitions.items()]
    return arguments, source_hash, python_hash


def _run_identity(command: list[str], environment: dict[str, str], **kwargs) -> dict[str, object]:
    completed = subprocess.run(
        command,
        env=environment,
        capture_output=True,
        encoding=("mbcs" if os.name == "nt" else "utf-8"),
        errors="replace",
        **kwargs,
    )
    return {
        "argv": command,
        "returncode": completed.returncode,
        "stdout": completed.stdout,
        "stderr": completed.stderr,
    }


def _msvc_identity(
    compiler: str,
    environment: dict[str, str],
    target: dict[str, object],
    work: Path,
) -> dict[str, object]:
    version = _run_identity([compiler], environment)
    banner = f"{version['stdout']}\n{version['stderr']}"
    if "Microsoft" not in banner or "C/C++" not in banner:
        raise RuntimeError(f"requested MSVC but the compiler identity is: {banner.strip()}")
    architecture = WINDOWS_ARCHITECTURES[target["platform"]]
    probe = work / "target-probe.c"
    markers = {
        "x64": ("defined(_M_X64)", "VCB_TARGET_X64"),
        "x86": ("defined(_M_IX86)", "VCB_TARGET_X86"),
        "arm64": ("defined(_M_ARM64) && !defined(_M_ARM64EC)", "VCB_TARGET_ARM64"),
    }
    conditions = [f"#if {condition}\n{marker}\n#endif\n" for condition, marker in markers.values()]
    probe.write_text("".join(conditions), encoding="utf-8")
    target_probe = _run_identity([compiler, "/nologo", "/EP", str(probe)], environment)
    expected = markers[architecture][1]
    markers_found = [marker for _, marker in markers.values() if marker in str(target_probe["stdout"])]
    if markers_found != [expected]:
        raise RuntimeError(
            f"MSVC target {markers_found or 'unknown'} does not match interpreter {architecture}"
        )
    return {
        "family": "msvc",
        "path": compiler,
        "version": version,
        "target_probe": target_probe,
        "target_triple": architecture,
    }


def _portable_identity(
    prefix: list[str],
    environment: dict[str, str],
    target: dict[str, object],
    requested: str | None,
) -> dict[str, object]:
    version = _run_identity([*prefix, "--version"], environment)
    if version["returncode"] != 0:
        raise RuntimeError(f"cannot execute C compiler: {prefix[0]}")
    macros = _run_identity(
        [*prefix, "-dM", "-E", "-"], environment, input=""
    )
    if macros["returncode"] != 0:
        raise RuntimeError(f"cannot query C compiler target macros: {prefix[0]}")
    macro_text = str(macros["stdout"])
    if "#define __clang__" in macro_text:
        family = "clang"
    elif "#define __GNUC__" in macro_text:
        family = "gcc"
    else:
        raise RuntimeError(f"unsupported portable C compiler: {prefix[0]}")
    if requested is not None and requested != family:
        raise RuntimeError(f"requested {requested}, but {prefix[0]} is {family}")
    config_probe = None
    if family == "clang":
        config_probe = _run_identity([*prefix, "--no-default-config", "--version"], environment)
        if config_probe["returncode"] != 0:
            detail = str(config_probe["stderr"]).strip()
            raise RuntimeError(
                f"{prefix[0]} does not support required --no-default-config"
                + (f": {detail}" if detail else "")
            )
    triple_result = _run_identity([*prefix, "-dumpmachine"], environment)
    triple = str(triple_result["stdout"]).strip()
    if triple_result["returncode"] != 0 or not triple:
        raise RuntimeError(f"compiler did not report its target triple: {prefix[0]}")
    architecture = triple.split("-", 1)[0].lower()
    expected = target["machine"]
    aliases = {"amd64": "x86_64", "arm64": "aarch64"}
    if aliases.get(architecture, architecture) != aliases.get(str(expected), expected):
        raise RuntimeError(
            f"compiler target {triple} does not match interpreter architecture {expected}"
        )
    if target["platform"].startswith("linux-") and "linux" not in triple:
        raise RuntimeError(f"compiler target {triple} is not Linux")
    versions = {
        name: match.group(1)
        for name in (
            "__GNUC__",
            "__GNUC_MINOR__",
            "__GNUC_PATCHLEVEL__",
            "__clang_major__",
            "__clang_minor__",
            "__clang_patchlevel__",
        )
        if (match := re.search(rf"^#define {name} (\d+)$", macro_text, re.MULTILINE))
    }
    return {
        "family": family,
        "path": prefix[0],
        "prefix": prefix,
        "version": version,
        "config_probe": config_probe,
        "macros_probe": macros,
        "versions": versions,
        "target_probe": triple_result,
        "target_triple": triple,
    }


def _msvc_command(
    output: Path,
    work: Path,
    source: Path,
    target: dict[str, object],
) -> tuple[list[str], dict[str, str], dict[str, object], str, str]:
    environment = _vs_environment(target)
    compiler = shutil.which("cl", path=_path(environment))
    if compiler is None:
        raise RuntimeError("MSVC compiler not found")
    identity = _msvc_identity(compiler, environment, target, work)
    flags = _split_environment_flags(environment)
    inherited = _environment_record(environment)
    include = Path(sysconfig.get_paths()["include"])
    platinclude = Path(sysconfig.get_paths()["platinclude"])
    library_directory = Path(
        sysconfig.get_config_var("LIBDIR")
        or Path(sysconfig.get_config_var("installed_platbase")) / "libs"
    )
    debug_suffix = "_d" if target["debug"] else ""
    thread_suffix = "t" if target["gil_disabled"] else ""
    python_library = f"python{sysconfig.get_config_var('py_version_nodot')}{thread_suffix}{debug_suffix}.lib"
    library = library_directory / python_library
    if not library.is_file():
        raise RuntimeError(f"Python import library for this ABI was not found: {library}")
    definitions, source_hash, python_hash = _macro_arguments(source, target)
    pdb = work / f"{source.stem}.pdb"
    command = [
        compiler,
        "/nologo",
        "/MDd" if target["debug"] else "/MD",
        "/D_DEBUG" if target["debug"] else "/DNDEBUG",
        "/LD",
        "/O2",
        "/Oy-",
        "/GS",
        "/guard:cf",
        "/W4",
        "/WX",
        "/std:c11",
        "/Z7",
        *flags["CPPFLAGS"],
        *flags["CFLAGS"],
        *definitions,
        f"/I{include}",
        f"/I{platinclude}",
        str(source),
        f"/Fe{output}",
        f"/Fo{work}{os.sep}",
        "/link",
        f"/LIBPATH:{library_directory}",
        python_library,
        *flags["LDFLAGS"],
        "/INCREMENTAL:NO",
        "/DYNAMICBASE",
        "/NXCOMPAT",
        "/guard:cf",
        "/DEBUG:FULL",
        f"/PDB:{pdb.name}",
    ]
    identity["environment"] = inherited
    return command, environment, identity, source_hash, python_hash


def _portable_command(
    output: Path,
    source: Path,
    target: dict[str, object],
    requested: str | None,
) -> tuple[list[str], dict[str, str], dict[str, object], str, str]:
    environment = os.environ.copy()
    cc = shlex.split(environment.get("CC", "cc"))
    if requested is not None:
        prefix = [requested]
    else:
        prefix = cc
    if not prefix:
        raise RuntimeError("CC does not name a C compiler")
    if len(prefix) != 1:
        raise RuntimeError(
            "CC must name one compiler executable; wrappers and inline flags are unsupported"
        )
    compiler = shutil.which(prefix[0], path=environment.get("PATH"))
    if compiler is None:
        raise RuntimeError(f"C compiler not found: {prefix[0]}")
    prefix = [compiler, *prefix[1:]]
    inherited = _environment_record(environment)
    flags = _split_environment_flags(environment)
    identity = _portable_identity(prefix, environment, target, requested)
    config_flags = ["--no-default-config"] if identity["family"] == "clang" else []
    definitions, source_hash, python_hash = _macro_arguments(source, target)
    linker_style = (
        ["-bundle", "-undefined", "dynamic_lookup"]
        if target["platform"].startswith("macosx-")
        else ["-shared"]
    )
    command = [
        *prefix,
        *config_flags,
        "-std=c11",
        "-O2",
        "-g",
        "-fno-omit-frame-pointer",
        "-fno-strict-aliasing",
        "-fPIC",
        "-fvisibility=hidden",
        "-fstack-protector-strong",
        "-Wall",
        "-Wextra",
        "-Werror",
        *flags["CPPFLAGS"],
        *flags["CFLAGS"],
        *definitions,
        f"-I{sysconfig.get_paths()['include']}",
        f"-I{sysconfig.get_paths()['platinclude']}",
        str(source),
        *linker_style,
        "-o",
        str(output),
        *flags["LDFLAGS"],
    ]
    identity["environment"] = inherited
    return command, environment, identity, source_hash, python_hash


def _validate_macho(path: Path, target: dict[str, object]) -> dict[str, object]:
    content = path.read_bytes()
    check_runtime_target(target)
    if content[:4] in {b"\xca\xfe\xba\xbe", b"\xca\xfe\xba\xbf"}:
        raise RuntimeError(f"universal/fat Mach-O is unsupported; build a thin target binary: {path}")
    if len(content) < 28:
        raise RuntimeError(f"native output is not a complete Mach-O header: {path}")
    magics = {
        b"\xcf\xfa\xed\xfe": (64, "little", 0xFEEDFACF),
        b"\xce\xfa\xed\xfe": (32, "little", 0xFEEDFACE),
        b"\xfe\xed\xfa\xcf": (64, "big", 0xFEEDFACF),
        b"\xfe\xed\xfa\xce": (32, "big", 0xFEEDFACE),
    }
    try:
        pointer_bits, byteorder, magic = magics[content[:4]]
    except KeyError as error:
        raise RuntimeError(f"native output is not a thin Mach-O file: {path}") from error
    if target["pointer_bits"] != pointer_bits or target["byteorder"] != byteorder:
        raise RuntimeError(f"Mach-O class/endianness does not match interpreter: {path}")
    machine = str(target["machine"]).lower()
    expected_cpu = MACHO_CPU_TYPES.get(machine)
    allowed_subtypes = MACHO_CPU_SUBTYPES.get(machine)
    if expected_cpu is None or allowed_subtypes is None:
        raise RuntimeError(f"unsupported macOS CPU target: {target['machine']}")
    cpu_type = int.from_bytes(content[4:8], byteorder)
    cpu_subtype = int.from_bytes(content[8:12], byteorder)
    file_type = int.from_bytes(content[12:16], byteorder)
    if cpu_type != expected_cpu:
        raise RuntimeError(
            f"Mach-O CPU type 0x{cpu_type:08x} does not match interpreter {machine} "
            f"(expected 0x{expected_cpu:08x}): {path}"
        )
    if file_type != 0x8:
        raise RuntimeError(f"Mach-O output is not MH_BUNDLE: {path}")
    base_subtype = cpu_subtype & ~MACHO_CPU_SUBTYPE_CAPABILITY_MASK
    if base_subtype not in allowed_subtypes:
        allowed = ", ".join(f"0x{subtype:x}" for subtype in sorted(allowed_subtypes))
        raise RuntimeError(
            f"Mach-O CPU subtype 0x{cpu_subtype:08x} (base 0x{base_subtype:x}) "
            f"does not match interpreter {machine}; allowed base subtypes: {allowed}: {path}"
        )
    return {
        "format": "Mach-O",
        "magic": magic,
        "cpu_type": cpu_type,
        "cpu_subtype": cpu_subtype,
        "file_type": file_type,
    }


def validate_binary(path: Path, target: dict[str, object]) -> dict[str, object]:
    content = path.read_bytes()
    if target["platform"] in PE_MACHINES:
        if len(content) < 0x40 or content[:2] != b"MZ":
            raise RuntimeError(f"native output is not a PE file: {path}")
        pe_offset = struct.unpack_from("<I", content, 0x3C)[0]
        if len(content) < pe_offset + 26 or content[pe_offset:pe_offset + 4] != b"PE\0\0":
            raise RuntimeError(f"invalid PE header: {path}")
        machine = struct.unpack_from("<H", content, pe_offset + 4)[0]
        optional_magic = struct.unpack_from("<H", content, pe_offset + 24)[0]
        expected_magic = 0x20B if target["pointer_bits"] == 64 else 0x10B
        if machine != PE_MACHINES[target["platform"]] or optional_magic != expected_magic:
            raise RuntimeError(f"PE architecture does not match interpreter: {path}")
        return {"format": "PE", "machine": machine, "optional_magic": optional_magic}
    if target["platform"] in ELF_MACHINES:
        if len(content) < 20 or content[:4] != b"\x7fELF":
            raise RuntimeError(f"native output is not an ELF file: {path}")
        expected_class = 2 if target["pointer_bits"] == 64 else 1
        expected_data = 1 if target["byteorder"] == "little" else 2
        if content[4] != expected_class or content[5] != expected_data:
            raise RuntimeError(f"ELF class/endianness does not match interpreter: {path}")
        byteorder = "little" if content[5] == 1 else "big"
        kind = int.from_bytes(content[16:18], byteorder)
        machine = int.from_bytes(content[18:20], byteorder)
        if kind != 3 or machine != ELF_MACHINES[target["platform"]]:
            raise RuntimeError(f"ELF architecture does not match interpreter: {path}")
        return {"format": "ELF", "machine": machine, "type": kind}
    if target["platform"].startswith("macosx-"):
        return _validate_macho(path, target)
    raise RuntimeError(f"unsupported native binary format for {target['platform']}")


def _atomic_json(path: Path, document: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{path.name}-", dir=path.parent)
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(document, stream, indent=2, ensure_ascii=False, allow_nan=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def _build(
    modules: tuple[str, ...],
    output_directory: Path,
    compiler: str | None,
) -> tuple[Path, ...]:
    target = runtime_target()
    check_runtime_target(target)
    if compiler == "msvc" and os.name != "nt":
        raise RuntimeError("MSVC is only supported for a Windows interpreter")
    if compiler in ("gcc", "clang") and os.name == "nt":
        raise RuntimeError("GCC/Clang release builds currently require a Linux interpreter")
    output_directory = output_directory.resolve()
    output_directory.mkdir(parents=True, exist_ok=True)
    targets = []
    for module in modules:
        if module not in MODULES:
            raise ValueError(f"unknown native module: {module}")
        source = PACKAGE / f"{module}.c"
        if not source.is_file():
            raise RuntimeError(f"native source not found: {source}")
        with tempfile.TemporaryDirectory(prefix=f".{module}-", dir=output_directory) as directory:
            work = Path(directory)
            output = work / f"{module}{target['ext_suffix']}"
            if os.name == "nt":
                command, environment, identity, source_hash, python_hash = _msvc_command(
                    output, work, source, target
                )
            else:
                command, environment, identity, source_hash, python_hash = _portable_command(
                    output, source, target, compiler
                )
            completed = subprocess.run(
                command,
                cwd=work,
                env=environment,
                capture_output=True,
                encoding=("mbcs" if os.name == "nt" else "utf-8"),
                errors="replace",
            )
            if completed.returncode or not output.is_file():
                raise RuntimeError(
                    f"native compiler failed for {module} ({completed.returncode})\n"
                    f"argv: {command}\nstdout:\n{completed.stdout}\nstderr:\n{completed.stderr}"
                )
            binary_format = validate_binary(output, target)
            debug_symbols = []
            for candidate in work.glob("*.pdb"):
                debug_symbols.append({
                    "filename": candidate.name,
                    "sha256": sha256(candidate.read_bytes()),
                })
                os.replace(candidate, output_directory / candidate.name)
            destination = output_directory / output.name
            os.replace(output, destination)
            document = {
                "schema": "vcb-native-build-v1",
                "module": module,
                "created_utc": datetime.now(timezone.utc).isoformat(),
                "target": target,
                "target_id": target_id(target),
                "python_sha256": python_hash,
                "python_sources": python_source_hashes(),
                "source": {
                    "path": source.relative_to(ROOT).as_posix(),
                    "name": source.name,
                    "sha256": source_hash,
                },
                "binary": {
                    "filename": destination.name,
                    "sha256": sha256(destination.read_bytes()),
                    **binary_format,
                },
                "debug_symbols": debug_symbols,
                "compiler": {
                    **identity,
                    "argv": command,
                    "cwd": str(work),
                    "environment": identity["environment"],
                    "stdout": completed.stdout,
                    "stderr": completed.stderr,
                    "returncode": completed.returncode,
                },
            }
            _atomic_json(manifest_path(output_directory, module), document)
            targets.append(destination)
    return tuple(targets)


def build_native(
    module: str = "_bch_native",
    output_directory: Path | None = None,
    compiler: str | None = None,
) -> Path:
    return _build((module,), PACKAGE if output_directory is None else output_directory, compiler)[0]


def build_natives(
    output_directory: Path | None = None,
    compiler: str | None = None,
) -> tuple[Path, ...]:
    return _build(MODULES, PACKAGE if output_directory is None else output_directory, compiler)


def main() -> None:
    parser = argparse.ArgumentParser(description="Build and bind the required native extensions")
    parser.add_argument("--print-path", action="store_true")
    parser.add_argument("--compiler", choices=("msvc", "gcc", "clang"))
    parser.add_argument("--output-dir", type=Path, default=PACKAGE)
    arguments = parser.parse_args()
    for target in build_natives(arguments.output_dir, arguments.compiler):
        try:
            display = target.relative_to(ROOT)
        except ValueError:
            display = target
        print(target if arguments.print_path else display)


if __name__ == "__main__":
    main()
