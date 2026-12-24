"""Exercise the real native KEM on explicitly sized worker-thread stacks."""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import queue
import subprocess
import sys
import tempfile
import traceback


_DEFAULT_STACK_SIZES = (53248, 65536)
_AARCH64_PLATFORM_STACK_SIZES = (131072, 196608)
_LINUX_CTYPES_ABI_BY_MACHINE = {
    "x86_64": "glibc-x86-64",
    "amd64": "glibc-x86-64",
    "aarch64": "glibc-aarch64",
    "arm64": "glibc-aarch64",
}


def _default_stack_sizes() -> tuple[int, ...]:
    return _DEFAULT_STACK_SIZES


def _callback_state() -> dict[str, object]:
    return {
        "entered": False,
        "scenario_returned": False,
        "result_queued": False,
        "exception": None,
    }


def _exception_document(error: BaseException) -> dict[str, str]:
    return {
        "type": type(error).__name__,
        "message": str(error),
        "traceback": traceback.format_exc(),
    }


def _run_python_callback(run, result, state: dict[str, object]) -> None:
    state["entered"] = True
    state.setdefault("scenario_returned", False)
    state.setdefault("result_queued", False)
    state.setdefault("exception", None)
    try:
        outcome = run()
    except BaseException as error:
        state["exception"] = _exception_document(error)
        outcome = {
            "ok": False,
            "failure_class": "python-callback-error",
            "error": str(error),
            "traceback": traceback.format_exc(),
        }
    else:
        state["scenario_returned"] = True
    try:
        result.put(outcome)
    except BaseException as error:
        queue_exception = _exception_document(error)
        state["result_queue_exception"] = queue_exception
        if state["exception"] is None:
            state["exception"] = queue_exception
        return
    state["result_queued"] = True


def _callback_outcome(result, state: dict[str, object]) -> dict[str, object]:
    try:
        outcome = result.get_nowait()
    except queue.Empty:
        exception = state.get("exception")
        if isinstance(exception, dict):
            return {
                "ok": False,
                "failure_class": "python-callback-error",
                "error": exception["message"],
                "traceback": exception["traceback"],
                "callback": dict(state),
            }
        return {
            "ok": False,
            "failure_class": "callback-no-result-indeterminate",
            "error": "The native callback returned no Python result; callback startup and native scenario completion are indeterminate.",
            "callback": dict(state),
        }
    if not isinstance(outcome, dict):
        return {
            "ok": False,
            "failure_class": "native-scenario-failure",
            "error": "The Python callback returned a non-object outcome.",
            "callback": dict(state),
        }
    outcome["callback"] = dict(state)
    return outcome


def _stack_bounds_valid(document: dict[str, object]) -> bool:
    low = document.get("low")
    high = document.get("high_exclusive")
    size = document.get("reported_stack_bytes")
    guard = document.get("guard_bytes")
    return (
        type(low) is int
        and type(high) is int
        and type(size) is int
        and type(guard) is int
        and low >= 0
        and size > 0
        and guard >= 0
        and high - low == size
    )


def _stack_span_document(low: int, size: int, guard: int) -> dict[str, object]:
    document = {
        "low": low,
        "high_exclusive": low + size,
        "reported_stack_bytes": size,
        "guard_bytes": guard,
    }
    if not _stack_bounds_valid(document):
        raise ValueError("invalid native thread stack bounds")
    return document


def _linux_ctypes_abi() -> str | None:
    import ctypes

    abi = _LINUX_CTYPES_ABI_BY_MACHINE.get(platform.machine().lower())
    if (
        abi is None
        or not sys.platform.startswith("linux")
        or sys.byteorder != "little"
        or ctypes.sizeof(ctypes.c_void_p) != 8
        or ctypes.sizeof(ctypes.c_ulong) != 8
    ):
        return None
    try:
        libc = os.confstr("CS_GNU_LIBC_VERSION")
    except (AttributeError, OSError, ValueError):
        libc = None
    if libc and libc.startswith("glibc"):
        return abi
    return abi if platform.libc_ver()[0] == "glibc" else None


def _linux_ctypes_abi_supported() -> bool:
    return _linux_ctypes_abi() is not None


def _linux_thread_stack_minimum() -> int | None:
    try:
        minimum = os.sysconf("SC_THREAD_STACK_MIN")
    except (AttributeError, OSError, ValueError):
        return None
    return minimum if type(minimum) is int and minimum > 0 else None


class _UnsupportedWorkerConfiguration(RuntimeError):
    def __init__(self, message: str, *, details: dict[str, object] | None = None) -> None:
        super().__init__(message)
        self.details = dict(details or {})


def _linux_thread_stack_document(
    libc, thread, source: str, abi_scope: str
) -> dict[str, object]:
    import ctypes

    libc.pthread_getattr_np.argtypes = [ctypes.c_ulong, ctypes.c_void_p]
    libc.pthread_getattr_np.restype = ctypes.c_int
    libc.pthread_attr_getstack.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_size_t),
    ]
    libc.pthread_attr_getstack.restype = ctypes.c_int
    libc.pthread_attr_getguardsize.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_size_t),
    ]
    libc.pthread_attr_getguardsize.restype = ctypes.c_int
    libc.pthread_attr_destroy.argtypes = [ctypes.c_void_p]
    libc.pthread_attr_destroy.restype = ctypes.c_int
    attribute = ctypes.create_string_buffer(256)
    try:
        error = libc.pthread_getattr_np(thread, attribute)
        if error:
            raise OSError(error, "pthread_getattr_np failed")
        address = ctypes.c_void_p()
        size = ctypes.c_size_t()
        guard = ctypes.c_size_t()
        try:
            error = libc.pthread_attr_getstack(
                attribute, ctypes.byref(address), ctypes.byref(size)
            )
            if error:
                raise OSError(error, "pthread_attr_getstack failed")
            error = libc.pthread_attr_getguardsize(attribute, ctypes.byref(guard))
            if error:
                raise OSError(error, "pthread_attr_getguardsize failed")
        finally:
            libc.pthread_attr_destroy(attribute)
        if address.value is None:
            raise OSError("pthread_attr_getstack returned a null stack address")
        document = _stack_span_document(address.value, size.value, guard.value)
        document.update({
            "api": "pthread_getattr_np/pthread_attr_getstack/pthread_attr_getguardsize",
            "source": source,
            "abi_scope": abi_scope,
            "meaning": "Parent-observed pthread stack bounds and guard used for requested-size verification, not native high-water usage.",
        })
        return document
    except (AttributeError, OSError, ValueError) as error:
        return {
            "status": "unavailable",
            "api": "pthread_getattr_np/pthread_attr_getstack/pthread_attr_getguardsize",
            "source": source,
            "abi_scope": abi_scope,
            "error": str(error),
        }


def _thread_stack_document() -> dict[str, object]:
    if sys.platform == "win32":
        import ctypes

        try:
            kernel = ctypes.WinDLL("kernel32", use_last_error=True)
            kernel.GetCurrentThreadStackLimits.argtypes = [
                ctypes.POINTER(ctypes.c_size_t),
                ctypes.POINTER(ctypes.c_size_t),
            ]
            kernel.GetCurrentThreadStackLimits.restype = None
            low = ctypes.c_size_t()
            high = ctypes.c_size_t()
            kernel.GetCurrentThreadStackLimits(ctypes.byref(low), ctypes.byref(high))
            return {
                "api": "GetCurrentThreadStackLimits",
                "span_bytes": high.value - low.value,
                "meaning": "Current thread stack limits used for reservation-size verification, not stack high-water usage.",
            }
        except (AttributeError, OSError) as error:
            return {"status": "unavailable", "error": str(error)}
    if sys.platform.startswith("linux"):
        import ctypes

        abi_scope = None
        try:
            abi_scope = _linux_ctypes_abi()
            if abi_scope is None:
                return {
                    "status": "unsupported-platform",
                    "abi_scope": None,
                    "supported_abi_scopes": sorted(set(_LINUX_CTYPES_ABI_BY_MACHINE.values())),
                }
            libc = ctypes.CDLL(None, use_errno=True)
            libc.pthread_self.restype = ctypes.c_ulong
            return _linux_thread_stack_document(
                libc, libc.pthread_self(), "callback thread via pthread_self", abi_scope
            )
        except (AttributeError, OSError) as error:
            return {"status": "unavailable", "error": str(error)}
    return {"status": "unsupported-platform"}


def _run_windows_thread(stack_bytes: int, run) -> dict[str, object]:
    import ctypes

    result = queue.SimpleQueue()
    state = _callback_state()
    callback_type = ctypes.WINFUNCTYPE(ctypes.c_uint32, ctypes.c_void_p)

    def callback(_):
        _run_python_callback(run, result, state)
        return 0

    start = callback_type(callback)
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateThread.argtypes = [
        ctypes.c_void_p,
        ctypes.c_size_t,
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
    ]
    kernel.CreateThread.restype = ctypes.c_void_p
    kernel.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    kernel.WaitForSingleObject.restype = ctypes.c_uint32
    kernel.GetExitCodeThread.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32)]
    kernel.GetExitCodeThread.restype = ctypes.c_int32
    kernel.CloseHandle.argtypes = [ctypes.c_void_p]
    kernel.CloseHandle.restype = ctypes.c_int32
    identifier = ctypes.c_uint32()
    handle = kernel.CreateThread(
        None,
        stack_bytes,
        ctypes.cast(start, ctypes.c_void_p),
        None,
        0x00010000,
        ctypes.byref(identifier),
    )
    if not handle:
        raise RuntimeError(f"CreateThread failed with Win32 error {ctypes.get_last_error()}")
    try:
        status = kernel.WaitForSingleObject(handle, 90000)
        if status == 0x00000102:
            raise TimeoutError("native Windows stack worker timed out")
        if status != 0:
            raise RuntimeError(f"WaitForSingleObject failed with status {status}")
        exit_code = ctypes.c_uint32()
        if not kernel.GetExitCodeThread(handle, ctypes.byref(exit_code)):
            raise RuntimeError("GetExitCodeThread failed")
    finally:
        kernel.CloseHandle(handle)
    outcome = _callback_outcome(result, state)
    outcome["native_exit_code"] = exit_code.value
    if exit_code.value and outcome.get("ok"):
        outcome["ok"] = False
        outcome["failure_class"] = "native-scenario-failure"
        outcome["error"] = f"native callback exited with {exit_code.value}"
    outcome["runner"] = "CreateThread with STACK_SIZE_PARAM_IS_A_RESERVATION"
    return outcome


def _run_linux_thread(stack_bytes: int, run) -> dict[str, object]:
    import ctypes
    import errno

    abi_scope = _linux_ctypes_abi()
    if abi_scope is None:
        raise _UnsupportedWorkerConfiguration(
            "Linux ctypes thread inspection requires 64-bit little-endian glibc on x86-64 or AArch64"
        )
    result = queue.SimpleQueue()
    state = _callback_state()
    callback_type = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p)

    def callback(_):
        _run_python_callback(run, result, state)
        return 0

    start = callback_type(callback)
    libc = ctypes.CDLL(None, use_errno=True)
    libc.pthread_attr_init.argtypes = [ctypes.c_void_p]
    libc.pthread_attr_init.restype = ctypes.c_int
    libc.pthread_attr_setstacksize.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    libc.pthread_attr_setstacksize.restype = ctypes.c_int
    libc.pthread_attr_destroy.argtypes = [ctypes.c_void_p]
    libc.pthread_attr_destroy.restype = ctypes.c_int
    libc.pthread_create.argtypes = [
        ctypes.POINTER(ctypes.c_ulong),
        ctypes.c_void_p,
        ctypes.c_void_p,
        ctypes.c_void_p,
    ]
    libc.pthread_create.restype = ctypes.c_int
    libc.pthread_join.argtypes = [ctypes.c_ulong, ctypes.POINTER(ctypes.c_void_p)]
    libc.pthread_join.restype = ctypes.c_int
    attribute = ctypes.create_string_buffer(256)
    status = libc.pthread_attr_init(attribute)
    if status:
        raise OSError(status, "pthread_attr_init failed")
    thread = ctypes.c_ulong()
    stack_size_applied = False
    try:
        status = libc.pthread_attr_setstacksize(attribute, stack_bytes)
        if status == 0:
            stack_size_applied = True
            status = libc.pthread_create(
                ctypes.byref(thread),
                attribute,
                ctypes.cast(start, ctypes.c_void_p),
                None,
            )
    finally:
        libc.pthread_attr_destroy(attribute)
    if status and not stack_size_applied:
        minimum = _linux_thread_stack_minimum()
        if minimum is not None and stack_bytes < minimum:
            raise _UnsupportedWorkerConfiguration(
                f"requested stack {stack_bytes} is below the runtime pthread minimum {minimum}",
                details={
                    "callback": dict(state),
                    "thread_configuration": {
                        "api": "pthread_attr_setstacksize",
                        "status": "rejected-before-thread-create",
                        "error_number": status,
                        "errno_name": errno.errorcode.get(status),
                        "error": os.strerror(status),
                        "requested_stack_bytes": stack_bytes,
                        "pthread_stack_min_bytes": minimum,
                        "stack_size_applied": False,
                        "abi_scope": abi_scope,
                        "meaning": "A runtime pthread configuration constraint, not a KEM crash, safety result or high-water measurement.",
                    },
                    "thread_stack": {
                        "status": "unsupported-platform-size",
                        "api": "pthread_attr_setstacksize",
                        "abi_scope": abi_scope,
                    },
                },
            )
    if status:
        operation = "pthread_create" if stack_size_applied else "pthread_attr_setstacksize"
        raise OSError(status, f"{operation} failed")
    thread_stack = _linux_thread_stack_document(
        libc,
        thread,
        "parent thread after pthread_create and before pthread_join",
        abi_scope,
    )
    join_status = libc.pthread_join(thread, None)
    outcome = _callback_outcome(result, state)
    if join_status and outcome.get("ok"):
        outcome["ok"] = False
        outcome["failure_class"] = "native-scenario-failure"
    if join_status:
        outcome["join_error"] = str(OSError(join_status, "pthread_join failed"))
    outcome["thread_stack"] = thread_stack
    outcome["runner"] = "pthread_create with explicit pthread_attr_setstacksize"
    return outcome


def _stack_is_verified(document: dict[str, object], requested: int) -> bool:
    if sys.platform == "win32":
        span = document.get("span_bytes")
        rounded = ((requested + 65535) // 65536) * 65536
        return (
            isinstance(span, int)
            and requested - 4096 <= span <= rounded
        )
    if sys.platform.startswith("linux"):
        return (
            document.get("reported_stack_bytes") == requested
            and _stack_bounds_valid(document)
        )
    return False


def _verify_loaded_native(module, document: dict[str, object]) -> None:
    from vcb_kem._native import python_source_hashes, python_source_id, runtime_target

    name = module.__name__.rsplit(".", 1)[-1]
    if document.get("module") != name:
        raise RuntimeError(f"native module identity mismatch for {name}")
    binary = document.get("binary")
    loaded = document.get("loaded_binary")
    if not isinstance(binary, dict) or not isinstance(loaded, dict):
        raise RuntimeError(f"invalid native binary metadata for {name}")
    module_file = getattr(module, "__file__", None)
    loaded_file = loaded.get("path")
    if not isinstance(module_file, str) or not isinstance(loaded_file, str):
        raise RuntimeError(f"missing native module path for {name}")
    actual_path = Path(module_file).resolve()
    if actual_path != Path(loaded_file).resolve():
        raise RuntimeError(f"native module path metadata mismatch for {name}")
    if loaded.get("source") != "verified-per-user-copy":
        raise RuntimeError(f"native module was not loaded from a verified per-user copy: {name}")
    if loaded.get("sha256") != binary.get("sha256"):
        raise RuntimeError(f"loaded native binary hash mismatch for {name}")
    target = runtime_target()
    filename = binary.get("filename")
    if (
        document.get("target") != target
        or filename != f"{name}{target['ext_suffix']}"
        or actual_path.name != filename
    ):
        raise RuntimeError(f"native filename/target binding mismatch for {name}")
    sources = python_source_hashes()
    if (
        document.get("python_sha256") != python_source_id()
        or document.get("python_sources") != sources
        or document.get("verified_python_sources") != sources
    ):
        raise RuntimeError(f"native Python source binding mismatch for {name}")


def _worker(archive: Path, stack_bytes: int) -> None:
    from vcb_kem import bch, kem, pke
    from vcb_kem._native import native_metadata
    from vcb_kem.randomness import implicit_reject

    archive = archive.resolve()
    bch._native_module()
    pke._native_module()

    def run():
        try:
            d = bytes(range(32))
            z = bytes(range(32, 64))
            message = bytes(reversed(range(32)))
            encoded = bch.encode_block(message[:16])
            assert bch.decode_block(encoded) == (message[:16], True)
            assert bch.syndromes([0, 0, 0, *encoded]) == [0] * 32
            ek, dk = kem.keygen_deterministic(d, z)
            ciphertext, shared_key = kem.encaps_deterministic(ek, message)
            assert pke.decrypt(dk[:kem.SECRET_BYTES], ciphertext) == message
            assert pke.derive_key(message, ciphertext) == shared_key
            assert kem.decaps(dk, ciphertext) == shared_key
            tampered = bytearray(ciphertext)
            tampered[0] ^= 1
            tampered = bytes(tampered)
            fallback = kem.decaps(dk, tampered)
            assert fallback != shared_key
            assert fallback == implicit_reject(z, tampered)
            assert fallback == pke.finish(message, tampered, z, 0)
            modules = (bch._native_module(), pke._native_module())
            metadata = [native_metadata(module) for module in modules]
            for module, document in zip(modules, metadata, strict=True):
                _verify_loaded_native(module, document)
            return {
                "ok": True,
                "operations": [
                    "bch_encode_decode_syndromes",
                    "keygen",
                    "encapsulate",
                    "decrypt",
                    "derive_key",
                    "valid_decapsulate",
                    "tampered_decapsulate",
                    "implicit_reject_reference",
                    "finish_reject",
                ],
                "shared_key_sha256": hashlib.sha256(shared_key).hexdigest(),
                "fallback_sha256": hashlib.sha256(fallback).hexdigest(),
                "loaded_binaries": [
                    document["loaded_binary"] for document in metadata
                ],
                "thread_stack": _thread_stack_document(),
            }
        except BaseException:
            return {
                "ok": False,
                "failure_class": "native-scenario-failure",
                "traceback": traceback.format_exc(),
            }

    try:
        if sys.platform == "win32":
            outcome = _run_windows_thread(stack_bytes, run)
        elif sys.platform.startswith("linux"):
            outcome = _run_linux_thread(stack_bytes, run)
        else:
            raise _UnsupportedWorkerConfiguration(
                f"unsupported small-stack host: {sys.platform}"
            )
    except _UnsupportedWorkerConfiguration as error:
        outcome = {
            "ok": False,
            "failure_class": "unsupported-worker-configuration",
            "error": str(error),
            "traceback": traceback.format_exc(),
        }
        outcome.update(error.details)
    except TimeoutError as error:
        outcome = {
            "ok": False,
            "failure_class": "worker-timeout",
            "error": str(error),
            "traceback": traceback.format_exc(),
        }
    except Exception as error:
        outcome = {
            "ok": False,
            "failure_class": "worker-harness-error",
            "error": str(error),
            "traceback": traceback.format_exc(),
        }
    outcome["requested_stack_bytes"] = stack_bytes
    outcome["configured_stack_bytes"] = stack_bytes
    outcome["runner_completed"] = bool(outcome.get("ok"))
    thread_stack = outcome.get("thread_stack")
    if not isinstance(thread_stack, dict):
        thread_stack = {"status": "unavailable"}
        outcome["thread_stack"] = thread_stack
    outcome["stack_verified"] = _stack_is_verified(thread_stack, stack_bytes)
    outcome["stack_verification_rule"] = (
        "Windows: OS stack limits must match the requested reservation up to 64-KiB allocation granularity and one 4-KiB guard allowance."
        if sys.platform == "win32"
        else "Linux: pthread_attr_getstack must report exactly the requested stack size."
    )
    if not outcome.get("ok"):
        outcome.setdefault("failure_class", "native-scenario-failure")
    print(json.dumps(outcome))
    if not outcome.get("ok"):
        raise SystemExit(1)


def _process_text(value) -> str:
    if value is None:
        return ""
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="replace")
    return str(value)


def _one(archive: Path, stack_bytes: int) -> dict[str, object]:
    command = [
        sys.executable,
        str(Path(__file__).resolve()),
        "--worker",
        "--archive",
        str(archive),
        "--stack-size",
        str(stack_bytes),
    ]
    environment = os.environ.copy()
    environment.pop("PYTHONPATH", None)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    started = datetime.now(timezone.utc).isoformat()
    base = {
        "requested_stack_bytes": stack_bytes,
        "argv": command,
        "started_utc": started,
    }
    try:
        completed = subprocess.run(
            command,
            env=environment,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=120,
        )
    except subprocess.TimeoutExpired as error:
        return base | {
            "passed": False,
            "failure_class": "worker-timeout",
            "returncode": None,
            "stdout": _process_text(error.stdout),
            "stderr": _process_text(error.stderr),
            "error": str(error),
        }
    except OSError as error:
        return base | {
            "passed": False,
            "failure_class": "worker-launch-error",
            "returncode": None,
            "stdout": "",
            "stderr": "",
            "error": str(error),
        }

    result = base | {
        "returncode": completed.returncode,
        "stdout": _process_text(completed.stdout),
        "stderr": _process_text(completed.stderr),
    }
    is_signal = completed.returncode < 0 and sys.platform != "win32"
    try:
        worker_output = json.loads(result["stdout"])
        if not isinstance(worker_output, dict):
            raise ValueError("worker stdout JSON is not an object")
    except (TypeError, ValueError) as error:
        result["passed"] = False
        if is_signal:
            result["failure_class"] = "worker-signal"
            result["signal_number"] = -completed.returncode
        elif completed.returncode != 0:
            result["failure_class"] = "worker-exit-error"
        else:
            result["failure_class"] = "invalid-worker-output"
        result["error"] = f"worker stdout was not one JSON object: {error}"
        return result

    reported_failure = worker_output.get("failure_class")
    result = worker_output | result
    if is_signal:
        result["passed"] = False
        result["failure_class"] = "worker-signal"
        result["signal_number"] = -completed.returncode
        if reported_failure:
            result["worker_reported_failure_class"] = reported_failure
    elif completed.returncode != 0:
        result["passed"] = False
        result["failure_class"] = reported_failure or "worker-exit-error"
    else:
        result["passed"] = bool(
            result.get("runner_completed") and result.get("stack_verified")
        )
        if not result["passed"]:
            result["failure_class"] = reported_failure or "invalid-worker-output"
    return result


def _evaluate(
    archive: Path,
    sizes: list[int],
    *,
    required_stack_bytes: int,
    schema: str,
    acceptance_scope: str,
    require_all: bool,
) -> dict[str, object]:
    from analysis.platform_metadata import platform_document as _platform_document

    archive = archive.resolve()
    results = [_one(archive, size) for size in sizes]
    required = (
        results
        if require_all
        else [result for result in results if result["requested_stack_bytes"] == required_stack_bytes]
    )
    shared_hashes = {
        result["shared_key_sha256"] for result in results if result.get("passed")
    }
    fallback_hashes = {
        result["fallback_sha256"] for result in results if result.get("passed")
    }
    consistent_shared = len(shared_hashes) <= 1
    consistent_fallback = len(fallback_hashes) <= 1
    required_count = len(results) if require_all else 1
    passed = (
        len(required) == required_count
        and all(result.get("passed") is True for result in required)
        and consistent_shared
        and consistent_fallback
    )
    report = {
        "schema": schema,
        "acceptance_scope": acceptance_scope,
        "tool": {
            "path": "analysis/small_stack.py",
            "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        },
        "passed": passed,
        "pass_meaning": (
            "The explicit AArch64 128/192 KiB native scenarios succeeded on OS-verified stacks; this is not the original 52/64 KiB acceptance or a stack high-water proof."
            if require_all
            else "The complete native scenarios succeeded on a native thread with an OS-verified 64 KiB stack; not a stack high-water proof."
        ),
        "archive": str(archive),
        "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
        "python": sys.version,
        "platform": _platform_document(),
        "machine": platform.machine(),
        "required_stack_bytes": required_stack_bytes,
        "evaluations": results,
        "consistent_shared_key_across_passing_sizes": consistent_shared,
        "consistent_fallback_across_passing_sizes": consistent_fallback,
        "limitations": [
            "The requested and platform-reported stack sizes are recorded separately; no unmeasured smaller stack is claimed to be safe.",
            "A passing scenario does not measure worst-case stack usage, signal-stack usage, other compilers or other Python builds.",
            "Native extension loading occurs on the parent thread; the ctypes callback and all listed KEM operations execute on the sized native thread.",
            "A smaller-size crash is contained in a child process and reported, not converted into a passing result.",
            "Failure to start a Python callback does not prove a native algorithm crash or safety; it is an unsupported harness configuration.",
            "Linux pthread_t=c_ulong and 256-byte pthread_attr_t ctypes declarations are limited to 64-bit little-endian glibc on x86-64 and AArch64; musl and other architectures are unsupported.",
            "PTHREAD_STACK_MIN is a pthread configuration constraint, not a KEM minimum-stack or high-water measurement.",
            "The separate AArch64 platform report never satisfies the original 52/64 KiB acceptance contract.",
            "Python immutable bytes, allocator copies and register spills are outside the native stack-wiping guarantee.",
        ],
    }
    if require_all:
        report["original_52_64_kib_acceptance"] = "not-claimed-by-this-platform-scope"
    return report


def evaluate(archive: Path, sizes: list[int]) -> dict[str, object]:
    return _evaluate(
        archive,
        sizes,
        required_stack_bytes=65536,
        schema="vcb-native-small-stack-v1",
        acceptance_scope="original-52-64-kib-required-64",
        require_all=False,
    )


def evaluate_platform(archive: Path, sizes: list[int]) -> dict[str, object]:
    if not sys.platform.startswith("linux") or _linux_ctypes_abi() != "glibc-aarch64":
        raise _UnsupportedWorkerConfiguration(
            "the explicit platform stack scope requires 64-bit little-endian glibc AArch64"
        )
    if tuple(sizes) != _AARCH64_PLATFORM_STACK_SIZES:
        raise ValueError("AArch64 platform evaluation requires exactly 131072,196608 bytes")
    minimum = _linux_thread_stack_minimum()
    if minimum is None or min(sizes) < minimum:
        raise _UnsupportedWorkerConfiguration(
            "the runtime pthread minimum is unavailable or exceeds the explicit platform scope"
        )
    return _evaluate(
        archive,
        sizes,
        required_stack_bytes=max(sizes),
        schema="vcb-native-small-stack-aarch64-v1",
        acceptance_scope="aarch64-glibc-128-192-kib-not-original-52-64",
        require_all=True,
    )


def _atomic_json(path: Path, document: dict[str, object]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary = tempfile.mkstemp(prefix=f".{path.name}-", dir=path.parent)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(document, stream, indent=2, ensure_ascii=False, allow_nan=False)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument(
        "--sizes",
        default=",".join(str(size) for size in _default_stack_sizes()),
    )
    parser.add_argument(
        "--platform-sizes",
        action="store_true",
        help="separate AArch64 glibc 128/192 KiB diagnostic, not the original 52/64 KiB contract",
    )
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("--stack-size", type=int)
    arguments = parser.parse_args()
    if arguments.worker:
        if arguments.platform_sizes:
            parser.error("--platform-sizes is not a worker option")
        if arguments.stack_size is None:
            parser.error("--worker requires --stack-size")
        sys.path.insert(0, str(arguments.archive.resolve()))
        try:
            _worker(arguments.archive.resolve(), arguments.stack_size)
        except Exception as error:
            print(json.dumps({
                "ok": False,
                "failure_class": "worker-harness-error",
                "requested_stack_bytes": arguments.stack_size,
                "configured_stack_bytes": arguments.stack_size,
                "runner_completed": False,
                "thread_stack": {"status": "unavailable"},
                "stack_verified": False,
                "error": str(error),
                "traceback": traceback.format_exc(),
            }))
            raise SystemExit(1) from error
        return
    if arguments.output is None:
        parser.error("--output is required outside worker mode")
    if arguments.platform_sizes and arguments.sizes != parser.get_default("sizes"):
        parser.error("--platform-sizes selects fixed sizes and cannot be combined with --sizes")
    try:
        sizes = [int(value, 0) for value in arguments.sizes.split(",")]
    except ValueError:
        parser.error("sizes must be comma-separated integers")
    if not sizes or any(size < 16384 or size % 4096 for size in sizes):
        parser.error("each stack size must be at least 16384 and a multiple of 4096")
    try:
        if arguments.platform_sizes:
            result = evaluate_platform(arguments.archive, list(_AARCH64_PLATFORM_STACK_SIZES))
        else:
            result = evaluate(arguments.archive, sizes)
    except _UnsupportedWorkerConfiguration as error:
        parser.error(str(error))
    if len({result.get("shared_key_sha256") for result in result["evaluations"] if result.get("passed")}) > 1:
        raise RuntimeError("small-stack runs produced inconsistent shared keys")
    _atomic_json(arguments.output, result)
    print(json.dumps({
        "passed": result["passed"],
        "acceptance_scope": result["acceptance_scope"],
        "required_stack_bytes": result["required_stack_bytes"],
        "evaluations": [
            {
                "stack": item["requested_stack_bytes"],
                "passed": item["passed"],
                "returncode": item.get("returncode"),
            }
            for item in result["evaluations"]
        ],
    }, indent=2))
    if not result["passed"]:
        message = (
            "the explicit AArch64 128/192 KiB scenarios failed\n"
            if arguments.platform_sizes
            else "the required 64 KiB native small-stack scenario failed\n"
        )
        parser.exit(1, message)


if __name__ == "__main__":
    main()
