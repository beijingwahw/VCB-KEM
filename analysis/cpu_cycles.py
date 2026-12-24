"""Pinned, per-thread CPU core-cycle measurement without a TSC fallback."""

from __future__ import annotations

import copy
import ctypes
import errno
import os
import platform
import struct
import sys
import threading

__all__ = ["CycleCounter", "UnsupportedCycleCounter", "diagnose_cycles", "probe_cycles"]

PERF_TYPE_HARDWARE = 0
PERF_COUNT_HW_CPU_CYCLES = 0
PERF_FORMAT_TOTAL_TIME_ENABLED = 1 << 0
PERF_FORMAT_TOTAL_TIME_RUNNING = 1 << 1

_PERF_ATTR_SIZE_VER0 = 64
_PERF_EXCLUDE_KERNEL = 1 << 5
_PERF_EXCLUDE_HV = 1 << 6
_PERF_SYSCALL_NUMBERS = {"x86_64": 298, "aarch64": 241}
_PERF_READ = struct.Struct("=QQQ")


class UnsupportedCycleCounter(RuntimeError):
    """The platform cannot provide the required per-thread core cycles."""


class _ProcessorNumber(ctypes.Structure):
    _fields_ = [
        ("Group", ctypes.c_uint16),
        ("Number", ctypes.c_uint8),
        ("Reserved", ctypes.c_uint8),
    ]


class _GroupAffinity(ctypes.Structure):
    _fields_ = [
        ("Mask", ctypes.c_size_t),
        ("Group", ctypes.c_uint16),
        ("Reserved", ctypes.c_uint16 * 3),
    ]


class _PerfEventAttr(ctypes.Structure):
    _fields_ = [
        ("type", ctypes.c_uint32),
        ("size", ctypes.c_uint32),
        ("config", ctypes.c_uint64),
        ("sample_period", ctypes.c_uint64),
        ("sample_type", ctypes.c_uint64),
        ("read_format", ctypes.c_uint64),
        ("flags", ctypes.c_uint64),
        ("wakeup_events", ctypes.c_uint32),
        ("bp_type", ctypes.c_uint32),
        ("config1", ctypes.c_uint64),
    ]


def _load_windows_kernel():
    windll = getattr(ctypes, "WinDLL", None)
    if windll is None:
        raise UnsupportedCycleCounter("ctypes.WinDLL is unavailable on this Python build")
    try:
        kernel = windll("kernel32", use_last_error=True)
        specifications = {
            "GetCurrentThread": (ctypes.c_void_p, []),
            "QueryThreadCycleTime": (
                ctypes.c_int32,
                [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)],
            ),
            "GetCurrentProcessorNumberEx": (
                None,
                [ctypes.POINTER(_ProcessorNumber)],
            ),
            "GetThreadGroupAffinity": (
                ctypes.c_int32,
                [ctypes.c_void_p, ctypes.POINTER(_GroupAffinity)],
            ),
            "SetThreadGroupAffinity": (
                ctypes.c_int32,
                [
                    ctypes.c_void_p,
                    ctypes.POINTER(_GroupAffinity),
                    ctypes.POINTER(_GroupAffinity),
                ],
            ),
            "GetActiveProcessorGroupCount": (ctypes.c_uint16, []),
            "GetActiveProcessorCount": (ctypes.c_uint32, [ctypes.c_uint32]),
        }
        for name, (result, arguments) in specifications.items():
            function = getattr(kernel, name)
            function.restype = result
            function.argtypes = arguments
        return kernel
    except (AttributeError, OSError) as exc:
        raise UnsupportedCycleCounter(
            "Windows core-cycle counting requires kernel32 QueryThreadCycleTime and "
            "processor-group affinity APIs (Windows 7 or later): " + str(exc)
        ) from exc


def _load_libc():
    try:
        libc = ctypes.CDLL(None, use_errno=True)
        libc.syscall.restype = ctypes.c_long
        return libc
    except (AttributeError, OSError) as exc:
        raise UnsupportedCycleCounter("libc.syscall is unavailable: " + str(exc)) from exc


def _windows_error(function: str) -> str:
    get_last_error = getattr(ctypes, "get_last_error", None)
    code = get_last_error() if get_last_error is not None else 0
    if code:
        try:
            detail = ctypes.FormatError(code).strip()
        except (AttributeError, OSError):
            detail = os.strerror(code)
        return f"{function} failed with Win32 error {code}: {detail}"
    return f"{function} failed without a Win32 error code"


def _json_cpu(cpu):
    if isinstance(cpu, tuple):
        return list(cpu)
    return cpu


def _affinity_document(affinity: _GroupAffinity) -> dict[str, object]:
    mask = int(affinity.Mask)
    return {
        "group": int(affinity.Group),
        "mask": mask,
        "cpus": [index for index in range(mask.bit_length()) if mask & (1 << index)],
        "reserved": [int(value) for value in affinity.Reserved],
    }


def _same_affinity(left: _GroupAffinity, right: _GroupAffinity) -> bool:
    return int(left.Group) == int(right.Group) and int(left.Mask) == int(right.Mask)


class CycleCounter:
    """Measure raw current-thread core cycles while pinned to one logical CPU.

    ``cpu=None`` selects the current CPU. Linux accepts a logical CPU integer.
    Windows accepts either a flattened active-processor index or an explicit
    ``(group, number)`` pair. Instances are single-use and thread-confined.
    """

    def __init__(self, cpu: int | tuple[int, int] | None = None):
        self._requested_cpu = cpu
        self._state = "new"
        self._backend = None
        self._owner = None
        self._kernel = None
        self._libc = None
        self._fd = None
        self._counter_closed = False
        self._affinity_changed = False
        self._original_affinity = None
        self._affinity_before = None
        self._affinity_pinned = None
        self._affinity_after = None
        self._affinity_restored = None
        self._target = None
        self._actual_cpu = None
        self._post_restore_cpu = None
        self._group_offsets = {}
        self._group_counts = {}
        self._thread_handle = None
        self._last_value = None
        self._last_raw = None
        self._last_error = None
        self._read_count = 0
        self._cpu_check_count = 0
        self._nondecreasing = True
        self._min_delta = None
        self._max_delta = None
        self._os_parameters = {}
        self._counter_info = {}
        self._getcpu_api = None
        self._overhead = self._empty_overhead_document(0, [])

    def __enter__(self):
        if self._state != "new":
            raise RuntimeError(f"cannot enter a {self._state} CycleCounter")
        self._owner = threading.get_ident()
        self._state = "entering"
        try:
            if sys.platform == "win32":
                self._enter_windows()
            elif sys.platform.startswith("linux"):
                self._enter_linux()
            else:
                raise UnsupportedCycleCounter(
                    f"unsupported operating system {sys.platform!r}; only Windows and Linux "
                    "provide the required per-thread core-cycle APIs"
                )
            self._state = "active"
            self.read()
            return self
        except BaseException as exc:
            self._last_error = str(exc)
            for cleanup_error in self._cleanup():
                exc.add_note(f"CycleCounter cleanup also failed: {cleanup_error}")
            self._state = "closed"
            raise

    def __exit__(self, exc_type, exc_value, traceback):
        self.close()
        return False

    def close(self) -> None:
        """Close the counter and restore the calling thread's original affinity."""
        if self._state == "closed":
            return
        if self._state == "new":
            self._state = "closed"
            return
        if self._owner != threading.get_ident():
            raise RuntimeError("CycleCounter must be closed by its entering thread")
        errors = self._cleanup()
        self._state = "closed"
        if errors:
            error = errors[0]
            for additional in errors[1:]:
                error.add_note(f"additional cleanup failure: {additional}")
            if isinstance(error, RuntimeError):
                raise error
            raise RuntimeError(f"CycleCounter cleanup failed: {error}") from error

    def read(self) -> int:
        """Return an unscaled, nondecreasing core-cycle count for this thread."""
        if self._state != "active":
            raise RuntimeError(f"cannot read a {self._state} CycleCounter")
        if self._owner != threading.get_ident():
            self._state = "failed"
            self._last_error = "CycleCounter read called from a different thread"
            raise RuntimeError(self._last_error)
        try:
            if self._backend == "windows":
                value = self._read_windows()
            elif self._backend == "linux":
                value = self._read_linux()
            else:
                raise RuntimeError("cycle counter backend is not initialized")
            if value < 0:
                raise RuntimeError(f"negative raw core-cycle count {value}")
            if self._last_value is not None and value < self._last_value:
                self._nondecreasing = False
                raise RuntimeError(
                    "non-monotonic core-cycle count: "
                    f"previous={self._last_value}, current={value}"
                )
        except Exception as exc:
            self._state = "failed"
            self._last_error = str(exc)
            if isinstance(exc, RuntimeError):
                raise
            raise RuntimeError(f"core-cycle read failed: {exc}") from exc

        if self._last_value is not None:
            delta = value - self._last_value
            self._min_delta = delta if self._min_delta is None else min(self._min_delta, delta)
            self._max_delta = delta if self._max_delta is None else max(self._max_delta, delta)
        self._last_value = value
        self._read_count += 1
        return value

    def metadata(self) -> dict[str, object]:
        """Return JSON-serializable counter, pinning, and validation metadata."""
        return copy.deepcopy(
            {
                "schema": "vcb-kem-cpu-cycles-v1",
                "platform": {
                    "system": platform.system(),
                    "release": platform.release(),
                    "version": platform.version(),
                    "machine": platform.machine(),
                    "python": sys.version,
                    "sys_platform": sys.platform,
                },
                "counter": self._counter_info,
                "counter_state": self._state,
                "counter_closed": self._counter_closed,
                "requested_cpu": _json_cpu(self._requested_cpu),
                "requested_target_cpu": self._target,
                "actual_target_cpu": self._target,
                "actual_cpu": self._actual_cpu,
                "post_restore_cpu": self._post_restore_cpu,
                "affinity_before": self._affinity_before,
                "affinity_pinned": self._affinity_pinned,
                "affinity_after": self._affinity_after,
                "affinity_restored": self._affinity_restored,
                "os_parameters": self._os_parameters,
                "overhead": self._overhead,
                "validation": {
                    "successful_reads": self._read_count,
                    "cpu_checks": self._cpu_check_count,
                    "nondecreasing_observed": self._nondecreasing,
                    "last_cycles": self._last_value,
                    "last_raw": self._last_raw,
                    "min_delta_core_cycles": self._min_delta,
                    "max_delta_core_cycles": self._max_delta,
                    "last_error": self._last_error,
                    "migration_policy": "check before and after every read; any change is fatal",
                    "monotonicity_policy": "reject a raw count below the previous successful read",
                    "linux_multiplex_policy": (
                        "return raw cycles only when time_running == time_enabled; never rescale"
                    ),
                },
                "limitations": [
                    "Core cycles are not wall-clock time and are not converted to nanoseconds.",
                    "Only explicitly recorded OS API arguments are reported; hidden kernel timing "
                    "implementation parameters are not claimed to be known.",
                    "Empty-call overhead samples are raw observations, not calibrated operation costs.",
                ],
            }
        )

    def _cleanup(self) -> list[Exception]:
        errors = []
        try:
            try:
                if self._backend == "linux":
                    self._close_linux_counter()
                elif self._backend == "windows":
                    self._counter_closed = True
            except Exception as exc:
                errors.append(exc)
        finally:
            try:
                if self._affinity_changed:
                    if self._backend == "windows":
                        self._restore_windows_affinity()
                    elif self._backend == "linux":
                        self._restore_linux_affinity()
            except Exception as exc:
                self._affinity_restored = False
                errors.append(exc)
        return errors

    def _enter_windows(self) -> None:
        self._backend = "windows"
        self._counter_info = {
            "name": "current-thread processor core cycles",
            "api": "kernel32.QueryThreadCycleTime",
            "units": "core_cycles",
            "scope": "current_thread",
            "raw_unscaled": True,
            "tsc_substitute": False,
            "parameter_scope": "only the recorded WinAPI call arguments, not internal kernel parameters",
        }
        self._kernel = _load_windows_kernel()
        self._build_windows_cpu_catalog()
        original = _GroupAffinity()
        if not self._kernel.GetThreadGroupAffinity(self._windows_thread_handle(), ctypes.byref(original)):
            raise UnsupportedCycleCounter(_windows_error("GetThreadGroupAffinity"))
        if not original.Mask:
            raise UnsupportedCycleCounter("GetThreadGroupAffinity returned an empty affinity mask")
        self._original_affinity = original
        self._affinity_before = _affinity_document(original)
        current = self._windows_current_cpu()
        target_group, target_number = self._resolve_windows_cpu(current, original)
        self._target = self._windows_cpu_document(target_group, target_number)
        target = _GroupAffinity()
        target.Group = target_group
        target.Mask = 1 << target_number
        previous = _GroupAffinity()
        if not self._kernel.SetThreadGroupAffinity(
            self._windows_thread_handle(), ctypes.byref(target), ctypes.byref(previous)
        ):
            raise UnsupportedCycleCounter(
                _windows_error("SetThreadGroupAffinity")
                + "; choose a logical CPU allowed for this process and thread"
            )
        self._affinity_changed = True
        if previous.Mask:
            self._original_affinity = previous
            self._affinity_before = _affinity_document(previous)
        self._affinity_pinned = _affinity_document(target)
        self._os_parameters = {
            "GetCurrentThread": {
                "result": "current-thread pseudo-handle",
                "value": self._thread_handle,
                "CloseHandle_called": False,
            },
            "GetCurrentProcessorNumberEx": {
                "ProcNumber": "pointer to PROCESSOR_NUMBER output"
            },
            "GetThreadGroupAffinity": {
                "hThread": self._thread_handle,
                "GroupAffinity": "pointer to GROUP_AFFINITY output",
            },
            "SetThreadGroupAffinity": {
                "hThread": self._thread_handle,
                "GroupAffinity": _affinity_document(target),
                "PreviousGroupAffinity": _affinity_document(previous),
            },
            "QueryThreadCycleTime": {
                "ThreadHandle": "fresh GetCurrentThread pseudo-handle on every read",
                "CycleTime": "pointer to unsigned 64-bit output",
            },
        }
        self._check_windows_cpu()

    def _build_windows_cpu_catalog(self) -> None:
        group_count = int(self._kernel.GetActiveProcessorGroupCount())
        if group_count < 1:
            raise UnsupportedCycleCounter("GetActiveProcessorGroupCount returned zero")
        offset = 0
        for group in range(group_count):
            count = int(self._kernel.GetActiveProcessorCount(group))
            if count < 1 or count > ctypes.sizeof(ctypes.c_size_t) * 8:
                raise UnsupportedCycleCounter(
                    f"GetActiveProcessorCount({group}) returned invalid count {count}"
                )
            self._group_offsets[group] = offset
            self._group_counts[group] = count
            offset += count

    def _resolve_windows_cpu(
        self, current: dict[str, object], original: _GroupAffinity
    ) -> tuple[int, int]:
        requested = self._requested_cpu
        if requested is None:
            group, number = int(current["group"]), int(current["number"])
        elif isinstance(requested, tuple):
            if len(requested) != 2 or any(
                isinstance(value, bool) or not isinstance(value, int) for value in requested
            ):
                raise ValueError("Windows (group, number) must contain two integers")
            group, number = requested
        elif isinstance(requested, bool) or not isinstance(requested, int):
            raise TypeError("Windows cpu must be an integer, (group, number), or None")
        else:
            if requested < 0:
                raise ValueError("cpu must be nonnegative")
            for group, count in self._group_counts.items():
                if requested < self._group_offsets[group] + count:
                    number = requested - self._group_offsets[group]
                    break
            else:
                raise ValueError(f"flattened Windows cpu index {requested} is not active")
        if group not in self._group_counts or not 0 <= number < self._group_counts[group]:
            raise ValueError(f"Windows CPU ({group}, {number}) is not active")
        if group == int(original.Group) and not int(original.Mask) & (1 << number):
            raise ValueError(
                f"Windows CPU ({group}, {number}) is outside the original thread affinity"
            )
        return group, number

    def _windows_cpu_document(self, group: int, number: int) -> dict[str, object]:
        flat = self._group_offsets.get(group)
        return {
            "group": group,
            "number": number,
            "flat_index": None if flat is None else flat + number,
        }

    def _windows_thread_handle(self):
        handle = self._kernel.GetCurrentThread()
        if handle is None or int(handle) == 0:
            raise RuntimeError("GetCurrentThread returned an invalid pseudo-handle")
        self._thread_handle = int(handle)
        get_current = self._os_parameters.get("GetCurrentThread")
        if get_current is not None:
            get_current["value"] = self._thread_handle
        return handle

    def _windows_current_cpu(self) -> dict[str, object]:
        current = _ProcessorNumber()
        self._kernel.GetCurrentProcessorNumberEx(ctypes.byref(current))
        return self._windows_cpu_document(int(current.Group), int(current.Number))

    def _check_windows_cpu(self) -> None:
        actual = self._windows_current_cpu()
        self._actual_cpu = actual
        self._cpu_check_count += 1
        if self._target is not None and (
            actual["group"] != self._target["group"]
            or actual["number"] != self._target["number"]
        ):
            raise RuntimeError(
                f"thread migrated or affinity changed: target={self._target}, actual={actual}"
            )

    def _read_windows(self) -> int:
        self._check_windows_cpu()
        value = ctypes.c_uint64()
        handle = self._windows_thread_handle()
        if not self._kernel.QueryThreadCycleTime(handle, ctypes.byref(value)):
            raise RuntimeError(_windows_error("QueryThreadCycleTime"))
        cycles = int(value.value)
        self._last_raw = {"cycles": cycles}
        self._check_windows_cpu()
        return cycles

    def _restore_windows_affinity(self) -> None:
        previous = _GroupAffinity()
        if not self._kernel.SetThreadGroupAffinity(
            self._windows_thread_handle(),
            ctypes.byref(self._original_affinity),
            ctypes.byref(previous),
        ):
            raise RuntimeError(_windows_error("SetThreadGroupAffinity restore"))
        self._affinity_changed = False
        restored = _GroupAffinity()
        if not self._kernel.GetThreadGroupAffinity(
            self._windows_thread_handle(), ctypes.byref(restored)
        ):
            raise RuntimeError(_windows_error("GetThreadGroupAffinity after restore"))
        self._affinity_after = _affinity_document(restored)
        self._affinity_restored = _same_affinity(self._original_affinity, restored)
        self._post_restore_cpu = self._windows_current_cpu()
        self._os_parameters["restore_SetThreadGroupAffinity"] = {
            "hThread": self._thread_handle,
            "GroupAffinity": _affinity_document(self._original_affinity),
            "PreviousGroupAffinity": _affinity_document(previous),
        }
        if not self._affinity_restored:
            raise RuntimeError(
                f"Windows affinity restore mismatch: before={self._affinity_before}, "
                f"after={self._affinity_after}"
            )

    def _enter_linux(self) -> None:
        self._backend = "linux"
        self._counter_info = {
            "name": "PERF_COUNT_HW_CPU_CYCLES",
            "api": "libc.syscall(perf_event_open)",
            "units": "core_cycles",
            "scope": "current_thread",
            "raw_unscaled": True,
            "tsc_substitute": False,
            "parameter_scope": "the perf_event_open syscall and perf_event_attr arguments used",
        }
        machine = platform.machine().lower()
        if machine not in _PERF_SYSCALL_NUMBERS:
            raise UnsupportedCycleCounter(
                f"unsupported Linux architecture {machine!r}; perf_event_open syscall numbers "
                "are defined only for x86_64 and aarch64"
            )
        for name in ("sched_getaffinity", "sched_setaffinity"):
            if not hasattr(os, name):
                raise UnsupportedCycleCounter(f"os.{name} is required on Linux")
        self._libc = _load_libc()
        try:
            original = set(os.sched_getaffinity(0))
        except OSError as exc:
            raise UnsupportedCycleCounter(f"cannot inspect current thread CPU affinity: {exc}") from exc
        current = self._linux_current_cpu()
        if not original or current < 0:
            raise UnsupportedCycleCounter("Linux returned an empty affinity or invalid current CPU")
        requested = current if self._requested_cpu is None else self._requested_cpu
        if isinstance(requested, bool) or not isinstance(requested, int):
            raise TypeError("Linux cpu must be an integer or None")
        if requested < 0:
            raise ValueError("cpu must be nonnegative")
        if requested not in original:
            raise ValueError(f"CPU {requested} is outside the original thread affinity {sorted(original)}")
        self._original_affinity = original
        self._affinity_before = sorted(original)
        self._target = {"cpu": requested}
        try:
            os.sched_setaffinity(0, {requested})
        except OSError as exc:
            raise UnsupportedCycleCounter(
                f"cannot pin the current thread to CPU {requested}: {exc}"
            ) from exc
        self._affinity_changed = True
        self._affinity_pinned = [requested]
        self._check_linux_cpu()

        attr = _PerfEventAttr()
        attr.type = PERF_TYPE_HARDWARE
        attr.size = _PERF_ATTR_SIZE_VER0
        attr.config = PERF_COUNT_HW_CPU_CYCLES
        attr.read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
        attr.flags = _PERF_EXCLUDE_KERNEL | _PERF_EXCLUDE_HV
        syscall_number = _PERF_SYSCALL_NUMBERS[machine]
        self._os_parameters = {
            "perf_event_open": {
                "syscall_number": syscall_number,
                "pid": 0,
                "cpu": -1,
                "group_fd": -1,
                "flags": 0,
                "attr": {
                    "type": int(attr.type),
                    "size": int(attr.size),
                    "config": int(attr.config),
                    "read_format": int(attr.read_format),
                    "flags": int(attr.flags),
                    "disabled": False,
                    "exclude_user": False,
                    "exclude_kernel": True,
                    "exclude_hv": True,
                },
            },
            "sched_setaffinity": {"pid": 0, "cpus": [requested]},
            "sched_getcpu": {"api": self._getcpu_api},
            "perf_read": {
                "fd": "perf_event_open result",
                "requested_bytes": _PERF_READ.size,
                "layout": "native-endian unsigned u64 cycles, time_enabled, time_running",
            },
        }
        ctypes.set_errno(0)
        result = self._libc.syscall(
            ctypes.c_long(syscall_number),
            ctypes.byref(attr),
            ctypes.c_int(0),
            ctypes.c_int(-1),
            ctypes.c_int(-1),
            ctypes.c_ulong(0),
        )
        if result == -1:
            error_number = ctypes.get_errno()
            self._os_parameters["perf_event_open"]["errno"] = error_number
            self._os_parameters["perf_event_open"]["errno_name"] = errno.errorcode.get(
                error_number
            )
            raise UnsupportedCycleCounter(self._perf_error(error_number))
        if result < 0:
            raise UnsupportedCycleCounter(f"perf_event_open returned unexpected result {result}")
        self._fd = int(result)
        self._os_parameters["perf_event_open"]["returned_fd"] = self._fd

    @staticmethod
    def _perf_error(error_number: int) -> str:
        try:
            detail = os.strerror(error_number)
        except (ValueError, OverflowError):
            detail = "unknown error"
        base = f"perf_event_open failed with errno {error_number} ({detail})"
        if error_number in (errno.EPERM, errno.EACCES):
            return base + (
                "; allow per-thread performance events (inspect kernel.perf_event_paranoid) "
                "or grant CAP_PERFMON/CAP_SYS_ADMIN, then retry"
            )
        if error_number == errno.ENOSYS:
            return base + "; the running kernel does not provide perf_event_open"
        if error_number in (errno.ENODEV, errno.EOPNOTSUPP):
            return base + "; the hardware CPU-cycle PMU/event is unavailable on this machine"
        if error_number == errno.EINVAL:
            return base + (
                "; the kernel rejected the hardware cycle event, perf_event_attr version, "
                "or TOTAL_TIME_ENABLED/TOTAL_TIME_RUNNING read format"
            )
        if error_number in (errno.EMFILE, errno.ENFILE, errno.ENOMEM):
            return base + "; release resources or raise the relevant process/system limit, then retry"
        return base + "; no QPC, RDTSC, or scaled fallback is permitted"

    def _linux_current_cpu(self) -> int:
        os_function = getattr(os, "sched_getcpu", None)
        if callable(os_function):
            self._getcpu_api = "os.sched_getcpu"
            try:
                result = os_function()
            except OSError as exc:
                raise UnsupportedCycleCounter(f"os.sched_getcpu failed: {exc}") from exc
        else:
            function = getattr(self._libc, "sched_getcpu", None)
            if function is None:
                raise UnsupportedCycleCounter(
                    "neither os.sched_getcpu nor libc.sched_getcpu is available"
                )
            self._getcpu_api = "libc.sched_getcpu"
            if hasattr(function, "restype"):
                function.restype = ctypes.c_int
            if hasattr(function, "argtypes"):
                function.argtypes = []
            result = function()
        if result < 0:
            error_number = ctypes.get_errno()
            detail = os.strerror(error_number) if error_number else "no errno was set"
            raise UnsupportedCycleCounter(f"{self._getcpu_api} failed: {detail}")
        return int(result)

    def _check_linux_cpu(self) -> None:
        try:
            actual = self._linux_current_cpu()
            affinity = set(os.sched_getaffinity(0))
        except OSError as exc:
            raise RuntimeError(f"cannot verify Linux thread placement: {exc}") from exc
        self._actual_cpu = {"cpu": actual}
        self._cpu_check_count += 1
        target = self._target["cpu"]
        if actual != target or affinity != {target}:
            raise RuntimeError(
                f"thread migrated or affinity changed: target CPU {target}, "
                f"actual CPU {actual}, affinity {sorted(affinity)}"
            )

    def _read_linux(self) -> int:
        if self._fd is None:
            raise RuntimeError("perf event file descriptor is closed")
        self._check_linux_cpu()
        data = os.read(self._fd, _PERF_READ.size)
        self._check_linux_cpu()
        if len(data) != _PERF_READ.size:
            raise RuntimeError(
                f"perf event read returned {len(data)} bytes; expected exactly {_PERF_READ.size}"
            )
        cycles, enabled, running = _PERF_READ.unpack(data)
        self._last_raw = {
            "cycles": cycles,
            "time_enabled": enabled,
            "time_running": running,
        }
        if running != enabled:
            raise RuntimeError(
                "perf CPU-cycle event was multiplexed: "
                f"time_running={running}, time_enabled={enabled}; raw cycles={cycles}; "
                "refusing to rescale"
            )
        return cycles

    def _close_linux_counter(self) -> None:
        if self._fd is None:
            self._counter_closed = True
            return
        fd, self._fd = self._fd, None
        try:
            os.close(fd)
        finally:
            self._counter_closed = True

    def _restore_linux_affinity(self) -> None:
        try:
            os.sched_setaffinity(0, self._original_affinity)
            after = set(os.sched_getaffinity(0))
        except OSError as exc:
            raise RuntimeError(f"cannot restore Linux thread affinity: {exc}") from exc
        self._affinity_changed = False
        self._affinity_after = sorted(after)
        self._affinity_restored = after == self._original_affinity
        self._post_restore_cpu = {"cpu": self._linux_current_cpu()}
        self._os_parameters["restore_sched_setaffinity"] = {
            "pid": 0,
            "cpus": sorted(self._original_affinity),
        }
        if not self._affinity_restored:
            raise RuntimeError(
                f"Linux affinity restore mismatch: before={self._affinity_before}, "
                f"after={self._affinity_after}"
            )

    @staticmethod
    def _empty_overhead_document(samples_requested: int, samples: list[int]) -> dict[str, object]:
        result = {
            "name": "empty_python_callable_between_two_counter_reads",
            "measured": bool(samples),
            "samples_requested": samples_requested,
            "sample_count": len(samples),
            "samples_core_cycles": samples,
            "calibrated_operation_cost": False,
            "note": (
                "Raw deltas around a no-op Python callable, including two counter reads and "
                "placement checks; these are not a calibrated operation cost."
            ),
        }
        if samples:
            result["min_core_cycles"] = min(samples)
            result["max_core_cycles"] = max(samples)
        return result


def _validate_overhead_samples(overhead_samples: int) -> None:
    if isinstance(overhead_samples, bool) or not isinstance(overhead_samples, int):
        raise TypeError("overhead_samples must be an integer")
    if overhead_samples < 0:
        raise ValueError("overhead_samples must be nonnegative")


def _sample_overhead(counter: CycleCounter, overhead_samples: int) -> None:
    operation = lambda: None
    samples = []
    for _ in range(overhead_samples):
        started = counter.read()
        operation()
        samples.append(counter.read() - started)
    counter._overhead = counter._empty_overhead_document(overhead_samples, samples)


def _completed_probe(counter: CycleCounter) -> dict[str, object]:
    result = counter.metadata()
    result["probe_completed"] = True
    return result


def probe_cycles(
    cpu: int | tuple[int, int] | None = None, *, overhead_samples: int = 32
) -> dict[str, object]:
    """Probe real core cycles in memory and restore affinity before returning.

    Unsupported platforms and unavailable PMUs raise ``UnsupportedCycleCounter``;
    no successful-looking metadata is fabricated for a failed probe.
    """
    _validate_overhead_samples(overhead_samples)
    counter = CycleCounter(cpu)
    with counter:
        _sample_overhead(counter, overhead_samples)
    return _completed_probe(counter)


def diagnose_cycles(
    cpu: int | tuple[int, int] | None = None, *, overhead_samples: int = 32
) -> dict[str, object]:
    """Return a real counter capability probe without hiding measurement failures."""
    _validate_overhead_samples(overhead_samples)
    counter = CycleCounter(cpu)
    try:
        counter.__enter__()
    except UnsupportedCycleCounter as exc:
        cleanup_failed = any(
            note.startswith("CycleCounter cleanup also failed:")
            for note in getattr(exc, "__notes__", ())
        )
        if cleanup_failed:
            raise
        result = counter.metadata()
        result.update({
            "diagnostic_schema": "vcb-kem-pmu-capability-probe-v1",
            "status": "environment-blocked",
            "passed": False,
            "probe_completed": False,
            "release_published": False,
            "release_eligible": False,
            "error": {"type": type(exc).__name__, "message": str(exc)},
            "scope": "PMU capability probe only; not a release timing measurement.",
        })
        return result
    try:
        _sample_overhead(counter, overhead_samples)
    finally:
        counter.close()
    result = _completed_probe(counter)
    result.update({
        "diagnostic_schema": "vcb-kem-pmu-capability-probe-v1",
        "status": "completed",
        "passed": True,
        "release_published": False,
        "release_eligible": False,
        "scope": "PMU capability probe only; not a release timing measurement.",
    })
    return result
