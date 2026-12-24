import contextlib
import ctypes
import errno
import json
import struct
import unittest
from unittest import mock

from analysis import cpu_cycles


def _value(argument):
    return getattr(argument, "value", argument)


def _copy_affinity(affinity):
    result = cpu_cycles._GroupAffinity()
    result.Mask = int(affinity.Mask)
    result.Group = int(affinity.Group)
    for index in range(3):
        result.Reserved[index] = int(affinity.Reserved[index])
    return result


class FakeLinux:
    def __init__(
        self,
        *,
        current=3,
        affinity=(2, 3),
        raw_reads=None,
        syscall_result=41,
        syscall_error=0,
    ):
        self.current = current
        self.affinity = set(affinity)
        self.raw_reads = None if raw_reads is None else list(raw_reads)
        self.syscall_result = syscall_result
        self.syscall_error = syscall_error
        self.syscalls = []
        self.affinity_history = []
        self.reads = []
        self.closed = []
        self.next_cycles = 1000
        self.tick = 0

    def syscall(self, number, attr_pointer, pid, cpu, group_fd, flags):
        attr = ctypes.cast(
            attr_pointer, ctypes.POINTER(cpu_cycles._PerfEventAttr)
        ).contents
        self.syscalls.append(
            {
                "number": _value(number),
                "pid": _value(pid),
                "cpu": _value(cpu),
                "group_fd": _value(group_fd),
                "flags": _value(flags),
                "attr_type": int(attr.type),
                "attr_size": int(attr.size),
                "attr_config": int(attr.config),
                "read_format": int(attr.read_format),
                "attr_flags": int(attr.flags),
            }
        )
        ctypes.set_errno(self.syscall_error)
        return self.syscall_result

    def sched_getaffinity(self, pid):
        if pid != 0:
            raise AssertionError("affinity must address the current thread")
        return set(self.affinity)

    def sched_setaffinity(self, pid, cpus):
        if pid != 0:
            raise AssertionError("affinity must address the current thread")
        self.affinity = set(cpus)
        if len(self.affinity) == 1:
            self.current = next(iter(self.affinity))
        self.affinity_history.append(set(cpus))

    def sched_getcpu(self):
        return self.current

    def read(self, fd, count):
        self.reads.append((fd, count))
        if self.raw_reads is not None:
            cycles, enabled, running = self.raw_reads.pop(0)
        else:
            cycles = self.next_cycles
            self.next_cycles += 7
            self.tick += 1
            enabled = running = self.tick
        return struct.pack("=QQQ", cycles, enabled, running)

    def close(self, fd):
        self.closed.append(fd)


@contextlib.contextmanager
def linux_environment(fake, machine="x86_64"):
    with (
        mock.patch.object(cpu_cycles.sys, "platform", "linux"),
        mock.patch.object(cpu_cycles.platform, "machine", return_value=machine),
        mock.patch.object(cpu_cycles, "_load_libc", return_value=fake),
        mock.patch.object(
            cpu_cycles.os, "sched_getaffinity", fake.sched_getaffinity, create=True
        ),
        mock.patch.object(
            cpu_cycles.os, "sched_setaffinity", fake.sched_setaffinity, create=True
        ),
        mock.patch.object(cpu_cycles.os, "sched_getcpu", fake.sched_getcpu, create=True),
        mock.patch.object(cpu_cycles.os, "read", fake.read),
        mock.patch.object(cpu_cycles.os, "close", fake.close),
    ):
        yield fake


class FakeWindows:
    def __init__(self, *, raw_cycles=None):
        self.pseudo_handle = (1 << (ctypes.sizeof(ctypes.c_void_p) * 8)) - 2
        self.group_counts = {0: 2, 1: 2}
        self.current = (0, 1)
        self.affinity = cpu_cycles._GroupAffinity()
        self.affinity.Group = 0
        self.affinity.Mask = 0b11
        self.raw_cycles = None if raw_cycles is None else list(raw_cycles)
        self.next_cycles = 100
        self.set_calls = []
        self.query_calls = 0

    def GetCurrentThread(self):
        return self.pseudo_handle

    def GetActiveProcessorGroupCount(self):
        return len(self.group_counts)

    def GetActiveProcessorCount(self, group):
        return self.group_counts[group]

    def GetCurrentProcessorNumberEx(self, pointer):
        current = ctypes.cast(
            pointer, ctypes.POINTER(cpu_cycles._ProcessorNumber)
        ).contents
        current.Group, current.Number = self.current
        current.Reserved = 0

    def GetThreadGroupAffinity(self, handle, pointer):
        if handle != self.pseudo_handle:
            return 0
        destination = ctypes.cast(
            pointer, ctypes.POINTER(cpu_cycles._GroupAffinity)
        ).contents
        source = _copy_affinity(self.affinity)
        destination.Mask = int(source.Mask)
        destination.Group = int(source.Group)
        for index in range(3):
            destination.Reserved[index] = int(source.Reserved[index])
        return 1

    def SetThreadGroupAffinity(self, handle, pointer, previous_pointer):
        if handle != self.pseudo_handle:
            return 0
        requested = _copy_affinity(
            ctypes.cast(pointer, ctypes.POINTER(cpu_cycles._GroupAffinity)).contents
        )
        previous = ctypes.cast(
            previous_pointer, ctypes.POINTER(cpu_cycles._GroupAffinity)
        ).contents
        old = _copy_affinity(self.affinity)
        previous.Mask = int(old.Mask)
        previous.Group = int(old.Group)
        for index in range(3):
            previous.Reserved[index] = int(old.Reserved[index])
        self.set_calls.append((int(requested.Group), int(requested.Mask)))
        self.affinity = requested
        self.current = (
            int(requested.Group),
            next(index for index in range(64) if int(requested.Mask) & (1 << index)),
        )
        return 1

    def QueryThreadCycleTime(self, handle, pointer):
        if handle != self.pseudo_handle:
            return 0
        self.query_calls += 1
        if self.raw_cycles is not None:
            cycles = self.raw_cycles.pop(0)
        else:
            cycles = self.next_cycles
            self.next_cycles += 10
        ctypes.cast(pointer, ctypes.POINTER(ctypes.c_uint64)).contents.value = cycles
        return 1


@contextlib.contextmanager
def windows_environment(fake):
    with (
        mock.patch.object(cpu_cycles.sys, "platform", "win32"),
        mock.patch.object(cpu_cycles, "_load_windows_kernel", return_value=fake),
    ):
        yield fake


class PlatformTests(unittest.TestCase):
    def test_unsupported_operating_system_fails_clearly(self):
        with mock.patch.object(cpu_cycles.sys, "platform", "darwin"):
            with self.assertRaisesRegex(
                cpu_cycles.UnsupportedCycleCounter, "unsupported operating system"
            ):
                with cpu_cycles.CycleCounter():
                    self.fail("unsupported counter must not enter")

    def test_unsupported_linux_architecture_fails_before_loading_libc(self):
        with (
            mock.patch.object(cpu_cycles.sys, "platform", "linux"),
            mock.patch.object(cpu_cycles.platform, "machine", return_value="riscv64"),
            mock.patch.object(cpu_cycles, "_load_libc") as load_libc,
        ):
            with self.assertRaisesRegex(
                cpu_cycles.UnsupportedCycleCounter, "unsupported Linux architecture"
            ):
                with cpu_cycles.CycleCounter():
                    self.fail("unsupported counter must not enter")
        load_libc.assert_not_called()

    def test_perf_permission_and_availability_errors_are_actionable(self):
        cases = (
            (errno.EPERM, "kernel.perf_event_paranoid"),
            (errno.ENOSYS, "does not provide perf_event_open"),
            (errno.ENODEV, "PMU/event is unavailable"),
        )
        for error_number, message in cases:
            with self.subTest(error_number=error_number):
                fake = FakeLinux(syscall_result=-1, syscall_error=error_number)
                with linux_environment(fake):
                    counter = cpu_cycles.CycleCounter()
                    with self.assertRaisesRegex(
                        cpu_cycles.UnsupportedCycleCounter, message
                    ):
                        with counter:
                            self.fail("unavailable PMU must not enter")
                    metadata = counter.metadata()
                self.assertEqual(fake.affinity, {2, 3})
                self.assertEqual(fake.affinity_history, [{3}, {2, 3}])
                self.assertTrue(metadata["affinity_restored"])


class LibcPlacementTests(unittest.TestCase):
    def test_libc_sched_getcpu_is_used_when_os_api_is_missing(self):
        fake = FakeLinux()
        with (
            linux_environment(fake),
            mock.patch.object(cpu_cycles.os, "sched_getcpu", None, create=True),
        ):
            counter = cpu_cycles.CycleCounter()
            with counter:
                self.assertEqual(counter.read() + 7, counter.read())
            metadata = counter.metadata()
        self.assertEqual(metadata["os_parameters"]["sched_getcpu"]["api"], "libc.sched_getcpu")
        self.assertTrue(metadata["affinity_restored"])
        self.assertEqual(fake.affinity, {2, 3})


class LinuxCycleCounterTests(unittest.TestCase):
    def test_perf_arguments_raw_fields_close_and_restore(self):
        fake = FakeLinux()
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter as entered:
                self.assertIs(entered, counter)
                self.assertEqual(counter.read(), 1007)
                active = counter.metadata()
                self.assertEqual(active["affinity_before"], [2, 3])
                self.assertEqual(active["affinity_pinned"], [3])
                self.assertEqual(active["actual_cpu"], {"cpu": 3})
            metadata = counter.metadata()
            counter.close()

        self.assertEqual(fake.affinity_history, [{3}, {2, 3}])
        self.assertEqual(fake.closed, [41])
        self.assertEqual(fake.reads, [(41, 24), (41, 24)])
        self.assertEqual(len(fake.syscalls), 1)
        call = fake.syscalls[0]
        self.assertEqual(call["number"], 298)
        self.assertEqual(call["pid"], 0)
        self.assertEqual(call["cpu"], -1)
        self.assertEqual(call["group_fd"], -1)
        self.assertEqual(call["flags"], 0)
        self.assertEqual(call["attr_type"], cpu_cycles.PERF_TYPE_HARDWARE)
        self.assertEqual(call["attr_size"], 64)
        self.assertEqual(call["attr_config"], cpu_cycles.PERF_COUNT_HW_CPU_CYCLES)
        self.assertEqual(
            call["read_format"],
            cpu_cycles.PERF_FORMAT_TOTAL_TIME_ENABLED
            | cpu_cycles.PERF_FORMAT_TOTAL_TIME_RUNNING,
        )
        self.assertEqual(call["attr_flags"], (1 << 5) | (1 << 6))
        self.assertEqual(metadata["validation"]["last_raw"]["cycles"], 1007)
        self.assertEqual(metadata["validation"]["last_raw"]["time_enabled"], 2)
        self.assertEqual(metadata["validation"]["last_raw"]["time_running"], 2)
        self.assertEqual(metadata["affinity_after"], [2, 3])
        self.assertTrue(metadata["affinity_restored"])
        self.assertTrue(metadata["counter_closed"])
        self.assertEqual(metadata["os_parameters"]["perf_event_open"]["returned_fd"], 41)
        with self.assertRaisesRegex(RuntimeError, "closed CycleCounter"):
            counter.read()

    def test_explicit_cpu_and_aarch64_syscall(self):
        fake = FakeLinux(current=2, affinity=(2, 3, 4))
        with linux_environment(fake, machine="aarch64"):
            with cpu_cycles.CycleCounter(4) as counter:
                self.assertEqual(counter.metadata()["actual_cpu"], {"cpu": 4})
        self.assertEqual(fake.syscalls[0]["number"], 241)
        self.assertEqual(fake.affinity_history, [{4}, {2, 3, 4}])

    def test_multiplexed_event_fails_without_rescaling(self):
        fake = FakeLinux(raw_reads=[(100, 10, 10), (120, 12, 10)])
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                with self.assertRaisesRegex(RuntimeError, "multiplexed.*refusing to rescale"):
                    counter.read()
                with self.assertRaisesRegex(RuntimeError, "failed CycleCounter"):
                    counter.read()
            metadata = counter.metadata()
        self.assertEqual(metadata["validation"]["last_raw"]["cycles"], 120)
        self.assertEqual(metadata["validation"]["last_raw"]["time_enabled"], 12)
        self.assertEqual(metadata["validation"]["last_raw"]["time_running"], 10)
        self.assertEqual(metadata["validation"]["last_cycles"], 100)
        self.assertEqual(fake.affinity, {2, 3})
        self.assertEqual(fake.closed, [41])

    def test_nonmonotonic_raw_count_is_fatal(self):
        fake = FakeLinux(raw_reads=[(100, 1, 1), (99, 2, 2)])
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                with self.assertRaisesRegex(RuntimeError, "non-monotonic.*100.*99"):
                    counter.read()
                with self.assertRaises(RuntimeError):
                    counter.read()
            metadata = counter.metadata()
        self.assertFalse(metadata["validation"]["nondecreasing_observed"])
        self.assertEqual(metadata["validation"]["last_cycles"], 100)
        self.assertEqual(fake.affinity, {2, 3})

    def test_migration_is_fatal_and_original_affinity_is_restored(self):
        fake = FakeLinux(affinity=(2, 3, 4))
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                fake.current = 4
                with self.assertRaisesRegex(RuntimeError, "migrated or affinity changed"):
                    counter.read()
                with self.assertRaisesRegex(RuntimeError, "failed CycleCounter"):
                    counter.read()
            metadata = counter.metadata()
        self.assertEqual(metadata["actual_cpu"], {"cpu": 4})
        self.assertEqual(metadata["affinity_after"], [2, 3, 4])
        self.assertTrue(metadata["affinity_restored"])

    def test_short_perf_read_fails_and_restores(self):
        fake = FakeLinux(raw_reads=[(100, 1, 1)])
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                with mock.patch.object(cpu_cycles.os, "read", return_value=b"short"):
                    with self.assertRaisesRegex(RuntimeError, "5 bytes.*24"):
                        counter.read()
        self.assertEqual(fake.affinity, {2, 3})
        self.assertEqual(fake.closed, [41])

    def test_body_exception_still_restores_affinity(self):
        fake = FakeLinux()
        with linux_environment(fake):
            with self.assertRaisesRegex(ValueError, "measurement failed"):
                with cpu_cycles.CycleCounter():
                    raise ValueError("measurement failed")
        self.assertEqual(fake.affinity, {2, 3})
        self.assertEqual(fake.closed, [41])

    def test_close_error_does_not_skip_affinity_restoration(self):
        fake = FakeLinux()
        with linux_environment(fake):
            counter = cpu_cycles.CycleCounter()
            counter.__enter__()
            with mock.patch.object(cpu_cycles.os, "close", side_effect=OSError("close failed")):
                with self.assertRaisesRegex(RuntimeError, "cleanup failed"):
                    counter.close()
            metadata = counter.metadata()
        self.assertEqual(fake.affinity_history, [{3}, {2, 3}])
        self.assertEqual(fake.affinity, {2, 3})
        self.assertTrue(metadata["affinity_restored"])
        self.assertTrue(metadata["counter_closed"])
        self.assertEqual(metadata["counter_state"], "closed")

    def test_probe_returns_json_raw_overhead_without_operation_cost_claim(self):
        fake = FakeLinux()
        with linux_environment(fake):
            document = cpu_cycles.probe_cycles(overhead_samples=4)
        encoded = json.dumps(document, allow_nan=False)
        self.assertIsInstance(encoded, str)
        self.assertTrue(document["probe_completed"])
        self.assertEqual(document["counter_state"], "closed")
        self.assertTrue(document["affinity_restored"])
        self.assertEqual(document["overhead"]["sample_count"], 4)
        self.assertEqual(len(document["overhead"]["samples_core_cycles"]), 4)
        self.assertTrue(
            all(value >= 0 for value in document["overhead"]["samples_core_cycles"])
        )
        self.assertFalse(document["overhead"]["calibrated_operation_cost"])


class CycleCounterDiagnosticTests(unittest.TestCase):
    def test_eperm_returns_real_blocked_metadata_and_restores_affinity(self):
        fake = FakeLinux(syscall_result=-1, syscall_error=errno.EPERM)
        with linux_environment(fake):
            document = cpu_cycles.diagnose_cycles(overhead_samples=0)
        self.assertEqual(document["diagnostic_schema"], "vcb-kem-pmu-capability-probe-v1")
        self.assertEqual(document["status"], "environment-blocked")
        self.assertFalse(document["passed"])
        self.assertFalse(document["probe_completed"])
        self.assertFalse(document["release_published"])
        self.assertFalse(document["release_eligible"])
        self.assertEqual(document["error"]["type"], "UnsupportedCycleCounter")
        self.assertEqual(
            document["error"]["message"],
            cpu_cycles.CycleCounter._perf_error(errno.EPERM),
        )
        parameters = document["os_parameters"]["perf_event_open"]
        self.assertEqual(parameters["errno"], errno.EPERM)
        self.assertEqual(parameters["errno_name"], "EPERM")
        self.assertNotIn("returned_fd", parameters)
        self.assertEqual(document["counter_state"], "closed")
        self.assertTrue(document["counter_closed"])
        self.assertTrue(document["affinity_restored"])
        self.assertEqual(document["affinity_after"], [2, 3])
        self.assertEqual(fake.affinity_history, [{3}, {2, 3}])
        self.assertEqual(fake.affinity, {2, 3})

    def test_success_is_only_a_capability_probe(self):
        fake = FakeLinux()
        with linux_environment(fake):
            document = cpu_cycles.diagnose_cycles(overhead_samples=2)
        self.assertEqual(document["status"], "completed")
        self.assertTrue(document["passed"])
        self.assertTrue(document["probe_completed"])
        self.assertFalse(document["release_published"])
        self.assertFalse(document["release_eligible"])
        self.assertIn("not a release timing measurement", document["scope"])
        self.assertEqual(document["overhead"]["sample_count"], 2)
        self.assertTrue(document["affinity_restored"])
        self.assertTrue(document["counter_closed"])
        json.dumps(document, allow_nan=False)

    def test_read_failure_is_not_reclassified_as_environment_blocked(self):
        fake = FakeLinux(raw_reads=[(100, 1, 1), (120, 2, 1)])
        with linux_environment(fake):
            with self.assertRaisesRegex(RuntimeError, "multiplexed.*refusing to rescale"):
                cpu_cycles.diagnose_cycles(overhead_samples=1)
        self.assertEqual(fake.affinity, {2, 3})
        self.assertEqual(fake.closed, [41])

    def test_entry_cleanup_failure_is_not_returned_as_environment_blocked(self):
        fake = FakeLinux(syscall_result=-1, syscall_error=errno.EPERM)
        with (
            linux_environment(fake),
            mock.patch.object(
                cpu_cycles.CycleCounter,
                "_restore_linux_affinity",
                side_effect=RuntimeError("injected restore failure"),
            ),
        ):
            with self.assertRaises(cpu_cycles.UnsupportedCycleCounter) as caught:
                cpu_cycles.diagnose_cycles(overhead_samples=0)
        self.assertTrue(
            any(
                "injected restore failure" in note
                for note in getattr(caught.exception, "__notes__", ())
            )
        )

    def test_successful_probe_cleanup_failure_is_not_swallowed(self):
        fake = FakeLinux()
        with (
            linux_environment(fake),
            mock.patch.object(cpu_cycles.os, "close", side_effect=OSError("close failed")),
        ):
            with self.assertRaisesRegex(RuntimeError, "cleanup failed"):
                cpu_cycles.diagnose_cycles(overhead_samples=0)
        self.assertEqual(fake.affinity, {2, 3})


class WindowsCycleCounterTests(unittest.TestCase):
    def test_flat_cpu_selects_group_and_restores_original_group_affinity(self):
        fake = FakeWindows()
        with windows_environment(fake):
            counter = cpu_cycles.CycleCounter(3)
            with counter:
                self.assertEqual(counter.read(), 110)
                active = counter.metadata()
                self.assertEqual(active["actual_cpu"]["group"], 1)
                self.assertEqual(active["actual_cpu"]["number"], 1)
                self.assertEqual(active["affinity_pinned"]["mask"], 0b10)
            metadata = counter.metadata()

        self.assertEqual(fake.set_calls, [(1, 0b10), (0, 0b11)])
        self.assertEqual(metadata["requested_cpu"], 3)
        self.assertEqual(metadata["actual_target_cpu"]["flat_index"], 3)
        self.assertEqual(metadata["affinity_before"]["group"], 0)
        self.assertEqual(metadata["affinity_before"]["mask"], 0b11)
        self.assertEqual(metadata["affinity_after"]["group"], 0)
        self.assertEqual(metadata["affinity_after"]["mask"], 0b11)
        self.assertTrue(metadata["affinity_restored"])
        self.assertEqual(metadata["post_restore_cpu"]["group"], 0)
        self.assertEqual(
            metadata["os_parameters"]["GetCurrentThread"]["value"], fake.pseudo_handle
        )
        self.assertFalse(metadata["os_parameters"]["GetCurrentThread"]["CloseHandle_called"])
        self.assertEqual(metadata["counter"]["api"], "kernel32.QueryThreadCycleTime")
        self.assertFalse(metadata["counter"]["tsc_substitute"])
        with self.assertRaises(RuntimeError):
            counter.read()

    def test_windows_nonmonotonic_count_is_fatal(self):
        fake = FakeWindows(raw_cycles=[100, 99])
        with windows_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                with self.assertRaisesRegex(RuntimeError, "non-monotonic"):
                    counter.read()
                with self.assertRaises(RuntimeError):
                    counter.read()
        self.assertEqual(fake.affinity.Group, 0)
        self.assertEqual(fake.affinity.Mask, 0b11)

    def test_windows_migration_is_fatal(self):
        fake = FakeWindows()
        with windows_environment(fake):
            counter = cpu_cycles.CycleCounter()
            with counter:
                fake.current = (0, 0)
                with self.assertRaisesRegex(RuntimeError, "migrated or affinity changed"):
                    counter.read()
        self.assertEqual(fake.affinity.Group, 0)
        self.assertEqual(fake.affinity.Mask, 0b11)


if __name__ == "__main__":
    unittest.main()
