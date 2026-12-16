"""Cycles and instructions of a process, counted by the processor through `perf_event_open`.

This needs /proc/sys/kernel/perf_event_paranoid to be 2 or less (Debian's default is 3), or the
capability CAP_PERFMON. `scripts/final-on.sh` sets it. Without it the suite runs, and leaves these
numbers out.
"""

import ctypes
import os
import struct

from .machine import number

SYSCALL = {"x86_64": 298, "aarch64": 241}.get(os.uname().machine)
HARDWARE = 0  # PERF_TYPE_HARDWARE
EVENTS = {"cycles": 0, "instructions": 1}
DISABLED, INHERIT, EXCLUDE_KERNEL, EXCLUDE_HYPERVISOR, ENABLE_ON_EXEC = 1, 1 << 1, 1 << 5, 1 << 6, 1 << 12
CLOSE_ON_EXEC = 8
libc = ctypes.CDLL(None, use_errno=True)


def open_counters(pid):
    """Counters that start when process `pid` executes its program; `None` if the kernel refuses."""
    # On a processor with two kinds of core an event names the kind it is counted on.
    kind = number("/sys/devices/cpu_core/type") or 0
    opened = {}
    for name, event in EVENTS.items():
        flags = DISABLED | INHERIT | EXCLUDE_KERNEL | EXCLUDE_HYPERVISOR | ENABLE_ON_EXEC
        attributes = struct.pack("<IIQQQQQ", HARDWARE, 128, kind << 32 | event, 0, 0, 0, flags).ljust(128, b"\0")
        descriptor = libc.syscall(SYSCALL, attributes, pid, -1, -1, CLOSE_ON_EXEC) if SYSCALL else -1
        if descriptor < 0:
            close_counters(opened)
            return None
        opened[name] = descriptor
    return opened


def read_counters(opened):
    return {name: struct.unpack("<Q", os.read(descriptor, 8))[0] for name, descriptor in opened.items()}


def close_counters(opened):
    for descriptor in opened.values():
        os.close(descriptor)


def available():
    opened = open_counters(0)
    if opened is None:
        return False
    close_counters(opened)
    return True
