"""Run one measured process: on one processor, with limits on its memory, stack and time."""

import json
import os
import resource
import select
import signal
import time

from . import counters
from .common import CACHE, environment
from .machine import Watch

STACK = 8 << 20  # bytes; the usual limit of a Linux system
LEAN_STACK = 1 << 30  # Lean runs its main program on a thread with a stack of its own, 1 GiB by default


def start(command, cpu, memory_gb, lean_stack, out, err, gate):
    """In the child: take the limits, wait for the parent, become the program."""
    try:
        os.sched_setaffinity(0, {cpu})
        limit = int(memory_gb * 1e9)
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        resource.setrlimit(resource.RLIMIT_STACK, (STACK, STACK))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.dup2(out, 1)
        os.dup2(err, 2)
        os.read(gate, 1)
        os.execve(command[0], command, environment() | {"LEAN_STACK_SIZE_KB": str(lean_stack >> 10)})
    finally:
        os._exit(127)


def why(status, errors):
    """A process that failed: the kind of failure and a note."""
    last = next((line for line in errors.splitlines() if line.strip()), "")[:150]
    if any(word in errors.lower() for word in ("memory", "bad_alloc")):
        return "memory", last
    if "stack overflow" in errors.lower():
        return "crash", "stack overflow"
    if os.WIFSIGNALED(status):
        name = signal.Signals(os.WTERMSIG(status)).name
        return "crash", f"{name} (stack overflow, most likely)" if name == "SIGSEGV" else f"{name}: {last}"
    return "crash", last or f"exit code {os.waitstatus_to_exitcode(status)}"


def measure(command, cpu, memory_gb=6, seconds=60, count=False, lean_stack=STACK):
    """Run a driver; its result, with the state of the machine meanwhile. With `count`, the cycles and
    instructions of the whole process too. Every language gets a stack of 8 MiB, unless `lean_stack` says
    otherwise for Lean."""
    temporary = CACHE / "tmp"
    temporary.mkdir(parents=True, exist_ok=True)
    with open(temporary / "stdout", "w+b") as out, open(temporary / "stderr", "w+b") as err:
        gate, opener = os.pipe()
        watch = Watch(cpu)
        pid = os.fork()
        if pid == 0:
            start(command, cpu, memory_gb, lean_stack, out.fileno(), err.fileno(), gate)
        opened = counters.open_counters(pid) if count else None
        os.write(opener, b"x")
        os.close(gate)
        os.close(opener)
        begin = time.monotonic()
        late = False
        ended = select.poll()
        descriptor = os.pidfd_open(pid)
        ended.register(descriptor, select.POLLIN)
        while not ended.poll(50):
            watch.look()
            if not late and time.monotonic() - begin > seconds:
                late = True
                os.kill(pid, signal.SIGKILL)
        _, status, usage = os.wait4(pid, 0)
        os.close(descriptor)
        machine = watch.record()
        out.seek(0)
        err.seek(0)
        text, errors = out.read().decode(errors="replace"), err.read().decode(errors="replace")
    if late:
        result = {"status": "timeout", "note": f"stopped after {seconds} s"}
    elif status != 0:
        result = dict(zip(("status", "note"), why(status, errors)))
    else:
        result = json.loads(text)
        if result["status"] == "rejected" and any(word in result["note"] for word in ("bad_alloc", "MEMALLOC")):
            result["status"] = "memory"
    result["max_rss_kb"] = usage.ru_maxrss
    result["machine"] = machine
    if opened:
        result["counters"] = counters.read_counters(opened)
        counters.close_counters(opened)
    return result
