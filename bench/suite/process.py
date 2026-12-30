"""Run one measured process: on one processor, with limits on its memory, stack and time."""

import json
import os
import resource
import select
import signal
import time

from . import counters
from .common import CACHE, KEEP_MEMORY, LINUX, environment
from .machine import Unwatched, Watch

UNKNOWN = 64  # exit code of a driver that does not know what it is asked for
STACK = 8 << 20  # bytes; the usual limit of a Linux system
LEAN_STACK = 1 << 30  # Lean runs its main program on a thread with a stack of its own, 1 GiB by default


def start(command, cpu, memory_gb, lean_stack, out, err, gate, warm_up=True):
    """In the child: take the limits, wait for the parent, become the program."""
    try:
        if LINUX:
            os.sched_setaffinity(0, {cpu} if isinstance(cpu, int) else set(cpu))
            limit = int(memory_gb * 1e9)
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        # Elsewhere the process is not pinned, and has no limit of memory: macOS refuses one of address space.
        resource.setrlimit(resource.RLIMIT_STACK, (STACK, STACK))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.dup2(out, 1)
        os.dup2(err, 2)
        os.read(gate, 1)
        # OCaml 5 also runs on a stack of its own, 1 GiB by default, and does not look at the limit of the system; it gets what Lean
        # gets (`l` counts words of 8 bytes). Programs in other languages read neither.
        stacks = {"LEAN_STACK_SIZE_KB": str(lean_stack >> 10), "OCAMLRUNPARAM": f"l={lean_stack // 8}"}
        settings = environment() | KEEP_MEMORY | stacks
        # The drivers of Node and Java warm up for 1 to 5 seconds; not where the limit of time is short.
        os.execve(command[0], command, settings | ({} if warm_up else {"BENCH_WARM_UP": "0"}))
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
        if name == "SIGKILL":  # not by the suite, which does it only at the time limit
            return "memory", "killed from outside, most likely for lack of memory"
        return "crash", f"{name} (stack overflow, most likely)" if name == "SIGSEGV" else f"{name}: {last}"
    return "crash", last or f"exit code {os.waitstatus_to_exitcode(status)}"


def wait_elsewhere(pid, begin, seconds):
    """Without Linux's `pidfd_open`: wait for the process by asking every 10 ms. Whether it was stopped late, its status and use."""
    late = False
    while True:
        ended, status, usage = os.wait4(pid, os.WNOHANG)
        if ended:
            return late, status, usage
        if not late and time.monotonic() - begin > seconds:
            late = True
            os.kill(pid, signal.SIGKILL)
        time.sleep(0.01)


def measure(command, cpu, memory_gb=4, seconds=60, count=False, lean_stack=STACK, warm_up=True):
    """Run a driver; its result, with the state of the machine meanwhile. With `count`, the cycles and
    instructions of the whole process too. `cpu` may be a list: a process with several threads. Every language gets a stack of 8 MiB, unless `lean_stack` says
    otherwise for Lean."""
    temporary = CACHE / "tmp"
    temporary.mkdir(parents=True, exist_ok=True)
    with open(temporary / "stdout", "w+b") as out, open(temporary / "stderr", "w+b") as err:
        gate, opener = os.pipe()
        watch = Watch(cpu) if LINUX else Unwatched()
        pid = os.fork()
        if pid == 0:
            start(command, cpu, memory_gb, lean_stack, out.fileno(), err.fileno(), gate, warm_up)
        opened = counters.open_counters(pid) if count else None
        os.write(opener, b"x")
        os.close(gate)
        os.close(opener)
        begin = time.monotonic()
        late = False
        if LINUX:
            ended = select.poll()
            descriptor = os.pidfd_open(pid)
            ended.register(descriptor, select.POLLIN)
            while not ended.poll(10):
                watch.look()
                if not late and time.monotonic() - begin > seconds:
                    late = True
                    os.kill(pid, signal.SIGKILL)
            _, status, usage = os.wait4(pid, 0)
            elapsed = time.monotonic() - begin
            os.close(descriptor)
        else:
            late, status, usage = wait_elsewhere(pid, begin, seconds)
            elapsed = time.monotonic() - begin
        machine = watch.record()
        out.seek(0)
        err.seek(0)
        text, errors = out.read().decode(errors="replace"), err.read().decode(errors="replace")
    if late:
        result = {"status": "timeout", "note": f"stopped after {seconds} s"}
    elif os.WIFEXITED(status) and os.WEXITSTATUS(status) == UNKNOWN:
        raise SystemExit(f"{' '.join(command[:3])}: {errors.strip()}")
    elif status != 0:
        result = dict(zip(("status", "note"), why(status, errors)))
    else:
        result = json.loads(text)
        if result.get("task") != command[-9]:
            raise SystemExit(f"{command[0]} was asked for {command[-9]} and measured {result.get('task')}")
        if result["status"] == "rejected" and any(word in result["note"] for word in ("bad_alloc", "MEMALLOC")):
            result["status"] = "memory"
    max_rss_kb = usage.ru_maxrss if LINUX else usage.ru_maxrss // 1024  # macOS counts bytes
    result["max_rss_kb"] = max_rss_kb
    if result["status"] in ("crash", "rejected") and max_rss_kb * 1024 > memory_gb * 1e9 / 2:
        # Buffers grow by doubling, and not every library checks whether it got the memory.
        result |= {"status": "memory", "note": f"the limit of {memory_gb:g} GB, most likely"}
    machine["preempted"] = usage.ru_nivcsw
    machine["seconds"] = round(elapsed, 3)
    machine["waited"] = round(max(elapsed - usage.ru_utime - usage.ru_stime, 0), 3)  # seconds without the processor
    result["machine"] = machine
    if opened:
        result["counters"] = counters.read_counters(opened)
        counters.close_counters(opened)
    return result
