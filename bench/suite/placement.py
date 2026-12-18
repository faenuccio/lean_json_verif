"""Whether a difference in time survives moving the code.

Where the linker puts a function can change its time by a third: the same driver, linked again with 16 or 32 bytes more in front of the
library, wrote one tree in 28 or in 38 µs. So a change that touches one function can seem to make another one slower. This command
links the driver of a revision again with a few bytes of padding in front of the library, several times, and measures each layout.
With two revisions, a difference counts as real only if every layout of one is slower than every layout of the other.

The idea that the layout of a program biases measurements, and that it should be varied: T. Mytkowicz, A. Diwan, M. Hauswirth and
P. F. Sweeney, "Producing Wrong Data Without Doing Anything Obviously Wrong!", ASPLOS 2009, https://doi.org/10.1145/1508244.1508275.
"""

import os
import statistics
import subprocess
from pathlib import Path

from . import machine
from .common import CACHE, REPOSITORY, output
from .fuzzed import build, disturbed
from .points import POINTS
from .process import LEAN_STACK, measure


def own_adapter(revision, name):
    """The adapter `name` as the revision has it, so that revisions on both sides of a change of the interface can be compared."""
    commit = output("git", "-C", REPOSITORY, "rev-parse", "--verify", f"{revision}^{{commit}}")
    found = subprocess.run(["git", "-C", REPOSITORY, "show", f"{commit}:bench/drivers/lean/{name}/Adapter.lean"], capture_output=True, text=True, check=False)
    if found.returncode:
        return name
    directory = CACHE / "placement" / f"adapter-{commit[:12]}"
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "Adapter.lean").write_text(found.stdout)
    return str(directory)


def toolchain_clang(directory):
    """The C compiler and linker of the Lean toolchain of a build."""
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=directory, capture_output=True, text=True, check=True).stdout.strip()
    return Path(prefix) / "bin" / "clang"


def padded(step, shift):
    """The driver of a build, linked again with `shift` bytes in front of the code of the library; the build itself for 0."""
    original = step.directory / ".lake/build/bin/driver"
    if shift == 0:
        return original
    target = step.directory / ".lake/build/bin" / f"driver-shift{shift}"
    if target.exists():
        return target
    clang = toolchain_clang(step.directory)
    # Only bytes, in a section of code that the linker keeps although nothing refers to it.
    padding = step.directory / ".lake/build/bin" / f"padding{shift}.o"
    source = f'.section .text.placement,"axR",@progbits\n.skip {shift}, 0x90\n'
    subprocess.run([clang, "-c", "-x", "assembler", "-", "-o", padding], input=source, text=True, check=True)
    arguments = (step.directory / ".lake/build/bin/driver.rsp").read_text().split()
    first = next(i for i, a in enumerate(arguments) if "/library/" in a and a.endswith('.o.export"'))
    arguments.insert(first, f'"{padding}"')
    response = step.directory / ".lake/build/bin" / f"driver-shift{shift}.rsp"
    response.write_text(" ".join(arguments))
    subprocess.run([clang, "-o", target, f"@{response}"], cwd=step.directory, check=True)
    return target


def inputs(arguments):
    """The files to measure, each with its type for the typed tasks."""
    found = []
    by_name = {p.name: p for p in POINTS}
    for name in arguments.points or []:
        if name not in by_name:
            raise SystemExit(f"no such point: {name}")
        found.append((name, by_name[name].prepare(), by_name[name].schema))
    for file in arguments.files or []:
        found.append((Path(file).name, Path(file), arguments.schema))
    if not found:
        raise SystemExit("give --points or --files")
    return found


def once(driver, step, mode, task, file, schema, cpu, samples, microseconds):
    """The median time of one process, measured again if something disturbed it (up to 3 times)."""
    command = [str(driver), f"ours:{step.name}-{mode}", task, str(file), "one", schema or "-", "-", str(samples), str(microseconds), "0", "-"]
    for _ in range(4):
        result = measure(command, cpu, memory_gb=4, seconds=60, lean_stack=LEAN_STACK)
        if result.get("status") != "ok" or not disturbed(result["machine"]):
            break
    if result.get("status") != "ok":
        raise SystemExit(f"{task} on {file} with {driver}: {result.get('status')} {result.get('note', '')}")
    return statistics.median(result["samples_ns"])


def placement(arguments):
    if len(arguments.revisions) > 2:
        raise SystemExit("give one or two revisions")
    steps = [build(revision, own_adapter(revision, arguments.adapter)) for revision in arguments.revisions]
    shifts = sorted(set([0] + arguments.shifts))
    drivers = {(k, s): padded(step, s) for k, step in enumerate(steps) for s in shifts}
    files = inputs(arguments)
    cpu = arguments.cpu if arguments.cpu is not None else machine.choose_cpu()
    os.sched_setaffinity(0, set(os.sched_getaffinity(0)) - set(machine.siblings(cpu)))
    print(f"{len(steps)} builds, shifts {' '.join(map(str, shifts))} bytes, {arguments.rounds} rounds, on processor {cpu}", flush=True)
    lines = ["| input | task | " + " | ".join(f"{r} (µs, by shift)" for r in arguments.revisions) + (" | new / base | verdict |" if len(steps) == 2 else " | spread |"),
             "|---|---|" + "---|" * len(steps) + ("--:|---|" if len(steps) == 2 else "--:|")]  # fmt: skip
    for name, file, schema in files:
        for task in arguments.tasks:
            times = {key: [] for key in drivers}
            for r in range(arguments.rounds):
                keys = list(drivers) if r % 2 == 0 else list(reversed(drivers))  # the order alternates
                for key in keys:
                    k, _ = key
                    times[key].append(once(drivers[key], steps[k], arguments.mode, task, file, schema, cpu, arguments.samples, arguments.microseconds))
            each = {key: statistics.median(v) for key, v in times.items()}
            per = [[each[(k, s)] for s in shifts] for k in range(len(steps))]
            cells = [" ".join(f"{t / 1000:.2f}" for t in row) for row in per]
            if len(steps) == 2:
                low, high = min(per[1]) / max(per[0]), max(per[1]) / min(per[0])
                verdict = "slower in every layout" if min(per[1]) > max(per[0]) else "faster in every layout" if max(per[1]) < min(per[0]) else "placement"
                lines.append(f"| {name} | {task} | {cells[0]} | {cells[1]} | {low:.3f} to {high:.3f} | {verdict} |")
            else:
                lines.append(f"| {name} | {task} | {cells[0]} | {max(per[0]) / min(per[0]):.3f} |")
            print(lines[-1], flush=True)
    print()
    print("\n".join(lines))
