"""Whether a difference in time survives moving the code.

Where the linker puts a function can change its time by a third: the same driver, linked again with 16 or 32 bytes more in front of the
library, wrote one tree in 28 or in 38 µs. So a change that touches one function can seem to make another one slower. This command
links the driver of a revision again with a few bytes of padding in front of the library, several times, and measures each layout.
A change also moves the modules after the ones it changes against those before them, by as much as the code grew: so it also links
the driver with a few KB of padding in front of the changed modules (`--within`), which moves the code the same way. With two revisions, a difference counts as real only if every layout of one is slower than every layout of the other.

The idea that the layout of a program biases measurements, and that it should be varied: T. Mytkowicz, A. Diwan, M. Hauswirth and
P. F. Sweeney, "Producing Wrong Data Without Doing Anything Obviously Wrong!", ASPLOS 2009, https://doi.org/10.1145/1508244.1508275.
"""

import hashlib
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
    commit = output("git", "-C", REPOSITORY, "rev-parse", "--verify", f"{revision.partition(':')[0]}^{{commit}}")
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


def padded(step, shift, within=0, modules=()):
    """The driver of a build, linked again with `shift` bytes in front of the code of the library, or with `within` bytes in front of
    each of `modules` (such as `JsonLib.Names`) that the build has; the build itself for no padding."""
    original = step.directory / ".lake/build/bin/driver"
    if shift == 0 and within == 0:
        return original
    arguments = (step.directory / ".lake/build/bin/driver.rsp").read_text().split()
    # The padded drivers of a build are kept, named after the driver they were linked from: the same commit built again with
    # another adapter (`--adapter`) has another driver, and must not find the padded drivers of the first.
    key = hashlib.sha256(original.read_bytes()).hexdigest()[:12]
    if within:
        ends = {m: f'/library/.lake/build/ir/{m.replace(".", "/")}.c.o.export"' for m in modules}
        places = [i for i, a in enumerate(arguments) if any(a.endswith(e) for e in ends.values())]
        if not places:
            return None  # none of the modules is in this build
        tag = hashlib.sha256(" ".join(sorted(modules)).encode()).hexdigest()[:8]
        name, size = f"driver-within{within}-{tag}-{key}", within
    else:
        places = [next(i for i, a in enumerate(arguments) if "/library/" in a and a.endswith('.o.export"'))]
        name, size = f"driver-shift{shift}-{key}", shift
    target = step.directory / ".lake/build/bin" / name
    if target.exists():
        return target
    for stale in (step.directory / ".lake/build/bin").glob(f"{name.removesuffix(key)}*"):
        stale.unlink()  # linked from an earlier driver of this build
    clang = toolchain_clang(step.directory)
    # Only bytes, in a section of code that the linker keeps although nothing refers to it.
    padding = step.directory / ".lake/build/bin" / f"padding{size}.o"
    source = f'.section .text.placement,"axR",@progbits\n.skip {size}, 0x90\n'
    subprocess.run([clang, "-c", "-x", "assembler", "-", "-o", padding], input=source, text=True, check=True)
    for i in reversed(places):
        arguments.insert(i, f'"{padding}"')
    response = step.directory / ".lake/build/bin" / f"{name}.rsp"
    response.write_text(" ".join(arguments))
    subprocess.run([clang, "-o", target, f"@{response}"], cwd=step.directory, check=True)
    return target


def changed_modules(base, new):
    """The modules of our library whose source differs between two revisions."""
    files = output("git", "-C", REPOSITORY, "diff", "--name-only", base.partition(":")[0], new.partition(":")[0], "--", "json_lib/JsonLib", "json_lib/JsonLib.lean").split()
    return sorted(f.removeprefix("json_lib/").removesuffix(".lean").replace("/", ".") for f in files if f.endswith(".lean"))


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


def once(driver, step, mode, task, file, schema, cpu, samples, microseconds, pointer="-"):
    """The median time of one process, measured again if something disturbed it (up to 3 times)."""
    command = [str(driver), f"ours:{step.name}-{mode}", task, str(file), "one", schema or "-", pointer, str(samples), str(microseconds), "0", "-"]
    for _ in range(4):
        result = measure(command, cpu, memory_gb=4, seconds=60, lean_stack=LEAN_STACK)
        if result.get("status") not in ("ok", "rejected") or not disturbed(result["machine"]):
            break
    if result.get("status") not in ("ok", "rejected"):
        raise SystemExit(f"{task} on {file} with {driver}: {result.get('status')} {result.get('note', '')}")
    return statistics.median(result["samples_ns"]), (result.get("status"), result.get("note", ""))


def compare_layouts(base, new):
    """The times of the new build ÷ those of the base, from the least to the greatest ratio over all pairs of layouts, and the verdict:
    a difference counts as real only if every layout of one is slower than every layout of the other."""
    low, high = min(new) / max(base), max(new) / min(base)
    verdict = "slower in every layout" if min(new) > max(base) else "faster in every layout" if max(new) < min(base) else "placement"
    return low, high, verdict


def placement(arguments):
    if len(arguments.revisions) > 2:
        raise SystemExit("give one or two revisions")
    steps = [build(revision, own_adapter(revision, arguments.adapter)) for revision in arguments.revisions]
    if arguments.within is not None:
        modules = arguments.within
    else:
        modules = changed_modules(*arguments.revisions) if len(steps) == 2 else []
    layouts = [(s, 0) for s in sorted(set([0] + arguments.shifts))] + [(0, w) for w in sorted(set(arguments.within_shifts)) if modules]
    drivers = {}
    for k, step in enumerate(steps):
        for shift, within in layouts:
            driver = padded(step, shift, within, modules)
            if driver is None:
                print(f"{arguments.revisions[k]} has none of {' '.join(modules)}: no padding inside its library", flush=True)
                driver = padded(step, 0)
            drivers[(k, (shift, within))] = driver
    files = inputs(arguments)
    cpu = arguments.cpu if arguments.cpu is not None else machine.choose_cpu()
    os.sched_setaffinity(0, set(os.sched_getaffinity(0)) - set(machine.siblings(cpu)))
    names = [f"+{w} in" if w else f"+{s}" for s, w in layouts]
    print(f"{len(steps)} builds, {len(layouts)} layouts: {' '.join(names)} bytes", flush=True)
    if modules and arguments.within_shifts:
        print(f"padding inside the library is in front of {' '.join(modules)}", flush=True)
    print(f"{arguments.rounds} rounds, on processor {cpu}", flush=True)
    lines = ["| input | task | " + " | ".join(f"{r} (µs, by layout: {' '.join(names)})" for r in arguments.revisions) + (" | new / base | verdict |" if len(steps) == 2 else " | spread |"),
             "|---|---|" + "---|" * len(steps) + ("--:|---|" if len(steps) == 2 else "--:|")]  # fmt: skip
    for name, file, schema in files:
        for task in arguments.tasks:
            times = {key: [] for key in drivers}
            outcomes = {}
            for r in range(arguments.rounds):
                keys = list(drivers) if r % 2 == 0 else list(reversed(drivers))  # the order alternates
                for key in keys:
                    k, _ = key
                    time, outcome = once(drivers[key], steps[k], arguments.mode, task, file, schema, cpu, arguments.samples, arguments.microseconds, arguments.pointer)
                    times[key].append(time)
                    outcomes[k] = outcomes.setdefault(k, outcome)
                    if outcome != outcomes[k] or outcomes[k] != outcomes[0]:
                        raise SystemExit(f"{task} on {name}: the builds differ in status or note: {outcomes}, now {outcome}")
            each = {key: statistics.median(v) for key, v in times.items()}
            per = [[each[(k, layout)] for layout in layouts] for k in range(len(steps))]
            cells = [" ".join(f"{t / 1000:.2f}" for t in row) for row in per]
            if len(steps) == 2:
                low, high, verdict = compare_layouts(per[0], per[1])
                lines.append(f"| {name} | {task} | {cells[0]} | {cells[1]} | {low:.3f} to {high:.3f} | {verdict} |")
            else:
                lines.append(f"| {name} | {task} | {cells[0]} | {max(per[0]) / min(per[0]):.3f} |")
            print(lines[-1], flush=True)
    print()
    print("\n".join(lines))
