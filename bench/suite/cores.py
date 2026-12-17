"""Several cores: threads of one process, each on a performance core of its own.

* own: each thread reads its own copy of the text, or writes its own tree. This is the best case for any library.
* shared: all threads read the same text, or use and write the same tree. In Lean this makes the reference counts of
  the tree atomic, which costs time even with one thread.
* lines: one large file with a document on each line, shared out among the threads.

Each thread is pinned to its core. A process is disturbed if a core was throttled or slower than usual, if other programs were busy, or
if the wall time is more than 15 % above the processor time of a thread, because threads waited for a processor or for each other.

The text is small enough for the cache of a core only where its size says so; the memory and the last cache are shared by all.
"""

import datetime
import fnmatch
import os
import random
import signal
import statistics

from . import machine
from .build import built
from .common import KEEP_MEMORY, RESULTS, driver_command, new_results, read_lines, steps, this_command, write_lines
from .memory import table
from .points import POINTS
from .process import measure

COUNTS = (1, 2, 4, 8)
INPUTS = ("size_100KB", "twitter", "canada")
LINES = "documents_100k"
TASKS = {"own": ("read", "read-use", "use", "write"), "shared": ("read", "use", "write"), "lines": ("read", "read-use", "write")}
LIBRARIES = ["lean-core", "yyjson", "simdjson", "serde"]
WAITED = 1.15  # wall time against the processor time for each thread: above this they waited
STACK = 64 << 20  # bytes of address space for each thread of Lean


def processors():
    """One logical processor of each performance core, that of processor 0 last: the kernel gives it work of its own."""
    cores = sorted({tuple(machine.siblings(cpu)) for cpu in machine.performance_cpus()})
    return [core[0] for core in cores[1:] + cores[:1]]


def once(library, task, way, point, count, milliseconds, highest, attempts=4):
    """One process, again if it was disturbed. `highest`: for each number of cores the highest frequency so far."""
    cpus = processors()[:count]
    command = [*driver_command(library), task, str(point.prepare()), "lines" if way == "lines" else "one", "-", "-",
               f"threads:{count}:{'shared' if way == 'shared' else 'own'}", str(milliseconds * 1000), "0", "-"]  # fmt: skip
    for attempt in range(attempts):
        result = measure(command, cpus, memory_gb=24, seconds=30, lean_stack=STACK)
        state = result["machine"]
        disturbed = [f"throttled ({name})" for name in state["throttled"]]
        if state["busy_sibling"] > 0.1:
            disturbed.append("sibling busy")
        if state["busy_elsewhere"] > 1:
            disturbed.append("others busy")
        if now := state["together_mhz"]:
            highest[count] = max(highest.get(count, 0), now)
            if now < 0.95 * highest[count]:
                disturbed.append("slow clock")
        if result["status"] == "ok" and result["wall_ns"] * count > WAITED * result["cpu_ns"]:
            disturbed.append("waited")
        result |= {"disturbed": disturbed, "attempt": attempt}
        if not disturbed:
            break
    return result


def speed(record):
    """MB each second, of all threads together."""
    texts = 1 if record["way"] == "lines" else record["count"]
    return record["bytes"] * record["calls"] * texts / record["wall_ns"] * 1000


def undisturbed(rounds):
    return [r for r in rounds if not r["disturbed"]] or rounds


def report(directory):
    environment, records = read_lines(directory / "cores.jsonl.gz")
    if "remark" in environment:
        remark = f"**Remark.** {environment['remark']}\n"
    else:
        remark = ""
    libraries = environment["libraries"]
    yield f"# Several cores: {directory.name}\n"
    if environment.get("missing"):
        yield "**This run is not complete**: " + "; ".join(environment["missing"]) + ".\n"
    if "commands" in environment:
        yield "Measured by:\n\n```\n" + "\n".join(environment["commands"]) + "\n```\n"
    yield remark
    yield __doc__.split("\n\n", 1)[1]
    yield f"{environment['machine']['processor']}, turbo {'on' if environment['machine']['turbo'] else 'off'}; the median of {environment['rounds']} processes. "
    yield "Each cell: **MB each second with one core**; with 2, 4 and 8 cores, the factor against it, and in brackets the processor time for each byte with 8 cores, against one core. `!`: for a number of cores every process was disturbed; otherwise disturbed ones are left out.\n"
    yield "| library | commit or version |\n| --- | --- |"
    for name, note in libraries.items():
        yield f"| {name} | {note.get('commit') or note.get('version')} |"
    found = {}
    for r in records:
        if r["status"] == "ok":
            found.setdefault((r["way"], r["task"], r["point"], r["library"], r["count"]), []).append(r)
    troubled = {key for key, rs in found.items() if all(r["disturbed"] for r in rs)}
    found = {key: undisturbed(rs) for key, rs in found.items()}
    for way, tasks in TASKS.items():
        for task in tasks:
            rows = []
            for point in [LINES] if way == "lines" else INPUTS:
                row = [point]
                for library in libraries:
                    values = {n: rs for n in COUNTS if (rs := found.get((way, task, point, library, n)))}
                    if 1 not in values:
                        row.append("")
                        continue
                    speeds = {n: statistics.median(map(speed, rs)) for n, rs in values.items()}
                    cost = {n: statistics.median(r["cpu_ns"] / r["calls"] / (1 if way == "lines" else n) for r in rs) for n, rs in values.items()}
                    factors = " / ".join(f"{speeds[n] / speeds[1]:.1f}" if n in speeds else "-" for n in COUNTS[1:])
                    row.append(f"**{speeds[1]:,.0f}**; {factors}" + (f" ({cost[8] / cost[1]:.2f})" if 8 in cost else "") + (" !" if any((way, task, point, library, n) in troubled for n in COUNTS) else ""))
                if any(row[1:]):
                    rows.append(row)
            if rows:
                yield f"\n## {way}, `{task}`\n"
                yield table(["", *libraries], rows)
                yield "\nWith unlimited cores (the best of the counts measured, not an extrapolation), MB each second (cores):\n"
                best = []
                for row in rows:
                    line = [row[0]]
                    for library in libraries:
                        speeds = {n: statistics.median(map(speed, rs)) for n in COUNTS if (rs := found.get((way, task, row[0], library, n)))}
                        top = max(speeds, key=speeds.get, default=None)
                        line.append(f"{speeds[top]:,.0f} ({top})" if top else "")
                    best.append(line)
                yield table(["", *libraries], best)
    yield "\n## The machine\n\nThe frequency falls with the number of cores, which explains a part of every factor below the number of cores. The figure is that of the slowest core, while all work.\n"
    rows = []
    for n in COUNTS:
        mhz = [mhz for r in records if r["count"] == n and (mhz := r["machine"].get("together_mhz"))]
        rows.append([str(n), str(len(mhz)), f"{statistics.median(mhz):,.0f}" if mhz else "", f"{min(mhz):,.0f}" if mhz else ""])
    yield table(["cores", "processes with a figure", "median MHz", "lowest median of a process"], rows)
    disturbed = [r for r in records if r["disturbed"]]
    yield f"\n{len(disturbed)} of {len(records)} processes were disturbed even in the last of 4 attempts."
    for reason in sorted({reason for r in disturbed for reason in r["disturbed"]}):
        yield f"\n* {reason}: {sum(reason in r['disturbed'] for r in disturbed)}"
    if failed := [r for r in records if r["status"] not in ("ok", "unsupported")]:
        yield "\n## Failures\n"
        yield from sorted({f"* {r['library']}, {r['way']} `{r['task']}` {r['point']}, {r['count']} threads: {r['status']} {r['note']}" for r in failed})


def write_report(directory):
    (directory / "cores.md").write_text("\n".join(report(directory)) + "\n")
    print(f"wrote {directory / 'cores.md'}")


def points_of(way):
    return [LINES] if way == "lines" else INPUTS


def cell(record):
    return record["way"], record["task"], record["library"]


def unfinished(environment, records):
    """Why the run is not complete: what was planned, by this command or an earlier one with `--add`, and is not there."""
    unsupported = set(map(tuple, environment["unsupported"]))
    planned = {
        (way, task, library, point, count, number)
        for way, task, library in map(tuple, environment["planned"])
        if (way, task, library) not in unsupported
        for point in points_of(way)
        for count in COUNTS
        for number in range(environment["rounds"])
    }
    missing = planned - {(*cell(r), r["point"], r["count"], r["round"]) for r in records}
    return [f"it was interrupted, and {len(missing)} of {len(planned)} measurements are missing"] if missing else []


SAME = ("rounds", "milliseconds", "allocator")  # what must be the same in everything that is in one file
SETTINGS = ("processor", "kernel", "turbo", "governor")  # and of the machine


def check_earlier(name, before, records, environment):
    """With `--add`, what was measured before must be of the same programs, in the same way, under the same settings."""

    def refuse(what):
        raise SystemExit(f"{name} was measured with {what}: use another --name, or --replace without --add")

    for library in {r["library"] for r in records}:
        if before["libraries"][library] != environment["libraries"][library]:
            refuse(f"another version of {library}")
    for key in SAME:
        if before.get(key) != environment[key]:
            refuse(f"{key} {before.get(key)}")
    for key in SETTINGS:
        if before["machine"][key] != environment["machine"][key]:
            refuse(f"{key} {before['machine'][key]}")


def cores(arguments):
    ours = [step.library for step in steps()]
    libraries = [step.library for step in steps() if step.name in (arguments.steps or ["baseline", "new"])] + LIBRARIES
    libraries = [name for name in libraries if not arguments.libraries or any(fnmatch.fnmatch(name, p) for p in arguments.libraries)]
    ways = arguments.ways or list(TASKS)
    planned = [(way, task, name) for way in ways for task in TASKS[way] if not arguments.tasks or task in arguments.tasks for name in libraries]
    if not planned:
        raise SystemExit("no such library, or no such task in these ways")
    directory = RESULTS / arguments.name if arguments.add else new_results(arguments.name, arguments.replace)
    file = directory / "cores.jsonl.gz"
    before, earlier = read_lines(file) if file.exists() and arguments.add else ({}, [])
    if again := sorted({cell(r) for r in earlier} & set(planned)):
        if not arguments.replace:
            raise SystemExit(f"{arguments.name} has results of {' '.join(again[0])} already ({len(again)} such cases): add --replace to measure them again")
    present = {r["library"] for r in earlier} | set(libraries)
    environment = {
        "libraries": {name: built(name) for name in [*ours, *LIBRARIES] if name in present},
        "machine": machine.describe(processors()[0]),
        "rounds": arguments.rounds,
        "milliseconds": arguments.milliseconds,
        "allocator": KEEP_MEMORY,
        "started": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
        "commands": [*before.get("commands", []), this_command()],
        "planned": list(dict.fromkeys([*map(tuple, before.get("planned", [])), *planned])),
        "unsupported": before.get("unsupported", []),
    }
    if earlier:
        check_earlier(arguments.name, before, earlier, environment)
    directory.mkdir(parents=True, exist_ok=True)
    points = {point.name: point for point in POINTS}
    for name in (*INPUTS, LINES):
        points[name].prepare()
    used = {cpu for first in processors() for cpu in machine.siblings(first)}
    os.sched_setaffinity(0, set(os.sched_getaffinity(0)) - used or os.sched_getaffinity(0))
    records, unsupported, highest = [], set(), {}

    def save():
        """An old record goes only when there is a new one in its place."""
        new = {(*cell(r), r["point"], r["count"], r["round"]) for r in records}
        kept = [r for r in earlier if (*cell(r), r["point"], r["count"], r["round"]) not in new]
        environment["unsupported"] = sorted({*map(tuple, environment["unsupported"]), *unsupported})
        environment["missing"] = unfinished(environment, kept + records)
        write_lines(file, [environment, *kept, *records])
        write_report(directory)

    signal.signal(signal.SIGTERM, signal.default_int_handler)  # as Ctrl-C: keep what was measured
    try:
        for number in range(arguments.rounds):
            for way in ways:
                for name in points_of(way):
                    for task in dict.fromkeys(task for other, task, _ in planned if other == way):
                        for count in COUNTS:
                            # Another order each time, but the same in each run.
                            for library in random.Random(repr((number, way, name, task, count))).sample(libraries, len(libraries)):
                                if (way, task, library) in unsupported:
                                    continue
                                result = once(library, task, way, points[name], count, arguments.milliseconds, highest)
                                if result["status"] == "unsupported":
                                    unsupported.add((way, task, library))
                                    continue
                                records.append({"library": library, "way": way, "task": task, "point": name, "count": count, "round": number,
                                                "bytes": points[name].prepare().stat().st_size, **result})  # fmt: skip
                    print(f"round {number + 1}, {way}, {name}: {len(records)} processes", flush=True)
    except KeyboardInterrupt:
        pass  # the results say that they are not complete
    finally:
        save()
    if environment["missing"]:
        print("THE RUN IS NOT COMPLETE: " + "; ".join(environment["missing"]))
