"""`bench.py check`: each driver once on a few small points, for every task that it has; their results must agree.

Nothing is timed, so this runs on any system, macOS too. Before a run it shows that the drivers are built, start, and give the same
results: for each point and task, every library that reads must give the same digest, and every step of our library that writes must
write the same bytes. What a library writes is also compared with the input, as a run does (`check.check_output`).

Two things that could pass unseen are refused:

* A digest compared with nothing. One driver alone is refused at once, and a digest that only one driver gave for a point and task (the
  others have no such task) is a problem: name another step, mode or library, such as `python`, for that task. There is no stored
  reference to compare with instead: the digest of each task is computed by the drivers themselves (`read`, `read-use` and `read-typed`
  differ), and a second copy of that code here would be one more thing to check. Python's driver is the independent reference.
* A lost task: one that a driver was expected to answer for a point but did not (no result, or `unsupported`). Expected are: `read`,
  `read-use` and `lookup` from every step of ours, whose harness always has them (`makeTask` in `drivers/lean/Harness.lean`); a task that
  another step of ours built from the same adapter and mode answers; and a task that the same driver answers on another point of the same
  kind (same documents per line, and for typed tasks the same schema). A pattern of `--points` or `--tasks` that selects nothing is
  refused before anything runs.

`bench.py check --self-test` plants each of these cases in fake drivers and shows that it is caught; it builds and runs nothing.
"""

import fnmatch
import hashlib
import json
import shutil
import subprocess
from collections import Counter

from . import build as building
from .build import built
from .check import EQUAL, NEAREST, WRONG, check_output
from .common import BUILD, CACHE, DATA, LATER, REFERENCES, REPOSITORY, driver_command, environment, python_executable, steps, use_current
from .points import POINTS, STREAMED
from .report import table

# Small points of every kind: containers, strings with escapes, numbers of each kind, typed records with a pointer, and lines for the
# streamed tasks. Generated, so nothing has to be fetched; 2 to 4 MB each.
POINTS_CHECKED = [
    "small_containers",
    "strings_escapes",
    "strings_unicode_escapes",
    "integers_20_to_40",
    "decimals_17",
    "exponents",
    "records",
    "orders",
    "lines_1KB",
]
SECONDS = 120  # for one process; a single call takes milliseconds
WRITING = ("write", "write-indented", "write-typed", "update")  # the tasks that write their output to the file given
ALWAYS_OURS = ("read", "read-use", "lookup")  # every step of ours has these: `makeTask` in drivers/lean/Harness.lean
TYPED = ("read-typed", "write-typed")


def libraries_of(names):
    """The libraries that the names given stand for: steps (in all their modes), `libraries`, or the names of libraries."""
    use_current(names)
    every = steps()
    if not names:
        names = list(dict.fromkeys(step.name for step in every))[-2:]
    found = []
    for name in names:
        if name == "libraries":
            found += REFERENCES
        elif ours := [step.library for step in every if name in (step.name, step.library)]:
            found += ours
        elif name in REFERENCES or name in LATER:
            found.append(name)
        else:
            raise SystemExit(f"{name} is neither a step of steps.toml nor a library: see `bench.py list`")
    return list(dict.fromkeys(found))


def make(libraries):
    """Build what is missing or out of date; a driver that is up to date is kept as it is."""
    names = dict.fromkeys(step.name for step in steps() if step.library in libraries)
    names |= dict.fromkeys(name for name in libraries if name in LATER)
    BUILD.mkdir(parents=True, exist_ok=True)  # also when no step is built first
    if names:
        building.build(list(names))
    for library in libraries:
        driver = REFERENCES.get(library)
        if driver in building.INCLUDES:
            building.build_cpp(driver)
        elif driver and driver.startswith("serde"):
            building.build_rust(driver)
        elif driver == "lean-core":
            building.build_lean("lean-core", "core", BUILD / "lean-core", REPOSITORY / "json_lib/lean-toolchain")


def run_once(library, task, point, output):
    """One process of the driver: one call, with the digest and, for a task that writes, the output in a file. Its result, as the
    driver gives it, or a failure."""
    command = driver_command(library) + [
        task, str(point.file), "lines" if point.lines else "one", point.schema or "-", point.resolve_pointer() or "-",
        "0", "0", "1", str(output),
    ]  # fmt: skip
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=SECONDS, env=environment())
    except subprocess.TimeoutExpired:
        return {"status": "failed", "note": f"no answer in {SECONDS} s"}
    except OSError as error:
        return {"status": "failed", "note": f"cannot start {command[0]}: {error.strerror} (`bench.py fetch`, `bench.py build`?)"}
    if done.returncode != 0:
        last = next((line for line in reversed(done.stderr.splitlines()) if line.strip()), f"exit code {done.returncode}")
        return {"status": "failed", "note": last[:150]}
    try:
        result = json.loads(done.stdout)
    except ValueError:
        return {"status": "failed", "note": f"not JSON: {done.stdout[:100]!r}"}
    if result.get("task") != task:
        return {"status": "failed", "note": f"asked for {task}, answered for {result.get('task')}"}
    return result


def kind(point, task):
    """What a driver's having a task may depend on, beside the task: documents per line, and for a typed task the schema."""
    return point.lines, point.schema if task in TYPED else None


def lost_tasks(planned, answers, points):
    """The planned (point, task, library) that a driver was expected to answer but did not, each with the reason it was expected."""
    had = {key for key, status in answers.items() if status in ("ok", "rejected")}
    driver = {step.library: (step.adapter, step.mode) for step in steps()}
    found = []
    for point_name, task, library in planned:
        if answers.get((point_name, task, library)) not in (None, "unsupported"):
            continue
        point = points[point_name]
        reasons = []
        if library.startswith("ours:") and task in ALWAYS_OURS:
            reasons.append("every step of ours has it")
        reasons += [
            f"{other} has it, built from the same adapter and mode"
            for p, t, other in sorted(had)
            if (p, t) == (point_name, task) and other != library and other in driver and driver.get(library) == driver[other]
        ]
        reasons += [
            f"it has it on {p}"
            for p, t, other in sorted(had)
            if (t, other) == (task, library) and p != point_name and kind(points[p], t) == kind(point, task)
        ]
        if reasons:
            what = "no result" if (point_name, task, library) not in answers else "unsupported"
            found.append((point_name, task, library, f"lost: {what}, but {reasons[0]}"))
    return found


def check(arguments):
    libraries = libraries_of(arguments.names)
    if len(libraries) == 1:
        # An example with another driver than the one named (python-exact has python's).
        example = "serde" if REFERENCES.get(libraries[0]) == "python" else "python"
        raise SystemExit(
            f"{libraries[0]} alone: its digests would be compared with nothing. Name a second step, mode or library, such as {example} "
            "(a step's name checks all its modes)"
        )
    patterns = arguments.points or POINTS_CHECKED
    points = [point for point in POINTS if any(fnmatch.fnmatch(point.name, pattern) for pattern in patterns)]
    if not points:
        raise SystemExit("no such point: see `bench.py list`")
    # A pattern that selects nothing would leave out what it was meant to check, unseen.
    if unused := [p for p in patterns if not any(fnmatch.fnmatch(point.name, p) for point in points)]:
        raise SystemExit(f"no point matches {', '.join(unused)}: see `bench.py list`")
    if unused := [p for p in arguments.tasks or [] if not any(fnmatch.fnmatch(t, p) for point in points for t in point.tasks)]:
        raise SystemExit(f"no task of these points matches {', '.join(unused)}: see `bench.py list`")
    if not arguments.no_build:
        make(libraries)
    for library in libraries:
        built(library)  # stops with a hint if a driver is missing or out of date
        if REFERENCES.get(library) == "python" and not python_executable():
            raise SystemExit(f"{library}: the pinned Python is not in cache/python: run `bench.py fetch`")
    place = CACHE / "tmp/check"
    shutil.rmtree(place, ignore_errors=True)
    place.mkdir(parents=True)
    DATA.mkdir(parents=True, exist_ok=True)  # the points are generated, so `bench.py fetch` is not needed
    print(f"checking {', '.join(libraries)} on {', '.join(point.name for point in points)}", flush=True)
    rows, problems, answered = {}, [], set()
    planned, answers = set(), {}  # (point, task, library) that must give a result, and the status of each result
    for point in points:
        file = point.prepare()
        documents = sum(1 for line in file.open("rb") if line.strip()) if point.lines else 1
        tasks = [task for task in point.tasks if not arguments.tasks or any(fnmatch.fnmatch(task, p) for p in arguments.tasks)]
        for task in tasks:
            cells, outcomes, ours = {}, {}, {}

            def problem(library, text):
                problems.append(f"{library} {point.name} {task}: {text}")

            for library in libraries:
                if task in STREAMED and not library.startswith("ours:"):
                    cells[library] = ""
                    continue
                planned.add((point.name, task, library))
                output = place / f"{library.replace(':', '-')}.{point.name}.{task}.json"
                result = run_once(library, task, point, output)
                status = result["status"]
                answers[(point.name, task, library)] = status
                cells[library] = {"ok": "ok", "unsupported": "-"}.get(status, status)
                if status == "failed":
                    problem(library, f"failed: {result['note']}")
                    cells[library] = "FAILED"
                    continue
                if status == "unsupported":
                    continue
                if status == "ok":
                    answered.add(library)
                outcomes[library] = (status, result.get("digest", ""))
                if library.startswith("ours:"):
                    ours[library] = [status, result.get("digest", ""), result.get("out_bytes"), None]
                    # Every point is valid JSON, of the type of its schema: our library must accept it.
                    if status != "ok":
                        problem(library, f"{status} a valid input: {result.get('note', '')}")
                        cells[library] = status.upper()
                if task in STREAMED and status == "ok" and result["out_bytes"] != documents:  # these count the documents
                    problem(library, f"{result['out_bytes']} documents of {documents}")
                    cells[library] = "WRONG"
                if status == "ok" and task in WRITING and not output.exists():
                    problem(library, "wrote no file")
                    cells[library] = "NO FILE"
                elif status == "ok" and output.exists():
                    verdict = check_output(output, point, task, point.resolve_pointer())
                    if verdict.startswith(WRONG):
                        problem(library, f"what it wrote is not the input: {verdict}")
                        cells[library] = "WRONG"
                    elif verdict != EQUAL:
                        cells[library] = "ok r" if verdict == NEAREST else "ok R"
                    if library in ours:
                        ours[library][3] = hashlib.sha256(output.read_bytes()).hexdigest()
                    output.unlink()
            # Our library: every step and mode must give the same outcome, digest, length and written bytes. Those that differ from
            # the value most of them give are named; if no value has more than every other, all the groups are named, and none is
            # taken as right.
            groups = {}
            for library, value in ours.items():
                groups.setdefault(tuple(value), []).append(library)
            sizes = sorted((len(names) for names in groups.values()), reverse=True)
            usual = max(groups, key=lambda value: len(groups[value])) if groups and (len(sizes) == 1 or sizes[0] > sizes[1]) else None
            if len(groups) > 1 and usual is None:
                sides = " against ".join(", ".join(names) for names in groups.values())
                problems.append(f"{point.name} {task}: our steps are split evenly, none taken as right: {sides}")
                for library in ours:
                    cells[library] = "DIFFERS"
            for library, value in ours.items():
                if usual is not None and tuple(value) != usual:
                    what = [name for name, a, b in zip(("outcome", "digest", "length", "written bytes"), value, usual) if a != b]
                    differ = "differ from those" if len(what) > 1 else "differs from that"
                    problem(library, f"its {' and '.join(what)} {differ} of {', '.join(groups[usual])}")
                    cells[library] = "DIFFERS"
            # The others beside it: the same outcome and digest, but they may reject what is beyond their limits, and round numbers
            # (the last part of the digest), as a run shows in its report. Where ours are split, there is nothing to compare with.
            if ours and usual is None:
                reference = None
            else:
                reference = usual[:2] if usual else Counter(outcomes.values()).most_common(1)[0][0] if outcomes else None
            for library, (status, digest) in outcomes.items():
                if library in ours or reference is None or (status, digest) == reference:
                    continue
                if status != reference[0]:
                    cells[library] = f"{status} (not {reference[0]})" if status != "rejected" else "rejected"
                    continue
                if digest.split(":")[:3] == reference[1].split(":")[:3]:
                    cells[library] = "ok n"
                else:
                    other = next(name for name, found in outcomes.items() if found == reference)
                    problem(library, f"its digest differs from that of {other}")
                    cells[library] = "DIFFERS"
            # A digest that no other driver gave for this point and task was compared with nothing.
            if len(alone := [library for library, (_, digest) in outcomes.items() if digest]) == 1:
                problem(alone[0], "its digest is compared with nothing: no other driver gave one for this task; "
                        "name another step, mode or library, such as python")
                cells[alone[0]] = "ALONE"
            rows[(point.name, task)] = [point.name, task, *(cells[library] for library in libraries)]
    for point_name, task, library, text in lost_tasks(planned, answers, {point.name: point for point in points}):
        problems.append(f"{library} {point_name} {task}: {text}")
        rows[(point_name, task)][2 + libraries.index(library)] = "LOST"
    rows = [row for row in rows.values() if any(cell not in ("", "-") for cell in row[2:])]
    if not rows:
        problems.append("nothing was compared: no driver has any of these tasks on these points")
    problems += [f"{library}: never answered ok on these points and tasks" for library in libraries if library not in answered]
    print(table(["point", "task", *(name.removeprefix("ours:") for name in libraries)], rows))
    print("`-`: the library has no such task. Our library's steps must accept every point and agree in outcome, digest, length and written bytes;")
    print("the other libraries must give the same digest apart from numbers, or reject. Every task that writes must write a file that is the input.")
    print("`r`: what it wrote is the input after rounding to 64 bits; `R`: rounded otherwise; `n`: the numbers of its digest differ.")
    print("`ALONE`: no other driver gave a digest to compare with; `LOST`: a task the driver was expected to answer gave no result.")
    if problems:
        print("\n".join(["", "PROBLEMS:", *problems]))
        raise SystemExit(1)
    print(f"all agree: {len(libraries)} drivers, {len(rows)} points and tasks")
