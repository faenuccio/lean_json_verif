"""A final measurement in passes: chunks of runs, one after the other, then joined and drawn. See README.md, "A final run in passes"."""

import gzip
import json
import shutil
import statistics
import subprocess
import sys

from . import machine
from .common import BENCH, LATER, RESULTS, load, steps

LIMIT = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=6G", "-p", "MemorySwapMax=1G"]


def chunks(number):
    """The plan of a pass, and its runs in order: (name, libraries, tasks)."""
    plan = load("passes.toml")["pass"][str(number)]
    every = steps()
    found = []
    if plan.get("latest"):
        found.append(("latest", [step.library for step in every if step.name in plan["latest"]] + plan["libraries"], plan["tasks"]))
    for name in plan["milestones"]:
        for step in [step for step in every if step.name == name]:
            tasks = [task for task in plan["tasks"] if step.mode is None or task in plan["modes"][step.mode]]
            found.append((f"{name}-{step.mode}" if step.mode else name, [step.library], tasks))
    if plan.get("later"):
        found.append(("later", plan["later"], plan["tasks"]))
    return plan, found


def needs(number):
    """What `bench.py build` must build for a pass: the steps of our library in it, `libraries` if it measures others, and yojson,
    node or jackson if it measures them."""
    plan, found = chunks(number)
    step_of = {step.library: step.name for step in steps()}
    closing = plan.get("closing", {}).get("libraries", [])
    named = [library for _, libraries, _ in found for library in libraries] + closing
    return list(dict.fromkeys(step_of.get(library) or (library if library in LATER else "libraries") for library in named))


def environment(name):
    """The description of the results of a run, or None if there are none."""
    try:
        with gzip.open(RESULTS / name / "results.jsonl.gz", "rt") as file:
            return json.loads(next(file))
    except FileNotFoundError:
        return None


def finished(name):
    """Whether a run came to its end; it may still be marked as not complete (processes disturbed)."""
    found = environment(name)
    return bool(found) and not any("interrupted" in reason for reason in found["missing"])


def passes(arguments):
    plan, found = chunks(arguments.number)
    prefix = f"{arguments.prefix}-{arguments.number}"
    points, rounds = arguments.points or plan["points"], arguments.rounds or plan["rounds"]
    # Every chunk on the same core: the one of the chunks measured so far, or else an idle one.
    taken = next((environment(f"{prefix}-{name}")["machine"]["cpu"] for name, *_ in found if environment(f"{prefix}-{name}")), None)
    cpu = next(cpu for cpu in (arguments.cpu, taken, machine.choose_cpu()) if cpu is not None)
    limit = [] if arguments.no_limit or not shutil.which("systemd-run") else LIMIT

    def execute(*command):
        command = [str(part) for part in command]
        print("$ bench/bench.py", " ".join(command), flush=True)
        if not arguments.dry_run:
            try:
                subprocess.run([*limit, sys.executable, BENCH / "bench.py", *command], check=True)
            except KeyboardInterrupt:
                raise SystemExit("\nstopped; run the same command again to continue") from None

    closing = plan.get("closing")
    for name, libraries, tasks in [*found, *([("closing", closing["libraries"], closing["tasks"])] if closing else [])]:
        existing = f"{prefix}-{name}"
        if finished(existing) and not arguments.again:
            print(f"{existing}: finished already")
        elif not arguments.only or name in arguments.only:
            execute(
                "run", *(["--final"] if arguments.final else []), "--name", existing, *(["--replace"] if environment(existing) else []),
                "--rounds", rounds, "--cpu", cpu, "--points", *(closing["points"] if name == "closing" and not arguments.points else points), "--tasks", *tasks, "--libraries", *libraries,
            )  # fmt: skip
            if not arguments.dry_run and not finished(existing):
                raise SystemExit(f"{existing} was interrupted; run the same command again to continue")
    done = [f"{prefix}-{name}" for name, *_ in found if finished(f"{prefix}-{name}")]
    if not done and not arguments.dry_run:
        raise SystemExit("nothing is finished yet: nothing to join")
    # What is finished is joined, also after a stop, with the earlier passes if they were joined.
    joined = prefix
    earlier = [f"{arguments.prefix}-{number}" for number in range(arguments.number - 1, 0, -1) if environment(f"{arguments.prefix}-{number}")]
    # In a dry run before any chunk is finished, "..." stands for the chunks, as for the steps below.
    execute("merge", "--name", joined, "--replace", *earlier[:1], *(done or ["..."]))
    # In a dry run the joined results of an earlier call, if any, stand in for those that the merge would write.
    drawn = [name for name in dict.fromkeys(step.name for step in steps()) if has_all(joined, name)] if environment(joined) else []
    execute("speed", "--steps", *(drawn or ["..."]), "--to", RESULTS / joined, RESULTS / joined)
    if closing and finished(f"{prefix}-closing") and not arguments.dry_run:
        drift(prefix, f"{prefix}-{found[0][0]}", f"{prefix}-closing", RESULTS / joined / "drift.md")
    if len(done) < len(found):
        print(f"{len(found) - len(done)} of {len(found)} runs are not finished: run the same command again to continue")
    else:
        later = f"bench/bench.py pass {arguments.number + 1}" + (" --final" if arguments.final else "")
        print(f"""
PASS {arguments.number} IS DONE. Stop measuring now. Next:
  1. look at bench/results/{joined}/report.md and drift.md, and at the charts in bench/results/{joined}/
  2. redraw the committed charts:   bench/bench.py speed bench/results/{joined} --steps {' '.join(drawn)}
  3. commit bench/results/{joined}, its chunks and the charts in bench/ in a pull request, and have it merged
  4. only then the next pass:       {later if str(arguments.number + 1) in load("passes.toml")["pass"] else "(none planned yet)"}""")


def has_all(joined, name):
    """Whether the joined results have our library at this step in all its modes."""
    libraries = environment(joined)["libraries"]
    return all(step.library in libraries for step in steps() if step.name == name)


def times(name):
    """The median time of each (library, point, task) of a run, leaving out disturbed processes where there are others."""
    with gzip.open(RESULTS / name / "results.jsonl.gz", "rt") as file:
        next(file)
        found = {}
        for record in map(json.loads, file):
            if record.get("status") == "ok" and record.get("samples_ns"):
                found.setdefault((record["library"], record["point"], record["task"]), []).append((bool(record["disturbed"]), statistics.median(record["samples_ns"])))
    return {key: statistics.median([t for bad, t in values if not bad] or [t for _, t in values]) for key, values in found.items()}


def drift(prefix, first, last, target):
    """How much slower (above 1) or faster the libraries of the closing chunk are than in the first: the geometric mean over its tests."""
    before, after = times(first), times(last)
    ratios = {}
    for key, time in after.items():
        if key in before:
            ratios.setdefault(key[0], []).append(time / before[key])
    lines = [f"Drift of the machine in pass {prefix}: the time of `{last}` divided by that of `{first}`, geometric mean over the tests they share.\n", "| library | tests | closing / first | spread of the tests (min to max) |", "|---|--:|--:|--:|"]
    for library, values in ratios.items():
        lines.append(f"| {library} | {len(values)} | {statistics.geometric_mean(values):.3f} | {min(values):.2f} to {max(values):.2f} |")
    target.write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
