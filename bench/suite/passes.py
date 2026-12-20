"""A final measurement in passes: chunks of runs, one after the other, then joined and drawn. See README.md, "A final run in passes"."""

import gzip
import json
import shutil
import subprocess
import sys

from . import machine
from .common import BENCH, RESULTS, load, steps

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

    for name, libraries, tasks in found:
        existing = f"{prefix}-{name}"
        if finished(existing) and not arguments.again:
            print(f"{existing}: finished already")
        elif not arguments.only or name in arguments.only:
            execute(
                "run", *(["--final"] if arguments.final else []), "--name", existing, *(["--replace"] if environment(existing) else []),
                "--rounds", rounds, "--cpu", cpu, "--points", *points, "--tasks", *tasks, "--libraries", *libraries,
            )  # fmt: skip
            if not arguments.dry_run and not finished(existing):
                raise SystemExit(f"{existing} was interrupted; run the same command again to continue")
    done = [f"{prefix}-{name}" for name, *_ in found if finished(f"{prefix}-{name}")]
    if not done and not arguments.dry_run:
        raise SystemExit("nothing is finished yet: nothing to join")
    # What is finished is joined, also after a stop, with the earlier passes if they were joined.
    joined = prefix
    earlier = [f"{arguments.prefix}-{number}" for number in range(arguments.number - 1, 0, -1) if environment(f"{arguments.prefix}-{number}")]
    execute("merge", "--name", joined, "--replace", *earlier[:1], *done)
    drawn = [] if arguments.dry_run else [name for name in dict.fromkeys(step.name for step in steps()) if has_all(joined, name)]
    execute("speed", "--steps", *(drawn or ["..."]), "--to", RESULTS / joined, RESULTS / joined)
    if len(done) < len(found):
        print(f"{len(found) - len(done)} of {len(found)} runs are not finished: run the same command again to continue")


def has_all(joined, name):
    """Whether the joined results have our library at this step in all its modes."""
    libraries = environment(joined)["libraries"]
    return all(step.library in libraries for step in steps() if step.name == name)
