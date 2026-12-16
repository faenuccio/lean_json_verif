"""A run: measure the chosen points, tasks and libraries, and write the raw data."""

import datetime
import fnmatch
import gzip
import json
import math
import os
import time
from dataclasses import asdict, dataclass

from . import counters, machine
from .build import CC, CXX, flags
from .check import check_digests, check_output, number_kinds
from .common import BUILD, CACHE, REFERENCES, REPOSITORY, RESULTS, driver_command, load, output, steps
from .points import DIGEST_LIMIT, POINTS, SERIES, TASKS
from .process import LEAN_STACK, STACK, measure
from .report import typical


@dataclass
class Plan:
    """How much is measured."""

    kind: str
    rounds: int  # processes for each library, task and point
    samples: int  # samples in each process
    microseconds: int  # least duration of a sample
    seconds: int  # time limit of a process
    memory_gb: float
    repeats: int  # how often a disturbed process is measured again


ROUGH = Plan("rough", rounds=3, samples=5, microseconds=5_000, seconds=30, memory_gb=6, repeats=1)
FINAL = Plan("final", rounds=10, samples=10, microseconds=50_000, seconds=600, memory_gb=6, repeats=5)


def version(library):
    if library.startswith("ours:"):
        step = next(step for step in steps() if step.library == library)
        if step.commit == ".":
            commit = output("git", "-C", REPOSITORY, "describe", "--always", "--dirty", "--abbrev=40")
        else:
            commit = (step.directory / "COMMIT").read_text()
        return {"version": (step.directory / "lean-toolchain").read_text().strip(), "commit": commit}
    if library == "lean-core":
        return {"version": (BUILD / "lean-core/lean-toolchain").read_text().strip()}
    if library.startswith("python"):
        return {"version": load("sources.toml")["python"]}
    if library.startswith("serde"):
        packages = load("drivers/rust/Cargo.lock")["package"]
        package = next(package for package in packages if package["name"] == "serde_json")
        return {"version": package["version"], "checksum": package["checksum"]}
    source = load("sources.toml")["libraries"][library.split("-")[0]]
    return {"version": source["version"], "commit": source["commit"]}


def chosen(names, patterns):
    return [name for name in names if not patterns or any(fnmatch.fnmatch(name, pattern) for pattern in patterns)]


class Run:
    def __init__(self, plan, name, cpu=None):
        self.plan = plan
        self.cpu = machine.choose_cpu() if cpu is None else cpu
        # The suite itself keeps away from the core that it measures on.
        others = set(os.sched_getaffinity(0)) - set(machine.siblings(self.cpu))
        os.sched_setaffinity(0, others - set(machine.performance_cpus()) or others)
        self.directory = RESULTS / name
        self.counting = counters.available()
        self.records = []
        self.output = CACHE / "tmp/output.json"
        self.environment = {
            "run": name,
            "started": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
            "plan": asdict(plan),
            "suite_commit": output("git", "-C", REPOSITORY, "describe", "--always", "--dirty", "--abbrev=40"),
            "machine": machine.describe(self.cpu),
            "compilers": {
                "C++": output(CXX, "--version").splitlines()[0],
                "C": output(CC, "--version").splitlines()[0],
                "Rust": output("rustc", "--version"),
            },
            "counters": self.counting,
            "numbers": {},  # the kinds of numbers in each point
        }

    def once(
        self,
        library,
        task,
        file,
        *,
        lines=False,
        schema=None,
        pointer=None,
        digest=False,
        write=False,
        samples=None,
        microseconds=None,
        count=False,
        lean_stack=LEAN_STACK,
        seconds=None,
    ):
        """One process. Lean has its usual stack of 1 GiB for the points, and the same as the others for the
        adversarial inputs."""
        command = driver_command(library) + [
            task, str(file), "lines" if lines else "one", schema or "-", pointer or "-",
            str(self.plan.samples if samples is None else samples),
            str(self.plan.microseconds if microseconds is None else microseconds),
            "1" if digest else "0", str(self.output) if write else "-",
        ]  # fmt: skip
        for attempt in range(self.plan.repeats + 1):
            if self.plan.kind != "rough":
                time.sleep(0.2)
                machine.cool_down()
            result = measure(command, self.cpu, self.plan.memory_gb, seconds or self.plan.seconds, count, lean_stack)
            state = result["machine"]
            disturbed = list(state["throttled"])
            if state["busy_sibling"] > 0.1:
                disturbed.append("sibling busy")
            result["disturbed"] = disturbed
            result["attempt"] = attempt
            if not disturbed:
                break
        return result

    def count(self, library, task, file, nanoseconds, **options):
        """Cycles and instructions per call: the difference between a process that makes one call and one
        that makes some more, divided by the number of these."""
        calls = min(max(math.ceil(50e6 / max(nanoseconds, 1)), 1), 100_000)
        # A sample of 0 microseconds is exactly one call.
        few, many = (
            self.once(library, task, file, samples=n, microseconds=0, count=True, **options).get("counters")
            for n in (0, calls)
        )
        return {name: (many[name] - few[name]) / calls for name in many} if few and many else {}

    def record(self, library, name, task, result, **more):
        self.records.append(
            {"library": library, "kind": self.plan.kind, **self.versions[library], "flags": flags(library),
             "point": name, "task": task, **more, **result}
        )  # fmt: skip

    def points(self, names, tasks, libraries):
        """The libraries take turns, so that a slow change of the machine touches all alike."""
        for point in [point for point in POINTS if point.name in names]:
            file = point.prepare()
            size = file.stat().st_size
            pointer = point.resolve_pointer()
            self.environment["numbers"][point.name] = number_kinds(file)
            checked = size <= DIGEST_LIMIT
            print(f"{point.name} ({size:,} bytes)", flush=True)
            finished = set()  # unsupported or failed: not measured again
            for number in range(self.plan.rounds):
                for task in [task for task in point.tasks if task in tasks]:
                    for library in libraries:
                        if (library, task) in finished:
                            continue
                        options = {"lines": point.lines, "schema": point.schema, "pointer": pointer}
                        first = number == 0 and checked
                        self.output.unlink(missing_ok=True)
                        result = self.once(library, task, file, digest=first, write=first, **options)
                        if result["status"] != "ok":
                            finished.add((library, task))
                        elif self.output.exists():
                            result["check"] = check_output(self.output, point, task, pointer)
                        if number == 0 and self.counting and result["status"] == "ok":
                            result |= self.count(library, task, file, typical(result), **options)
                        self.record(library, point.name, task, result, round=number, bytes=size)
            if point.temporary:
                file.unlink()

    def series(self, names, libraries):
        for series in [series for series in SERIES if series.name in names]:
            print(f"{series.name}: {series.attacks}", flush=True)
            failed = set()  # a larger input would fail too
            for size in series.sizes:
                file = series.prepare(size)
                for task in series.tasks:
                    for library in libraries:
                        if (library, task) in failed:
                            continue
                        # One input more or less is enough to see the growth.
                        limit = min(self.plan.seconds, 10)
                        result = self.once(library, task, file, samples=3, lean_stack=STACK, seconds=limit)
                        if result["status"] in ("crash", "memory", "timeout"):
                            failed.add((library, task))
                        self.record(library, series.name, task, result, size=size, bytes=file.stat().st_size)

    def save(self):
        check_digests(self.records)
        self.environment["finished"] = datetime.datetime.now().astimezone().isoformat(timespec="seconds")
        disturbed = sum(bool(record["disturbed"]) for record in self.records)
        self.environment["disturbed"] = disturbed
        self.directory.mkdir(parents=True, exist_ok=True)
        with gzip.open(self.directory / "results.jsonl.gz", "wt") as file:
            for line in [self.environment, *self.records]:
                file.write(json.dumps(line, ensure_ascii=False, separators=(",", ":")) + "\n")
        return disturbed


def run(arguments):
    plan = FINAL if arguments.final else ROUGH
    plan = Plan(**{
        **asdict(plan),
        **{name: getattr(arguments, name) for name in ("rounds", "samples", "seconds", "memory_gb") if getattr(arguments, name) is not None},
    })  # fmt: skip
    libraries = chosen([step.library for step in steps()] + list(REFERENCES), arguments.libraries)
    default = [point.name for point in POINTS if point.rough or arguments.final]
    if arguments.points:
        names = [point.name for point in POINTS if chosen([point.name, point.group], arguments.points)]
        series = chosen([series.name for series in SERIES], arguments.points)
        series += [s.name for s in SERIES if "adversarial" in arguments.points and s.name not in series]
    else:
        names, series = default, [series.name for series in SERIES]
    if not names and not series:
        raise SystemExit("no such point")
    tasks = chosen(TASKS, arguments.tasks)
    date = datetime.date.today().isoformat()
    this = Run(plan, arguments.name or f"{plan.kind}-{date}", arguments.cpu)
    if arguments.final:
        obstacles = machine.obstacles(this.cpu)
        if arguments.turbo:
            obstacles = [obstacle for obstacle in obstacles if "turbo" not in obstacle]
            this.plan.kind = this.environment["plan"]["kind"] = "final with turbo"
        if obstacles:
            raise SystemExit("not a final run now: " + "; ".join(obstacles) + " (see README.md, A final run)")
    this.versions = {library: version(library) for library in libraries}
    print(
        f"{plan.kind} run on processor {this.cpu}, cycles and instructions {'counted' if this.counting else 'not available'}"
    )
    try:
        this.points(names, tasks, libraries)
        this.series(series, libraries)
    finally:
        disturbed = this.save()
    if disturbed:
        meaning = (
            "marked in the data"
            if plan.kind == "rough"
            else "THE RUN IS NOT COMPLETE: repeat it when the machine is quiet and cool"
        )
        print(
            f"{disturbed} of {len(this.records)} processes were disturbed (throttling or a busy sibling thread): {meaning}"
        )
    return this.directory
