"""A run: measure the chosen points, tasks and libraries, and write the raw data."""

import datetime
import fnmatch
import math
import os
import random
import resource
import signal
import time
from dataclasses import asdict, dataclass

from . import counters, machine
from .build import built
from .check import WRONG, check_digests, check_output, check_series, number_kinds
from .common import CACHE, KEEP_MEMORY, LATER, LINUX, REFERENCES, REPOSITORY, RESULTS, driver_command, new_results, output, steps, this_command, use_current, write_lines
from .points import DIGEST_LIMIT, POINTS, SERIES, STREAMED, TASKS
from .process import LEAN_STACK, STACK, measure
from .report import read_run, typical


@dataclass
class Plan:
    """How much is measured."""

    kind: str
    rounds: int  # processes for each library, task and point
    samples: int  # samples in each process
    microseconds: int  # least duration of a sample
    seconds: int  # time limit of a process
    memory_gb: float  # address space of a process; the suite itself needs about 0.3 GB more
    repeats: int  # how often a disturbed process is measured again
    series_rounds: int  # processes for each adversarial input
    busy: float  # how many other processors may be busy, on average, before a process counts as disturbed


ROUGH = Plan("rough", rounds=3, samples=5, microseconds=5_000, seconds=30, memory_gb=4, repeats=1, series_rounds=1, busy=2)
FINAL = Plan("final", rounds=10, samples=10, microseconds=50_000, seconds=600, memory_gb=4, repeats=5, series_rounds=5, busy=0.5)


def chosen(names, patterns):
    return [name for name in names if not patterns or any(fnmatch.fnmatch(name, pattern) for pattern in patterns)]


class Run:
    def __init__(self, plan, name, cpu=None):
        self.plan = plan
        if LINUX:
            self.cpu = machine.choose_cpu() if cpu is None else cpu
            # The suite itself keeps away from the core that it measures on.
            others = set(os.sched_getaffinity(0)) - set(machine.siblings(self.cpu))
            os.sched_setaffinity(0, others - set(machine.performance_cpus()) or others)
        else:
            self.cpu = None  # not pinned: the machine is not controlled
        self.directory = RESULTS / name
        self.counting = counters.available()
        self.records = []
        self.highest = 0  # the highest frequency (median of a process) seen so far, in MHz
        self.output = CACHE / "tmp/output.json"
        self.environment = {
            "run": name,
            "commands": [this_command()],
            "allocator": KEEP_MEMORY,
            "started": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
            "plan": asdict(plan),
            "suite_commit": output("git", "-C", REPOSITORY, "describe", "--always", "--dirty", "--abbrev=40"),
            "machine": machine.describe(self.cpu) if LINUX else machine.describe_elsewhere(),
            "counters": self.counting,
            "complete": False,  # set at the end
            "missing": ["it was interrupted"],  # why a run is not complete; until the end, this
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
        warm_up=True,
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
            result = measure(command, self.cpu, self.plan.memory_gb, seconds or self.plan.seconds, count, lean_stack, warm_up)
            result["disturbed"] = self.disturbances(result["machine"])
            result["attempt"] = attempt
            if not result["disturbed"]:
                break
        return result

    def disturbances(self, state):
        """What may have made a process slower than it is. The limits are explained in README.md."""
        found = [f"throttled ({name})" for name in state["throttled"]]
        if state["busy_sibling"] > 0.1:
            found.append("sibling busy")
        if state["busy_elsewhere"] > self.plan.busy:
            found.append("others busy")
        # A few milliseconds pass while a program is loaded.
        if state["waited"] > 0.005 + 0.05 * state["seconds"]:
            found.append("waited")
        fixed = self.environment["machine"]["base_mhz"] if self.environment["machine"]["turbo"] is False else 0
        now = state["mhz"][1]
        if now and state["looks"] >= 4:
            self.highest = max(self.highest, now)
            if now < 0.95 * (fixed or self.highest):
                found.append("slow clock")
        return found

    def count(self, library, task, file, nanoseconds, **options):
        """Cycles and instructions per call: a process whose only sample is a batch of 2N calls against one
        with N, so that everything but N calls is the same in both."""
        calls = min(max(math.ceil(50e6 / max(nanoseconds, 1)), 1), 100_000)
        if 4 * calls * nanoseconds > self.plan.seconds * 1e9:
            return {}
        few, many = (
            self.once(library, task, file, samples=1, microseconds=f"x{n}", count=True, **options).get("counters")
            for n in (calls, 2 * calls)
        )
        return {name: (many[name] - few[name]) / calls for name in many} if few and many else {}

    def record(self, library, name, task, result, **more):
        self.records.append(
            {"library": library, "kind": self.plan.kind, "point": name, "task": task, **more, **result}
        )  # fmt: skip

    def shuffled(self, libraries, *place):
        """Another order each time, so that no library always comes after the same one; but the same in each run."""
        return random.Random(repr(place)).sample(libraries, len(libraries))

    def points(self, names, tasks, libraries):
        """The libraries take turns, so that a slow change of the machine touches all alike."""
        for point in [point for point in POINTS if point.name in names]:
            file = point.prepare()
            size = file.stat().st_size
            pointer = point.resolve_pointer()
            self.environment["numbers"][point.name] = number_kinds(file)
            checked = size <= DIGEST_LIMIT
            documents = sum(1 for line in file.open("rb") if line.strip()) if point.lines else 1
            print(f"{point.name} ({size:,} bytes)", flush=True)
            finished = set()  # unsupported or failed: not measured again
            for number in range(self.plan.rounds):
                for task in [task for task in point.tasks if task in tasks]:
                    for library in self.shuffled(libraries, point.name, task, number):
                        if (library, task) in finished or (task in STREAMED and not library.startswith("ours:")):
                            continue
                        options = {"lines": point.lines, "schema": point.schema, "pointer": pointer}
                        first = number == 0 and checked
                        self.output.unlink(missing_ok=True)
                        result = self.once(library, task, file, digest=first, write=first, **options)
                        if result["status"] != "ok":
                            finished.add((library, task))
                        elif self.output.exists():
                            result["check"] = check_output(self.output, point, task, pointer)
                        elif task in STREAMED and result["out_bytes"] != documents:  # these count the documents
                            result["check"] = f"{WRONG}: {result['out_bytes']} documents of {documents}"
                        if number == 0 and self.counting and result["status"] == "ok":
                            result |= self.count(library, task, file, typical(result), **options)
                        self.record(library, point.name, task, result, round=number, bytes=size)
            if point.temporary:
                file.unlink()
            self.save()

    def series(self, names, libraries):
        for series in [series for series in SERIES if series.name in names]:
            print(f"{series.name}: {series.attacks}", flush=True)
            failed = set()  # a larger input would fail too
            # One input more or less is enough to see the growth.
            # Node and Java do not warm up here, so that they reach the limit of time at the same sizes as the others.
            options = {"lean_stack": STACK, "seconds": min(self.plan.seconds, 10), "warm_up": False}
            for size in series.sizes:
                file = series.prepare(size)
                for task in series.tasks:
                    # Options, and how a typed reader refuses, are questions for the libraries in Lean only.
                    lean = task in ("read-with", "read-typed")
                    users = [name for name in libraries if not lean or name.startswith(("ours:", "lean-core"))]
                    for number in range(self.plan.series_rounds):
                        for library in self.shuffled(users, series.name, size, task, number):
                            if (library, task) in failed:
                                continue
                            pointer = series.options(size) if task == "read-with" else None
                            result = self.once(library, task, file, samples=3, schema=series.schema, pointer=pointer, **options)
                            if result["status"] in ("crash", "memory", "timeout"):
                                failed.add((library, task))
                            elif number == 0 and result["status"] != "unsupported":
                                self.output.unlink(missing_ok=True)
                                if task.startswith("write") and result["status"] == "ok":
                                    # By a process of its own, as writing the file takes more time and memory.
                                    self.once(library, task, file, samples=0, write=True, **options)
                                result["check"] = check_series(series, task, file, result, self.output)
                            self.record(library, series.name, task, result, round=number, size=size, bytes=file.stat().st_size)
            self.save()

    def finish(self):
        """After the last measurement."""
        missing = self.environment["missing"] = []
        if self.plan.kind != "rough":
            if disturbed := sum(bool(record["disturbed"]) for record in self.records):
                missing.append(f"{disturbed} processes were disturbed, even when repeated")
            before, after = self.environment["machine"], machine.settings(self.cpu)
            missing += [f"{name} changed from {before[name]} to {new}" for name, new in after.items() if new != before[name]]
        self.environment["complete"] = not missing

    def save(self):
        """Write everything so far; called after each point, so that a run that is killed loses little."""
        check_digests([record for record in self.records if "size" not in record])
        self.environment["finished"] = datetime.datetime.now().astimezone().isoformat(timespec="seconds")
        self.environment["disturbed"] = sum(bool(record["disturbed"]) for record in self.records)
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        self.environment["suite_memory_mb"] = peak // 1024 if LINUX else peak // 2**20  # macOS counts bytes
        write(self.directory, self.environment, self.records)


def write(directory, environment, records):
    directory.mkdir(parents=True, exist_ok=True)
    write_lines(directory / "results.jsonl.gz", [environment, *records])


def merge(name, parts, replace=False, other_kernel=False):
    """One run from several of the same programs, so that the machine can be left to others in between. With `other_kernel`
    the parts may come from different kernels (only after a step measured again under both has shown no difference); the
    results then list them in `kernels`."""
    target = new_results(name, replace)
    runs = [read_run(RESULTS / part) for part in parts]
    environment, records = dict(runs[0][0]), []
    environment |= {"run": name, "parts": parts, "numbers": {}, "missing": [], "disturbed": 0, "commands": []}
    for part, (other, found) in zip(parts, runs):
        for library, source in other["libraries"].items():
            if environment["libraries"].setdefault(library, source) != source:
                raise SystemExit(f"{part} measured another version of {library}")
        for key in ("plan", "allocator"):
            if other.get(key) != environment.get(key):
                raise SystemExit(f"{part} is a run of another kind than {parts[0]}: {key} {other.get(key)}, not {environment.get(key)}")
        # Results of an uncontrolled machine (not Linux) have this key; those of Linux do not, and are never joined with them.
        if other["machine"].get("uncontrolled") != environment["machine"].get("uncontrolled"):
            raise SystemExit(f"{part} and {parts[0]} are not both from an uncontrolled machine (not Linux): they cannot be joined")
        for key in ("processor", "kernel", "turbo", "governor", "base_mhz", "max_mhz"):
            if key == "kernel" and other_kernel:
                continue
            if other["machine"][key] != environment["machine"][key]:
                raise SystemExit(f"{part} was measured with another {key} than {parts[0]}: {other['machine'][key]}, not {environment['machine'][key]}")
        environment["numbers"] |= other["numbers"]
        environment["commands"] += other.get("commands", [])
        environment["missing"] += [f"{part}: {reason}" for reason in other["missing"]]
        environment["disturbed"] += other["disturbed"]
        environment["finished"] = other["finished"]
        records += found
    # How many processes stand behind each result: the rounds of every part that measured it. A part that is itself
    # a merged run counts with its own number, if it is the same for all its results.
    seen = {}
    for part, (other, found) in zip(parts, runs):
        rounds = other.get("rounds_per_result", [other["plan"]["rounds"]])
        if len(rounds) != 1:
            raise SystemExit(f"{part} joins results of {' and '.join(map(str, rounds))} processes; merge its parts instead")
        for key in {(record["library"], record["point"], record["task"]) for record in found if "library" in record}:
            seen[key] = seen.get(key, 0) + rounds[0]
    environment["rounds_per_result"] = sorted(set(seen.values()))
    # In the order of a single run; the tables and charts keep it.
    order = {library: place for place, library in enumerate([step.library for step in steps()] + list(REFERENCES) + list(LATER))}
    environment["libraries"] = dict(sorted(environment["libraries"].items(), key=lambda item: order.get(item[0], len(order))))
    kernels = sorted({kernel for other, _ in runs for kernel in other.get("kernels", [other["machine"]["kernel"]])})
    if len(kernels) > 1:
        environment["kernels"] = kernels
    environment["complete"] = not environment["missing"]
    write(target, environment, records)
    return target


def run(arguments):
    plan = FINAL if arguments.final else ROUGH
    plan = Plan(**{
        **asdict(plan),
        **{name: getattr(arguments, name) for name in ("rounds", "samples", "seconds", "memory_gb", "repeats") if getattr(arguments, name) is not None},
    })  # fmt: skip
    use_current(arguments.libraries or [])
    libraries = chosen([step.library for step in steps()] + list(REFERENCES), arguments.libraries)
    libraries += [name for name in LATER if name in (arguments.libraries or [])]  # only by their full name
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
    if not tasks or not libraries:
        raise SystemExit("no such task or library")
    date = datetime.date.today().isoformat()
    name = arguments.name or f"{plan.kind}-{date}"
    new_results(name, arguments.replace)
    built_from = {library: built(library) for library in libraries}
    this = Run(plan, name, arguments.cpu)
    this.environment["libraries"] = built_from
    if arguments.final:
        obstacles = machine.obstacles(this.cpu)
        if arguments.turbo:
            obstacles = [obstacle for obstacle in obstacles if "turbo" not in obstacle]
            this.plan.kind = this.environment["plan"]["kind"] = "final with turbo"
        if obstacles:
            raise SystemExit("not a final run now: " + "; ".join(obstacles) + " (see README.md, A final run)")
    if LINUX:
        print(
            f"{plan.kind} run on processor {this.cpu}, cycles and instructions {'counted' if this.counting else 'not available'}"
        )
    else:
        print(f"{plan.kind} run on an uncontrolled machine (not Linux): not pinned, for orientation only")
    signal.signal(signal.SIGTERM, signal.default_int_handler)  # as Ctrl-C: keep what was measured
    try:
        this.points(names, tasks, libraries)
        this.series(series, libraries)
        this.finish()
    except KeyboardInterrupt:
        pass  # the results say that they are not complete
    finally:
        this.save()
    print(f"{this.environment['disturbed']} of {len(this.records)} processes were disturbed: marked in the data")
    if this.environment["missing"]:
        print("THE RUN IS NOT COMPLETE: " + "; ".join(this.environment["missing"]))
    return this.directory
