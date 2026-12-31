"""The Markdown report of a run."""

import math
import statistics
from collections import Counter

from .check import EQUAL, NEAREST, ROUNDED, UNSEEN, WRONG
from .common import BENCH, LATER, REFERENCES, holds, read_lines, run, steps
from .points import POINTS, SERIES, TASKS


def typical(record):
    """The time of one call in nanoseconds: the median of the samples, or the first call of a long one."""
    return statistics.median(record["samples_ns"]) if record.get("samples_ns") else record["first_ns"]


def read_run(directory):
    return read_lines(directory / "results.jsonl.gz")


def table(header, rows):
    head = [header, ["---"] + ["--:"] * (len(header) - 1)]
    return "\n".join("| " + " | ".join(map(str, row)) + " |" for row in head + rows)


def three(value):
    """A number with three significant digits."""
    if value == 0:
        return "0"
    return f"{value:.{max(0, 2 - math.floor(math.log10(abs(value))))}f}"


def ratio(value):
    """A ratio of times, always with three decimals, so that every ratio of a report is rounded alike (1.000, not 1.00 beside 0.999)."""
    return f"{value:.3f}"


def duration(nanoseconds):
    for unit, size in (("s", 1e9), ("ms", 1e6), ("µs", 1e3)):
        if nanoseconds >= size:
            return f"{three(nanoseconds / size)} {unit}"
    return f"{three(nanoseconds)} ns"


PAGE = 800  # nanoseconds that a new page of 4 KB costs, with filling it; measured on an i7-12700 with yyjson, serde_json and RapidJSON


def paging(record):
    """The part of the time in which the process got new pages from the system, estimated. It should be next to nothing: otherwise the
    allocator and not the library is measured."""
    return record.get("faults", 0) * PAGE / typical(record) if record.get("samples_ns") else 0


# The tasks with a tree, where it matters how numbers are held.
TREES = ("read", "read-use", "write", "write-indented", "update")


class Summary:
    """The results of a run, put together over its rounds."""

    def __init__(self, records, numbers, libraries):
        # A kind that is less than one in a thousand of the numbers makes no difference to the work.
        self.numbers = {
            point: [kind for kind, count in kinds.items() if count * 1000 >= sum(kinds.values())]
            for point, kinds in numbers.items()
        }
        self.groups = {}
        for record in records:
            if "size" not in record:
                self.groups.setdefault((record["point"], record["task"], record["library"]), []).append(record)
        self.libraries = list(libraries)  # in this order in all tables

    def times(self, key):
        """The time of each round; of the undisturbed ones only, if there are any."""
        good = [record for record in self.groups.get(key, []) if record["status"] == "ok"]
        return [typical(record) for record in [r for r in good if not r["disturbed"]] or good]

    def disturbed(self, *key):
        """Whether every successful round was disturbed."""
        good = [record for record in self.groups.get(key, []) if record["status"] == "ok"]
        return bool(good) and all(record["disturbed"] for record in good)

    def time(self, *key):
        """The median over the rounds; `None` without a result."""
        times = self.times(key)
        return statistics.median(times) if times else None

    def spread(self, *key):
        """The standard deviation between the rounds, relative to the mean."""
        times = self.times(key)
        return statistics.stdev(times) / statistics.mean(times) if len(times) > 1 else None

    def paging(self, *key):
        """The part of the time that new pages took, the median over the rounds."""
        return statistics.median([paging(r) for r in self.groups.get(key, []) if r["status"] == "ok"] or [0])

    def failure(self, *key):
        status = next((record["status"] for record in self.groups.get(key, []) if record["status"] != "ok"), None)
        return "" if status in (None, "unsupported") else status

    def way(self, point, task, library):
        """How the library holds the numbers of the point: "exact", "rounded" or "text"."""
        return holds(library, self.numbers.get(point, ["long integers", "decimals"]), task)

    def imprecise(self, point, library):
        """Whether the library rounded a number of the point to another than the nearest."""
        return any(
            record.get("check") == ROUNDED
            for (place, task, name), group in self.groups.items()
            if (place, name) == (point, library) and task in TREES
            for record in group
        )


def cell(summary, size, point, task, library):
    """Throughput, with the marks that the report explains."""
    time, failure = summary.time(point, task, library), summary.failure(point, task, library)
    if not time:
        return failure
    marks = [three(size / time * 1000)]
    if task in TREES:
        way = summary.way(point, task, library)
        if way == "rounded":
            marks.append("R" if summary.imprecise(point, library) else "r")
        elif way == "text":
            marks.append("t")
    if (summary.spread(point, task, library) or 0) > 0.05:
        marks.append("~")
    if summary.paging(point, task, library) > 0.05:
        marks.append("p")
    if summary.disturbed(point, task, library):
        marks.append("!")
    if failure:
        marks.append(f"(once {failure})")
    return " ".join(marks)


# Compiled while they run: beside their result, the first call of a process, cold (after the start of the process, before the warm-up).
COLD = ("node", "jackson")


def first_call(summary, size, point, task, library):
    """Throughput of the first call of the processes, the median; not used by any other table or chart."""
    firsts = [r["first_ns"] for r in summary.groups.get((point, task, library), []) if r["status"] == "ok" and r.get("first_ns")]
    return three(size / statistics.median(firsts) * 1000) if firsts else ""


def fastest(summary, point, task, libraries, way=None):
    """The time of ours (the first library) ÷ that of the fastest of the others, and its name."""
    ours, *others = libraries
    times = {
        name: time
        for name in others
        if not name.startswith("ours") and (time := summary.time(point, task, name))
        if way is None or summary.way(point, task, name) == way
    }
    mine = summary.time(point, task, ours)
    if not times or not mine:
        return ""
    best = min(times, key=times.get)
    return f"{ratio(mine / times[best])} {best}"


def speed_tables(summary, records, ratios=None):
    """For each task, the throughput of every library on every point, and a second table of ratios of times where there is one to
    compare; the name of the task of each second table is appended to `ratios`."""
    size = {record["point"]: record["bytes"] for record in records}
    for task, meaning in TASKS.items():
        points = [
            point.name
            for point in POINTS
            if any((point.name, task, name) in summary.groups for name in summary.libraries)
        ]
        libraries = [
            name
            for name in summary.libraries
            if any(summary.time(point, task, name) or summary.failure(point, task, name) for point in points)
        ]
        if not libraries:
            continue
        yield f"### `{task}`: {meaning}\n"
        columns = [(name, cell) for name in libraries] + [(name, first_call) for name in libraries if name in COLD]
        columns.sort(key=lambda column: libraries.index(column[0]))  # each cold first call beside its library
        rows = [[point, *(way(summary, size[point], point, task, name) for name, way in columns)] for point in points]
        header = [name if way is cell else f"{name}, cold first call" for name, way in columns]
        yield table(["MB/s", *header], rows) + "\n"
        steps = [name for name in libraries if name.startswith("ours")]
        if not steps:
            continue
        ours = steps[-1]
        # Each other step (or mode) of ours against the first one, then the last against the others.
        first, *later = steps

        def label(name):
            deferred = task in TREES and any(summary.way(point, task, name) == "text" for point in points)
            return name.removeprefix("ours:") + (" (t)" if deferred else "")

        last, base_name = label(ours), label(first)
        ways = {"exact": "fastest exact", "rounded": "fastest rounding", "text": "fastest text"} if task in TREES else {None: "fastest"}
        rows = []
        for point in points:
            mine, core = summary.time(point, task, ours), summary.time(point, task, "lean-core")
            rows.append([point, ratio(mine / core) if mine and core else ""])
            rows[-1] += [fastest(summary, point, task, [ours, *libraries], way) for way in ways]
        for row, point in zip(rows, points, strict=True):
            base = summary.time(point, task, first)
            slower = [(time := summary.time(point, task, name)) and base and time / base for name in later]
            row[1:1] = [ratio(value) if value else "" for value in slower]
        compared = [f"{label(name)} ÷ {base_name}" for name in later]
        header = [f"`{task}`, time", *compared, f"{last} ÷ core", *(f"{last} ÷ {name}" for name in ways.values())]
        # Columns without a number (no Lean core, no reference of that group) are left out.
        keep = [0] + [i for i in range(1, len(header)) if any(row[i] for row in rows)]
        if len(keep) > 1:
            if ratios is not None:
                ratios.append(task)
            yield table([header[i] for i in keep], [[row[i] for i in keep] for row in rows]) + "\n"


def first_call_table(summary):
    """How much slower the first call of a process is: what a program pays that reads one document."""
    rows = []
    for point in POINTS:
        row = [point.name]
        for name in summary.libraries:
            good = [r for r in summary.groups.get((point.name, "read", name), []) if r.get("samples_ns")]
            row.append(three(statistics.median(r["first_ns"] / typical(r) for r in good)) if good else "")
        if any(row[1:]):
            rows.append(row)
    if rows:
        yield "### The first call of `read` in a process, in times of a later one\n"
        yield table(["", *summary.libraries], rows) + "\n"


def number_table(numbers):
    kinds = {
        "short": "integers of 64 bits, and decimals equal to a 64-bit number",
        "long integers": "longer integers",
        "decimals": "other decimals",
    }
    yield "### Numbers in each input (in its first 20 MB)\n"
    rows = [[point, *(f"{found.get(kind, 0):,}" for kind in kinds)] for point, found in numbers.items() if found]
    yield table(["", *kinds.values()], rows) + "\n"


def size_tables(summary):
    """The length of what each library writes, as the speed is in terms of the input."""
    for task in ("write", "write-indented"):
        rows = []
        for point in POINTS:
            row = [point.name]
            for name in summary.libraries:
                good = [r for r in summary.groups.get((point.name, task, name), []) if r["status"] == "ok"]
                row.append(f"{good[0]['out_bytes'] / good[0]['bytes']:.2f}" if good else "")
            if any(row[1:]):
                rows.append(row)
        if rows:
            yield f"### Length of the output of `{task}`, for each byte of input\n"
            yield table(["", *summary.libraries], rows) + "\n"


def memory_table(summary):
    rows = []
    libraries = [name for name in summary.libraries if any(key[1:] == ("read", name) for key in summary.groups)]
    for point in [point for point in POINTS if any((point.name, "read", name) in summary.groups for name in libraries)]:
        row = [point.name]
        for name in libraries:
            good = [r for r in summary.groups.get((point.name, "read", name), []) if r["status"] == "ok"]
            if good and good[0]["bytes"] >= 500_000 and not point.lines:
                row.append(
                    three(statistics.median((r["rss_peak_kb"] - r["rss_before_kb"]) * 1024 / r["bytes"] for r in good))
                )
            else:
                row.append("")
        if any(row[1:]):
            rows.append(row)
    if rows:
        yield "### Memory used by `read`, in bytes for each byte of text\n"
        yield table(["bytes per byte", *libraries], rows) + "\n"


def peak_table(summary):
    """In place of `memory_table` on an uncontrolled machine, where the drivers cannot read the memory of their process: the peak of
    the whole process (`getrusage`), program and text included."""
    rows = []
    libraries = [name for name in summary.libraries if any(key[1:] == ("read", name) for key in summary.groups)]
    for point in [point for point in POINTS if any((point.name, "read", name) in summary.groups for name in libraries)]:
        row = [point.name]
        for name in libraries:
            good = [r for r in summary.groups.get((point.name, "read", name), []) if r["status"] == "ok"]
            row.append(three(statistics.median(r["max_rss_kb"] * 1024 / r["bytes"] for r in good)) if good else "")
        if any(row[1:]):
            rows.append(row)
    if rows:
        yield "### Peak memory of the process of `read` (getrusage), in bytes for each byte of text, program included\n"
        yield table(["bytes per byte", *libraries], rows) + "\n"


def counter_tables(summary):
    for event in ("instructions", "cycles"):
        rows = []
        for point, task, _ in dict.fromkeys((point, task, None) for point, task, _ in summary.groups):
            found = {}
            for name in summary.libraries:
                for record in summary.groups.get((point, task, name), []):
                    if event in record:
                        found[name] = record[event] / record["bytes"]
            if found:
                rows.append(
                    [f"{point}, {task}"] + [three(found[name]) if name in found else "" for name in summary.libraries]
                )
        if rows:
            yield f"### {event.capitalize()} for each byte of text\n"
            yield table(["", *summary.libraries], rows) + "\n"


STEEP = 1.2  # a growth that is marked; caches and the allocation of memory alone give up to about 1.15


def growth(times, stopped=None):
    """The exponent k in time = c * size^k, between the two largest sizes; only for times over 100 µs. `stopped` is
    a larger size and the time after which it was stopped: then k is at least what is given."""
    good = [(size, time) for size, time in [*times, *([stopped] if stopped else [])] if time >= 1e5]
    if len(good) < 2:
        return ""
    (size, time), (size2, time2) = good[-2:]
    k = math.log(time2 / time) / math.log(size2 / size)
    text = f"{'≥ ' if stopped else ''}{k:.2f}"
    return f"**{text}**" if k >= STEEP else text


def middle(rounds):
    """The record with the median time."""
    return sorted(rounds, key=lambda r: typical(r) if r and r.get("first_ns") else 0)[(len(rounds) - 1) // 2]


def series_tables(records, libraries):
    for series in SERIES:
        for task in series.tasks:
            found = {}
            for r in records:
                if (r["point"], r["task"]) == (series.name, task):
                    found.setdefault((r["library"], r["size"]), []).append(r)
            rows = []
            for library in libraries:
                row, times, notes, status, stopped = [library], [], [], None, None
                for size in series.sizes:
                    rounds = found.get((library, size), [None])
                    # A failure in any round counts; otherwise the round with the median time.
                    record = next((r for r in rounds if r and r["status"] not in ("ok", "rejected")), None)
                    record = record or middle(rounds)
                    if record is None or record["status"] == "unsupported":
                        row.append("")
                    elif record.get("note", "").startswith("input:"):
                        row.append("input rejected")
                    elif record.get("first_ns") and record["status"] in ("ok", "rejected"):
                        times = [*(times if record["status"] == status else []), (size, typical(record))]
                        status = record["status"]
                        row.append(
                            duration(typical(record))
                            + (" (rejected)" if record["status"] == "rejected" else "")
                            + (" !" if record["disturbed"] else "")
                        )
                    else:
                        row.append(record["status"])
                        if record["status"] == "timeout":
                            stopped = (size, 1e9 * record["machine"]["seconds"])
                    if record and record.get("note") and record["note"] not in notes:
                        notes.append(record["note"])
                if any(row[1:]):
                    rows.append(
                        [
                            *row,
                            growth(times, stopped) if series.sizes[-1] <= 10**7 and series.name[:8] != "exponent" else "",
                            "; ".join(notes[:2]),
                        ]
                    )
            if rows:
                yield f"### `{series.name}`, `{task}`: {series.attacks}\n"
                yield (
                    table(
                        [
                            "N =",
                            *(f"{size:,}" if size < 10**9 else f"{size:.0e}" for size in series.sizes),
                            "growth",
                            "notes",
                        ],
                        rows,
                    )
                    + "\n"
                )


def repeated(records, causes, repeats=None):
    """How many processes the harness measured again because a try was disturbed, and which try it kept: always the last, so a retry
    that was not disturbed replaces the first try, and one that stayed disturbed is kept and marked."""
    disturbed = sum(bool(r["disturbed"]) for r in records)
    why = ", ".join(f"{name}: {count}" for name, count in causes.most_common())
    stayed = f"{disturbed} stayed disturbed after every try, and are kept and marked ({why})" if disturbed else "none stayed disturbed"
    if not any("attempt" in r for r in records):
        yield f"* Processes measured: {len(records)}; whether a try was repeated is not recorded in these results; {stayed}."
        return
    again = [r for r in records if r.get("attempt", 0) > 0]
    by_library = Counter(r["library"] for r in again)
    upto = f", up to {repeats} more times," if repeats else ""
    if again:
        kept = sum(not r["disturbed"] for r in again)
        most = [f"{name}: {count}" for name, count in by_library.most_common(5)]
        more = f", and {len(by_library) - 5} more libraries" if len(by_library) > 5 else ""
        which = f" ({', '.join(most)}{more})" if len(by_library) > 1 else f" (all {next(iter(by_library))})"
        yield (
            f"* Processes measured: {len(records)}. The harness measures a disturbed process again{upto} and keeps only its last try: "
            f"{len(again)} were measured again{which}, and "
            + (f"for {kept} of them the try kept is undisturbed; {stayed}." if disturbed else "the try kept is undisturbed for all of them.")
        )
    elif disturbed:
        yield f"* Processes measured: {len(records)}. None was measured again; {stayed}."
    else:
        yield f"* Processes measured: {len(records)}. None was disturbed, so none was measured again."


def problems(summary, records, uncontrolled=False, repeats=None):
    """What a reader must know before using the numbers."""
    checks = Counter()
    noted = {}
    for record in records:
        if check := record.get("check"):
            checks[check.split(":")[0]] += 1
            place = f"{record['point']} ({record['task']})"
            if check == ROUNDED or check.startswith(WRONG):
                noted.setdefault((record["library"], check), []).append(place)
            elif (
                check == NEAREST
                and record["task"] in ("write", "write-indented", "update")
                and summary.way(record["point"], record["task"], record["library"]) != "rounded"
            ):
                noted.setdefault((record["library"], "DIGITS LOST, though it should keep them"), []).append(place)
    yield f"* Texts written, compared with the input by exact numbers, and trees read, compared by numbers rounded to 64 bits: {checks[EQUAL]} texts equal; {checks[NEAREST]} texts and trees equal after rounding to the nearest; {checks[ROUNDED]} with numbers rounded otherwise; {checks[UNSEEN]} results of `read-use` equal, where numbers are not compared; {checks[WRONG]} wrong."
    for (library, check), places in noted.items():
        yield f"  * {library}, {check}: {', '.join(dict.fromkeys(places))}"
    spreads = [spread for key in summary.groups if (spread := summary.spread(*key)) is not None]
    if spreads:
        yield f"* Standard deviation between rounds, relative to the mean: {statistics.median(spreads) * 100:.1f} % typically; more than 5 % for {sum(s > 0.05 for s in spreads)} of {len(spreads)} results."
    paged = Counter(key[2] for key in summary.groups if summary.paging(*key) > 0.05)
    yield f"* Results in which new pages of memory took more than 5 % of the time, so that the allocator is measured too (marked `p`): {sum(paged.values())} of {len(summary.groups)}" + (
        f" ({', '.join(f'{name}: {count}' for name, count in paged.most_common())})." if paged else "."
    )
    causes = Counter(cause for record in records for cause in record["disturbed"])
    alone = [" ".join(key) for key in summary.groups if summary.disturbed(*key)]
    if alone:
        yield f"* Results without any undisturbed round (marked `!`): {len(alone)} of {len(summary.groups)}."
    yield from repeated(records, causes, repeats)
    busy = [record["machine"]["busy_elsewhere"] for record in records]
    speeds = [record["machine"]["mhz"][1] for record in records if record["machine"]["mhz"][1]]
    warm = [record["machine"]["temperature"][1] for record in records if record["machine"]["temperature"][1]]
    if uncontrolled:  # not Linux: the load of the other processors is not read
        yield "* How busy other programs kept the processors: not measured."
    else:
        yield f"* Other programs kept {statistics.median(busy):.1f} processors busy (median; at most {max(busy):.1f})."
    if speeds:
        yield f"* Frequency while measuring: {min(speeds):.0f} to {max(speeds):.0f} MHz, median {statistics.median(speeds):.0f}. Temperature: {min(warm, default=0):.0f} to {max(warm, default=0):.0f} °C."


SPEED = """In MB (10^6 bytes) of *input text* per second, for writing too. More is better. The libraries do not
all do the same work, so the marks{second} keep them apart by what they do with numbers:

* no mark: the numbers of this input are held exactly;
* `r`: some are rounded, each to the nearest 64-bit floating-point number; `R`: rounded, and in this run not always to the nearest;
* `t`: some are kept as text and not converted, work which is left to the user. In `read-use` they are converted, to 64 bits.

`read` does not touch the result, so a library that leaves work for later looks fast in it; **compare designs
by `read-use`**. Writing to a longer text is more work: see the lengths of the outputs below.
"""

# The second table of each task: every ratio is of times, first named ÷ second named, with three decimals.
RATIOS = """In the second table every ratio is of *times*, first named ÷ second named: below 1 the first named is faster. The first columns are each later step
(or mode) of our library ÷ the first one. `(t)` after the name of ours: its numbers are not converted in this task, so a comparison
with a library that converts them flatters ours."""
RATIOS_CORE = "`... ÷ core` is the last step of ours that has the task ÷ Lean's library."
RATIOS_REFERENCES = """`... ÷ fastest exact`, `... ÷ fastest rounding` and `... ÷ fastest text` are the last step of ours ÷ the fastest reference that
holds numbers that way, whose name follows the ratio; where no number matters (`validate`, `lookup`) or the type decides (`read-typed`,
`write-typed`) there is one column, `... ÷ fastest`."""

MARKS = """`~`: the standard deviation between the rounds is over 5 %. `p`: the process got so many new pages of memory from the system that they
took more than 5 % of the time (about 0.8 µs each). `!`: every round was disturbed. An empty place: the library has no such function.
Disturbed rounds are left out where there are others.
"""

COLD_TEXT = """`node, cold first call` and `jackson, cold first call`: Node and the JVM compile code while it runs, and their result is that of warm
calls; this column is the first call of each process, before any warm-up (the start of the process is not in it), the median over the
processes. It is context only, and not used elsewhere.
"""


def speed_text(summary, ratios):
    """The explanations of the speed tables, only those that this run needs; those of the second tables only if `ratios`, if there
    is at least one."""
    libraries = summary.libraries
    second = " and the second table of each task" if ratios else ""
    yield SPEED.format(second=second)
    # The marks too depend on which kinds of numbers count, so this is said with or without a second table.
    twitter = ": `twitter` contains a single decimal" if any(point == "twitter" for point, _, _ in summary.groups) else ""
    yield f"Kinds of numbers that are less than 1 in 1000 of those of the input are neglected for the marks{second}{twitter}.\n"
    if ratios:
        yield RATIOS
        if "lean-core" in libraries:
            yield RATIOS_CORE
        if any(not name.startswith("ours") and name != "lean-core" for name in libraries):
            yield RATIOS_REFERENCES
        yield ""
    yield MARKS
    if any(name in COLD for name in libraries):
        yield COLD_TEXT


def write_report(directory):
    environment, records = read_run(directory)
    summary = Summary(records, environment["numbers"], environment["libraries"])
    plan, machine = environment["plan"], environment["machine"]
    title = "rough run, for orientation only" if plan["kind"] == "rough" else f"{plan['kind']} run"
    yield f"# Benchmark results: {environment['run']} ({title})\n"
    yield f"Started {environment['started']}, finished {environment['finished']}. Suite at commit `{environment['suite_commit'][:16]}`.\n"
    if "remark" in environment:
        yield f"**Remark.** {environment['remark']}\n"
    if environment["missing"]:
        yield "**This run is not complete**: " + "; ".join(environment["missing"]) + ".\n"
    if "commands" in environment:
        yield "Measured by:\n\n```\n" + "\n".join(environment["commands"]) + "\n```\n"
    if "uncontrolled" in machine:  # not Linux: see machine.describe_elsewhere
        yield f"**Measured on an uncontrolled machine** ({machine['uncontrolled']}). Exploratory only: not to be compared with the results of Linux, nor published.\n"
        yield f"* {machine['processor']}, {machine['memory_gb']} GB, {machine['system']} (kernel {machine['kernel']}); no processor of its own."
    else:
        kernel = " and ".join(environment["kernels"]) + " (joined after a step measured again under both)" if environment.get("kernels") else machine["kernel"]
        yield f"* {machine['processor']}, {machine['memory_gb']} GB, {machine['system']}, Linux {kernel}; processor {machine['cpu']}."
        yield f"* Governor {machine['governor']}; turbo {'on' if machine['turbo'] else 'off'}; base frequency {machine['base_mhz']} MHz, highest {machine['max_mhz']} MHz."
    limits = f"no limit of memory, a limit of {plan['seconds']} s" if "uncontrolled" in machine else f"limits {plan['memory_gb']} GB and {plan['seconds']} s"
    yield f"* {' or '.join(map(str, environment.get('rounds_per_result', [plan['rounds']])))} processes for each result, {plan['samples']} samples in each, of at least {plan['microseconds'] / 1000:g} ms; {limits}. The suite itself used at most {environment.get('suite_memory_mb', 0)} MB."
    if "allocator" in environment and "uncontrolled" not in machine:
        yield f"* The allocator of the C library keeps free memory (`{environment['allocator']['GLIBC_TUNABLES']}`), see README.md."
    yield "* Stack: 8 MiB, but 1 GiB for the Lean programs, which is their default. For the adversarial inputs 8 MiB for all."
    if "uncontrolled" not in machine:
        yield f"* Cycles and instructions: {'counted' if environment['counters'] else 'not available (perf_event_paranoid is ' + str(machine['perf_event_paranoid']) + ')'}."
    yield from problems(summary, records, "uncontrolled" in machine, plan.get("repeats"))
    yield "\n## Libraries\n"
    built = environment["libraries"]
    rows = [
        [name, b["version"], f"`{b['commit'][:10]}`" if b.get("commit") else "", b["compiler"], b["flags"]]
        for name, b in built.items()
    ]
    # The same compiler and flags for every library are said once, not in each row.
    if len(rows) > 1 and len({tuple(row[3:]) for row in rows}) == 1:
        yield table(["library", "version", "commit"], [row[:3] for row in rows]) + "\n"
        yield f"All built by {rows[0][3]}, with {rows[0][4]}.\n"
    else:
        yield table(["library", "version", "commit", "compiler", "built with"], rows) + "\n"
    if summary.groups:
        yield "## Speed\n"
        ratios = []
        tables = list(speed_tables(summary, [record for record in records if "size" not in record], ratios))
        yield from speed_text(summary, ratios)
        yield from tables
        yield from number_table(environment["numbers"])
        yield from size_tables(summary)
        yield from (peak_table(summary) if "uncontrolled" in machine else memory_table(summary))
        yield from first_call_table(summary)
        yield from counter_tables(summary)
    if any("size" in record for record in records):
        yield "## Adversarial inputs\n"
        yield f"Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic. From {STEEP} on it is in bold. `!`: the process was disturbed, also when repeated.\n"
        yield from series_tables([record for record in records if "size" in record], summary.libraries)


def report(directory):
    target = directory / "report.md"
    target.write_text("\n".join(write_report(directory)))
    print(f"wrote {target}")


def charts(directory):
    run("uv", "run", "--quiet", BENCH / "suite/plot.py", directory)


def speed(runs, steps=None, to=None):
    options = [*(["--steps", *steps] if steps else []), *(["--to", to] if to else [])]
    run("uv", "run", "--quiet", BENCH / "suite/speed.py", *options, "--", *(runs or sorted((BENCH / "results").glob("speed-*"))))


def overview():
    lines = ["Points:"]
    lines += [f"  {p.name:24} {p.group:10} {'' if p.rough else '(final runs) '}{p.isolates}" for p in POINTS]
    lines += ["Adversarial series (all: 'adversarial'):"] + [f"  {s.name:24} {s.attacks}" for s in SERIES]
    lines += ["Tasks:"] + [f"  {name:24} {meaning}" for name, meaning in TASKS.items()]
    lines += ["Libraries:", *(f"  {name}" for name in REFERENCES)]
    lines += ["Libraries measured only when named (see README.md, Three more drivers):", *(f"  {name}" for name in LATER)]
    lines += ["Steps of our library:", *(f"  {step.library:24} {step.commit}" for step in steps())]
    return "\n".join(lines)
