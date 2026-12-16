"""The Markdown report of a run."""

import gzip
import json
import math
import statistics
from collections import Counter

from .common import BENCH, REFERENCES, run, steps
from .points import POINTS, SERIES, TASKS


def typical(record):
    """The time of one call in nanoseconds: the median of the samples, or the first call of a long one."""
    return statistics.median(record["samples_ns"]) if record.get("samples_ns") else record["first_ns"]


def read_run(directory):
    with gzip.open(directory / "results.jsonl.gz", "rt") as file:
        environment, *records = map(json.loads, file)
    return environment, records


def table(header, rows):
    head = [header, ["---"] + ["--:"] * (len(header) - 1)]
    return "\n".join("| " + " | ".join(map(str, row)) + " |" for row in head + rows)


def three(value):
    """A number with three significant digits."""
    if value == 0:
        return "0"
    return f"{value:.{max(0, 2 - math.floor(math.log10(abs(value))))}f}"


def duration(nanoseconds):
    for unit, size in (("s", 1e9), ("ms", 1e6), ("µs", 1e3)):
        if nanoseconds >= size:
            return f"{three(nanoseconds / size)} {unit}"
    return f"{three(nanoseconds)} ns"


class Summary:
    """The results of a run, put together over its rounds."""

    def __init__(self, records):
        self.groups = {}
        for record in records:
            if "round" in record:
                self.groups.setdefault((record["point"], record["task"], record["library"]), []).append(record)
        self.libraries = list(dict.fromkeys(record["library"] for record in records))

    def times(self, key):
        """The time of each round; of the undisturbed ones only, if there are any."""
        good = [record for record in self.groups.get(key, []) if record["status"] == "ok"]
        return [typical(record) for record in [r for r in good if not r["disturbed"]] or good]

    def time(self, *key):
        """The median over the rounds; `None` without a result."""
        times = self.times(key)
        return statistics.median(times) if times else None

    def spread(self, *key):
        """The difference between the slowest and the fastest round, relative to the median."""
        times = self.times(key)
        return (max(times) - min(times)) / statistics.median(times) if len(times) > 1 else None

    def failure(self, *key):
        status = next((record["status"] for record in self.groups.get(key, []) if record["status"] != "ok"), None)
        return "" if status in (None, "unsupported") else status


def mark(spread):
    return " ~" if spread and spread > 0.1 else ""


def speed_tables(summary, records):
    """For each task, the throughput of every library on every point."""
    size = {record["point"]: record["bytes"] for record in records}
    ours = next((name for name in reversed(summary.libraries) if name.startswith("ours")), None)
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
        rows = []
        for point in points:
            row, times = [point], {}
            for name in libraries:
                times[name] = time = summary.time(point, task, name)
                row.append(
                    three(size[point] / time * 1000) + mark(summary.spread(point, task, name))
                    if time
                    else summary.failure(point, task, name)
                )
            others = [time for name, time in times.items() if time and not name.startswith("ours")]
            mine, core = times.get(ours), times.get("lean-core")
            if ours in libraries:
                row.append(three(core / mine) if mine and core else "")
                row.append(three(mine / min(others)) if mine and others else "")
            rows.append(row)
        header = ["MB/s", *libraries]
        if ours in libraries:
            header += ["ours : core", "best : ours"]
        yield table(header, rows) + "\n"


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


def growth(times):
    """The exponent k in time = c * size^k, between the two largest sizes; only for times over 100 µs."""
    good = [(size, time) for size, time in times if time >= 1e5]
    if len(good) < 2:
        return ""
    (size, time), (size2, time2) = good[-2:]
    return f"{math.log(time2 / time) / math.log(size2 / size):.1f}"


def series_tables(records, libraries):
    for series in SERIES:
        for task in series.tasks:
            found = {(r["library"], r["size"]): r for r in records if r["point"] == series.name and r["task"] == task}
            rows = []
            for library in libraries:
                row, times, notes, status = [library], [], [], None
                for size in series.sizes:
                    record = found.get((library, size))
                    if record is None or record["status"] == "unsupported":
                        row.append("")
                    elif record.get("note", "").startswith("input:"):
                        row.append("input rejected")
                    elif record.get("first_ns") and record["status"] in ("ok", "rejected"):
                        times = [*(times if record["status"] == status else []), (size, typical(record))]
                        status = record["status"]
                        row.append(
                            duration(typical(record)) + (" (rejected)" if record["status"] == "rejected" else "")
                        )
                    else:
                        row.append(record["status"])
                    if record and record.get("note") and record["note"] not in notes:
                        notes.append(record["note"])
                if any(row[1:]):
                    rows.append(
                        [
                            *row,
                            growth(times) if series.sizes[-1] <= 10**7 and series.name[:8] != "exponent" else "",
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


def problems(summary, records):
    """What a reader must know before using the numbers."""
    checks = Counter()
    wrong = {}
    for record in records:
        if record.get("check"):
            checks[record["check"].split(":")[0]] += 1
            if record["check"] != "ok":
                wrong.setdefault((record["library"], record["check"]), []).append(
                    f"{record['point']} ({record['task']})"
                )
    yield f"* Results compared with Python's reading of the input: {checks['ok']} equal, {checks['numbers rounded']} with rounded numbers, {checks['WRONG']} wrong."
    for (library, check), places in wrong.items():
        yield f"  * {library}, {check}: {', '.join(dict.fromkeys(places))}"
    spreads = [spread for key in summary.groups if (spread := summary.spread(*key)) is not None]
    if spreads:
        yield f"* Difference between rounds, relative to the median: {statistics.median(spreads):.1%} typically; more than 10 % for {sum(s > 0.1 for s in spreads)} of {len(spreads)} results."
    throttled = sum(bool(record["machine"]["throttled"]) for record in records)
    sibling = sum("sibling busy" in record["disturbed"] for record in records)
    yield f"* Processes measured: {len(records)}; during {throttled} of them the processor was throttled, during {sibling} the sibling thread was busy."
    busy = [record["machine"]["busy_elsewhere"] for record in records]
    speeds = [record["machine"]["mhz"][1] for record in records if record["machine"]["mhz"][1]]
    warm = [record["machine"]["temperature"][1] for record in records if record["machine"]["temperature"][1]]
    yield f"* Other programs kept {statistics.median(busy):.1f} processors busy (median; at most {max(busy):.1f})."
    if speeds:
        yield f"* Frequency while measuring: {min(speeds):.0f} to {max(speeds):.0f} MHz, median {statistics.median(speeds):.0f}. Temperature: {min(warm, default=0):.0f} to {max(warm, default=0):.0f} °C."


def write_report(directory):
    environment, records = read_run(directory)
    summary = Summary(records)
    plan, machine = environment["plan"], environment["machine"]
    title = "rough run, for orientation only" if plan["kind"] == "rough" else f"{plan['kind']} run"
    yield f"# Benchmark results: {environment['run']} ({title})\n"
    yield f"Started {environment['started']}, finished {environment['finished']}. Suite at commit `{environment['suite_commit'][:16]}`.\n"
    yield f"* {machine['processor']}, {machine['memory_gb']} GB, {machine['system']}, Linux {machine['kernel']}; processor {machine['cpu']}."
    yield f"* Governor {machine['governor']}; turbo {'on' if machine['turbo'] else 'off'}; base frequency {machine['base_mhz']} MHz, highest {machine['max_mhz']} MHz."
    yield f"* {plan['rounds']} processes for each result, {plan['samples']} samples in each, of at least {plan['microseconds'] / 1000:g} ms; limits {plan['memory_gb']} GB and {plan['seconds']} s."
    yield f"* Cycles and instructions: {'counted' if environment['counters'] else 'not available (perf_event_paranoid is ' + str(machine['perf_event_paranoid']) + ')'}."
    yield "* " + "; ".join(environment["compilers"].values()) + "."
    yield from problems(summary, records)
    yield "\n## Libraries\n"
    versions = {record["library"]: record for record in records}
    yield (
        table(
            ["library", "version", "commit", "built with"],
            [
                [name, r["version"], f"`{r.get('commit', '')[:10]}`" if r.get("commit") else "", r["flags"]]
                for name, r in versions.items()
            ],
        )
        + "\n"
    )
    if summary.groups:
        yield "## Speed\n"
        yield "In MB (10^6 bytes) of *input text* per second, for writing tasks too, so that all libraries are compared on the same work. More is better. `ours : core` above 1 means that our library (the last step) is faster than Lean's; `best : ours` is how many times faster the fastest reference is. An empty place: the library has no such function. `~`: the rounds differ by more than 10 %. Disturbed rounds are left out where there are others.\n"
        yield from speed_tables(summary, [record for record in records if "round" in record])
        yield from memory_table(summary)
        yield from counter_tables(summary)
    if any("size" in record for record in records):
        yield "## Adversarial inputs\n"
        yield "Times for one document. `growth` is the exponent k of time = c · N^k between the two largest sizes: 1 is linear, 2 quadratic.\n"
        yield from series_tables([record for record in records if "size" in record], summary.libraries)


def report(directory):
    target = directory / "report.md"
    target.write_text("\n".join(write_report(directory)))
    print(f"wrote {target}")


def charts(directory):
    run("uv", "run", "--quiet", BENCH / "suite/plot.py", directory)


def overview():
    lines = ["Points:"]
    lines += [f"  {p.name:24} {p.group:10} {'' if p.rough else '(final runs) '}{p.isolates}" for p in POINTS]
    lines += ["Adversarial series (all: 'adversarial'):"] + [f"  {s.name:24} {s.attacks}" for s in SERIES]
    lines += ["Tasks:"] + [f"  {name:24} {meaning}" for name, meaning in TASKS.items()]
    lines += ["Libraries:", *(f"  {name}" for name in REFERENCES)]
    lines += ["Steps of our library:", *(f"  {step.library:24} {step.commit}" for step in steps())]
    return "\n".join(lines)
