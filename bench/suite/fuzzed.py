"""Experimental: random documents, and two builds of our library compared on them.

Every other input of the suite is fixed. A change can be fitted to those inputs and lose elsewhere. Here each document
draws its own shape (sizes, kinds of values, strings, numbers, names, whitespace) from wide distributions, and two builds
are timed on the same documents. The seed of a run is new each time and is printed, so a run can be repeated; each document
has a seed of its own, so a single document can be made again and kept as a test.
"""

import gzip
import hashlib
import json
import math
import os
import random
import statistics
import subprocess
import time
from pathlib import Path

from . import generate, machine
from .build import build_lean, export_library
from .common import CACHE, REPOSITORY, Step, environment, output
from .measure import ROUGH
from .memory import small_pages
from .process import LEAN_STACK, measure

FUZZED = CACHE / "fuzzed"

# Characters that are not ASCII, by the length of their UTF-8 form.
WIDE = {
    2: "абвгдежзиклмнопрстуфαβγδεζηθλμπσωאבגדהוזחטיابتثجحخدذرزسéèêàçüöñß",
    3: "素早い茶色の狐が敏捷的棕色狐狸跳过了懒狗तेज़भूरीलोमड़ीสวัสดีชาวโลก€™",
    4: "😀🎉🚀🌍🎵🐍👍🏽🤖𝄞𐍈",
}
ESCAPES = ['\\"', "\\\\", "\\n", "\\t", "\\r", "\\b", "\\f", "\\/", "\\u00e9", "\\u4e2d", "\\ud83d\\ude00", "\\u0001"]
LETTERS = "abcdefghijklmnopqrstuvwxyz"
SCHEMAS = ["records", "orders", "products", "events"]


def spike(rng, chance, low, high, logarithmic=False):
    """0 with probability `1 - chance`, else a number from `low` to `high`: many shapes have none of a feature."""
    if rng.random() >= chance:
        return 0.0
    if logarithmic:
        return math.exp(rng.uniform(math.log(low), math.log(high)))
    return rng.uniform(low, high)


def log_uniform(rng, low, high):
    return math.exp(rng.uniform(math.log(low), math.log(high)))


def parameters(rng):
    """The shape of one document. Every draw has its own, so that a run covers the space."""
    p = {
        "size": round(log_uniform(rng, 200, 600_000)),
        "whitespace": rng.choice(["none", "none", "space", "pretty", "tabs", "crlf", "random"]),
    }
    if rng.random() < 0.2:
        p |= {
            "kind": "typed",
            "schema": rng.choice(SCHEMAS),
            "shuffle": rng.choice([0.0, 0.0, 0.1, 0.5, 1.0]),  # share of objects whose members are in another order
            "unknown": spike(rng, 0.4, 0.01, 0.5),  # share of objects with a member that the type does not have
        }
        return p
    weights = [spike(rng, 0.8, 0.01, 1.0), spike(rng, 0.6, 0.01, 1.0), spike(rng, 0.6, 0.01, 1.0), spike(rng, 0.5, 0.01, 0.3), spike(rng, 0.8, 0.01, 1.0)]
    # strings, integers, decimals, literals, containers
    if sum(weights[:4]) == 0:
        weights[rng.randrange(4)] = 1.0
    p |= {
        "kind": "random",
        "root": rng.choice(["array", "array", "object"]),
        "weights": [round(w, 3) for w in weights],
        "depth": rng.choice([1, 1, 2, 3, 4, 8, 30]),
        "width": round(log_uniform(rng, 1, 300), 1),  # mean number of elements or members of an inner container
        # strings: median length, spread, escapes, characters that are not ASCII and how they come
        "length": round(spike(rng, 0.9, 1, 3000, logarithmic=True)),
        "spread": round(rng.uniform(0, 1.5), 2),
        "escapes": round(spike(rng, 0.3, 0.001, 0.4, logarithmic=True), 4),
        "wide": round(spike(rng, 0.4, 0.01, 1.0), 3),
        "bytes": rng.choice([2, 3, 4, 2, 3]),
        "runs": rng.choice([1, 1, 4, 40]),  # characters that are not ASCII come in runs of about this length
        # numbers: the share of each kind
        "numbers": [round(spike(rng, 0.7, 0.01, 1.0), 3) for _ in range(6)],
        "negative": round(rng.choice([0.0, 0.1, 0.5]), 2),
        # names: how many different ones, their length, and repeated names in one object
        "names": rng.choice([1, 3, 10, 100, 2000]),
        "name_length": round(log_uniform(rng, 1, 40)),
        "records": rng.random() < 0.5,  # the objects of one container have the same names in the same order
        "repeated": round(spike(rng, 0.1, 0.01, 0.3), 3),
    }
    if sum(p["numbers"]) == 0:
        p["numbers"][rng.randrange(6)] = 1.0
    return p


class Writer:
    """The text of one random document, as `p` describes it."""

    def __init__(self, rng, p):
        self.rng, self.p = rng, p
        self.parts = []
        self.size = 0
        style = p["whitespace"]
        self.random = style == "random"  # any whitespace, wherever JSON allows it
        self.after_comma = {"space": " "}.get(style, "")
        self.after_colon = {"space": " ", "pretty": " ", "tabs": " ", "crlf": " "}.get(style, "")
        self.newline = {"pretty": "\n", "tabs": "\n", "crlf": "\r\n"}.get(style)
        self.indent = {"pretty": "  ", "tabs": "\t", "crlf": " "}.get(style, "")
        if p["kind"] == "random":
            rng2 = random.Random(rng.random())
            self.name_pool, seen = [], set()
            for _ in range(p["names"]):  # different names
                name = self.make_name(rng2)
                while name in seen:
                    name = name[:-1] + rng2.choice(LETTERS) + '"'
                seen.add(name)
                self.name_pool.append(name)

    def emit(self, text):
        self.parts.append(text)
        self.size += len(text.encode())

    def space(self, fixed=""):
        """`fixed`, or in the random style any whitespace."""
        if self.random:
            return self.rng.choice(["", "", "", " ", " ", "  ", "\n", "\t", "\r\n  ", " " * 7, "\n\t\t"])
        return fixed

    def separator(self, depth):
        self.emit(self.space() + "," + (self.newline + self.indent * depth if self.newline else self.space(self.after_comma)))

    def opening(self, bracket, depth):
        self.emit(bracket + (self.newline + self.indent * depth if self.newline else self.space()))

    def closing(self, bracket, depth):
        self.emit((self.newline + self.indent * depth if self.newline else self.space()) + bracket)

    def colon(self):
        return self.space() + ":" + self.space(self.after_colon)

    # strings

    def characters(self, count, rng=None, limit=None):
        """About `count` characters, and not many more than `limit` bytes."""
        rng = rng or self.rng
        p, out, i, size = self.p, [], 0, 0
        while i < count and (limit is None or size < limit):
            chance = rng.random()
            if chance < p["escapes"]:
                piece = rng.choice(ESCAPES)
                i += 1
            elif chance < p["escapes"] + p["wide"] / p["runs"]:
                run = max(1, round(rng.expovariate(1 / p["runs"])))
                piece = "".join(rng.choice(WIDE[p["bytes"]]) for _ in range(run))
                i += run
            else:
                run = max(1, round(rng.expovariate(1 / 6)))
                piece = "".join(rng.choice(LETTERS) for _ in range(run)) + (" " if rng.random() < 0.5 else "")
                i += run + 1
            out.append(piece)
            size += len(piece.encode())
        return "".join(out)

    def string(self, limit):
        p = self.p
        length = round(p["length"] * math.exp(self.rng.gauss(0, p["spread"]))) if p["length"] else 0
        return '"' + self.characters(length, limit=limit) + '"'

    def make_name(self, rng):
        length = max(0, round(self.p["name_length"] * math.exp(rng.gauss(0, 0.5))))
        return '"' + self.characters(length, rng) + '"'

    # numbers

    def number(self, kinds):
        """A number of one of the `kinds`, with their shares: 0 to 3 integers, 4 and 5 decimals."""
        rng, p = self.rng, self.p
        shares = [p["numbers"][k] for k in kinds]
        kind = rng.choices(kinds, shares)[0] if sum(shares) else rng.choices(range(6), p["numbers"])[0]
        sign = "-" if rng.random() < p["negative"] else ""
        if kind == 0:  # small integers
            return sign + str(rng.randrange(1000))
        if kind == 1:  # integers of 4 to 18 digits
            return sign + generate.digits(rng, rng.randint(4, 18))
        if kind == 2:  # around 19 digits, where 64 bits end
            return sign + generate.digits(rng, rng.randint(18, 21))
        if kind == 3:  # long integers
            return sign + generate.digits(rng, rng.randint(22, 80))
        if kind == 4:  # short decimals
            return sign + str(rng.randrange(1000)) + "." + "".join(rng.choices("0123456789", k=rng.randint(1, 3)))
        mantissa = generate.digits(rng, rng.randint(1, 19))  # long decimals and exponents
        text = mantissa[0] + "." + mantissa[1:] if len(mantissa) > 1 else mantissa
        if rng.random() < 0.6:
            text += rng.choice(["e", "E"]) + rng.choice(["", "+", "-"]) + str(rng.choice([rng.randrange(10), rng.randrange(400)]))
        return sign + text

    # values

    def value(self, depth, budget):
        rng, p = self.rng, self.p
        kind = rng.choices(range(5), p["weights"])[0] if depth < p["depth"] else rng.choices(range(4), p["weights"][:4] if sum(p["weights"][:4]) else [1, 1, 1, 1])[0]
        if kind == 0:
            self.emit(self.string(max(budget, 8)))
        elif kind == 1:
            self.emit(self.number((0, 1, 2, 3)))
        elif kind == 2:
            self.emit(self.number((4, 5)))
        elif kind == 3:
            self.emit(rng.choice(["true", "false", "null"]))
        else:
            width = max(0, round(rng.expovariate(1 / p["width"])))
            self.container(rng.random() < 0.5, depth + 1, width, budget)

    def name(self, index, used, seen):
        """The name of member `index` of an object with the names `used` so far (`seen` as a set). A name comes once in an object, unless
        `repeated` asks for repeats. Where the pool runs out, names are made longer."""
        rng, p, pool = self.rng, self.p, self.name_pool
        if index > 0 and rng.random() < p["repeated"]:
            return rng.choice(used)
        if p["records"]:
            name = pool[index % len(pool)]
        else:
            name = rng.choice(pool)
            for _ in range(8):
                if name not in seen:
                    break
                name = rng.choice(pool)
        while name in seen:
            name = name[:-1] + LETTERS[index % 26] + '"'
        return name

    def container(self, is_object, depth, width, budget):
        start = self.size
        self.opening("{" if is_object else "[", depth)
        count, used, seen = 0, [], set()
        while (width is None and self.size - start < budget) or (width is not None and count < width and self.size - start < budget):
            if count:
                self.separator(depth)
            if is_object:
                name = self.name(count, used, seen)
                if name not in seen:
                    seen.add(name)
                    used.append(name)
                self.emit(name + self.colon())
            self.value(depth, max(budget - (self.size - start), 0) // 2)
            count += 1
        self.closing("}" if is_object else "]", depth - 1)

    def text(self):
        self.container(self.p["root"] == "object", 1, None, self.p["size"])
        return "".join(self.parts).encode()


def reformat(value, rng, p, writer, depth=1):
    """A typed document again, with members in another order, members the type does not have, and the chosen whitespace."""
    if isinstance(value, dict):
        items = list(value.items())
        if rng.random() < p["shuffle"]:
            rng.shuffle(items)
        # Not in an object of one member: that is the wrapper of an alternative of a union, which has no room for more.
        if len(items) > 1 and rng.random() < p["unknown"]:
            items.insert(rng.randrange(len(items) + 1), (generate.IGNORED, rng.choice(["A-17", 1234, None, ["old", 2]])))
        writer.opening("{", depth)
        for k, (name, member) in enumerate(items):
            if k:
                writer.separator(depth)
            writer.emit(json.dumps(name, ensure_ascii=False) + writer.colon())
            reformat(member, rng, p, writer, depth + 1)
        writer.closing("}", depth - 1)
    elif isinstance(value, list):
        writer.opening("[", depth)
        for k, element in enumerate(value):
            if k:
                writer.separator(depth)
            reformat(element, rng, p, writer, depth + 1)
        writer.closing("]", depth - 1)
    else:
        writer.emit(json.dumps(value, ensure_ascii=False))


def document(seed):
    """The parameters and the text of the document with this seed."""
    rng = random.Random(seed)
    p = parameters(rng)
    writer = Writer(rng, p)
    if p["kind"] == "random":
        return p, writer.text()
    make = {"records": generate.records, "orders": generate.orders, "products": generate.products, "events": generate.events}[p["schema"]]
    reformat(json.loads(make(rng, size=p["size"])), rng, p, writer)
    return p, "".join(writer.parts).encode()


def family(p):
    """A coarse name for the shape of a document, for the summary."""
    if p["kind"] == "typed":
        return f"typed {p['schema']}"
    w = p["weights"]
    if p["depth"] >= 4 and w[4] >= max(w[:4]):
        return "nested"
    main = max(range(4), key=lambda k: w[k])
    if main == 0:
        size = "empty" if p["length"] == 0 else "short" if p["length"] < 16 else "medium" if p["length"] < 200 else "long"
        what = "escapes" if p["escapes"] > 0.05 else f"{p['bytes']}-byte" if p["wide"] > 0.2 else "ASCII"
        return f"strings {size} {what}"
    if main in (1, 2):
        kinds = ["small integers", "integers", "19 digits", "long integers", "short decimals", "long decimals"]
        return "numbers " + kinds[max(range(6), key=lambda k: p["numbers"][k])]
    return "literals"


# Builds


def build(revision, adapter):
    """Our library at a revision of this repository, with the adapter that fits its interface. `REVISION:pure` is the same
    revision built all in Lean, without the routines in C."""
    revision, _, setting = revision.partition(":")
    if setting not in ("", "pure"):
        raise SystemExit(f"{revision}:{setting}: after the revision only `:pure` is known")
    try:
        commit = output("git", "-C", REPOSITORY, "rev-parse", "--verify", "--quiet", f"{revision}^{{commit}}")
    except subprocess.CalledProcessError:
        raise SystemExit(f"no such revision: {revision}") from None
    step = Step(commit=commit, name=f"fuzzed-{commit[:12]}" + ("-pure" if setting else ""), adapter=adapter,
                directory_in_repository="json_lib", package="JsonLib", pure=bool(setting))
    print(f"building our library at {revision} ({commit[:12]}){' all in Lean' if setting else ''}", flush=True)
    library = export_library(step)
    build_lean(step.library, adapter, step.directory, library / "lean-toolchain", step.package, step.pure, commit=commit)
    return step


# Measuring

TASKS = {  # the name in the report: mode of the driver, task, whether it needs a typed document
    "Doc.parse": ("document", "read", False),
    "tree": ("tree", "read", False),
    "write": ("tree", "write", False),
    "typed": ("document", "read-typed", True),
}


def command(step, task, file, schema, samples, microseconds, last):
    mode, name, _ = TASKS[task]
    return [str(step.directory / ".lake/build/bin/driver"), f"ours:{step.name}-{mode}", name, str(file), "one", schema or "-", "-",
            str(samples), str(microseconds), "0", str(last)]  # fmt: skip


def memory_mode(step, task, file, schema):
    """What the driver says about the memory while the task is done once, as `bench.py memory` measures it: after the same task on
    `[]`, without pages of 2 MB."""
    small = FUZZED / "small.json"
    small.write_text("[]")
    try:
        done = subprocess.run(command(step, task, file, schema, "memory", 0, small), capture_output=True, preexec_fn=small_pages,
                              env=environment() | {"LEAN_STACK_SIZE_KB": str(LEAN_STACK >> 10)}, timeout=120, check=False)  # fmt: skip
    except subprocess.TimeoutExpired:
        return None
    if done.returncode:
        return None
    result = json.loads(done.stdout)
    return result if result.get("status") == "ok" else None


def memory(step, task, file, schema):
    """The growth of the resident memory while the task is done once. For writing, the tree counts too: the peak while it is written,
    less the memory before it is read, in a process that only reads it. The growth while writing alone depends on what reading left
    behind: memory that was freed but stays in the process, which writing uses again."""
    result = memory_mode(step, task, file, schema)
    if result is None:
        return None
    if task == "write":
        reading = memory_mode(step, "tree", file, schema)
        return result["peak_kb"] - reading["before_kb"] if reading else None
    return result["peak_kb"] - result["before_kb"]


def disturbed(state):
    """Whether something else may have slowed a process down, by the rules of `measure.py` for rough runs; the clock is not
    watched."""
    return bool(state["throttled"] or state["busy_sibling"] > 0.1 or state["busy_elsewhere"] > ROUGH.busy
                or state["waited"] > 0.005 + 0.05 * state["seconds"])  # fmt: skip


def once(step, task, file, schema, cpu, samples, microseconds):
    """The median time of a task and the memory it needs. A disturbed process is measured again, up to 3 times."""
    for _ in range(4):
        result = measure(command(step, task, file, schema, samples, microseconds, "-"), cpu, memory_gb=4, seconds=60, lean_stack=LEAN_STACK)
        if result.get("status") != "ok" or not disturbed(result["machine"]):
            break
    if result.get("status") != "ok":
        return {"status": result.get("status"), "note": result.get("note", "")}
    return {"status": "ok", "ns": statistics.median(result["samples_ns"]), "kb": memory(step, task, file, schema),
            "disturbed": disturbed(result["machine"])}  # fmt: skip


def pair(steps, task, file, schema, cpu, samples, microseconds, swap):
    """Both builds on one document, in an order that alternates between documents."""
    order = (1, 0) if swap else (0, 1)
    results = [None, None]
    for k in order:
        results[k] = once(steps[k], task, file, schema, cpu, samples, microseconds)
    return results


def percentile(values, share):
    values = sorted(values)
    return values[min(len(values) - 1, max(0, round(share * (len(values) - 1))))]


def summary_line(label, ratios):
    return (f"| {label} | {len(ratios)} | {statistics.median(ratios):.3f} | {percentile(ratios, 0.05):.3f} | "
            f"{percentile(ratios, 0.95):.3f} | {max(ratios):.3f} |")  # fmt: skip


def compare(arguments):
    if arguments.documents and arguments.seed is not None:
        raise SystemExit("give either --seed or --documents")
    seed = arguments.seed if arguments.seed is not None else random.SystemRandom().getrandbits(48)
    if arguments.documents:
        seed = "kept-" + hashlib.sha256(" ".join(map(str, arguments.documents)).encode()).hexdigest()[:12]
    print(f"seed {seed}", flush=True)
    steps = [build(arguments.base, arguments.adapter), build(arguments.new, arguments.adapter)]
    if arguments.draws == 0 and not arguments.documents:
        return
    directory = FUZZED / f"{seed}-{time.strftime('%Y%m%d-%H%M%S')}"
    directory.mkdir(parents=True, exist_ok=True)
    rng = random.Random(seed)
    draws = []
    chosen = arguments.documents or [rng.getrandbits(48) for _ in range(arguments.draws)]
    for i, draw_seed in enumerate(chosen):
        p, text = document(draw_seed)
        file = directory / f"{i}.json"
        file.write_bytes(text)
        draws.append({"index": i, "seed": draw_seed, "family": family(p), "parameters": p, "bytes": len(text), "file": file})
    cpu = arguments.cpu if arguments.cpu is not None else machine.choose_cpu()
    others = set(os.sched_getaffinity(0)) - set(machine.siblings(cpu))
    os.sched_setaffinity(0, others)
    print(f"{len(draws)} documents, {sum(d['bytes'] for d in draws) / 1e6:.1f} MB; measuring on processor {cpu}", flush=True)
    tasks = [t for t in TASKS if not arguments.tasks or t in arguments.tasks]
    begin = time.monotonic()
    rows = []
    for d in draws:
        for task in tasks:
            if TASKS[task][2] and d["parameters"]["kind"] != "typed":
                continue
            a, b = pair(steps, task, d["file"], d["parameters"].get("schema"), cpu, arguments.samples, arguments.microseconds, d["index"] % 2)
            row = {"index": d["index"], "task": task, "a": a, "b": b}
            if a["status"] == "ok" and b["status"] == "ok":
                row["time"] = b["ns"] / a["ns"]
                if a["kb"] is not None and b["kb"] is not None:
                    row["memory"] = (b["kb"] + 1024) / (a["kb"] + 1024)  # 1 MB added: a few pages more or less are not a change
            rows.append(row)
        if d["index"] % 20 == 19:
            print(f"  {d['index'] + 1} documents, {time.monotonic() - begin:.0f} s", flush=True)
    # The worst documents of each task, measured again.
    again = {}
    for task in tasks:
        for what in ("time", "memory"):
            worst = sorted((r for r in rows if r["task"] == task and r.get(what, 0) > 1), key=lambda r: -r[what])[: arguments.worst]
            for r in worst:
                key = (r["index"], task)
                if key in again:
                    continue
                d = draws[r["index"]]
                repeated = [pair(steps, task, d["file"], d["parameters"].get("schema"), cpu, arguments.samples * 2, arguments.microseconds * 2, k % 2)
                            for k in range(arguments.repeats)]  # fmt: skip
                ok = [x for x in repeated if x[0]["status"] == "ok" and x[1]["status"] == "ok" and x[0]["kb"] is not None and x[1]["kb"] is not None]
                if ok:
                    again[key] = {
                        "time": statistics.median(x[1]["ns"] / x[0]["ns"] for x in ok),
                        "memory": statistics.median((x[1]["kb"] + 1024) / (x[0]["kb"] + 1024) for x in ok),
                        "base_ns": statistics.median(x[0]["ns"] for x in ok),
                        "base_kb": statistics.median(x[0]["kb"] for x in ok),
                    }
    seconds = time.monotonic() - begin
    report = write_report(arguments, seed, steps, draws, rows, again, tasks, cpu, seconds)
    with gzip.open(directory / "rows.jsonl.gz", "wt") as out:
        for d in draws:
            out.write(json.dumps({k: (str(v) if k == "file" else v) for k, v in d.items()}) + "\n")
        for r in rows:
            out.write(json.dumps(r) + "\n")
    (directory / "report.md").write_text(report)
    for d in draws:  # each can be made again from its seed
        d["file"].unlink()
    print(report)
    print(f"written to {directory}")


def write_report(arguments, seed, steps, draws, rows, again, tasks, cpu, seconds):
    lines = [
        f"# Random documents: {arguments.new} against {arguments.base}",
        "",
        (
            f"Experimental. Seed {seed}, {len(draws)} documents of {min(d['bytes'] for d in draws)} to {max(d['bytes'] for d in draws)} bytes, "
            f"processor {cpu}, {seconds / 60:.1f} minutes. Base {steps[0].commit[:12]}, new {steps[1].commit[:12]}. "
            "Ratios are new / base: above 1 the new build is slower or needs more memory. "
            "Memory is the growth of the resident memory while the task is done once, as `bench.py memory` measures it, with 1 MB added to both; "
            "for writing, the memory of the tree counts too."
        ),
        "",
    ]
    failed = [r for r in rows if r["a"]["status"] != r["b"]["status"]]
    if failed:
        lines += ["**Different results** (one build failed or refused, the other not):", ""]
        lines += [f"- document {r['index']} (seed {draws[r['index']]['seed']}), {r['task']}: base {r['a']}, new {r['b']}" for r in failed]
        lines += [""]
    both = [r for r in rows if r["a"]["status"] != "ok" and r["b"]["status"] != "ok"]
    if both:  # most likely the generator is wrong
        counts = ", ".join(f"{task} {sum(r['task'] == task for r in both)}" for task in tasks if any(r["task"] == task for r in both))
        lines += [f"**Both builds failed** on {len(both)} measurements ({counts}):", ""]
        lines += [f"- document {r['index']} (seed {draws[r['index']]['seed']}), {r['task']}: {r['a'].get('note', '')[:200]}" for r in both[:20]]
        lines += ["- …"] if len(both) > 20 else []
        lines += [""]
    restless = sum(bool(x.get("disturbed")) for r in rows for x in (r["a"], r["b"]))
    if restless:
        lines += [f"{restless} processes were disturbed by other work even when measured 4 times; their figures are kept.", ""]
    for what in ("time", "memory"):
        lines += [f"## {what.capitalize()}", "", "| task | documents | median | 5 % | 95 % | worst |", "|---|--:|--:|--:|--:|--:|"]
        for task in tasks:
            ratios = [r[what] for r in rows if r["task"] == task and what in r]
            if ratios:
                lines.append(summary_line(task, ratios))
        lines += ["", "By family and task:", "", "| family | documents | median | 5 % | 95 % | worst |", "|---|--:|--:|--:|--:|--:|"]
        families = sorted({draws[r["index"]]["family"] for r in rows})
        for f in families:
            for task in tasks:
                ratios = [r[what] for r in rows if r["task"] == task and what in r and draws[r["index"]]["family"] == f]
                if ratios:
                    lines.append(summary_line(f"{f}: {task}", ratios))
        lines += ["", f"The worst documents for {what}; those above 1 measured again {arguments.repeats} times:", "",
                  "| task | document | first | again | base | family | seed | size |", "|---|--:|--:|--:|--:|---|--:|--:|"]  # fmt: skip
        for task in tasks:
            worst = sorted((r for r in rows if r["task"] == task and what in r), key=lambda r: -r[what])[: arguments.worst]
            for r in worst:
                d = draws[r["index"]]
                a = again.get((r["index"], task))
                base = f"{a['base_ns'] / 1000:.1f} µs" if what == "time" and a else f"{a['base_kb'] / 1024:.1f} MB" if a else ""
                lines.append(f"| {task} | {r['index']} | {r[what]:.3f} | {a[what]:.3f} | {base} | {d['family']} | {d['seed']} | {d['bytes']} |" if a else
                             f"| {task} | {r['index']} | {r[what]:.3f} | | | {d['family']} | {d['seed']} | {d['bytes']} |")  # fmt: skip
        lines.append("")
    lines += ["Make a document again with `bench.py fuzzed --document SEED FILE`; its parameters are in `rows.jsonl.gz`.", ""]
    return "\n".join(lines)


def fuzzed(arguments):
    if arguments.document:
        seed, file = arguments.document
        p, text = document(int(seed))
        Path(file).write_bytes(text)
        print(json.dumps(p))
        return
    if not (arguments.base and arguments.new):
        raise SystemExit("give two revisions: BASE and NEW")
    compare(arguments)
