"""Memory: for every task, its peak and what the result keeps, as multiples of the size of the text.

A process of its own does each operation once and keeps the result. Before, it does the same on a small text, so that the
program and its libraries are in memory. Three figures, each less that before the operation:

* peak: the highest resident memory (VmHWM) during the operation. What was freed but not yet given back counts too;
* kept: the resident memory afterwards, when all free memory was given back to the system;
* allocated: the bytes of all blocks in use, as the allocator counts them: mimalloc for Lean, the C library for the others
  and for large integers. This includes room that was reserved and never touched, which costs addresses and not memory.

Pages are 4 KB here: with the pages of 2 MB that Linux takes by default, small inputs seem to need up to twice as much.
"""

import ctypes
import json
import os
import random
import resource
import signal
import subprocess
from concurrent.futures import ThreadPoolExecutor

from . import generate, machine
from .build import built
from .common import DATA, driver_command, environment, new_results, read_lines, steps, this_command, write_lines
from .process import LEAN_STACK, why

SIZES = (1_000_000, 4_000_000, 16_000_000)
SMALL = 300  # bytes of the text for the warm-up
LIBRARIES = ["yyjson", "simdjson", "serde", "lean-core"]


def repeated(make):
    """An array of about `size` bytes of elements."""
    return lambda size: generate.array(make(random.Random("memory")), size)


def nested(size):
    return b"[" * (size // 2) + b"]" * (size // 2)


def numbered(size):
    """One object with many names."""
    return generate.members(b"name%07d" % i for i in range(size // 14))


# The name: what it is, how it is made, and its type for the typed tasks.
CONTENTS = {
    "naturals": ("numbers of 6 digits", repeated(lambda rng: lambda: str(rng.randrange(100_000, 10**6))), "naturals"),
    "floats": ("numbers of 17 digits", repeated(lambda rng: lambda: f"{rng.uniform(-1000, 1000):.17g}"), "floats"),
    "short_strings": ("strings of 8 letters", repeated(lambda rng: lambda: '"' + "".join(rng.choices("abcdefgh", k=8)) + '"'), "strings"),
    "long_strings": ("strings of 2000 letters", repeated(lambda rng: lambda: '"' + "word " * 400 + '"'), "strings"),
    "escaped_strings": ("strings of 1000 letters and 500 escapes", repeated(lambda rng: lambda: '"' + "ab\\n" * 500 + '"'), "strings"),
    "one_string": ("a single string", lambda size: b'"' + b"a" * size + b'"', None),
    "objects": ("objects with 2 members", repeated(lambda rng: lambda: '{"id":%d,"ok":true}' % rng.randrange(1000)), None),
    "records": ("records with 6 members", lambda size: generate.records(random.Random("memory"), size), "records"),
    "map": ("one object with many names", numbered, "map"),
    "nested": ("arrays in each other", nested, None),
    # The shortest values that there are, so the most of them in a text: the worst case for what is kept for each value.
    "ones": ("numbers of 1 digit", repeated(lambda rng: lambda: "1"), "naturals"),
    "tens": ("numbers of 2 digits", repeated(lambda rng: lambda: "12"), "naturals"),
    "empty_strings": ("empty strings", repeated(lambda rng: lambda: '""'), "strings"),
    "empty_arrays": ("empty arrays", repeated(lambda rng: lambda: "[]"), None),
    "tiny_objects": ("objects with 1 member, whose name is empty", repeated(lambda rng: lambda: '{"":1}'), None),
}
READ = ["read", "read-use", "read-typed", "read-pieces", "read-stream"]
TREE = ["write", "write-indented", "write-bytes", "write-stream", "write-canonical", "edit-own", "edit-shared", "compare", "from-tree"]
TASKS = [*READ, "elements", "members", *TREE, "write-typed", "to-tree"]
OPTIONS = {"names": "/names=reject", "surrogates": "/surrogates=reject", "depth": "/depth=100000000", "digits": "/digits=1000", "length": "/length=100000000", "short-length": "/length=5000"}
TYPED = ("read-typed", "write-typed", "from-tree", "to-tree")
WHAT = {
    "read": "read into a tree or document, which is kept",
    "read-use": "read, then use every value",
    "read-typed": "read into a given type",
    "read-pieces": "`Reader`, from pieces of 64 KB",
    "read-stream": "`Doc.parseStream`",
    "read-lines": "`LineReader`, all documents kept",
    "fold-lines": "`Doc.foldLines`, no document kept",
    "elements": "`elems?` of the root: an array of all its elements",
    "members": "`members?` of the root",
    "write": "write a tree compactly",
    "write-indented": "write a tree with indentation",
    "write-bytes": "`writeBytes`",
    "write-stream": "`writeTo`, to a stream that keeps nothing",
    "write-canonical": "`writeCanonical`",
    "edit-own": "change one value and add one, nothing else refers to the tree",
    "edit-shared": "the same, and the old tree stays",
    "compare": "`==` of two equal trees",
    "from-tree": "`fromJson?`: typed data from a tree",
    "write-typed": "write typed data",
    "to-tree": "`toJson`: a tree from typed data",
    "reject": "read a text that lacks its last byte",
    **{f"read, {name}": f"read with the option `{value[1:]}`, which the text respects" for name, value in OPTIONS.items()},
}


def small_pages():
    """In the child, before it starts: no pages of 2 MB, and a limit."""
    ctypes.CDLL(None).prctl(41, 1, 0, 0, 0)  # PR_SET_THP_DISABLE
    resource.setrlimit(resource.RLIMIT_AS, (6_000_000_000, 6_000_000_000))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def prepare(content, size, cut=False, lines=False):
    directory = DATA / "memory"
    directory.mkdir(parents=True, exist_ok=True)
    file = directory / f"{content}-{size}{'-cut' if cut else ''}.json{'l' if lines else ''}"
    if not file.exists():
        if lines:
            rng, text = random.Random("lines"), []
            make = CONTENTS["records"][1]
            record = (lambda: generate.compact(generate.record(rng, rng.randrange(10**5))).encode()) if size == 100 else (lambda: make(size))
            while sum(map(len, text[-1:])) * len(text) < 4_000_000 and len(text) < 40_000:
                text.append(record())
            file.write_bytes(b"\n".join(text) + b"\n")
        else:
            text = CONTENTS[content][1](size)
            file.write_bytes(text[:-1] if cut else text)
    return file


def once(library, task, file, small, *, lines=False, schema=None, pointer=None):
    command = [*driver_command(library), task, str(file), "lines" if lines else "one", schema or "-", pointer or "-", "memory", "0", "0", str(small)]
    own = environment() | {"LEAN_STACK_SIZE_KB": str(LEAN_STACK >> 10)}
    try:
        done = subprocess.run(command, capture_output=True, env=own, preexec_fn=small_pages, timeout=120)
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "note": "stopped after 120 s"}
    if done.returncode:
        status = done.returncode << 8 if done.returncode > 0 else -done.returncode
        return dict(zip(("status", "note"), why(status, done.stderr.decode(errors="replace"))))
    return json.loads(done.stdout)


def jobs(libraries):
    """Everything that is measured: (library, name of the task, content, size, arguments for `once`)."""
    for content, (_, _, schema) in CONTENTS.items():
        for size in SIZES:
            for library in libraries:
                for task in TASKS:
                    # Indentation of deeply nested arrays grows with the square of the depth.
                    if (task in TYPED and not schema) or (content == "nested" and task == "write-indented") or (task == "members" and content != "map"):
                        continue
                    yield library, task, content, size, (task, prepare(content, size), prepare(content, SMALL), {"schema": schema if task in TYPED else None})
                yield library, "reject", content, size, ("read", prepare(content, size, cut=True), prepare(content, SMALL, cut=True), {})
                if library.startswith("ours:new"):
                    for name, value in OPTIONS.items():
                        yield library, f"read, {name}", content, size, ("read-with", prepare(content, size), prepare(content, SMALL), {"pointer": value})
    for size in (100, 1_000, 10_000):
        for library in libraries:
            for task in ("read", "read-typed", "read-lines", "fold-lines"):
                own = task in ("read-lines", "fold-lines")  # these get the whole file, and find the lines themselves
                schema = ("record" if size == 100 else "records") if task == "read-typed" else None
                file = prepare("lines", size, lines=True)
                yield library, task, "lines", size, (task, file, file, {"lines": not own, "schema": schema})


def factors(record):
    """Peak, kept and allocated, in bytes for each byte of the text."""
    size = record["bytes"]
    return (
        (record["peak_kb"] - record["before_kb"]) * 1024 / size,
        (record["after_kb"] - record["before_kb"]) * 1024 / size,
        (record["live_after"] - record["live_before"]) / size,
    )


def show(value):
    return "0" if abs(value) < 0.005 else f"{value:.2f}" if abs(value) < 10 else f"{value:.1f}"


def table(header, rows):
    return "\n".join("| " + " | ".join(row) + " |" for row in [header, ["---"] + ["--:"] * (len(header) - 1), *rows])


def report(directory):
    environment, records = read_lines(directory / "memory.jsonl.gz")
    if "remark" in environment:
        remark = f"**Remark.** {environment['remark']}\n"
    else:
        remark = ""
    found = {(r["task"], r["content"], r["library"], r["size"]): r for r in records}
    libraries = environment["libraries"]
    yield f"# Memory: {directory.name}\n"
    if environment.get("missing"):
        yield "**This run is not complete**: " + "; ".join(environment["missing"]) + ".\n"
    if "commands" in environment:
        yield "Measured by `" + "`, `".join(environment["commands"]) + "`.\n"
    yield remark
    yield "Bytes for each byte of the text: **peak / kept / allocated**, at the largest of the sizes " + ", ".join(f"{s // 10**6}" for s in SIZES) + " MB, beyond what was there before the operation.\n"
    yield __doc__.split("\n\n", 1)[1]
    yield "The text itself is not counted when it is read, and the tree or data not when they are written; a result below 0 means that the operation freed what it was given. `read-use` of `nested` includes the stack of the driver, which visits values recursively. A document keeps the text alive, so add 1 to what it keeps. "
    yield "The text written is part of what is kept. `~`: the peak or what is kept differs by more than 15 % and 0.1 between the two larger sizes.\n"
    yield "| library | commit or version |\n| --- | --- |"
    for name, note in libraries.items():
        yield f"| {name} | {note.get('commit') or note.get('version')} |"
    yield "\n| text | |\n| --- | --- |"
    for name, (what, *_) in CONTENTS.items():
        yield f"| {name} | {what} |"
    for task, what in WHAT.items():
        rows = []
        for content in CONTENTS:
            row = [content]
            for library in libraries:
                r = found.get((task, content, library, SIZES[-1]))
                if not r or r["status"] == "unsupported":
                    row.append("")
                elif "peak_kb" not in r:
                    row.append(r["status"] if not r.get("note", "").startswith("input:") else "input rejected")
                else:
                    now = factors(r)
                    smaller = found.get((task, content, library, SIZES[-2]), {})
                    steady = "peak_kb" not in smaller or all(abs(a - b) <= max(0.1, 0.15 * max(a, b)) for a, b in zip(now[:2], factors(smaller)))
                    row.append(" / ".join(map(show, now)) + ("" if steady else " ~") + (" (rejected)" if r["status"] == "rejected" and task != "reject" else "") + (" ACCEPTED" if task == "reject" and r["status"] == "ok" else ""))
            if any(row[1:]):
                rows.append(row)
        if rows:
            used = [i for i in range(len(libraries)) if any(row[i + 1] for row in rows)]
            yield f"\n## `{task}`: {what}\n"
            yield table(["", *(list(libraries)[i] for i in used)], [[row[0], *(row[i + 1] for i in used)] for row in rows])
    yield "\n## Small texts\n\nMany small texts are read and all results kept. Bytes **kept (allocated)** for one text; for `fold-lines`, which keeps nothing, the peak of the whole run.\n"
    rows = []
    for size in (100, 1_000, 10_000):
        for task in ("read", "read-typed", "read-lines", "fold-lines"):
            row = [f"`{task}`, about {size:,} bytes"]
            for library in libraries:
                r = found.get((task, "lines", library, size))
                if not r or "peak_kb" not in r:
                    row.append("" if not r or r["status"] == "unsupported" else r["status"])
                elif task == "fold-lines":
                    row.append(f"{r['peak_kb'] - r['before_kb']:,} kB")
                else:
                    count = r["texts"]
                    row.append(f"{(r['after_kb'] - r['before_kb']) * 1024 / count:,.0f} ({(r['live_after'] - r['live_before']) / count:,.0f})")
            if any(row[1:]):
                rows.append(row)
    yield table(["", *libraries], rows)


def write_report(directory):
    (directory / "memory.md").write_text("\n".join(report(directory)) + "\n")
    print(f"wrote {directory / 'memory.md'}")


def memory(arguments):
    ours = [step.library for step in steps() if step.name in (arguments.steps or ["baseline", "new"])]
    libraries = ours + LIBRARIES
    directory = new_results(arguments.name, arguments.replace)
    directory.mkdir(parents=True, exist_ok=True)
    todo = list(jobs(libraries))
    # Several at a time: this does not change the memory of a process.
    os.sched_setaffinity(0, set(os.sched_getaffinity(0)) - set(machine.siblings(0)))
    signal.signal(signal.SIGTERM, signal.default_int_handler)  # as Ctrl-C: keep what was measured
    lines = [{"libraries": {name: built(name) for name in libraries}, "commands": [this_command()], "missing": ["it was interrupted"]}]
    (directory / "memory.md").unlink(missing_ok=True)  # never an old report beside new data
    pool = ThreadPoolExecutor(arguments.parallel)
    try:
        results = pool.map(lambda job: once(job[0], job[4][0], job[4][1], job[4][2], **job[4][3]), todo)
        for i, ((library, task, content, size, (_, file, _, _)), result) in enumerate(zip(todo, results)):
            own = {"texts": file.read_bytes().count(b"\n")} if content == "lines" else {}
            lines.append({**result, "library": library, "task": task, "content": content, "size": size, "bytes": file.stat().st_size, **own})
            if i % 200 == 0:
                print(f"{i} of {len(todo)}", flush=True)
                write_lines(directory / "memory.jsonl.gz", lines)
        lines[0]["missing"] = []
    except KeyboardInterrupt:
        lines[0]["missing"] = [f"it was interrupted after {len(lines) - 1} of {len(todo)} measurements"]
        print("THE RUN IS NOT COMPLETE: " + lines[0]["missing"][0])
    finally:
        pool.shutdown(cancel_futures=True)
        write_lines(directory / "memory.jsonl.gz", lines)
        write_report(directory)
