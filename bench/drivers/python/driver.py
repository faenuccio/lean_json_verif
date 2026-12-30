"""Python's `json`, and its mode that reads decimals exactly. See ../README.md for the protocol.

Run by the pinned interpreter with the option -I, so that only the standard library is imported.
"""

import decimal
import functools
import gc
import json
import resource
import struct
import sys
import time
from dataclasses import dataclass

PRIME = 4294967291
LINUX = sys.platform.startswith("linux")  # elsewhere (macOS) there is no /proc: the fields of memory are 0
# How a text or a number is refused; the decimal module raises an ArithmeticError.
REFUSALS = (ValueError, RecursionError, ArithmeticError)


@dataclass(slots=True)
class Record:
    id: int
    name: str
    email: str | None
    active: bool
    score: float
    tags: list[str]


def record_to_dict(r):
    return {"id": r.id, "name": r.name, "email": r.email, "active": r.active, "score": r.score, "tags": r.tags}


def hash_text(text):
    data = text.encode()
    return int.from_bytes(data) % PRIME + len(data)


class Digest:
    def __init__(self):
        self.shape = self.names = self.strings = self.numbers = 0

    def add(self, value):
        if value is None:
            self.shape += 1
        elif value is False:
            self.shape += 2
        elif value is True:
            self.shape += 3
        elif isinstance(value, str):
            self.shape += 7
            self.strings += hash_text(value)
        elif isinstance(value, list):
            self.shape += 11
            for element in value:
                self.add(element)
        elif isinstance(value, dict):
            self.shape += 13
            for name, member in value.items():
                self.names += hash_text(name)
                self.add(member)
        elif isinstance(value, Record):
            self.add(record_to_dict(value))
            self.names = 0
        else:
            self.shape += 5
            try:
                number = float(value)
            except OverflowError:
                number = float("inf")
            self.numbers += (struct.unpack("<Q", struct.pack("<d", number))[0] % PRIME) ** 2

    def __str__(self):
        sums = self.shape, self.names, self.strings, self.numbers
        return ":".join(f"{number % (1 << 64):x}" for number in sums)


def use(tree):
    """What `read-use` does with every value: as little as possible, but enough that it must be there."""
    values = names = strings = numbers = 0
    waiting = [tree]
    while waiting:
        value = waiting.pop()
        values += 1
        if isinstance(value, str):
            strings += len(value)
        elif isinstance(value, dict):
            for name in value:
                names += len(name)
            waiting.extend(value.values())
        elif isinstance(value, list):
            waiting.extend(value)
        elif value is not None:
            numbers += value != 0
    return values, names, strings, numbers


def use_digest(tree):
    """The sums that the compiled drivers report for `read-use`; they count bytes, which Python would
    have to encode for, so this is not what is timed."""

    def touch(text):
        data = text.encode()
        return len(data) + data[-1] if data else 0

    values = names = strings = 0
    waiting = [tree]
    while waiting:
        value = waiting.pop()
        values += 1
        if isinstance(value, str):
            strings += touch(value)
        elif isinstance(value, dict):
            names += sum(map(touch, value))
            waiting.extend(value.values())
        elif isinstance(value, list):
            waiting.extend(value)
    return values, names, strings


class Library:
    def __init__(self, name):
        self.exact = name == "python-exact"
        self.read = functools.partial(json.loads, parse_float=decimal.Decimal) if self.exact else json.loads

    def write(self, tree, indent=None):
        separators = (",", ":") if indent is None else None
        return json.dumps(tree, ensure_ascii=False, separators=separators, indent=indent).encode()

    @staticmethod
    def find(tree, pointer):
        """The container and the key of the place that `pointer` names."""
        *path, last = pointer.split("/")[1:]
        for key in path:
            tree = tree[int(key)] if isinstance(tree, list) else tree[key]
        return tree, int(last) if isinstance(tree, list) else last

    def lookup(self, text, pointer):
        container, key = self.find(self.read(text), pointer)
        return container[key]

    def update(self, text, pointer):
        tree = self.read(text)
        container, key = self.find(tree, pointer)
        container[key] = "changed"
        return self.write(tree)

    def read_typed(self, text, schema):
        tree = self.read(text)
        if schema == "records":
            return [Record(**item) for item in tree]
        return Record(**tree)

    def write_typed(self, value, schema):
        if schema == "records":
            return self.write([record_to_dict(record) for record in value])
        return self.write(record_to_dict(value))


def make_task(library, task, documents, schema, pointer):
    """The function to time for one document, the items to call it on, and whether it writes a text;
    `None` if there is no such task. For `canada` and `strings` a Python program would use the dictionaries and lists as they
    are, so it has no typed task; the types `orders`, `products` and `events` are not written for Python."""
    if library.exact and (task.startswith("write") or task in ("read-typed", "update")):
        return None  # the encoder of the standard library cannot write `Decimal`
    if task == "read":
        return library.read, documents, False
    if task == "read-use":
        return lambda text: use(library.read(text)), documents, False
    if task == "lookup":
        return lambda text: library.lookup(text, pointer), documents, False
    if task == "update":
        return lambda text: library.update(text, pointer), documents, True
    if task in ("write", "write-indented"):
        indent = 4 if task == "write-indented" else None
        return lambda tree: library.write(tree, indent), [library.read(text) for text in documents], True
    if schema in ("records", "record"):
        if task == "read-typed":
            return lambda text: library.read_typed(text, schema), documents, False
        if task == "write-typed":
            values = [library.read_typed(text, schema) for text in documents]
            return lambda value: library.write_typed(value, schema), values, True
    return None


def memory(field):
    """A field of /proc/self/status, in kB."""
    if not LINUX:
        return 0
    with open("/proc/self/status") as status:
        return next((int(line.split()[1]) for line in status if line.startswith(field)), 0)


def measure(library, task, function, items, writes, samples, least, fixed, want_digest, target):
    failure = None
    written = 0

    def call():
        nonlocal written
        size = 0
        for item in items:
            result = function(item)
            if writes:
                size += len(result)
            del result
        written = size

    def timed(calls):
        start = time.perf_counter_ns()
        try:
            for _ in range(calls):
                call()
        except REFUSALS:
            # Only the first call of the batch was made.
            return (time.perf_counter_ns() - start) * calls
        return time.perf_counter_ns() - start

    if LINUX:
        with open("/proc/self/clear_refs", "w") as file:
            file.write("5")  # start the peak afresh
    before = memory("VmRSS:")
    start = time.perf_counter_ns()
    try:
        call()
    except REFUSALS as error:
        failure = f"{type(error).__name__}: {error}"
    first = time.perf_counter_ns() - start
    peak = memory("VmHWM:")
    if not fixed:
        samples = 0 if first > 10e9 else min(samples, 3) if first > 2e9 else samples
    batch = fixed or 1
    if samples and least and first < least:
        # The first call is slow, so the size of a batch is set from later ones.
        each = first
        for _ in range(6):
            batch = int(least / max(each, 1)) + 1
            total = timed(batch)
            each = total / batch
            if failure or total >= least * 0.8:
                break
    before_samples = resource.getrusage(resource.RUSAGE_SELF).ru_minflt
    times = [round(timed(batch) / batch, 1) for _ in range(samples)]
    faults = resource.getrusage(resource.RUSAGE_SELF).ru_minflt - before_samples
    digest = ""
    if failure is None and want_digest and not writes:
        if task == "read-use":
            sums = [use_digest(library.read(item)) for item in items]
            digest = ":".join(f"{sum(column):x}" for column in zip(*sums, strict=True)) + ":0"
        else:
            total = Digest()
            for item in items:
                total.add(function(item))
            digest = str(total)
    if failure is None and target != "-" and writes:
        with open(target, "wb") as file:
            for item in items:
                file.write(function(item) + b"\n")
    return {
        "task": task,
        "status": "rejected" if failure else "ok",
        "note": (failure or "")[:150],
        "batch": batch,
        "first_ns": first,
        "samples_ns": times,
        "faults": round(faults / max(samples * batch, 1), 1),
        "out_bytes": written,
        "rss_before_kb": before,
        "rss_peak_kb": peak,
        "digest": digest,
    }


def known(task, documents, schema):
    """Whether the drivers know what they are asked for. A driver that does not must not answer."""
    typed = task in ("read-typed", "write-typed")
    tasks = ("validate", "read", "read-use", "lookup", "write", "write-indented", "update")
    shape = schema in ("records", "record", "canada", "strings", "orders", "products", "events") or (schema == "-" and not typed)
    return (typed or task in tasks) and documents in ("one", "lines") and shape


def main():
    name, task, file, lines, schema, pointer, samples, microseconds, digest, target = sys.argv[1:]
    if not known(task, lines, schema):
        print(f"unknown: task {task}, documents {lines}, schema {schema}", file=sys.stderr)
        sys.exit(64)
    library = Library(name)
    with open(file, "rb") as source:
        content = source.read()
    documents = content.splitlines() if lines == "lines" else [content]
    try:
        made = make_task(library, task, documents, schema, pointer)
    except REFUSALS as error:
        print(json.dumps({"task": task, "status": "rejected", "note": f"input: {error}"[:150]}))
        return
    if made is None:
        print(json.dumps({"task": task, "status": "unsupported"}))
        return
    gc.freeze()  # what exists already is not searched again for garbage
    # `xN`: every sample is a batch of N calls.
    fixed = int(microseconds[1:]) if microseconds.startswith("x") else 0
    least = 0 if fixed else int(microseconds) * 1000
    print(json.dumps(measure(library, task, *made, int(samples), least, fixed, digest == "1", target)))


if __name__ == "__main__":
    main()
