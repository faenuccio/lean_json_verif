"""Find out by tests what each library does and does not do: the table of fairness.

Each test is a small text that the library reads and, where it can, writes again.
"""

import json
import os
import random
import re
import struct

from .build import built
from .common import CACHE, LINUX, REFERENCES, RESULTS, driver_command, steps
from .process import measure
from .report import table

CPU = max(os.sched_getaffinity(0)) if LINUX else None  # nothing is timed here; elsewhere nothing is pinned
DEPTH_LIMIT = 10_000_000
NUMERAL = re.compile(rb"-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?")


class Probe:
    def __init__(self, library):
        self.library = library
        self.input, self.output = CACHE / "tmp/probe.json", CACHE / "tmp/probe-output.json"
        self.input.parent.mkdir(parents=True, exist_ok=True)

    def run(self, text, task="read", pointer="-", schema="-"):
        self.input.write_bytes(text if isinstance(text, bytes) else text.encode())
        self.output.unlink(missing_ok=True)
        command = [
            *driver_command(self.library),
            task,
            str(self.input),
            "one",
            schema,
            pointer,
            "0",
            "0",
            "0",
            str(self.output),
        ]
        return measure(command, CPU)

    def status(self, text, **options):
        return self.run(text, **options)["status"]

    def accepts(self, text):
        return self.status(text) == "ok"

    def again(self, text):
        """The text that the library writes for what it read; `None` if it does not."""
        result = self.run(text, "write")
        return self.output.read_bytes().removesuffix(b"\n") if result["status"] == "ok" else None


def keeps(probe, text):
    """Whether a number comes back with all its digits."""
    if not probe.accepts(text):
        return "rejected"
    written = probe.again(text)
    if written is None:
        return "cannot write"
    if not NUMERAL.fullmatch(written):  # Node writes `null` for a number too large for a 64-bit float
        return f"becomes `{written.decode()[:20]}`"
    return "exact" if same_number(written.decode(), text) else "rounded"


def same_number(a, b):
    from decimal import Context, Decimal

    context = Context(prec=10_000, Emax=10**17, Emin=-(10**17))
    return context.compare(Decimal(a), Decimal(b)) == 0


def rounding(probe):
    """Whether decimals become the nearest 64-bit number."""
    rng = random.Random("rounding")
    numbers = ["9007199254740993.0", "8.5e-320", "2.2250738585072011e-308", "1.7976931348623157e308", "0.1", "5e-324"]
    while len(numbers) < 4000:
        value = struct.unpack("<d", rng.randbytes(8))[0]
        if abs(value) < float("inf"):
            numbers.append(f"{value:.16e}")
        numbers.append(f"{rng.uniform(-1000, 1000):.17g}")
    written = probe.again("[" + ",".join(numbers) + "]")
    if written is None:
        return "cannot write"
    pairs = list(zip(json.loads(written), map(float, numbers), strict=True))
    wrong = sum(float(found) != expected for found, expected in pairs)
    return "nearest" if wrong == 0 else f"{wrong / len(pairs):.1%} off"


def exponent(probe, sign=""):
    """The largest exponent read, and what a number beyond 64-bit floating point becomes."""
    sizes = (10**18, 10**6, 100_000, 4_300, 400, 308)
    largest = next((size for size in sizes if probe.accepts(f"[1e{sign}{size}]")), 0)
    if largest < 400:
        return f"to {largest}"
    if (again := probe.again(f"[1e{sign}400]")) is None:  # yojson reads 1e400 as infinity, and refuses to write it
        return f"1e{sign}400 read, cannot be written"
    written = again.decode()[1:-1]
    if written in ("0", "0.0", "0e0", "null", "Infinity", '"Infinity"'):  # Jackson writes the string "Infinity"
        return f"1e{sign}400 becomes {written}"
    return "any" if largest == 10**18 else f"to {largest:,}"


def depth(probe):
    """The deepest nesting read, with a stack of 8 MiB, and what happens beyond it."""

    def status(n):
        return probe.status(b"[" * n + b"]" * n)

    low, high = 1, DEPTH_LIMIT
    if (beyond := status(high)) == "ok":
        return f"over {DEPTH_LIMIT:,}"
    while high - low > 1:
        middle = (low + high) // 2 if high < 2 * low else min(int((low * high) ** 0.5) + 1, high - 1)
        result = status(middle)
        if result == "ok":
            low = middle
        else:
            high, beyond = middle, result
    return f"{low:,}, then {'rejects' if beyond == 'rejected' else beyond}"


def utf8(probe):
    cases = {
        "lone byte": b'["\x80"]', "cut short": b'["\xe4\xb8"]', "overlong": b'["\xc0\xaf"]',
        "surrogate": b'["\xed\xa0\x80"]', "above U+10FFFF": b'["\xf4\x90\x80\x80"]',
    }  # fmt: skip
    missed = [name for name, text in cases.items() if probe.accepts(text)]
    return "checked" if not missed else "NOT checked" if len(missed) == len(cases) else "misses " + ", ".join(missed)


def utf8_validate(probe):
    """The same for the task `validate`."""
    if probe.status("[1]", task="validate") == "unsupported":
        return "no such function"
    return "checked" if probe.status(b'["\x80\xff"]', task="validate") != "ok" else "NOT checked"


def surrogate(probe):
    if not probe.accepts(r'["\ud800"]'):
        return "rejected"
    written = probe.again(r'["\ud800"]')
    if written is None:
        return "read; cannot be written"
    if b"\xef\xbf\xbd" in written or b"fffd" in written.lower():
        return "becomes U+FFFD"
    return "kept" if b"d800" in written.lower() else f"written as bytes {written[2:-2].hex()}"


def duplicates(probe):
    text = '{"a":1,"b":2,"a":3}'
    if not probe.accepts(text):
        return "rejected"
    written = (probe.again(text) or b"").decode()
    if written.count('"a"') == 2:
        return "all kept"
    return "last kept" if '"a":3' in written else "first kept" if '"a":1' in written else "cannot write"


def order(probe):
    written = (probe.again('{"b":1,"c":2,"a":3}') or b"").decode()
    names = "".join(c for c in written if c in "abc")
    return {"bca": "kept", "abc": "sorted"}.get(names, names)


def lenient(probe):
    cases = {
        "trailing comma": "[1,]", "comment": "[1/**/]", "NaN": "[NaN]", "leading zero": "[01]", "1.": "[1.]", "+1": "[+1]",
        "control character": '["\x01"]', "byte order mark": b"\xef\xbb\xbf[1]", "text after the end": "[1] x", "empty": "",
        "form feed as space": "[\x0c1]", "text after a zero byte": "[1]\0x",
    }  # fmt: skip
    return ", ".join(name for name, text in cases.items() if probe.accepts(text)) or "nothing"


def typed_floats(probe):
    """Whether a 64-bit number in a typed value is written so that reading gives it back."""
    missed = []
    for number in ("0.1234567890123", "1e-10", "1.7976931348623157e308"):
        text = f'{{"id":1,"name":"","email":null,"active":true,"score":{number},"tags":[]}}'
        if probe.run(text, "write-typed", schema="record")["status"] != "ok":
            return "no such function"
        written = json.loads(probe.output.read_text())["score"]
        if float(written) != float(number):
            missed.append(f"{number} becomes {written}")
    return ", ".join(missed) or "exact"


def lookup_checks(probe):
    return "yes" if probe.status('{"a":"x","b":[tru]}', task="lookup", pointer="/a") != "ok" else "NO"


TESTS = {
    "integer of 30 digits": lambda p: keeps(p, "123456789012345678901234567891"),
    "decimal of 30 digits": lambda p: keeps(p, "0.123456789012345678901234567891"),
    "integer of 5000 digits": lambda p: keeps(p, "7" * 5000),
    "decimals to 64-bit floats": rounding,
    "64-bit floats, `write-typed`": typed_floats,
    "large exponents": exponent,
    "small exponents": lambda p: exponent(p, "-"),
    "`-0.0`": lambda p: (p.again("[-0.0]") or b"[cannot write]").decode()[1:-1],
    "depth of arrays": depth,
    "UTF-8, `read`": utf8,
    "UTF-8, `validate`": utf8_validate,
    "lone surrogate `\\ud800`": surrogate,
    "repeated names": duplicates,
    "order of members": order,
    "accepts, against the RFC": lenient,
    "`lookup` checks the rest": lookup_checks,
}


def features(only=()):
    """The table of all libraries measured by default, into results/features.md; or, for the libraries named, printed."""
    libraries = list(only) or [*(step.library for step in steps()), *REFERENCES]
    rows = []
    for library in libraries:
        print(library, flush=True)
        probe = Probe(library)
        rows.append([test(probe) for test in TESTS.values()])
    columns = [[name, *(row[i] for row in rows)] for i, name in enumerate(TESTS)]
    if only:
        print(table(["", *libraries], columns))
        return
    versions = ", ".join(f"{library} {built(library)['version']}" for library in REFERENCES)
    text = [
        "# What each library does and does not do\n",
        "Written by `./bench.py features`, which tests every library on small inputs; nothing here is from",
        "memory. The libraries are used as their drivers use them, in their default modes unless the name says",
        "otherwise, with a stack of 8 MiB and 4 GB of memory.\n",
        table(["", *libraries], columns) + "\n",
        "* *Decimals to 64-bit floats*: 4000 numerals of 17 digits, half of them over the whole range of",
        "  exponents; the share that does not come back as the nearest number.",
        "* *Accepts, against the RFC*: texts that RFC 8259 does not allow.",
        "* *`lookup` checks the rest*: whether a mistake after the member that is looked up is noticed.\n",
        f"Versions: {versions}.",
    ]
    target = RESULTS / "features.md"
    target.write_text("\n".join(text) + "\n")
    print(f"wrote {target}")
