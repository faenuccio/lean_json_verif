"""The benchmark points: one input for each strength that a library may have, and what is measured on it."""

import random
from collections.abc import Callable
from dataclasses import dataclass
from functools import partial

from . import generate
from .common import DATA

TASKS = {
    "validate": "check that the text is JSON, building nothing",
    "read": "read into a generic tree, and free it",
    "read-use": "read into a generic tree, use every value (strings decoded, numbers converted), and free it",
    "read-typed": "read into a given type, and free it",
    "lookup": "from the text, get one string at a known place",
    "write": "write a tree compactly",
    "write-indented": "write a tree with indentation",
    "write-typed": "write a value of a given type",
    "update": "read, replace one string at a known place, write",
}
DIGEST_LIMIT = 20_000_000  # bytes; larger results are not compared, to keep the checks short


@dataclass(frozen=True)
class Point:
    name: str
    group: str
    isolates: str
    make: Callable | None = None  # None for a downloaded file
    rough: bool = True  # whether a rough run includes it by default
    schema: str | None = None  # the type for the typed tasks
    pointer: str | Callable | None = None  # the string that `lookup` and `update` want, as a JSON Pointer
    lines: bool = False  # one document per line
    streamed: bool = False  # `make` writes to a file instead of returning the bytes
    temporary: bool = False  # deleted after use

    @property
    def tasks(self):
        tasks = ["validate", "read", "read-use", "write", "write-indented"]
        tasks += ["read-typed", "write-typed"] if self.schema else []
        tasks += ["lookup", "update"] if self.pointer else []
        return [task for task in TASKS if task in tasks]

    @property
    def file(self):
        return DATA / f"{self.name}.json"

    def prepare(self):
        """Generate the input if it is not there yet."""
        if self.file.exists():
            return self.file
        if self.make is None:
            raise SystemExit(f"{self.file} is missing: run `bench.py fetch`")
        part = self.file.with_suffix(".part")
        with open(part, "wb") as file:
            if self.streamed:
                self.make(file)
            else:
                file.write(self.make(random.Random(self.name)))
        part.rename(self.file)
        return self.file

    def resolve_pointer(self):
        return self.pointer() if callable(self.pointer) else self.pointer


def sized(label, size, rough):
    return Point(
        f"size_{label}",
        "size",
        "caches, and linear growth",
        generate.sized(size),
        rough,
        schema="records",
        pointer="/1/name",
        streamed=True,
        temporary=size > 200_000_000,
    )


POINTS = [
    Point("strings_plain", "scanning", "finding the end of a string", generate.strings_plain),
    Point("strings_escapes", "scanning", "decoding short escapes", generate.strings_escapes),
    Point(
        "strings_unicode_escapes",
        "scanning",
        "decoding \\u escapes and surrogate pairs",
        generate.strings_unicode_escapes,
    ),
    Point("strings_non_ascii", "scanning", "checking UTF-8", generate.strings_non_ascii),
    Point("whitespace", "scanning", "skipping white space", generate.whitespace),
    Point("small_containers", "structure", "allocation and bookkeeping per value", generate.small_containers),
    Point("array_flat", "structure", "growth of an array", generate.array_flat),
    Point(
        "object_flat",
        "structure",
        "storing and finding many names",
        generate.object_flat,
        pointer=generate.object_flat_pointer,
    ),
    Point(
        "records",
        "structure",
        "the same names in many records",
        generate.records,
        schema="records",
        pointer="/8000/name",
    ),
    Point("nested_100", "structure", "nesting, 100 deep", generate.nested),
    Point("integers", "numbers", "the fast path for small integers", generate.integers),
    Point("decimals_17", "numbers", "conversion of 17-digit decimals", generate.decimals),
    Point("exponents", "numbers", "conversion over the whole range of 64-bit floating point", generate.exponents),
    Point("integers_20_to_40", "numbers", "integers beyond 64 bits", generate.integers_long),
    Point("decimals_1000", "numbers", "long decimals", generate.decimals_long),
    Point(
        "documents_100k",
        "size",
        "cost per call: 100 000 documents of 100 bytes",
        partial(generate.documents, count=100_000),
        schema="record",
        pointer="/name",
        lines=True,
    ),
    Point(
        "documents_1M",
        "size",
        "cost per call: 1 000 000 documents of 100 bytes",
        partial(generate.documents, count=1_000_000),
        False,
        schema="record",
        pointer="/name",
        lines=True,
    ),
    sized("1KB", 1_000, True),
    sized("10KB", 10_000, False),
    sized("100KB", 100_000, True),
    sized("1MB", 1_000_000, False),
    sized("10MB", 10_000_000, True),
    sized("100MB", 100_000_000, False),
    sized("1GB", 1_000_000_000, False),
    Point("twitter", "whole", "a mixture; much non-ASCII text", pointer="/search_metadata/max_id_str"),
    Point(
        "citm_catalog", "whole", "a mixture; indented, repeated names and integers", pointer="/venueNames/PLEYEL_PLEYEL"
    ),
    Point("canada", "whole", "a mixture; nearly all 17-digit decimals", schema="canada"),
    Point("twitterescaped", "whole", "twitter with \\u escapes", rough=False, pointer="/search_metadata/max_id_str"),
    Point("gsoc-2018", "whole", "long ASCII strings", rough=False),
    Point("poet", "whole", "long Chinese strings", rough=False),
    Point("lottie", "whole", "short strings and numbers", rough=False),
    Point("github_events", "whole", "a small mixture", rough=False),
]


@dataclass(frozen=True)
class Series:
    """An adversarial input that grows: what matters is how the time grows, and how a library fails."""

    name: str
    attacks: str
    make: Callable
    sizes: tuple
    tasks: tuple = ("read", "write")
    valid: bool = True  # whether it is JSON

    def prepare(self, size):
        file = DATA / "adversarial" / f"{self.name}-{size}.json"
        if not file.exists():
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(self.make(size))
        return file


POWERS = (1_000, 10_000, 100_000, 1_000_000)

SERIES = [
    Series("integer_digits", "an integer of N digits", generate.integer_digits, POWERS),
    Series("fraction_digits", "0. and N digits", generate.fraction_digits, POWERS),
    Series("exponent", "1eN", lambda n: b"1e%d" % n, (300, 4_000, 100_000, 10_000_000, 10**18)),
    Series("exponent_negative", "1e-N", lambda n: b"1e-%d" % n, (300, 4_000, 100_000, 10_000_000, 10**18)),
    Series(
        "flat_array",
        "one array of N numbers, side by side",
        lambda n: b"[" + b",".join([b"1"] * n) + b"]",
        POWERS,
        ("read", "write", "write-indented"),
    ),
    Series(
        "nested_arrays",
        "N arrays in each other",
        lambda n: b"[" * n + b"]" * n,
        POWERS,
        ("read", "write", "write-indented"),
    ),
    Series("nested_objects", "N objects in each other", lambda n: b'{"a":' * n + b"1" + b"}" * n, POWERS),
    Series("same_name", "one object, N times the same name", generate.same_name, POWERS, ("read",)),
    Series(
        "colliding_names",
        "one object, N names with the same hash in Lean",
        generate.colliding_names,
        (1_024, 8_192, 65_536),
        ("read",),
    ),
    Series("unclosed_string", "a string of N characters without its end", lambda n: b'"' + b"a" * n, POWERS, ("read",), False),
    Series("unclosed_arrays", "N times [", lambda n: b"[" * n, POWERS, ("read",), False),
    Series("unclosed_list", "an array of N numbers without its end", lambda n: b"[" + b"1," * n, POWERS, ("read",), False),
]
