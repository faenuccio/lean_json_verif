"""Check that the results of a library are right."""

import importlib.util
import json
import math
import re
from collections import Counter
from decimal import Decimal

from .common import DRIVERS
from .generate import IGNORED
from .points import POINTS

EQUAL = "equal"
NEAREST = "equal after rounding to 64 bits"  # every number is the same once it is rounded to the nearest double
ROUNDED = "rounded otherwise"  # some number is not even the nearest double
UNSEEN = "equal, numbers not compared"
WRONG = "WRONG"
WORDS = (WRONG, ROUNDED, NEAREST, EQUAL)
STRING = re.compile(rb'"(?:[^"\\]|\\.)*(?:"|$)', re.DOTALL)
NUMBER = re.compile(rb"-?\d+(\.\d+)?([eE][+-]?\d+)?")


def number_kinds(file):
    """How many numbers of each kind the first 20 MB of a file contain; the kinds are those of `common.NUMBERS`."""
    with open(file, "rb") as source:
        text = STRING.sub(b"", source.read(20_000_000))
    kinds = Counter()
    for number in NUMBER.finditer(text):
        if number[1] or number[2]:
            value = number[0].decode()
            kinds["short" if Decimal(as_float(value)) == Decimal(value) else "decimals"] += 1
        else:
            fits = len(number[0]) <= 20 and -(2**63) <= int(number[0]) < 2**64
            kinds["short" if fits else "long integers"] += 1
    return kinds


def as_float(number):
    try:
        return float(number)
    except OverflowError:
        return math.inf


def same(expected, found):
    """How equal two values are, as an index of WORDS. Numbers are read exactly, as `int` or `Decimal`."""
    if type(expected) in (int, Decimal) and type(found) in (int, Decimal):
        if expected == found:
            return 3
        expected, found = as_float(expected), as_float(found)
        return 2 if expected == found else int(math.isclose(expected, found, rel_tol=1e-14))
    if type(expected) is not type(found):
        return 0
    if isinstance(expected, list):
        if len(expected) != len(found):
            return 0
        return min(map(same, expected, found), default=3)
    if isinstance(expected, dict):
        if expected.keys() != found.keys():
            return 0
        return min((same(value, found[name]) for name, value in expected.items()), default=3)
    return 3 if expected == found else 0


def known(members):
    """An object without the member that no type has: typed readers pass over it."""
    members.pop(IGNORED, None)
    return members


def load(file, lines, typed=False):
    """The document in a file, or with `lines` the list of the documents, which may themselves be indented. `typed`: only
    what a typed reader keeps."""
    text = file.read_text()
    if not lines:
        return json.loads(text, parse_float=Decimal, object_hook=known if typed else None)
    decoder, documents, place = json.JSONDecoder(parse_float=Decimal), [], 0
    while place < len(text):
        document, place = decoder.raw_decode(text, place)
        documents.append(document)
        while place < len(text) and text[place].isspace():
            place += 1
    return documents


def changed(tree, pointer):
    """`tree` with the string at `pointer` replaced, as the task `update` does."""
    *path, last = pointer.split("/")[1:]
    place = tree
    for key in path:
        place = place[int(key)] if isinstance(place, list) else place[key]
    place[int(last) if isinstance(place, list) else last] = "changed"
    return tree


def check_output(file, point, task, pointer):
    """Compare a written text with the input, both read by Python with exact numbers."""
    expected = load(point.file, point.lines, task == "write-typed")
    if task == "update":
        expected = [changed(tree, pointer) for tree in expected] if point.lines else changed(expected, pointer)
    try:
        found = load(file, point.lines)
    except ValueError as error:
        return f"{WRONG}: {error}"[:150]
    return EQUAL if expected == found else WORDS[same(expected, found)]


def check_series(series, task, file, result, output):
    """Check the result for an adversarial input: invalid ones, and those that an option refuses, must be rejected, and what is written must be the
    input. A library may have limits, so it may reject a valid one. Deep nesting and enormous exponents are too much
    for Python too, so there only the texts are compared, without the white space."""
    status = result["status"]
    if task == "read-with" and result["note"].startswith("input:"):
        raise SystemExit(f"{series.name}: {result['note']}")
    if task == "read-with" and not (status == "rejected" and series.reason in result["note"]):
        return f"{WRONG}: {result['note'] or 'accepted'}"
    if not series.valid or task == "read-with":
        return EQUAL if status == "rejected" else f"{WRONG}: accepted"
    if status == "rejected" or not output.exists() or output.stat().st_size > 100_000_000:
        return None
    text, written = file.read_bytes(), output.read_bytes()
    if b"".join(text.split()) == b"".join(written.split()):
        return EQUAL
    try:
        decode = json.JSONDecoder(parse_float=Decimal, parse_int=Decimal).decode
        return WORDS[same(decode(text.decode()), decode(written.decode()))]
    except (ArithmeticError, RecursionError):
        return None
    except ValueError as error:
        return f"{WRONG}: {error}"[:150]


def typed_digest(name):
    """The digest that `read-typed` must have at a point, from the text itself; `None` for the types whose digest is not that of
    the text."""
    point = next(point for point in POINTS if point.name == name)
    if point.schema not in ("orders", "products", "events", "strings"):
        return None
    source = importlib.util.spec_from_file_location("driver", DRIVERS / "python/driver.py")
    driver = importlib.util.module_from_spec(source)
    source.loader.exec_module(driver)

    def present(members):
        return {name: value for name, value in known(members).items() if value is not None}

    total = driver.Digest()
    total.add(json.loads(point.file.read_text(), object_hook=present))
    return str(total)


def check_digests(records):
    """Compare the digests of each point and task with that of the text, with Python's, or with the most frequent one. They
    contain the numbers rounded to 64 bits, or for `read-use` not at all."""
    groups = {}
    for record in records:
        if record.get("digest"):
            groups.setdefault((record["point"], record["task"]), []).append(record)
    for (point, task), group in groups.items():
        reference = typed_digest(point) if task == "read-typed" else None
        reference = reference or next((r["digest"] for r in group if r["library"] == "python"), None)
        reference = reference or Counter(r["digest"] for r in group).most_common(1)[0][0]
        for record in group:
            if record["digest"] == reference:
                record["check"] = UNSEEN if record["task"] == "read-use" else NEAREST
            else:
                rest = record["digest"].split(":")[:3] == reference.split(":")[:3]
                record["check"] = ROUNDED if rest else WRONG
