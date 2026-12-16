"""Check that the results of a library are right."""

import json
import math
from collections import Counter


def as_float(number):
    try:
        return float(number)
    except OverflowError:
        return math.inf


def same(expected, found):
    """2 if the values are equal, 1 if only numbers differ, by rounding, 0 otherwise."""
    if type(expected) in (int, float) and type(found) in (int, float):
        # An exact library may write 1e300 as an integer, which Python does not round.
        if expected == found or (isinstance(expected, float) and as_float(found) == expected):
            return 2
        return int(math.isclose(expected, found, rel_tol=1e-14))
    if type(expected) is not type(found):
        return 0
    if isinstance(expected, list):
        if len(expected) != len(found):
            return 0
        return min(map(same, expected, found), default=2)
    if isinstance(expected, dict):
        if expected.keys() != found.keys():
            return 0
        return min((same(value, found[name]) for name, value in expected.items()), default=2)
    return 2 if expected == found else 0


WORDS = {2: "ok", 1: "numbers rounded", 0: "WRONG"}


def load(file, lines):
    """The document in a file, or with `lines` the list of the documents, which may themselves be indented."""
    text = file.read_text()
    if not lines:
        return json.loads(text)
    decoder, documents, place = json.JSONDecoder(), [], 0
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
    """Compare a written text with the input, both read by Python."""
    expected = load(point.file, point.lines)
    if task == "update":
        expected = [changed(tree, pointer) for tree in expected] if point.lines else changed(expected, pointer)
    try:
        found = load(file, point.lines)
    except ValueError as error:
        return f"WRONG: {error}"[:150]
    return "ok" if expected == found else WORDS[same(expected, found)]


def check_digests(records):
    """Compare the digests of each point and task with Python's, or with the most frequent one."""
    groups = {}
    for record in records:
        if record.get("digest"):
            groups.setdefault((record["point"], record["task"]), []).append(record)
    for group in groups.values():
        reference = next((r["digest"] for r in group if r["library"] == "python"), None)
        reference = reference or Counter(r["digest"] for r in group).most_common(1)[0][0]
        for record in group:
            if record["digest"] == reference:
                record["check"] = "ok"
            else:
                rest = record["digest"].split(":")[:3] == reference.split(":")[:3]
                record["check"] = "numbers rounded" if rest else "WRONG"
