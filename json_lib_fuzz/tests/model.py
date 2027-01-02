"""What `JsonLib` should answer, computed in Python alone, in the form in which `JsonServer.lean` shows it.

This is an implementation of its own: a parser by RFC 8259 that says where a text stops being JSON, the limits and options, the
two layouts, and the canonical form of RFC 8785 (JSON Canonicalization Scheme). Floats are those of Python, which rounds
correctly and prints the shortest digits. It has no recursion, so texts may be deep.
"""

from __future__ import annotations

import re
import struct
from dataclasses import dataclass, field, replace

BOM = b"\xef\xbb\xbf"
WS = b" \t\n\r"
REJECT, KEEP_FIRST, KEEP_LAST, KEEP_ALL = range(4)
ON_ACCESS, LONE_REJECT, REPLACE = range(3)


@dataclass(frozen=True)
class Options:
    repeated: int = KEEP_LAST
    lone: int = ON_ACCESS
    max_bytes: int | None = None
    max_depth: int | None = None
    max_digits: int | None = None
    max_string: int | None = None
    skip_bom: bool = False
    max_zeros: int | None = None

    def __str__(self) -> str:
        limits = ("-" if n is None else str(n) for n in (self.max_bytes, self.max_depth, self.max_digits, self.max_string))
        return ",".join([str(self.repeated), str(self.lone), *limits, str(int(self.skip_bom)),
                         "-" if self.max_zeros is None else str(self.max_zeros)])

    def for_tree(self) -> Options:
        """A tree has no repeated names and no lone surrogates."""
        return replace(self, repeated=REJECT if self.repeated == KEEP_ALL else self.repeated,
                       lone=LONE_REJECT if self.lone == ON_ACCESS else self.lone)


class NotJson(Exception):
    """`offset` is the first place with which no JSON text goes on."""

    def __init__(self, offset: int, kind: str):
        self.offset, self.kind = offset, kind


# What was expected, by the number of the constructor of `Expected`.
(VALUE, VALUE_OR_BRACKET, NAME_OR_BRACE, NAME, COLON, COMMA_OR_BRACKET, COMMA_OR_BRACE, DIGIT, HEX_DIGIT, ESCAPE, LITERAL,
 STRING_END, END) = range(13)


@dataclass
class Text:
    """A string or a name."""
    start: int
    units: list[int] = field(default_factory=list)  # UTF-16
    places: list[int] = field(default_factory=list)  # where each unit is written

    def lone(self) -> list[int]:
        """The places in `units` of the surrogates that stand alone."""
        out, k = [], 0
        while k < len(self.units):
            u = self.units[k]
            if 0xD800 <= u < 0xDC00 and k + 1 < len(self.units) and 0xDC00 <= self.units[k + 1] < 0xE000:
                k += 2
                continue
            if 0xD800 <= u < 0xE000:
                out.append(k)
            k += 1
        return out

    def replaced(self) -> str:
        units = list(self.units)
        for k in self.lone():
            units[k] = 0xFFFD
        return struct.pack(f"<{len(units)}H", *units).decode("utf-16-le")

    def string(self, o: Options) -> str | None:
        return self.replaced() if o.lone == REPLACE or not self.lone() else None


@dataclass
class Number:
    start: int
    text: str

    def decimal(self) -> tuple[bool, str, int]:
        """Sign, digits without zeros at either end, and exponent."""
        m = re.fullmatch(r"(-?)(\d+)(?:\.(\d*))?(?:[eE]([+-]?\d+))?", self.text)
        assert m
        sign, whole, fraction, exponent = m[1], m[2], m[3] or "", int(m[4] or 0)
        digits = (whole + fraction).lstrip("0")
        if not digits:
            return False, "0", 0
        stripped = digits.rstrip("0")
        return sign == "-", stripped, exponent - len(fraction) + len(digits) - len(stripped)


@dataclass
class Literal:
    start: int
    text: str


@dataclass
class Array:
    start: int
    items: list[Node] = field(default_factory=list)


@dataclass
class Object:
    start: int
    members: list[tuple[Text, Node]] = field(default_factory=list)


Node = Text | Number | Literal | Array | Object


# ---------------------------------------------------------------------------------------------
# Parsing


def found(a: bytes, i: int, expected: int) -> NotJson:
    return NotJson(i, f"X{expected}:{f'{a[i]:02x}' if i < len(a) else '-'}")


# The second byte of a character in UTF-8, by the first (RFC 3629 §4), and how many follow it.
LEADS = {**{b: (0x80, 0xBF, 0) for b in range(0xC2, 0xE0)}, 0xE0: (0xA0, 0xBF, 1), **{b: (0x80, 0xBF, 1) for b in range(0xE1, 0xF0)},
         0xED: (0x80, 0x9F, 1), 0xF0: (0x90, 0xBF, 2), **{b: (0x80, 0xBF, 2) for b in range(0xF1, 0xF4)}, 0xF4: (0x80, 0x8F, 2)}
ESCAPES = {b'"'[0]: '"', b"\\"[0]: "\\", b"/"[0]: "/", b"b"[0]: "\b", b"f"[0]: "\f", b"n"[0]: "\n", b"r"[0]: "\r", b"t"[0]: "\t"}


def string_at(a: bytes, start: int) -> tuple[Text, int]:
    t, i = Text(start), start + 1
    while True:
        if i >= len(a):
            raise found(a, i, STRING_END)
        b, at = a[i], i
        if b == 0x22:
            return t, i + 1
        if b < 0x20:
            raise NotJson(i, f"C{b:02x}")
        if b == 0x5C:
            i += 1
            if i >= len(a):
                raise found(a, i, STRING_END)
            if a[i] in ESCAPES:
                unit = ord(ESCAPES[a[i]])
                i += 1
            elif a[i] == ord("u"):
                i += 1
                for k in range(i, i + 4):
                    if k >= len(a):
                        raise found(a, k, STRING_END)
                    if a[k] not in b"0123456789abcdefABCDEF":
                        raise found(a, k, HEX_DIGIT)
                unit = int(a[i:i + 4], 16)
                i += 4
            else:
                raise found(a, i, ESCAPE)
            t.units.append(unit)
            t.places.append(at)
            continue
        i += 1
        if b >= 0x80:
            if b not in LEADS:
                raise NotJson(at, "U")
            lo, hi, more = LEADS[b]
            for lo, hi in [(lo, hi)] + [(0x80, 0xBF)] * more:
                if i >= len(a):
                    raise found(a, i, STRING_END)
                if not lo <= a[i] <= hi:
                    raise NotJson(i, "U")
                i += 1
        for unit in struct.iter_unpack("<H", a[at:i].decode().encode("utf-16-le")):
            t.units.append(unit[0])
            t.places.append(at)


def number_at(a: bytes, start: int) -> tuple[Number, int]:
    i = start + (a[start] == ord("-"))

    def digits(i: int) -> int:
        if i >= len(a) or not 0x30 <= a[i] <= 0x39:
            raise found(a, i, DIGIT)
        while i < len(a) and 0x30 <= a[i] <= 0x39:
            i += 1
        return i

    i = i + 1 if a[i:i + 1] == b"0" else digits(i)
    if a[i:i + 1] == b".":
        i = digits(i + 1)
    if a[i:i + 1] in (b"e", b"E"):
        i += 1
        i = digits(i + (a[i:i + 1] in (b"+", b"-")))
    return Number(start, a[start:i].decode()), i


def parse(a: bytes) -> Node:
    """The content of a JSON text, or `NotJson`."""
    root: list[Node] = []
    open_: list[Array | Object] = []
    i, state = 0, VALUE
    name: Text | None = None
    while True:
        while i < len(a) and a[i] in WS:
            i += 1
        c = a[i:i + 1]
        if state in (VALUE, VALUE_OR_BRACKET):
            if c == b"]" and state == VALUE_OR_BRACKET:
                open_.pop()
                i, state = i + 1, END
                continue
            node: Node
            if c == b'"':
                node, i = string_at(a, i)
            elif c and c in b"-0123456789":
                node, i = number_at(a, i)
            elif c and c in b"ntf":
                word = {b"n": b"null", b"t": b"true", b"f": b"false"}[c]
                for k, b in enumerate(word):
                    if i + k >= len(a) or a[i + k] != b:
                        raise found(a, i + k, LITERAL)
                node, i = Literal(i, word.decode()), i + len(word)
            elif c == b"[":
                node, i = Array(i), i + 1
            elif c == b"{":
                node, i = Object(i), i + 1
            else:
                raise found(a, i, state)
            match open_[-1] if open_ else None:
                case None:
                    root.append(node)
                case Array(items=items):
                    items.append(node)
                case Object(members=members):
                    assert name
                    members.append((name, node))
            state = END
            if isinstance(node, Array | Object):
                open_.append(node)
                state = VALUE_OR_BRACKET if isinstance(node, Array) else NAME_OR_BRACE
        elif state in (NAME_OR_BRACE, NAME):
            if c == b"}" and state == NAME_OR_BRACE:
                open_.pop()
                i, state = i + 1, END
            elif c == b'"':
                name, i = string_at(a, i)
                state = COLON
            else:
                raise found(a, i, state)
        elif state == COLON:
            if c != b":":
                raise found(a, i, COLON)
            i, state = i + 1, VALUE
        elif not open_:
            if c:
                raise found(a, i, END)
            return root[0]
        else:
            in_array = isinstance(open_[-1], Array)
            if c == (b"]" if in_array else b"}"):
                open_.pop()
                i += 1
            elif c == b",":
                i, state = i + 1, VALUE if in_array else NAME
            else:
                raise found(a, i, COMMA_OR_BRACKET if in_array else COMMA_OR_BRACE)


# ---------------------------------------------------------------------------------------------
# Limits and options


def walk(root: Node):
    """All nodes and names in the order of the text, each with the number of arrays and objects around it."""
    todo: list[tuple[Node, int]] = [(root, 0)]
    while todo:
        n, depth = todo.pop()
        yield n, depth
        if isinstance(n, Array):
            todo += [(m, depth + 1) for m in reversed(n.items)]
        elif isinstance(n, Object):
            for k, v in reversed(n.members):
                todo += [(v, depth + 1), (k, depth + 1)]


def over_limit(root: Node, o: Options) -> tuple[int, str] | None:
    places = []
    for n, depth in walk(root):
        if isinstance(n, Array | Object) and o.max_depth is not None and depth >= o.max_depth:
            places.append((n.start, f"L1:{o.max_depth}"))
        if isinstance(n, Number) and o.max_digits is not None:
            digits = [k for k, c in enumerate(n.text) if c.isdigit()]
            if len(digits) > o.max_digits:
                places.append((n.start + digits[o.max_digits], f"L2:{o.max_digits}"))
        if isinstance(n, Text) and o.max_string is not None and len(n.units) > o.max_string:
            places.append((n.start, f"L3:{o.max_string}"))
    return min(places, default=None)


def refused(root: Node, o: Options) -> tuple[int, str] | None:
    places = []
    for n, _ in walk(root):
        if isinstance(n, Text) and o.lone == LONE_REJECT:
            places += [(n.places[k], f"S{n.units[k]:04x}") for k in n.lone()[:1]]
        if isinstance(n, Object) and o.repeated == REJECT:
            seen = set()
            for k, _ in n.members:
                key = k.replaced() if o.lone == REPLACE or not k.lone() else tuple(k.units)
                if key in seen:
                    places.append((k.start, f"R{k.replaced().encode().hex()}"))
                    break
                seen.add(key)
    return min(places, default=None)


class Positions:
    """Line and column of a byte: lines end with 0x0A, columns count characters."""

    def __init__(self, a: bytes, offset: int, above: int = 0):
        self.a, self.offset, self.above = a, offset, above

    def __call__(self, i: int) -> str:
        before = self.a[:i]
        line = before[before.rfind(b"\n") + 1:]
        return f"{self.offset + i}:{self.above + before.count(10) + 1}:{sum(b & 0xC0 != 0x80 for b in line) + 1}"


def body(a: bytes, o: Options) -> tuple[bytes, int]:
    return (a[3:], 3) if o.skip_bom and a.startswith(BOM) else (a, 0)


def too_long(a: bytes, o: Options) -> bool:
    return o.max_bytes is not None and len(body(a, o)[0]) > o.max_bytes


def read(a: bytes, o: Options, above: int = 0) -> tuple[Node | str, Positions]:
    """The content, or the error as the server shows it."""
    text, offset = body(a, o)
    at = Positions(text, offset, above)
    if o.max_bytes is not None and len(text) > o.max_bytes:
        return f"EL0:{o.max_bytes}@{at(o.max_bytes)}", at
    try:
        root = parse(text)
    except NotJson as e:
        return f"E{e.kind}@{at(e.offset)}", at
    place = over_limit(root, o) or refused(root, o)
    return (f"E{place[1]}@{at(place[0])}" if place else root), at


# ---------------------------------------------------------------------------------------------
# What is shown


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def integer(n: Number) -> int | None:
    """None: it is none, or beyond 10^400."""
    sign, digits, exp = n.decimal()
    return None if exp < 0 or exp > 400 else int(("-" if sign else "") + digits + "0" * exp)


def show_decimal(n: Number) -> str:
    sign, digits, exp = n.decimal()
    return f"n{'-' if sign else ''}{digits}e{exp}"


def show_number(n: Number, o: Options) -> str:
    sign, digits, exp = n.decimal()
    i = integer(n)
    sizes = [(0, 2**8), (-2**7, 2**7), (0, 2**64), (-2**63, 2**63)]
    out = [show_decimal(n), f"F{0 if digits == '0' else bits(float(n.text))}",
           *(str(i) if i is not None and lo <= i < hi else "r" for lo, hi in sizes)]
    if o.max_zeros is None and exp > 400:
        return ";".join(out)
    # `int?` and `nat?` under `integers := .plain`, the default: only plain digits, `-0` not (`notPlainInteger`, shown `?`); the
    # digits are read as they stand, so `maxZeros` plays no part
    if not re.fullmatch(r"-?\d+", n.text) or n.text == "-0":
        return ";".join(out + ["?", "?"])
    value = str(int(n.text))
    return ";".join(out + [value, "r" if sign else value])


def show_text(t: Text, o: Options) -> str:
    s = t.string(o)
    return "s" + "".join(f"{u:04x}" for u in t.units) + ("!" if s is None else "=" + s.encode().hex())


def show_doc(result: tuple[Node | str, Positions], o: Options, short: bool) -> str:
    root, at = result
    if isinstance(root, str):
        return root
    out: list[str] = []
    todo: list[Node | str] = [root]
    place = (lambda n: f" {at(n.start)}") if short else (lambda n: " ")
    while todo:
        n = todo.pop()
        if isinstance(n, str):
            out.append(n)
            continue
        out.append(place(n))
        match n:
            case Text():
                out.append(show_text(n, o))
            case Number():
                out.append(show_number(n, o))
            case Literal():
                out.append("z" if n.text == "null" else n.text[0])
            case Array():
                out.append("[")
                todo += ["]", *reversed(n.items)]
            case Object():
                out.append("{")
                todo.append("}")
                for k, v in reversed(n.members):
                    get = ""
                    name = k.string(o)
                    if short and name is not None:
                        same = [w for l, w in n.members if l.string(o) == name]
                        if len(same) > 1 and o.repeated == KEEP_ALL:
                            get = ":-"
                        else:
                            get = f":{at(same[0 if o.repeated == KEEP_FIRST else -1].start).split(':')[0]}"
                    todo += [v, place(k) + show_text(k, o) + get]
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# Trees: what `Options` make of a content. A tree is None, True, False, Number, str, list, or dict


Tree = None | bool | Number | str | list | dict


def tree(a: bytes, o: Options) -> Tree | NotJson:
    """`NotJson` with the error as it is shown."""
    root, at = read(a, o)
    if isinstance(root, str):
        return NotJson(0, root)
    place = refused(root, o.for_tree())
    if place:
        return NotJson(0, f"E{place[1]}@{at(place[0])}")
    top: list[Tree] = []
    todo: list[tuple[Node, list | dict, str | None]] = [(root, top, None)]
    while todo:
        n, into, key = todo.pop()
        v: Tree
        match n:
            case Text():
                v = n.replaced()
            case Number():
                v = n
            case Literal():
                v = {"null": None, "true": True, "false": False}[n.text]
            case Array():
                v = []
                todo += [(m, v, None) for m in reversed(n.items)]
            case Object():
                v = {}
                kept: dict[str, Node] = {}
                for k, m in n.members:
                    name = k.replaced()
                    if name not in kept or o.repeated == KEEP_LAST:
                        kept[name] = m  # a name keeps the place of its first occurrence
                for name, m in kept.items():
                    v[name] = None
                todo += [(m, v, name) for name, m in reversed(kept.items())]
        if isinstance(into, dict):
            assert key is not None
            into[key] = v
        else:
            into.append(v)
    return top[0]


def emit(root: Tree, scalar, name, before, colon: str = "", order=lambda d: d.items()) -> str:
    """Write a tree; `before(depth)` is the whitespace before an element, a member or a closing bracket, at this depth."""
    out: list[str] = []
    todo: list = [("node", root, 0)]
    while todo:
        kind, v, depth = todo.pop()
        if kind == "text":
            out.append(v)
        elif isinstance(v, list | dict):
            brackets = "[]" if isinstance(v, list) else "{}"
            if not v:
                out.append(brackets)
                continue
            rest: list = []
            for k, item in enumerate([(None, e) for e in v] if isinstance(v, list) else order(v)):
                key, e = item
                rest.append(("text", (brackets[0] if k == 0 else ",") + before(depth + 1) + ("" if key is None else name(key) + ":" + colon), 0))
                rest.append(("node", e, depth + 1))
            rest.append(("text", before(depth) + brackets[1], 0))
            todo += reversed(rest)
        else:
            out.append(scalar(v))
    return "".join(out)


def show_tree(t: Tree | NotJson, order=lambda d: d.items()) -> str:
    if isinstance(t, NotJson):
        return t.kind
    out: list[str] = []
    todo: list = [t]
    while todo:
        v = todo.pop()
        match v:
            case tuple():
                out.append(v[0])
            case None:
                out.append(" z")
            case bool():
                out.append(" t" if v else " f")
            case Number():
                out.append(" " + show_decimal(v))
            case str():
                out.append(" s" + v.encode().hex())
            case list():
                out.append(" [")
                todo += [("]",), *reversed(v)]
            case dict():
                out.append(" {")
                todo.append(("}",))
                for k, w in reversed(list(order(v))):
                    todo += [w, (" s" + k.encode().hex(),)]
    return "".join(out)


def read_shown(shown: str) -> Tree:
    """The tree that `show_tree` shows so. Scalars stay as they are shown."""
    top: list = []
    open_: list[list | dict] = [top]
    names: list[str | None] = [None]  # of the next member, for each of `open_`
    for word in re.findall(r"[\[\]{}]|[^ \[\]{}]+", shown):
        if word in ("]", "}"):
            open_.pop()
            names.pop()
            continue
        into = open_[-1]
        if isinstance(into, dict) and names[-1] is None:
            names[-1] = bytes.fromhex(word[1:]).decode()
            continue
        v: list | dict | tuple = [] if word == "[" else {} if word == "{" else (" " + word,)
        if isinstance(into, dict):
            into[names[-1]] = v
            names[-1] = None
        else:
            into.append(v)
        if word in ("[", "{"):
            open_.append(v)
            names.append(None)
    return top[0]


def plain_order(d: dict):
    """By the characters of the names; for comparison only."""
    return sorted(d.items())


# ---------------------------------------------------------------------------------------------
# Writing


SHORT = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\t": "\\t", "\r": "\\r", "\b": "\\b", "\f": "\\f"}


def quote(s: str, ascii_only: bool = False) -> str:
    out = []
    for c in s:
        if c in SHORT:
            out.append(SHORT[c])
        elif ord(c) < 0x20 or (ascii_only and ord(c) >= 0x80):
            out += [f"\\u{u:04x}" for (u,) in struct.iter_unpack("<H", c.encode("utf-16-le"))]
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def number_text(sign: bool, digits: str, exp: int, canonical: bool = False, plain_zeros: int | None = 5000) -> str:
    """All digits, unless the number is under 10^-6, or has more than `plain_zeros` zeros at its end (the option `plainZeros`, by
    default 5000), or canonically more than 20 zeros at its end or 21 digits before the point (ECMAScript, Number::toString)."""
    out, n = "-" if sign else "", len(digits) + exp
    if digits == "0":
        return "0"
    if 0 <= exp and (n <= 21 if canonical else plain_zeros is None or exp <= plain_zeros):
        return out + digits + "0" * exp
    if exp < 0 and 0 < n and (n <= 21 or not canonical):
        return out + digits[:n] + "." + digits[n:]
    if exp < 0 and -6 < n <= 0:
        return out + "0." + "0" * -n + digits
    return out + digits[0] + ("." + digits[1:] if len(digits) > 1 else "") + f"e{'-' if n - 1 < 0 else '+'}{abs(n - 1)}"


def write(t: Tree, width: int | None, ascii_only: bool) -> str:
    def scalar(v) -> str:
        if isinstance(v, str):
            return quote(v, ascii_only)
        return number_text(*v.decimal()) if isinstance(v, Number) else {None: "null", True: "true", False: "false"}[v]
    before = (lambda depth: "") if width is None else (lambda depth: "\n" + " " * (width * depth))
    return emit(t, scalar, lambda k: quote(k, ascii_only), before, "" if width is None else " ")


def shortest(x: float) -> tuple[bool, str, int]:
    """The shortest decimal that gives the float `x`, of these the nearest."""
    return Number(0, repr(x)).decimal()


def is_float(n: Number) -> bool:
    x = float(n.text)
    return x not in (float("inf"), float("-inf")) and shortest(x) == n.decimal()


def canonical(t: Tree) -> str | None:
    """RFC 8785, or None if a number is not the shortest form of a float."""
    if not_canonical(t) is not None:
        return None

    def scalar(v) -> str:
        if isinstance(v, str):
            return quote(v)
        return number_text(*v.decimal(), canonical=True) if isinstance(v, Number) else {None: "null", True: "true", False: "false"}[v]
    return emit(t, scalar, quote, lambda depth: "", order=lambda d: sorted(d.items(), key=lambda m: m[0].encode("utf-16-be")))


def not_canonical(t: Tree) -> str | None:
    """The path to the first number that is not the shortest form of a float."""
    # A path is linked from its end, so that depth does not cost quadratic time.
    todo: list = [(t, None)]
    while todo:
        v, path = todo.pop()
        if isinstance(v, Number) and not is_float(v):
            steps = []
            while path:
                steps.append(path[1])
                path = path[0]
            return "P" + "".join(reversed(steps))
        if isinstance(v, list):
            todo += [(e, (path, f"/{k}")) for k, e in reversed(list(enumerate(v)))]
        elif isinstance(v, dict):
            todo += [(e, (path, "." + k.encode().hex())) for k, e in reversed(list(v.items()))]
    return None


# ---------------------------------------------------------------------------------------------
# JSON Lines


def lines(a: bytes, o: Options) -> str:
    out = []
    for k, line in enumerate(a.split(b"\n"), 1):
        here = o if k == 1 else replace(o, skip_bom=False)
        if not too_long(line, here) and not body(line, here)[0].strip(WS):
            continue
        out.append(f"/{k}{show_doc(read(line, here, above=k - 1), here, short=True)}")
    return "".join(out)
