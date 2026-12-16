"""Hypothesis strategies for JSON and near-JSON, controlled by a `Tuning`.

    docs(t)        trees: what a text says, and how each of its literals is spelt
    styles(t)      how a tree is laid out: whitespace between tokens, the order of members
    json_texts(t)  render(doc, style): valid JSON
    near_json(t)   a valid text after one `Mutation`
    any_input(t)   json_texts | near_json | arbitrary bytes

A tree separates what a text says from how it is laid out, so that two layouts of one tree must
denote the same value (property P7). Probabilities in a `Tuning` are approximate: Hypothesis
favours boundary values and the values things shrink towards.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from itertools import accumulate, cycle
from random import Random

from hypothesis import assume, note
from hypothesis import strategies as st
from hypothesis.strategies import DrawFn, SearchStrategy

from .cases import BOM
from .tuning import (LEAVES, Chance, Kind, Mutation, Numbers, Piece, Span, Strings, Tuning,
                     Weighted)

# ---------------------------------------------------------------------------------------------
# Trees


@dataclass(frozen=True)
class Null:
    pass


@dataclass(frozen=True)
class Bool:
    value: bool


@dataclass(frozen=True)
class Number:
    text: str


@dataclass(frozen=True)
class String:
    body: str   # what is written between the quotes, escapes included
    value: str  # the characters it stands for (lone surrogates included)


@dataclass(frozen=True)
class Array:
    items: tuple[Doc, ...]


@dataclass(frozen=True)
class Object:
    members: tuple[tuple[String, Doc], ...]


@dataclass(frozen=True)
class Deep:
    depth: int  # `inner` wrapped in this many arrays, rendered without recursion
    inner: Doc


Doc = Null | Bool | Number | String | Array | Object | Deep


@dataclass(frozen=True)
class Style:
    gaps: tuple[str, ...] = ()  # the whitespace between tokens, used in turn; () is compact
    reorder: bool = False       # write the members of each object in a shuffled order
    seed: int = 0               # of the shuffle


COMPACT = Style()


def render(doc: Doc, style: Style = COMPACT) -> bytes:
    gaps = cycle(style.gaps or ("",))
    shuffle = Random(style.seed).shuffle

    def sep(token: str) -> str:
        return next(gaps) + token + next(gaps)

    def go(d: Doc) -> str:
        match d:
            case Null():
                return "null"
            case Bool(value):
                return "true" if value else "false"
            case Number(text):
                return text
            case String(body, _):
                return f'"{body}"'
            case Array(items):
                return "[" + next(gaps) + sep(",").join(go(i) for i in items) + next(gaps) + "]"
            case Object(members):
                members = list(members)
                if style.reorder and names_are_unique(members):
                    shuffle(members)
                written = (go(k) + sep(":") + go(v) for k, v in members)
                return "{" + next(gaps) + sep(",").join(written) + next(gaps) + "}"
            case Deep(depth, inner):
                return "[" * depth + go(inner) + "]" * depth
        raise TypeError(d)

    return (next(gaps) + go(doc) + next(gaps)).encode("utf-8", errors="surrogatepass")


def names_are_unique(members: list[tuple[String, Doc]]) -> bool:
    """Reordering keeps the value only if no name repeats; the parser reads each lone
    surrogate as U+FFFD before it compares names, so names containing one are not trusted to be
    distinct."""
    names = [k.value for k, _ in members]
    return len(set(names)) == len(names) and not any(is_surrogate(c) for n in names for c in n)


def is_surrogate(c: str) -> bool:
    return 0xD800 <= ord(c) < 0xE000


# ---------------------------------------------------------------------------------------------
# Strategies for the knobs


def chance(c: Chance) -> SearchStrategy[bool]:
    """True with probability about `c.p`; shrinks to False (unless the chance is certain)."""
    return st.integers(0, 999).map(lambda n: n >= 1000 - round(c.p * 1000))


def span(s: Span) -> SearchStrategy[int]:
    return st.integers(s.lo, s.hi)


def choose[K](w: Weighted[K], among: Iterable[K] | None = None) -> SearchStrategy[K]:
    """A case drawn in proportion to its weight; shrinks to the first case declared."""
    weights = w.among(w.weights if among is None else among)
    if not weights:
        raise ValueError(f"no case of {w} with a positive weight is allowed here")
    keys, bounds = list(weights), list(accumulate(weights.values()))
    return st.integers(0, bounds[-1] - 1).map(lambda n: keys[bisect_right(bounds, n)])


def digits(lo: int, hi: int) -> SearchStrategy[str]:
    return st.text(alphabet="0123456789", min_size=lo, max_size=hi)


# ---------------------------------------------------------------------------------------------
# Numbers and strings

EDGE_NUMBERS = [
    "-0", "-0.0", "0e-48", "-0.0e+0", "0.000000000000", "0.1", "100e-2", "1E+2",
    "1e308", "1.7976931348623157e308", "2.2250738585072014e-308", "5e-324", "1e400", "1e-400",
    "9007199254740993", "-9223372036854775809", "18446744073709551616",
    "123456789012345678901234567890e-30",
]


@st.composite
def numbers(draw: DrawFn, t: Numbers = Numbers()) -> Number:
    if draw(chance(t.edge_case)):
        return Number(draw(st.sampled_from(EDGE_NUMBERS)))
    text = "-" if draw(chance(t.minus)) else ""
    if draw(chance(t.zero_whole)):
        text += "0"
    else:
        text += draw(st.sampled_from("123456789")) + draw(digits(t.whole_digits.lo - 1, t.whole_digits.hi - 1))
    if draw(chance(t.fraction)):
        text += "." + draw(digits(t.fraction_digits.lo, t.fraction_digits.hi))
    if draw(chance(t.scientific)):
        text += (draw(choose(t.marker)).value + draw(choose(t.exp_sign)).value
                 + "0" * draw(span(t.exp_leading_zeros))
                 + draw(digits(t.exp_digits.lo, t.exp_digits.hi)))
    return Number(text)


def escape(code: int, upper: bool = False) -> str:
    return ("\\u%04X" if upper else "\\u%04x") % code


def pair(code: int) -> str:
    high, low = divmod(code - 0x10000, 0x400)
    return escape(0xD800 + high) + escape(0xDC00 + low)


SIMPLE_ESCAPES = [('\\"', '"'), ("\\\\", "\\"), ("\\/", "/"), ("\\b", "\b"), ("\\f", "\f"),
                  ("\\n", "\n"), ("\\r", "\r"), ("\\t", "\t")]
BMP_SCALARS = st.integers(0, 0xFFFF).filter(lambda n: not 0xD800 <= n < 0xE000)

# Each piece as (written, the characters it stands for).
PIECES: dict[Piece, SearchStrategy[tuple[str, str]]] = {
    Piece.ASCII: st.characters(min_codepoint=0x20, max_codepoint=0x7E, exclude_characters='"\\').map(lambda c: (c, c)),
    Piece.RAW_BMP: st.characters(min_codepoint=0x80, max_codepoint=0xFFFF, exclude_categories=["Cs"]).map(lambda c: (c, c)),
    Piece.RAW_ASTRAL: st.characters(min_codepoint=0x10000, max_codepoint=0x10FFFF).map(lambda c: (c, c)),
    Piece.NONCHARACTER: st.sampled_from([0xFFFE, 0xFFFF, 0xFDD0, 0x10FFFF]).map(lambda n: (chr(n), chr(n))),
    Piece.SIMPLE_ESCAPE: st.sampled_from(SIMPLE_ESCAPES),
    Piece.UNICODE_ESCAPE: BMP_SCALARS.map(lambda n: (escape(n), chr(n))),
    Piece.UPPER_HEX_ESCAPE: BMP_SCALARS.map(lambda n: (escape(n, upper=True), chr(n))),
    Piece.CONTROL_ESCAPE: st.integers(0, 0x1F).map(lambda n: (escape(n), chr(n))),
    Piece.SURROGATE_PAIR: st.integers(0x10000, 0x10FFFF).map(lambda n: (pair(n), chr(n))),
    Piece.LONE_SURROGATE: st.integers(0xD800, 0xDFFF).map(lambda n: (escape(n), chr(n))),
}


def strings(t: Strings = Strings()) -> SearchStrategy[String]:
    pieces = st.lists(choose(t.piece).flatmap(PIECES.__getitem__), min_size=t.pieces.lo, max_size=t.pieces.hi)
    return pieces.map(lambda ps: String("".join(w for w, _ in ps), "".join(v for _, v in ps)))


# ---------------------------------------------------------------------------------------------
# Trees and texts


def docs(t: Tuning = Tuning()) -> SearchStrategy[Doc]:
    s = t.structure

    def at(depth: int) -> SearchStrategy[Doc]:
        kinds = Kind if depth < s.depth else LEAVES
        return choose(s.kind, kinds).flatmap(lambda kind: of_kind(kind, depth))

    def of_kind(kind: Kind, depth: int) -> SearchStrategy[Doc]:
        match kind:
            case Kind.NULL:
                return st.just(Null())
            case Kind.BOOL:
                return st.builds(Bool, st.booleans())
            case Kind.NUMBER:
                return numbers(t.numbers)
            case Kind.STRING:
                return strings(t.strings)
            case Kind.ARRAY:
                return st.lists(at(depth + 1), min_size=s.width.lo, max_size=s.width.hi).map(lambda xs: Array(tuple(xs)))
            case Kind.OBJECT:
                return objects(depth)

    @st.composite
    def objects(draw: DrawFn, depth: int) -> Object:
        members: list[tuple[String, Doc]] = []
        for _ in range(draw(span(s.width))):
            reuse = members and draw(chance(s.duplicate_key))
            name = draw(st.sampled_from([k for k, _ in members])) if reuse else draw(strings(t.strings))
            members.append((name, draw(at(depth + 1))))
        return Object(tuple(members))

    @st.composite
    def top(draw: DrawFn) -> Doc:
        doc = draw(at(0))
        return Deep(draw(st.sampled_from([1_000, 10_000, 100_000])), doc) if draw(chance(s.deep_wrap)) else doc

    return top()


@st.composite
def styles(draw: DrawFn, t: Tuning = Tuning()) -> Style:
    layout = t.layout
    gap = st.text(alphabet=" \t\n\r", min_size=layout.gap.lo, max_size=layout.gap.hi)
    gaps = tuple(draw(st.lists(gap, min_size=1, max_size=8))) if draw(chance(layout.whitespace)) else ()
    return Style(gaps, draw(chance(layout.reorder)), draw(st.integers(0, 2**16)))


def json_texts(t: Tuning = Tuning()) -> SearchStrategy[bytes]:
    return st.builds(render, docs(t), styles(t))


# ---------------------------------------------------------------------------------------------
# Mutations


def string_spans(data: bytes) -> list[tuple[int, int]]:
    """The positions of the opening and closing quote of each string literal."""
    spans, start, escaped = [], None, False
    for k, b in enumerate(data):
        if start is None:
            if b == ord('"'):
                start = k
        elif escaped:
            escaped = False
        elif b == ord("\\"):
            escaped = True
        elif b == ord('"'):
            spans.append((start, k))
            start = None
    return spans


def outside_strings(data: bytes) -> list[int]:
    """The positions of `data` that are not inside a string literal (quotes count as outside)."""
    inside = {k for start, end in string_spans(data) for k in range(start + 1, end)}
    return [k for k in range(len(data)) if k not in inside]


def token_boundaries(data: bytes) -> list[int]:
    """Positions between tokens."""
    structural = [k for k in outside_strings(data) if data[k] in b"[]{},:"]
    quotes = [k for start, end in string_spans(data) for k in (start, end + 1)]
    return sorted({0, len(data), *structural, *(k + 1 for k in structural), *quotes})


def string_starts(data: bytes) -> list[int]:
    """Positions just after the opening quote of each string."""
    return [start + 1 for start, _ in string_spans(data)]


def before_nonempty_close(data: bytes) -> list[int]:
    return [k for k in outside_strings(data) if data[k] in b"]}" and k > 0 and data[k - 1] not in b"[{"]


def number_starts(data: bytes) -> list[int]:
    """Positions of the first digit of each number (after any minus sign)."""
    return [k for k in outside_strings(data) if data[k:k + 1].isdigit()
            and (k == 0 or not (data[k - 1:k].isdigit() or data[k - 1] in b".eE+"))
            and data[max(k - 2, 0):k] not in (b"e-", b"E-")]


def literal_starts(data: bytes) -> list[int]:
    return [k for k in outside_strings(data) if data[k] in b"tfn"]


def insert(data: bytes, at: int, piece: bytes) -> bytes:
    return data[:at] + piece + data[at:]


Mutate = Callable[[bytes, DrawFn], bytes | None]  # None when the mutation does not apply


def insert_one_of(positions: Callable[[bytes], list[int]], pieces: list[bytes]) -> Mutate:
    def mutate(data: bytes, draw: DrawFn) -> bytes | None:
        places = positions(data)
        return insert(data, draw(st.sampled_from(places)), draw(st.sampled_from(pieces))) if places else None
    return mutate


def truncate(data: bytes, draw: DrawFn) -> bytes | None:
    return data[:draw(st.integers(1, len(data) - 1))] if len(data) > 1 else None


def capitalise_literal(data: bytes, draw: DrawFn) -> bytes | None:
    places = literal_starts(data)
    if not places:
        return None
    k = draw(st.sampled_from(places))
    return data[:k] + data[k:k + 1].upper() + data[k + 1:]


def delete_byte(data: bytes, draw: DrawFn) -> bytes | None:
    if not data:
        return None
    k = draw(st.integers(0, len(data) - 1))
    return data[:k] + data[k + 1:]


def insert_byte(data: bytes, draw: DrawFn) -> bytes:
    return insert(data, draw(st.integers(0, len(data))), bytes([draw(st.integers(0, 255))]))


MUTATE: dict[Mutation, Mutate] = {
    Mutation.TRAILING_COMMA: insert_one_of(before_nonempty_close, [b","]),
    Mutation.TRUNCATE: truncate,
    Mutation.EXTRA_VALUE: lambda data, draw: data + b" " + data,
    Mutation.COMMENT: insert_one_of(token_boundaries, [b"/*c*/", b"//c\n"]),
    Mutation.FOREIGN_WHITESPACE: insert_one_of(
        token_boundaries, [b"\x00", b"\x0b", b"\x0c", b"\xc2\xa0", b"\xe2\x80\xa8", b"\xe3\x80\x80"]),
    Mutation.INVALID_UTF8: insert_one_of(string_starts, [b"\xff", b"\xc3", b"\xc0\xaf", b"\xed\xa0\x80"]),
    Mutation.RAW_CONTROL: insert_one_of(string_starts, [bytes([c]) for c in range(0x20)]),
    Mutation.INVALID_ESCAPE: insert_one_of(string_starts, [b"\\x", b"\\'", b"\\U0041", b"\\u12G"]),
    Mutation.LEADING_ZERO: insert_one_of(number_starts, [b"0"]),
    Mutation.PLUS_SIGN: insert_one_of(number_starts, [b"+"]),
    Mutation.CAPITALISE_LITERAL: capitalise_literal,
    Mutation.BOM: lambda data, draw: BOM + data,
    Mutation.DELETE_BYTE: delete_byte,
    Mutation.INSERT_BYTE: insert_byte,
}


@st.composite
def near_json(draw: DrawFn, t: Tuning = Tuning()) -> bytes:
    text = draw(json_texts(t))
    mutation = draw(st.sampled_from([m for m in Mutation if m in t.mutations]))
    mutated = MUTATE[mutation](text, draw)
    assume(mutated is not None)
    note(f"mutation: {mutation.name} ({mutation.value})")
    return mutated


def any_input(t: Tuning = Tuning()) -> SearchStrategy[bytes]:
    return st.one_of(json_texts(t), near_json(t), st.binary(max_size=64))
