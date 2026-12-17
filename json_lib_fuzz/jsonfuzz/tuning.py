"""The knobs of the generators.

Every invariant is checked when a value is built, so a tuning that would make the "valid JSON"
generator produce invalid JSON cannot be written.

    Tuning()                                                             # the baseline
    replace(Tuning(), numbers=replace(Numbers(), scientific=Chance(1)))  # every number has an exponent
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from enum import Enum
from typing import Generic, TypeVar

K = TypeVar("K", bound=Enum)


@dataclass(frozen=True)
class Chance:
    """A probability, 0 ≤ p ≤ 1."""
    p: float

    def __post_init__(self) -> None:
        if not 0 <= self.p <= 1:
            raise ValueError(f"Chance({self.p}) is not a probability")


@dataclass(frozen=True)
class Span:
    """An inclusive range of naturals, lo ≤ hi."""
    lo: int
    hi: int

    def __post_init__(self) -> None:
        if not 0 <= self.lo <= self.hi:
            raise ValueError(f"Span({self.lo}, {self.hi}) is not a range of naturals")


class Weighted(Generic[K]):
    """A total map from the cases of an enum to natural weights. Cases are drawn in proportion to
    their weight; the shrinker prefers the cases declared first in the enum."""

    def __init__(self, weights: Mapping[K, int]):
        kinds = {type(k) for k in weights}
        if len(kinds) != 1:
            raise ValueError("Weighted needs the cases of exactly one enum")
        (enum,) = kinds
        missing = set(enum) - set(weights)
        if missing:
            raise ValueError(f"Weighted is missing weights for {sorted(m.name for m in missing)}")
        if any(w < 0 for w in weights.values()) or not any(weights.values()):
            raise ValueError("weights must be natural and not all zero")
        self.weights = {k: weights[k] for k in enum}  # in declaration order

    @classmethod
    def uniform(cls, enum: type[K]) -> Weighted[K]:
        return cls({k: 1 for k in enum})

    def among(self, allowed: Iterable[K]) -> dict[K, int]:
        allowed = set(allowed)
        return {k: w for k, w in self.weights.items() if k in allowed and w > 0}

    def __repr__(self) -> str:
        return "Weighted({" + ", ".join(f"{k.name}: {w}" for k, w in self.weights.items()) + "})"


class Marker(Enum):
    LOWER = "e"
    UPPER = "E"


class ExpSign(Enum):
    NONE = ""
    PLUS = "+"
    MINUS = "-"


class Piece(Enum):
    """The ways a character of a string can be written."""
    ASCII = "printable ASCII, written as itself"
    RAW_BMP = "a non-ASCII character of the BMP, written as itself"
    RAW_ASTRAL = "a character beyond U+FFFF, written as itself"
    NONCHARACTER = "a noncharacter such as U+FFFF, written as itself"
    SIMPLE_ESCAPE = r"one of \" \\ \/ \b \f \n \r \t"
    UNICODE_ESCAPE = r"\uXXXX with lowercase hex"
    UPPER_HEX_ESCAPE = r"\uXXXX with uppercase hex"
    CONTROL_ESCAPE = r"\u0000 to \u001f"
    SURROGATE_PAIR = r"a character beyond U+FFFF as a pair of \u escapes"
    LONE_SURROGATE = r"an unpaired \uD800-\uDFFF escape (valid)"


class Kind(Enum):
    NULL = "null"
    BOOL = "bool"
    NUMBER = "number"
    STRING = "string"
    ARRAY = "array"
    OBJECT = "object"


LEAVES = (Kind.NULL, Kind.BOOL, Kind.NUMBER, Kind.STRING)


@dataclass(frozen=True)
class Numbers:
    minus: Chance = Chance(0.3)
    zero_whole: Chance = Chance(0.2)            # the integer part is exactly "0"
    whole_digits: Span = Span(1, 20)
    fraction: Chance = Chance(0.4)
    fraction_digits: Span = Span(1, 20)
    scientific: Chance = Chance(0.4)            # has an exponent part
    marker: Weighted[Marker] = field(default_factory=lambda: Weighted.uniform(Marker))
    exp_sign: Weighted[ExpSign] = field(default_factory=lambda: Weighted.uniform(ExpSign))
    exp_digits: Span = Span(1, 3)
    exp_leading_zeros: Span = Span(0, 0)        # 1e007
    edge_case: Chance = Chance(0.05)            # a number from `EDGE_NUMBERS` instead

    def __post_init__(self) -> None:
        for name in ("whole_digits", "fraction_digits", "exp_digits"):
            if getattr(self, name).lo < 1:
                raise ValueError(f"Numbers.{name} must allow at least one digit (RFC 8259 §6)")


@dataclass(frozen=True)
class Strings:
    pieces: Span = Span(0, 6)
    piece: Weighted[Piece] = field(default_factory=lambda: Weighted(
        {p: 0 if p is Piece.LONE_SURROGATE else 1 for p in Piece}))


@dataclass(frozen=True)
class Structure:
    depth: int = 5                              # the recursion depth: below it, only leaves
    width: Span = Span(0, 4)                    # elements of an array, members of an object
    kind: Weighted[Kind] = field(default_factory=lambda: Weighted.uniform(Kind))
    duplicate_key: Chance = Chance(0.05)        # a member reuses the name of an earlier one
    deep_wrap: Chance = Chance(0.0)             # wrapped in 1,000 to 100,000 arrays: a stack test

    def __post_init__(self) -> None:
        if self.depth < 0:
            raise ValueError("Structure.depth must be a natural")


@dataclass(frozen=True)
class Layout:
    """How a tree is written as text; never changes the value it denotes."""
    whitespace: Chance = Chance(0.2)            # the text has whitespace between its tokens
    gap: Span = Span(0, 3)                      # characters of whitespace between two tokens
    reorder: Chance = Chance(0.0)               # members written in another order (unique names only)


class Mutation(Enum):
    """An edit that turns JSON into near-JSON, to reach the parser's error paths. The model and
    `JsonSpec.evaluateBytes` decide whether the result is valid JSON, so a mutation only denotes the edit, but
    may leave the text valid."""
    TRAILING_COMMA = "a comma before a closing bracket"
    TRUNCATE = "a proper prefix of the text"
    EXTRA_VALUE = "a second JSON value after the first, e.g. [1] [1]"
    COMMENT = "a /* */ or // comment between tokens"
    FOREIGN_WHITESPACE = "form feed, vertical tab, NUL, NBSP, U+2028 or U+3000 between tokens"
    INVALID_UTF8 = "an invalid UTF-8 sequence inside a string"
    RAW_CONTROL = "an unescaped control character inside a string"
    INVALID_ESCAPE = r"an escape such as \x, \', \U0041 or \u12G"
    LEADING_ZERO = "a zero before the digits of a number"
    PLUS_SIGN = "a plus sign before a number"
    CAPITALISE_LITERAL = "True, False or Null"
    BOM = "a UTF-8 byte order mark in front"
    DELETE_BYTE = "one byte removed"
    INSERT_BYTE = "one arbitrary byte inserted"


@dataclass(frozen=True)
class Tuning:
    numbers: Numbers = Numbers()
    strings: Strings = Strings()
    structure: Structure = Structure()
    layout: Layout = Layout()
    mutations: frozenset[Mutation] = frozenset(Mutation)
