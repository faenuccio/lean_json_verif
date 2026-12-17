"""Fixed texts for a JSON parser, following Seriot's "Parsing JSON is a Minefield".

A case is some bytes, and what RFC 8259 requires a parser to do with them. The cases come from two sources:

  SEEDS        hand-written, a few per category of the paper
  corpus()     the JSONTestSuite files, verdict taken from the `y_`/`n_`/`i_` prefix

Random texts are drawn by the Hypothesis strategies of `jsonfuzz.generate`.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

Expect = Literal["accept", "reject", "implementation-defined"]


@dataclass(frozen=True)
class Case:
    data: bytes
    # What RFC 8259 requires a parser to do with `data`.
    expect: Expect
    # The rule of RFC 8259 that decides `expect`, e.g. "§6: no leading zeros". It is shown next to
    # a wrong verdict, so the reader sees which rule was broken without looking it up.
    spec_rule: str = ""
    # Where the case came from, e.g. "seed:number.zero", "corpus:n_number_0_capital_E.json".
    source: str = ""


BOM = b"\xef\xbb\xbf"


# ---------------------------------------------------------------------------------------------
# Hand-written seeds.

def seed(expect: Expect, tag: str, data: bytes, spec_rule: str = "") -> Case:
    return Case(data, expect, spec_rule, f"seed:{tag}")


def accept(tag: str, data: bytes, spec_rule: str = "") -> Case:
    return seed("accept", tag, data, spec_rule)


def reject(tag: str, data: bytes, spec_rule: str = "") -> Case:
    return seed("reject", tag, data, spec_rule)


def implementation_defined(tag: str, data: bytes, spec_rule: str = "") -> Case:
    return seed("implementation-defined", tag, data, spec_rule)


GRAMMAR_NUMBER = "§6: number = [ minus ] int [ frac ] [ exp ]"
GRAMMAR_INT = "§6: int = zero / ( digit1-9 *DIGIT )"
NUMBER_LIMITS = "§9: an implementation may set limits on the range and precision of numbers"
ESCAPES = "§7: escape = \\ followed by one of \" \\ / b f n r t uXXXX"
CONTROL = "§7: U+0000 to U+001F must be escaped"
UTF8 = "§8.1: JSON text exchanged between systems must be encoded in UTF-8"
WS = "§2: ws = space, horizontal tab, line feed, carriage return"
TEXT = "§2: JSON-text = ws value ws"

SEEDS = [
    # numbers
    accept("number.zero", b"0", GRAMMAR_INT),
    accept("number.negative_zero", b"-0", GRAMMAR_NUMBER),
    reject("number.int.leading_zero", b"01", GRAMMAR_INT),
    reject("number.int.leading_zero", b"-01", GRAMMAR_INT),
    reject("number.plus_sign", b"+1", "§6: only a minus sign is allowed"),
    reject("number.fraction.no_digits", b"1.", "§6: frac = decimal-point 1*DIGIT"),
    reject("number.fraction.no_leading_digit", b".1", GRAMMAR_INT),
    reject("number.exponent.no_digits", b"1e", "§6: exp = e [ minus / plus ] 1*DIGIT"),
    reject("number.exponent.no_digits", b"1e+", "§6: exp = e [ minus / plus ] 1*DIGIT"),
    accept("number.exponent.capital", b"1E5", "§6: e = %x65 / %x45"),
    accept("number.exponent.plus", b"1e+5", "§6: exp = e [ minus / plus ] 1*DIGIT"),
    accept("number.exponent.leading_zeros", b"1e007", "§6: exp = e [ minus / plus ] 1*DIGIT"),
    implementation_defined("number.exponent.huge", b"1e10000000000", NUMBER_LIMITS),
    implementation_defined("number.exponent.huge", b"1e-10000000000", NUMBER_LIMITS),
    implementation_defined("number.int.big", b"1" + b"0" * 1000, NUMBER_LIMITS),
    implementation_defined("number.fraction.long", b"0." + b"0" * 1000, NUMBER_LIMITS),
    reject("number.nan", b"NaN", "§6: NaN and Infinity are not permitted"),
    reject("number.infinity", b"-Infinity", "§6: NaN and Infinity are not permitted"),
    reject("number.hex", b"0x1", GRAMMAR_NUMBER),
    # strings
    accept("string.empty", b'""', "§7: string = quotation-mark *char quotation-mark"),
    accept("string.escape.simple", rb'"\"\\\/\b\f\n\r\t"', ESCAPES),
    accept("string.escape.unicode", rb'"\u00e9\u00E9"', ESCAPES),
    accept("string.escape.surrogate.pair", rb'"\ud83d\ude00"', "§7: a pair of escapes encodes an astral character"),
    implementation_defined("string.escape.surrogate.lone_high", rb'"\ud800"', "§8.2: unpaired surrogates: behaviour is unpredictable"),
    implementation_defined("string.escape.surrogate.lone_low", rb'"\udc00"', "§8.2: unpaired surrogates: behaviour is unpredictable"),
    implementation_defined("string.escape.surrogate.reversed", rb'"\udc00\ud800"', "§8.2: unpaired surrogates: behaviour is unpredictable"),
    reject("string.escape.invalid", rb'"\x41"', ESCAPES),
    reject("string.escape.invalid", rb'"\u12"', ESCAPES),
    reject("string.escape.invalid", rb'"\U0041"', ESCAPES),
    reject("string.control.raw", b'"\t"', CONTROL),
    reject("string.control.raw", b'"\x00"', CONTROL),
    accept("string.control.delete", b'"\x7f"', "§7: unescaped = %x20-21 / %x23-5B / %x5D-10FFFF"),
    accept("string.unicode.raw", '"é中"'.encode(), "§7: unescaped = %x20-21 / %x23-5B / %x5D-10FFFF"),
    accept("string.unicode.astral", '"😀"'.encode(), "§7: unescaped = %x20-21 / %x23-5B / %x5D-10FFFF"),
    accept("string.unicode.noncharacter", '"￿"'.encode(), "§7: unescaped = %x20-21 / %x23-5B / %x5D-10FFFF"),
    reject("string.single_quotes", b"'a'", "§7: strings begin and end with quotation marks"),
    reject("string.unterminated", b'"abc', "§7: strings begin and end with quotation marks"),
    # encoding
    reject("encoding.utf8.invalid", b'"\xff"', UTF8),
    reject("encoding.utf8.overlong", b'"\xc0\xaf"', UTF8),
    reject("encoding.utf8.truncated", b'"\xc3"', UTF8),
    reject("encoding.utf8.surrogate", b'"\xed\xa0\x80"', UTF8),
    reject("encoding.utf16", "[1]".encode("utf-16-le"), UTF8),
    implementation_defined("encoding.bom", BOM + b"{}", "§8.1: parsers may ignore a byte order mark"),
    # structure
    accept("structure.scalar", b"1", "§2: a JSON text is any serialized value"),
    reject("structure.empty", b"", TEXT),
    reject("structure.empty", b" ", TEXT),
    reject("structure.trailing_comma", b"[1,]", "§5: values are separated by value-separator"),
    reject("structure.trailing_comma", b'{"a":1,}', "§4: members are separated by value-separator"),
    reject("structure.missing_value", b"[,1]", "§5: values are separated by value-separator"),
    reject("structure.missing_comma", b"[1 2]", "§5: values are separated by value-separator"),
    reject("structure.object.unquoted_key", b"{a:1}", "§4: member = string name-separator value"),
    reject("structure.object.non_string_key", b"{1:1}", "§4: member = string name-separator value"),
    reject("structure.object.missing_colon", b'{"a" 1}', "§4: member = string name-separator value"),
    accept("structure.object.duplicate_key", b'{"a":1,"a":2}', "§4: names SHOULD be unique, but the text is still JSON"),
    reject("structure.extra_value", b"1 2", TEXT),
    reject("structure.trailing_garbage", b"[1]x", TEXT),
    reject("structure.comment", b"[1]//c", TEXT),
    reject("structure.comment", b"/*c*/[1]", TEXT),
    reject("literal.invalid", b"True", "§3: literal names must be lowercase"),
    reject("literal.invalid", b"tru", "§3: false / null / true"),
    implementation_defined("structure.depth.deep", b"[" * 10_000 + b"]" * 10_000, "§9: an implementation may set limits on nesting depth"),
    implementation_defined("structure.depth.deep", b"[" * 100_000 + b"]" * 100_000, "§9: an implementation may set limits on nesting depth"),
    # whitespace
    accept("whitespace.allowed", b" \t\n\r[ \t\n\r1 \t\n\r] \t\n\r", WS),
    reject("whitespace.foreign", b"[\x0c1]", WS),
    reject("whitespace.foreign", b"[\x0b1]", WS),
    reject("whitespace.foreign", b"[\xc2\xa01]", WS),
]


# ---------------------------------------------------------------------------------------------
# The JSONTestSuite corpus.

CORPUS = Path(__file__).resolve().parents[2] / "json_spec" / "JsonSpec" / "Tests" / "corpus"
PREFIX: dict[str, Expect] = {"y": "accept", "n": "reject", "i": "implementation-defined"}


def corpus(directory: Path = CORPUS) -> Iterator[Case]:
    # A missing directory would otherwise yield no cases, and the corpus would drop out unnoticed.
    if not directory.is_dir():
        raise FileNotFoundError(f"the JSONTestSuite corpus is not at {directory}")
    for path in sorted(directory.glob("*.json")):
        yield Case(path.read_bytes(), PREFIX[path.stem.split("_")[0]], "JSONTestSuite", f"corpus:{path.name}")


FIXED = [*SEEDS, *corpus()]
