"""The properties of JsonLib's parser and printers.

Values are compared by their canonical forms (`Parsed.value`, `Checked.value`), which are equal
exactly when the values are equivalent in the sense of `Grammar.Value.Equiv`; Python never
interprets JSON. The verdicts and values of the specification come from `Grammar.check` in
liberal mode, within the limits `implLimits` that the parser is verified against.
"""

from dataclasses import replace

from .generate import Doc, Style, any_input, docs, json_texts, render, styles
from .property import expect, parsed, prop
from .server import lean
from .tuning import Chance, Layout, Tuning

TUNING = Tuning()
LAYOUTS = replace(TUNING, layout=Layout(whitespace=Chance(0.5), reorder=Chance(0.5)))


@prop(any_input(TUNING))
def parser_accepts_exactly_what_the_grammar_accepts(s: bytes) -> None:
    """The parser accepts a text exactly when `Grammar.check` does."""
    expect(lean.parse(s).accepted == lean.check(s).accepted, "parse and Grammar.check disagree", s)


@prop(any_input(TUNING))
def parser_never_crashes_or_hangs(s: bytes) -> None:
    """The parser answers every input, without a panic, a stack overflow or a timeout."""
    lean.parse(s)


@prop(json_texts(TUNING))
def compact_printer_writes_valid_json(s: bytes) -> None:
    """`compress` of a parsed value is a JSON text."""
    expect(lean.check(parsed(s).compact).accepted, "compress wrote a text that is not JSON", s)


@prop(json_texts(TUNING))
def compact_printing_then_parsing_keeps_the_value(s: bytes) -> None:
    """Parsing what `compress` wrote gives back an equivalent value."""
    v = parsed(s)
    expect(lean.parse(v.compact).value == v.value, "compress then parse changed the value", s)


@prop(json_texts(TUNING))
def reprinting_a_printed_text_changes_nothing(s: bytes) -> None:
    """`compress` of the parse of a `compress`ed text is that same text, byte for byte."""
    once = parsed(s).compact
    expect(lean.parse(once).compact == once, "compress of the reparsed text differs", s)


@prop(json_texts(TUNING))
def parser_returns_the_value_the_grammar_denotes(s: bytes) -> None:
    """The parser's value is equivalent to the value `Grammar.check` assigns the text."""
    expect(parsed(s).value == lean.check(s).value, "parse and Grammar.check denote different values", s)


@prop(docs(LAYOUTS), styles(LAYOUTS), styles(LAYOUTS))
def whitespace_and_member_order_do_not_change_the_value(doc: Doc, a: Style, b: Style) -> None:
    """Two layouts of one tree (whitespace, order of distinct members) parse to equivalent values."""
    s, t = render(doc, a), render(doc, b)
    expect(lean.parse(s).value == lean.parse(t).value, "two layouts of one tree denote different values", s)


@prop(json_texts(TUNING))
def pretty_printer_writes_json_with_the_same_value(s: bytes) -> None:
    """`pretty` of a parsed value is a JSON text, and parses to an equivalent value."""
    v = parsed(s)
    printed = lean.pretty(s)
    expect(lean.check(printed).accepted, "pretty wrote a text that is not JSON", s)
    expect(lean.parse(printed).value == v.value, "pretty then parse changed the value", s)


PROPERTIES = [
    parser_accepts_exactly_what_the_grammar_accepts,
    parser_never_crashes_or_hangs,
    compact_printer_writes_valid_json,
    compact_printing_then_parsing_keeps_the_value,
    reprinting_a_printed_text_changes_nothing,
    parser_returns_the_value_the_grammar_denotes,
    whitespace_and_member_order_do_not_change_the_value,
    pretty_printer_writes_json_with_the_same_value,
]
