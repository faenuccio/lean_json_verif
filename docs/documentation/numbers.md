# Why JSON parsers evaluate numerals rather than keep them as expressions

*Question (17 September 2026).* The Lean JSON parser parses numbers as numerical values rather
than as expressions that might represent a number; in particular it does not distinguish `10`
from `1E1`. Why is this so, and what do parsers in other languages do?

## Two models, and what the standards say

Call the design you expected the *expression model*: the parser returns the numeral itself, that
is the digit string or a small syntax tree, and evaluation is a separate later act, so that `10`
and `1E1` are distinct results. Call the design Lean follows the *value model*: the parser
returns an element of a number type, and the spelling is discarded. Almost every JSON library
adopts the value model, for reasons that are partly historical, partly semantic and partly
practical.

RFC 8259 describes JSON as a "data interchange format" and its `number` production as "the
representation of numbers", noting that "a number is represented in base 10 using decimal
digits". ECMA-404, the companion standard, is more explicit: JSON "is agnostic about the
semantics of numbers" and "offers only the representation of numbers that humans use: a sequence
of digits", which every language "knows how to make sense of even if they disagree on internal
representations". Both texts, then, regard the numeral as a representation whose meaning is a
number, and leave to each language the act of making sense of it. A parser is precisely the
place where a language does so. JSON descends from JavaScript object literals, whose original
parser was `eval`; JavaScript has one number type, and the distinction between `10` and `1E1`
never existed in the data model that JSON was invented to serialise. A format that transmits
data transmits the datum, not its spelling: were `{"a":10}` and `{"a":1E1}` different data, two
conforming senders would disagree about what they had sent, and every receiver would have to
perform the evaluation that the parser declined to perform before it could compare, sort or
compute. The printer's freedom is the mirror image of this: no canonical spelling is prescribed
(RFC 8785 later supplies one for signing purposes), so a round trip is expected to return the
same number, not the same text. The theorem `Json.parse_write` states exactly that contract.

## What is really at issue: loss of information

The expression model recurs in practice not to distinguish `10` from `1E1` but because
evaluation to a binary floating-point type loses information: `9007199254740993`, `0.1` and
`1e400` have no exact binary64 representative. The survey below, which was checked where the
tools are installed on this machine, shows every major library adopting the value model by
default and admitting the expression model in one of three guises: as an option, as an internal
laziness, or as a fallback where the value type cannot hold the value.

- JavaScript's `JSON.parse` yields binary64 only, so `1E1` and `1.0` become `10` and `1` and
  large integers are rounded. The TC39 proposal "JSON.parse source text access", implemented in
  V8, gives the reviver the original text of each numeral and adds `JSON.rawJSON` to emit one,
  which is the expression model reintroduced as an exception for exactly these cases.
- Python's `json` module evaluates integer literals to arbitrary-precision `int` and others to
  `float`; here `10` and `1E1` gave `10` and `10.0`, equal as numbers but of different types, and
  `12345678901234567890123` was kept exact. Its hooks `parse_int` and `parse_float` receive the
  source string, so `parse_float=decimal.Decimal` returned `Decimal('1E+1')` and
  `Decimal('1.0')`. The text is thus available at the moment of evaluation and nowhere
  afterwards.
- Go's `encoding/json` yields `float64` unless `Decoder.UseNumber()` is set, in which case a
  `json.Number`, a string holding the literal, is returned instead.
- In Java, Gson stores each parsed numeral as a `LazilyParsedNumber`, the string itself, and
  evaluates on request; Jackson distinguishes integer from floating tokens and offers
  `BigDecimal` and `BigInteger` on demand.
- In .NET, `System.Text.Json` keeps the document as the original text with an index;
  `JsonElement.GetRawText()` returns the literal and `GetDecimal()` parses on demand. This is
  the most thorough expression model in a mainstream library.
- Rust's `serde_json` stores an integer or a `f64`, and stores the literal string only under the
  feature `arbitrary_precision`.
- Haskell's Aeson stores numbers as `Scientific`, an arbitrary-precision coefficient with a
  decimal exponent, whose equality is numeric: `10` and `1E1` are equal.
- OCaml's Yojson stores `Int` or `Float`, and falls back to `Intlit of string` precisely when an
  integer does not fit.
- jq 1.7, present on this machine, printed `[10,1E+1,1.0,9007199254740993,1.50]` unchanged
  from its input: since that version it preserves the literal of any number it does not compute
  with, because earlier versions converted everything to doubles and altered large integers.

## Lean's position

`Lean.JsonNumber` is a pair of an integer mantissa and a natural exponent denoting
`mantissa · 10^(−exponent)`, that is, the same arbitrary-precision decimal as Aeson's
`Scientific`. Evaluation therefore loses no numeric information at all: `1e400`,
`9007199254740993` and `0.1` are exact. What is discarded is presentation only, namely exponent
notation, since `1E1` becomes `⟨10, 0⟩` through `shiftl`, together with the plus sign, leading
zeros of an exponent, and the sign of zero. The representation is not canonical either, for it
retains trailing fractional zeros: `1.0` becomes `⟨10, 1⟩` and `1.50` becomes `⟨150, 2⟩`, and
since the derived equality is structural, `⟨10, 1⟩` and `⟨1, 0⟩` are unequal as terms though
equal as numbers, whilst `JsonNumber.lt` normalises before comparing and `toString` prints
`⟨10, 1⟩` as `1`. This intermediate behaviour is an accident of the representation rather than a
design, and it was the reason why the differential test of the earlier library compared printed
forms after a round trip.

The specification `JsonSpec` holds both views in their proper places. The derivation
`NumberText L cs d` is the expression: it records the sign, the integer digits, the fraction and
the exponent of the text. The decimal `d` is its evaluation: the rational number
±(I + F / 10^|F|) · 10^X, represented by a coefficient and an exponent in lowest terms, so that `10`
and `1E1` denote the same decimal, as do `1.0` and `1`. The `JsonNumber` of `JsonLib` is the
same decimal, a sign, a coefficient and an exponent in lowest terms, so a number has one representation, and
`JsonLib.Guarantee.node_number` states that the one of the text is returned. (The earlier library, until commit 2bf5f23, had a
copy of Lean's `JsonNumber`, where `1.0` was `⟨10, 1⟩` and `1` was `⟨1, 0⟩`.) Under an expression model the round trip would be textual identity in one
direction, but the statement that the parser saves the datum denoted by the text would become
empty, since the parser would denote nothing.
