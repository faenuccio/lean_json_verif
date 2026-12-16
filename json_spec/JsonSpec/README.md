# `JsonSpec`: the inherent notion of JSON according to RFC 8259

The files of [`Spec/`](Spec) formalise the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259), what JSON texts say, and the values that
software makes of them. They are all that has to be believed, and [`Spec.lean`](Spec.lean) gives the order
in which to read them. This document compares them with the RFC and lists what has been proved about them.
They do not depend on any implementation of a parser or a printer; in particular
they do not import `Lean.Data.Json`. The Lean namespace is `JsonSpec`. The other directories hold
definitions beside the specification ([`Related/`](Related)), a checker ([`Checker/`](Checker)), the proofs
([`Proofs/`](Proofs)) and the tests ([`Tests/`](Tests)); [`Theorems.lean`](Theorems.lean) states the main
theorems.
Which statements of the RFC are formalised, and which are not, is listed in
[`../RFC8259-COVERAGE.md`](../RFC8259-COVERAGE.md).

## Setting

A JSON text is a finite sequence of Unicode scalar values, modelled as `List Char`. (RFC 8259
§8.1 prescribes the UTF-8 encoding for interchange; the encoding is not part of the grammar, and is
treated separately, see [Bytes](#bytes-specbyteslean) below.)

**What a text says** is an element of the inductive type `Content` (`Spec/Content.lean`): `null`, a Boolean, a
number, a string, an array (a list of contents), or an object (the list of all its members, names and
contents, in the order of the text). Nothing is left out and nothing is chosen.

* A string is the list of its UTF-16 code units (`Spec/Utf16.lean`; UTF-16 is the 16-bit Unicode
  Transformation Format). An escape `\uXXXX` states one code unit, so an escaped surrogate pair needs no
  rule of its own, and a lone surrogate, which the grammar admits (§8.2), is a code unit like any other.
* A number is an exact decimal (`Spec/Decimal.lean`), a pair of integers `coefficient` and `exponent` denoting
  the rational number `coefficient · 10^exponent` (`Decimal.toRat`). Decimals are in lowest terms: the
  coefficient does not end in the digit 0, and zero is `0 · 10^0`. Two decimals are therefore equal exactly
  when they denote the same number (`Decimal.toRat_inj`).

**A value** (`Spec/Value.lean`) is what software usually returns: the same, except that strings and names are
lists of characters. Two values are equivalent (`Value.Equiv`) when they are equal on numbers, and
agree element by element on arrays, and as finite maps from names to values on objects
(RFC 8259 §1: "An object is an unordered collection of zero or more name/value pairs"). It is
meant for values in which the names within every object are distinct, as they are in every value
that a text has; of members that share a name it sees only the first.

**A policy** (`Spec/Policy.lean`) turns a content into a value, or refuses it. RFC 8259 observes that software
differs in two matters. (§8.2) A string may contain an unpaired UTF-16 surrogate escape, such as
`"\uDEAD"`: "The behavior of software that receives JSON texts containing such values is unpredictable".
(§4) "When the names within an object are not unique, the behavior of software that
receives such an object is unpredictable." A policy says what is done in each case:

* lone surrogates are rejected, or each is replaced by U+FFFD;
* repeated names are rejected, or the first or the last member with the name is kept.

The strings are interpreted first and the names are compared afterwards, so that the result always has
distinct names. Names that differ in the text may become equal when surrogates are replaced, and then
the policy for repeated names decides; the head of `Spec/Policy.lean` explains the danger. *The strict
reading*, `StrictText`, rejects both.

(§6) "This specification allows implementations to set limits on the range and precision of numbers
accepted." The relations carry `Limits` (`Spec/Limits.lean`): an optional bound `maxExp` on the value of an
exponent part without minus sign, and an optional bound `maxFrac` on the number of digits of a
fraction part. `Limits.none` imposes no limit and yields the grammar of the RFC itself.

## Correspondence with the ABNF of RFC 8259

| RFC 8259 production | Definition | What it says | File |
|---|---|---|---|
| `ws = *( %x20 / %x09 / %x0A / %x0D )` | `IsWs`, `Ws` | nothing | `Spec/Grammar.lean` |
| `begin-array = ws %x5B ws`, and the five other structural characters | `Structural`: `BeginArray`, `BeginObject`, `EndArray`, `EndObject`, `NameSeparator`, `ValueSeparator` | nothing | `Spec/Grammar.lean` |
| `DIGIT`, `digit1-9`, `HEXDIG` | `IsDigit`, `IsDigit19`, `IsHexDig` | `digitVal`, `hexVal` | `Spec/Chars.lean` |
| `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` | `IsUnescaped` | the character | `Spec/Chars.lean` |
| `char = unescaped / escape ( … )` | `CharText`, one constructor for `unescaped`, one for the two-character escapes (`SimpleEscape`), one for `%x75 4HEXDIG` (`UEscape`, `hex4`) | code units: those of the character (`utf16`), or the one that the digits state | `Spec/Chars.lean` |
| `string = quotation-mark *char quotation-mark` | `CharsText`, `StringText` | the code units, in order | `Spec/Chars.lean` |
| `int = zero / ( digit1-9 *DIGIT )` | `IntText` | its digits | `Spec/Number.lean` |
| `frac = decimal-point 1*DIGIT` | `FracText` | its digits | `Spec/Number.lean` |
| `exp = e [ minus / plus ] 1*DIGIT` | `ExpText` | an integer | `Spec/Number.lean` |
| `number = [ minus ] int [ frac ] [ exp ]` | `NumberText` | the number `numeralValue` | `Spec/Number.lean` |
| `value = false / null / true / object / array / number / string`, and `false`, `null`, `true` | `ValueText`, one constructor for each alternative | a `Content` | `Spec/Grammar.lean` |
| `object = begin-object [ member *( value-separator member ) ] end-object` | `ObjectText`, `MembersText` | the members, in order | `Spec/Grammar.lean` |
| `member = string name-separator value` | `MemberText` | the name and the content | `Spec/Grammar.lean` |
| `array = begin-array [ value *( value-separator value ) ] end-array` | `ArrayText`, `ElementsText` | the contents of the elements, in order | `Spec/Grammar.lean` |
| `JSON-text = ws value ws` | `JsonText`; `IsJsonText` | the content of the value | `Spec/Grammar.lean` |

The docstring of each definition and constructor quotes the production it formalises, so that the two can be
compared by inspection. Of the relations, `CharsText`, `MembersText` and `ElementsText` have no name in
the RFC: they are the repetitions that its rules write with `*`.

The number text `[-] I [. F] [e X]` denotes the rational number ±(I + F / 10^|F|) · 10^X, where |F| is
the number of digits of `F` (`numeralValue`). The relation `NumberText L cs d` holds exactly when `cs`
is a number text within the limits `L` and the decimal `d` is that number. For a given text there is
at most one such `d` (`NumberText.unique`, in `JsonSpec.Proofs.Complete`), so the relation is the graph of a
partial function from texts to decimals; the spellings `1`, `1.0` and `10e-1` denote one decimal. The
sign of a zero has no effect: `-0` denotes the number 0, as `0` does (`numberText_negZero`).

Nothing computes a power of ten whose exponent is taken from the text: `1e10000000000` denotes the
decimal with coefficient 1 and exponent 10000000000. For this reason values contain a `Decimal` and
not a `Rat`. The function that computes the decimal, `Decimal.ofParts`, is proved to give the number
that the text denotes (`Decimal.toRat_ofParts`).

## The grammar of the RFC, transcribed (`Related/Abnf.lean`)

The table above compares relations that also assign meanings. `Related/Abnf.lean` transcribes the grammar of
the RFC alone, as data: the names of the rules as the RFC spells them, the right-hand side of each in
its order with the line of the RFC beside it (`Abnf.definition`), and the meaning of the notation
according to RFC 5234 (`Abnf.Matches`). The theorem `isJsonText_iff_abnf` (`Proofs/AbnfEquiv.lean`) says that
`IsJsonText Limits.none cs` holds exactly when the rule `JSON-text` generates `cs`. The rows of the
table have their own theorems: `Abnf.matches_ws`, `Abnf.matches_int`, `Abnf.matches_frac`,
`Abnf.matches_exp`, `Abnf.matches_number`, `Abnf.matches_char`, `Abnf.matches_string`,
`Abnf.matches_structural`, `Abnf.matches_value_iff`.

## Escaping (`Proofs/Chars.lean`)

In §7 the RFC says: "All Unicode characters may be placed within the quotation marks, except for the
characters that MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000
through U+001F)", and "Any character may be escaped." Both are theorems. `MustBeEscaped c` says that
`c` is one of the characters named (`Related/Strings.lean`).

* `unescaped_iff`: a character may stand for itself in a string exactly when it is not one that must
  be escaped. `isUnescaped_iff`: these are the characters of the rule `unescaped`.
* `unicodeEscape_exists`, `UnicodeEscape.charsText_iff`: every character has an escape by its code, of
  six characters or, outside the Basic Multilingual Plane, of twelve, and the escape stands for it and
  for nothing else.
* `CharsText.not_control`: a control character occurs nowhere inside a string.

In particular the solidus `/` may be escaped and need not be (`solidus`). Erratum 5318 to the RFC
would forbid it unescaped; the comment at the head of `Spec/Chars.lean` gives the
reasons for not following it.

## Bytes (`Spec/Bytes.lean`)

§8.1: "JSON text exchanged between systems that are not part of a closed ecosystem MUST be encoded using
UTF-8 [RFC3629]." UTF-8, the 8-bit Unicode Transformation Format, is defined as in RFC 3629 §3:

| RFC 3629 §3 | `utf8 c`, where `n` is the number of `c` |
|---|---|
| `0000 0000-0000 007F`: `0xxxxxxx` | `n` |
| `0000 0080-0000 07FF`: `110xxxxx 10xxxxxx` | `0b11000000 + n / 2^6`, `0b10000000 + n % 2^6` |
| `0000 0800-0000 FFFF`: `1110xxxx 10xxxxxx 10xxxxxx` | `0b11100000 + n / 2^12`, `0b10000000 + n / 2^6 % 2^6`, `0b10000000 + n % 2^6` |
| `0001 0000-0010 FFFF`: `11110xxx 10xxxxxx 10xxxxxx 10xxxxxx` | `0b11110000 + n / 2^18`, `0b10000000 + n / 2^12 % 2^6`, `0b10000000 + n / 2^6 % 2^6`, `0b10000000 + n % 2^6` |

`JsonBytes L bs c` states that `bs` is the encoding of a text that says `c`. There is no definition of
decoding: what is not the encoding of some characters, such as an overlong form or an encoded surrogate, is
not valid.

Why the encoding is defined here although Lean core has one (`String.utf8EncodeChar`, in
`Init/Prelude.lean`): core's definition is equivalent but hard to compare with the RFC. It takes some thirty
lines, without infix operators and with constants such as 262144, because it stands at a point where
Lean has no notation yet. It is proved equal to the one here (`utf8_eq_utf8EncodeChar`), so that everything
core proves about strings applies.

* *One meaning* (`Proofs/Bytes.lean`): `JsonBytes.unique`, `HasValueBytes.unique`.
* *The two levels agree*: `jsonBytes_utf8String`; for the bytes of a Lean string, `jsonBytes_toByteArray`;
  for a byte array that is decoded by `String.fromUTF8?`, `jsonBytes_iff_fromUTF8?`. Every content is said
  by some bytes (`Content.exists_jsonBytes`).
* *Which bytes are valid* (`Proofs/Utf8.lean`): exactly those of the grammar in RFC 3629 §4
  (`Rfc3629.utf8Octets_iff`; transcribed in `Related/Utf8.lean`), and exactly those that Lean core calls valid (`isValidUTF8_iff`). Every JSON
  text is among them (`IsJsonBytes.utf8Octets`, `IsJsonBytes.isValidUTF8`).
* *The byte order mark*: "Implementations MUST NOT add a byte order mark (U+FEFF) to the beginning of a
  networked-transmitted JSON text", and no JSON text begins with one
  (`not_isJsonBytes_byteOrderMark_append`). Implementations that parse "MAY ignore the presence of a byte
  order mark rather than treating it as an error": what such a parser reads is `JsonBytesIgnoringMark`, a
  JSON text or a single mark followed by one (`MarkedJsonBytes`). The two cases exclude each other
  (`MarkedJsonBytes.not_isJsonBytes`), so that here too the bytes say at most one thing
  (`JsonBytesIgnoringMark.unique`).
* *Decidability* (`Checker/Bytes.lean`): `checkBytes`, `evaluateBytes` and `checkBytesIgnoringMark` are sound
  and complete (`checkBytes_iff`, `evaluateBytes_iff`, `checkBytesIgnoringMark_iff`), and the kernel
  evaluates them in time proportional to the length of a flat text.

## Theorems

* *One meaning* (`Proofs/Complete.lean`). A text says one thing (`JsonText.unique`), as an equality and for every
  text. It may have several derivations, for the grammar of the RFC is ambiguous in the usual sense: the
  space of the text ` []` belongs to the `ws` of `JSON-text` or to that of `begin-array`. All of them give
  the same content. Hence under each policy a text has at most one value (`HasValue.unique`). Conversely
  every content is said by some text (`Content.exists_jsonText`, in `Proofs/Properties.lean`).
* *The strict reading* (`Proofs/Properties.lean`). The strict value of a text is `v` exactly when the text says
  `v.content`, which is `v` with its strings in UTF-16, and the names in `v` are distinct
  (`strictText_iff`). On such a text every policy gives the same value (`StrictText.hasValue`); more
  generally, the treatment of lone surrogates matters only where there is one, and likewise for repeated
  names (`Content.value?_of_agree`).
* *Policies* (`Proofs/Properties.lean`). A policy that rejects nothing gives a value to every JSON text
  (`isJsonText_iff_exists_hasValue`). `keepFirst` and `keepLast` keep the first and the last member with
  each name (`Value.lookup_selectFirst`, `Value.lookup_selectLast`). Under any policy the values that
  texts have are those in which the names within each object, at every depth, are pairwise distinct
  (`Value.NamesDistinct` in `Related/StrictReading.lean`, `exists_hasValue_iff`).
* *Comparison of strings* (§8.3; `Proofs/Chars.lean`, `Proofs/Properties.lean`). `sameUnits` compares two strings
  numerically, code unit by code unit, after the escapes have been resolved. For strings without lone
  surrogates this agrees with the comparison of their characters (`sameUnits_utf16String`,
  `LoneSurrogates.sameUnits_iff_of_reject`).
* *Limits* (`Proofs/Weakening.lean`). A JSON text within any limits is a JSON text of RFC 8259 without
  limits, and says the same (`JsonText.of_limits`, `IsJsonText.of_limits`).
* *Equivalence* (`Proofs/Value.lean`, `Proofs/Properties.lean`). `Value.Equiv` is an equivalence
  relation (`Value.Equiv.refl`, `.symm`, `.trans`). The order of the members of an object with distinct
  names is immaterial (`Value.equiv_of_perm`).
* *Numbers* (`Proofs/Decimal.lean`, `Proofs/Number.lean`, `Proofs/Properties.lean`). Decimals that denote the same number
  are equal (`Decimal.toRat_inj`), and every decimal is denoted by a number text (`exists_numberText`).
* *Parsers and generators* (`Proofs/Conformance.lean`; the definitions are in `Spec/Treatment.lean`,
  `Spec/DeclaredLimits.lean` and `Spec/Conformance.lean`). Two conforming parsers with the same declaration agree
  on every JSON text that both accept (`Parser.Conforms.agree`); without limits and extensions the texts that are
  accepted are determined (`Parser.Conforms.accepted_iff`); a parser may declare narrower limits than it has
  (`Parser.Conforms.narrow`). If a parser that refuses lone surrogates and repeated names accepts a JSON text, every
  other that accepts it reads it in the same way, up to rounding (`Parser.Conforms.agree_of_strict`). What a conforming generator
  writes is read back as the same datum (`roundTrip`, `roundTrip_rounded`, `roundTrip_binary64`), and what is
  read and then written says the same (`rewrite`). If the data are read as values, and the datum returned has
  distinct names, it is the value that the policy gives (`Parser.Conforms.value`). A parser for strings that conforms
  does so for bytes, if they are decoded first, and a generator of strings if the bytes of the string are
  written (`Parser.Conforms.onBytes`, `Generator.Conforms.onBytes`); this covers bytes in a `ByteArray` only. Every declaration can be satisfied, if each number within its
  limits can be rounded (`exists_parser_conforms`, `exists_generator_conforms`), and for exact numbers by parsers
  that can be run (`referenceParse_conforms`, `referenceParseBytes_conforms`). Programs that do not conform are
  in `Tests/Conformance.lean`.
* *Rounding to binary64* (`Proofs/Binary64.lean`; the definition is in `Related/Interoperability.lean`). A number
  within the range of binary64 is rounded to exactly one number (`exists_roundsToBinary64`,
  `RoundsToBinary64.unique`), and a number of the format to itself (`roundsToBinary64_self_iff`).
* *The numbers of a text* (`Proofs/Numerals.lean`). The function `numerals`, by which limits on numbers are stated,
  returns exactly the numbers of a JSON text, as written and in order (`numerals_denote`). The limits that the
  grammar carries are a case of declared limits (`jsonText_limits_iff`).
* *Interoperability* (`Proofs/Interoperability.lean`). The RFC's advice on numbers, which is not part of the
  grammar: the integers in [-(2^53)+1, 2^53-1] (`Decimal.IsInteroperableInteger`) are rounded to
  themselves by software that uses IEEE 754 binary64, the double-precision format of the standard for
  floating-point numbers (`Decimal.IsInteroperableInteger.nearest_iff`); `Decimal.InBinary64Range`
  says that a number is not too large for that format.
* *Whitespace and code points* (`Proofs/Properties.lean`, `Proofs/Utf16.lean`, `Proofs/Chars.lean`). Whitespace around a text
  does not change what it says (`JsonText.ws_append`). The function `Char.ofNat` is never applied to a
  number that is not a scalar value (`toNat_ofNat_codeUnit`, `toNat_ofNat_surrogateVal`), nor `UInt16.ofNat`
  to one that is too large (`UEscape.toNat_ofNat`).
* *Decidability* (`Checker/Decide.lean`, `Proofs/Sound.lean`, `Proofs/Complete.lean`). The computable checker `check L cs`
  returns what the text says, and `evaluate p L cs` its value under the policy `p`; both are proved sound
  and complete (`check_iff`, `evaluate_iff`). Hence the instances `Decidable (IsJsonText L cs)`
  (`decidableIsJsonText`) and `Decidable (∃ v, HasValue p L cs v)` (`decidableExistsHasValue`), with which
  `by decide` settles a concrete text. The module `JsonSpec.Tests` uses them to certify the specification
  against a standard test suite.
