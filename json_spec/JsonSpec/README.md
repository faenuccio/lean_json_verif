# `JsonSpec`: the inherent notion of JSON according to RFC 8259

The files of [`Spec/`](Spec) formalise the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259), what JSON texts say, and the values that
software makes of them. They are all that has to be believed, and [`Spec.lean`](Spec.lean) gives the order
in which to read them. This document compares them with the RFC and lists what has been proved about them.
They do not depend on any implementation of a parser or a printer; in particular
they do not import `Lean.Data.Json`. The Lean namespace is `JsonSpec`. The other directories hold
definitions beside the specification ([`Related/`](Related)), a checker ([`Checker/`](Checker)), the proofs
([`Proofs/`](Proofs)) and the tests ([`Tests/`](Tests)); [`Theorems.lean`](Theorems.lean) states the main
theorems with their proofs, and [`../ChallengeSpec.lean`](../ChallengeSpec.lean) the most important of them without.
Which statements of the RFC are formalised, and which are not, is listed in
[`../RFC8259-COVERAGE.md`](../RFC8259-COVERAGE.md). JSON Pointer (RFC 6901) is formalised in
[`Spec/Rfc6901.lean`](Spec/Rfc6901.lean), see [JSON Pointer](#json-pointer-specrfc6901lean) below, and its coverage
is listed in [`../RFC6901-COVERAGE.md`](../RFC6901-COVERAGE.md). The JSON Canonicalization Scheme (RFC 8785) is
formalised in [`Spec/Rfc8785.lean`](Spec/Rfc8785.lean), see [JCS](#the-json-canonicalization-scheme-specrfc8785lean)
below, and its coverage is listed in [`../RFC8785-COVERAGE.md`](../RFC8785-COVERAGE.md). JSON Merge Patch (RFC 7396)
is formalised in [`Spec/Rfc7396.lean`](Spec/Rfc7396.lean), see [JSON Merge Patch](#json-merge-patch-specrfc7396lean)
below, and its coverage is listed in [`../RFC7396-COVERAGE.md`](../RFC7396-COVERAGE.md).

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

**Limits** (`Spec/Limits.lean`). (§6) "This specification allows implementations to set limits on the range and
precision of numbers accepted." The grammar contains no limits. Those of an implementation are stated apart from
it: `Limits` has one field for each of the four kinds named in §9, and `Limits.Admits L cs c` says that the text
`cs`, which says `c`, is within them.

## The grammar (`Spec/Rfc8259.lean`)

The grammar is written as data, in the notation of the RFC. The forms of Augmented Backus–Naur Form (ABNF, RFC 5234)
and which texts match them are defined once, in `Spec/Rfc5234.lean` (`Rfc5234.Element`, `Rfc5234.Matches`), for every
grammar here. `Rfc8259.Element α` is that notation over the names of the rules of RFC 8259 (`Rfc8259.Rule`); `α` is
the type of what the texts of the element mean. `Rfc8259.definition` gives for each rule its right-hand side, below the quotation from the
RFC, and after an arrow its meaning. `Rfc8259.Matches a cs m` says that the text `cs` matches `a` and means `m`. A
text says `c`, `JsonText cs c`, if it matches the rule `JSON-text` with the meaning `c`.

| Rule | What its texts mean |
|---|---|
| `ws`, `begin-array` and the five other structural characters, `decimal-point`, `e`, `quotation-mark`, `escape` | nothing |
| `DIGIT`, `digit1-9`, `HEXDIG`, `zero` | the value of the digit |
| `int` | a natural number |
| `frac` | a rational number, F / 10^\|F\| |
| `exp`, `minus`, `plus` | an integer; the two signs mean −1 and 1 |
| `number` | the number below, as a `Decimal` |
| `unescaped` | the character |
| `char`, `string` | UTF-16 code units, in order |
| `false`, `null`, `true`, `value`, `JSON-text` | a `Content` |
| `member` | the name and the content |
| `object` | the members, in order |
| `array` | the contents of the elements, in order |

The number text `[-] I [. F] [e X]` denotes the rational number ±(I + F / 10^|F|) · 10^X, where |F| is
the number of digits of `F`. The decimal is the one that is equal to this number; there is at most one
(`Rfc8259.matches_number_unique`), and the spellings `1`, `1.0` and `10e-1` denote one decimal. The
sign of a zero has no effect: `-0` denotes the number 0, as `0` does (`numberText_negZero`).

Nothing computes a power of ten whose exponent is taken from the text: `1e10000000000` denotes the
decimal with coefficient 1 and exponent 10000000000. For this reason values contain a `Decimal` and
not a `Rat`. The function that computes the decimal, `Decimal.ofParts`, is proved to give the number
that the text denotes (`Decimal.toRat_ofParts`).

**A check** (`Related/Abnf.lean`). The grammar of the RFC is transcribed a second time, without meanings. The theorem
`isJsonText_iff_abnf` (`Proofs/Rfc8259.lean`) says that `IsJsonText cs` holds exactly when the rule `JSON-text` of that
transcription generates `cs`.

## JSON Pointer (`Spec/Rfc6901.lean`)

RFC 6901 defines a syntax for identifying a specific value within a JSON document. Its grammar (§3) is written in the
same notation as that of RFC 8259, over the rules `json-pointer`, `reference-token`, `unescaped`, `escaped` and
`array-index`:

| Rule | What its texts mean |
|---|---|
| `json-pointer` | the reference tokens, decoded, in order |
| `reference-token` | the token, decoded: a list of characters |
| `unescaped` | the character |
| `escaped` | `~` for `~0` and `/` for `~1` |
| `array-index` | a natural number |

`JsonPointer cs ts` says that the text `cs` is a pointer whose tokens are `ts`. The decoding of the RFC, "first
transforming any occurrence of the sequence '~1' to '/', and then transforming any occurrence of the sequence '~0' to
'~'", is `Rfc6901.decode`, and it gives the tokens that the grammar gives (`Rfc6901.decode_of_matches`).

The evaluation (§4) is a relation on `Content`, `Rfc6901.Evaluates n c ts r`: the result `r` is a part of `c`, or
says that the part does not exist, or that a name was not unique. A token is compared with the names of an object
as code points, after the escapes of the JSON text have been resolved; a token selects an element of an array only
when it is an `array-index`, without leading zeros, and `-`, the element after the last, does not exist. The RFC
says that evaluation fails where a name is not unique; `n : Rfc6901.NonUniqueNames` is that or a declared
alternative, the first or the last member with the name. A text refers to `r` when `PointerRefers n cs c r`.

What is proved (`Proofs/Rfc6901.lean`): the texts of the grammar are exactly the encoded tokens, each with `/` before
it (`Rfc6901.jsonPointer_iff`), so that a text has one list of tokens (`JsonPointer.unique`) and the escaping is a
bijection (`Rfc6901.encode_inj`, `Rfc6901.decode_encode`); the array indices are the decimal numerals without
leading zeros (`Rfc6901.arrayIndex_iff`); a computable evaluation agrees with the relation, which therefore has one
result (`Rfc6901.evaluate_iff`, `Rfc6901.Evaluates.unique`); in the content of a value with distinct names the
choice does not matter and no name is found twice (`Rfc6901.evaluate_content_of_namesDistinct`). The examples of
§5 are in `Tests/Rfc6901.lean`.

## The JSON Canonicalization Scheme (`Spec/Rfc8785.lean`)

RFC 8785 defines one text for each JSON value: no whitespace, strings with fixed escapes, numbers as ECMAScript writes
them, and the members of every object sorted by the UTF-16 code units of their names. The RFC has no grammar, so the
file quotes its prose rule by rule.

| RFC 8785 | Definition |
|---|---|
| §3.1, the input (I-JSON, RFC 7493) | `Rfc8785.InputData`: distinct names, binary64 numbers; `Rfc7493.IsMessage` for the whole of I-JSON |
| §3.2.2.2, strings | `Rfc8785.escape`, `Rfc8785.quote` |
| §3.2.2.3, numbers (ECMA-262 §7.1.12.1 with Note 2) | `Rfc8785.Shortest` (step 5), `Rfc8785.layout` (steps 6 to 10), `Rfc8785.NumberText` |
| §3.2.3, the order of names | `Rfc8785.Precedes` |
| §3.2.1, §3.2.4 and the whole | `Rfc8785.Canonical`, `Rfc8785.CanonicalBytes`, `Rfc8785.Canonicalizes` |

The binary64 numbers and rounding to them are in `Spec/Binary64.lean`: `IsBinary64`, and `RatRoundsToBinary64`,
rounding to the nearest with ties to even. "The Number value for x" of ECMAScript is `RatRoundsToBinary64 x`.

What is proved (`Proofs/Rfc8785Rounding.lean`, `Proofs/Rfc8785Numbers.lean`, `Proofs/Rfc8785.lean`): the numbers
rounded to a positive binary64 number `M · 2^E` are those between the two half-way points to its neighbours
(`Rfc8785.ratRoundsToBinary64_iff`); the digits of step 5 are unique (`Rfc8785.Shortest.unique`), so that a number
has at most one text (`Rfc8785.NumberText.unique`), and every binary64 number has one (`Rfc8785.exists_numberText_iff`);
a computable function finds it (`Rfc8785.numberText?_iff`); the same for values (`Rfc8785.canonical?_iff`,
`Rfc8785.Canonical.unique`), which have a canonical text exactly when they are `Rfc8785.InputData`
(`Rfc8785.exists_canonical_iff`); `Rfc8785.Precedes` is the order `<` of Lean on lists (`Rfc8785.precedes_iff_lt`).
The examples of appendix B and of §3.2.2 to §3.2.4 are in `Tests/Rfc8785.lean`.

## JSON Merge Patch (`Spec/Rfc7396.lean`)

RFC 7396 describes changes to a JSON value, the target, by another, the patch. Its §2 gives the result as a function in
pseudocode, `MergePatch(Target, Patch)`, and the file transcribes it line by line, on values, with the pseudocode quoted
beside each line.

| RFC 7396, §2 | Definition |
|---|---|
| "The Target argument can be any JSON value or undefined" | the target is an `Option Value`; `none` is undefined |
| `if Patch is an Object` … `else: return Patch` | `Rfc7396.mergePatch` |
| `if Target is not an Object: Target = {}` | `Rfc7396.targetMembers` |
| `for each Name/Value pair in Patch` | `Rfc7396.mergeMembers`, through the members of the patch in their order |
| `if Value is null` | `Rfc7396.isNull` |
| `remove the Name/Value pair from Target` | `Rfc7396.remove` |
| `Target[Name] = MergePatch(Target[Name], Value)` | `Rfc7396.assign`, `Value.lookup` |

The RFC leaves open the order of the members of the result, and the result for objects in which a name is repeated
("not defined", §2). The file declares both: the members of the target keep their order and a member that the patch adds
comes last; `Target[Name]` is the first member with the name, and `Target[Name] = …` leaves one member with it. Where the
names of target and patch are distinct only the order remains, which `Value.Equiv` disregards.

What is proved (`Proofs/Rfc7396.lean`): a patch that is no object replaces the target
(`Rfc7396.mergePatch_not_object`), and a target that is no object is ignored (`Rfc7396.mergePatch_target_not_object`);
member by member, a `null` in the patch removes and any other value is merged (`Rfc7396.lookup_mergePatch`), so that a
patch cannot set a member to `null` (`Rfc7396.lookup_mergePatch_ne_null`); the members of the result in the declared
order (`Rfc7396.mergePatch_object_eq`); distinct names stay distinct (`Rfc7396.namesDistinct_mergePatch`); a patch applied
twice gives what it gives once (`Rfc7396.mergePatch_idem`). The examples of §1, §3 and appendix A are in
`Tests/Rfc7396.lean`.

## The grammar as relations (`Relations/`)

This directory is a tool for proofs and need not be read. It contains the grammar as inductive relations:

| RFC 8259 production | Relation | File |
|---|---|---|
| `ws` and the structural characters | `Ws`, `Structural` | `Relations/Grammar.lean` |
| `char`, `*char`, `string` | `CharText`, `CharsText`, `StringText` | `Relations/Chars.lean` |
| `int`, `frac`, `exp`, `number` | `IntText`, `FracText`, `ExpText`, `NumberText` | `Relations/Number.lean` |
| `value`, `object`, `member`, `array`, and the sequences inside `object` and `array` | `ValueText`, `ObjectText`, `MemberText`, `ArrayText`, `MembersText`, `ElementsText` | `Relations/Grammar.lean` |
| `JSON-text` | `JsonTextWithin`; `IsJsonTextWithin`, `HasValueWithin` | `Relations/Grammar.lean` |

They carry `NumberLimits` (`Relations/Limits.lean`): an optional bound `maxExp` on the value of an exponent part without
minus sign, and an optional bound `maxFrac` on the number of digits of a fraction part, as many parsers have them. The
relations say the same as the specification: without limits by `jsonText_iff` (`Proofs/Rfc8259.lean`), and with limits by
`jsonTextWithin_iff` (`Proofs/Numerals.lean`), where `L.toLimits` are the same limits in the form of the specification:

  `JsonTextWithin L cs c ↔ JsonText cs c ∧ L.toLimits.Admits cs c`

## Escaping (`Proofs/Texts.lean`, `Proofs/Chars.lean`)

In §7 the RFC says: "All Unicode characters may be placed within the quotation marks, except for the
characters that MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000
through U+001F)", and "Any character may be escaped." Both are theorems. `MustBeEscaped c` says that
`c` is one of the characters named (`Related/Strings.lean`).

* `unescaped_iff`: a character may stand for itself in a string exactly when it is not one that must
  be escaped. `isUnescaped_iff`: these are the characters of the rule `unescaped`.
* `unicodeEscape_exists`, `UnicodeEscape.matches_string_iff`: every character has an escape by its code, of
  six characters or, outside the Basic Multilingual Plane, of twelve, and the escape stands for it and
  for nothing else.
* `CharsText.not_control`: a control character occurs nowhere inside a string.

In particular the solidus `/` may be escaped and need not be (`solidus`). Erratum 5318 to the RFC
would forbid it unescaped; the comment at the head of `Related/Strings.lean` gives the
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

`JsonBytes bs c` states that `bs` is the encoding of a text that says `c`. There is no definition of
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

* *One meaning* (`Proofs/Texts.lean`). A text says one thing (`JsonText.unique`), as an equality and for every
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
* *Equivalence* (`Proofs/Value.lean`, `Proofs/Properties.lean`). `Value.Equiv` is an equivalence
  relation (`Value.Equiv.refl`, `.symm`, `.trans`). The order of the members of an object with distinct
  names is immaterial (`Value.equiv_of_perm`).
* *Numbers* (`Proofs/Decimal.lean`, `Proofs/Number.lean`, `Proofs/Properties.lean`). Decimals that denote the same number
  are equal (`Decimal.toRat_inj`), and every decimal is denoted by a number text (`exists_numberText`).
* *Parsers and generators* (`Proofs/Conformance.lean`; the definitions are in `Spec/Treatment.lean`,
  `Spec/Limits.lean` and `Spec/Conformance.lean`). Two conforming parsers with the same declaration agree
  on every JSON text that both accept, if the rounding that they declare leaves no choice (`Parser.Conforms.agree`); without limits and extensions the texts that are
  accepted are determined (`Parser.Conforms.accepted_iff`); a parser may declare narrower limits than it has
  (`Parser.Conforms.narrow`). If a parser that refuses lone surrogates and repeated names accepts a JSON text, every
  other that accepts it reads it in the same way, up to rounding (`Parser.Conforms.agree_of_strict`). What a generator writes
  that conforms without declaring anything is read back as the same datum, up to rounding, by a conforming parser within
  whose limits it is (`roundTrip`; with rounded numbers `roundTrip_rounded`, `roundTrip_binary64`), and what is
  read and then written says the same (`rewrite`). If the data are read as values, and the datum returned has
  distinct names, it is the value that the policy gives (`Parser.Conforms.value`). A parser for strings that conforms
  does so for bytes, if they are decoded first, and a generator of strings if the bytes of the string are
  written (`Parser.Conforms.onBytes`, `Generator.Conforms.onBytes`); this covers bytes in a `ByteArray` only. Every declaration can be satisfied, if each number within its
  limits can be rounded (`exists_parser_conforms`, `exists_generator_conforms`), and for exact numbers by parsers
  that can be run (`referenceParse_conforms`, `referenceParseBytes_conforms`). Programs that do not conform are
  in `Tests/Conformance.lean`, and what conformance does not exclude is in `Tests/Warnings.lean`.
* *Rounding to binary64* (`Proofs/Binary64.lean`; the definition is in `Spec/Binary64.lean`). A number
  within the range of binary64 is rounded to exactly one number (`exists_roundsToBinary64`,
  `RoundsToBinary64.unique`), and a number of the format to itself (`roundsToBinary64_self_iff`).
* *The numbers of a text* (`Proofs/Numerals.lean`). The function `numerals`, by which limits on numbers are stated,
  returns exactly the numbers of a JSON text, as written and in order (`numerals_denote`). The limits that the
  relations carry are a case of these (`jsonTextWithin_iff`).
* *Interoperability* (`Proofs/Interoperability.lean`). The RFC's advice on numbers, which is not part of the
  grammar: the integers in [-(2^53)+1, 2^53-1] (`Decimal.IsInteroperableInteger`) are rounded to
  themselves by software that uses IEEE 754 binary64, the double-precision format of the standard for
  floating-point numbers (`Decimal.IsInteroperableInteger.nearest_iff`); `Decimal.InBinary64Range`
  says that a number is not too large for that format.
* *Whitespace and code points* (`Proofs/Properties.lean`, `Proofs/Utf16.lean`, `Proofs/Chars.lean`). Whitespace around a text
  does not change what it says (`JsonText.ws_append`). The function `Char.ofNat` is never applied to a
  number that is not a scalar value (`toNat_ofNat_codeUnit`, `toNat_ofNat_surrogateVal`), nor `UInt16.ofNat`
  to one that is too large (`UEscape.toNat_ofNat`).
* *Decidability* (`Checker/Decide.lean`, `Proofs/Texts.lean`). The computable checker `check NumberLimits.none cs`
  returns what the text says, and `evaluate p NumberLimits.none cs` its value under the policy `p`; both are proved
  sound and complete (`check_iff`, `evaluate_iff`; with limits, `check_within_iff`, `evaluate_within_iff`). Hence the
  instances `Decidable (IsJsonText cs)` (`decidableIsJsonText`) and `Decidable (∃ v, HasValue p cs v)`
  (`decidableExistsHasValue`), with which
  `by decide` settles a concrete text. The module `JsonSpec.Tests` uses them to certify the specification
  against a standard test suite.
