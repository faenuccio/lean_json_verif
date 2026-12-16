# `JsonSpec`: the inherent notion of JSON according to RFC 8259

These modules (the package `JsonSpec` apart from the corpus theorems `JsonSpec.Tests.*`, all
imported by `import JsonSpec`) formalise the grammar of
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259) and the values that JSON texts denote.
They do not depend on any implementation of a parser or a printer; in particular they do not
import `Lean.Data.Json`. The Lean namespace is `JsonSpec`. The proofs
that the checker of `Decide.lean` is sound and complete are in the same package (modules
`JsonSpec.Sound` and `JsonSpec.Complete`), as are the example derivations (`JsonSpec.Derivations`).
Which statements of the RFC are formalised, and which are not, is listed in
[`../RFC8259-COVERAGE.md`](../RFC8259-COVERAGE.md).

## Setting

A JSON text is a finite sequence of Unicode scalar values, modelled as `List Char`. (RFC 8259
§8.1 prescribes the UTF-8 encoding for interchange; the encoding is outside the grammar. A Lean
`String` is by construction a valid UTF-8 encoding of the sequence `s.toList`.)

A JSON value is an element of the inductive type `Value` (file `Value.lean`): `null`, a
Boolean, a number, a string, an array (a list of values), or an object (a list of name/value
pairs). Numbers are represented exactly by decimals (`Decimal.lean`), pairs of integers
`coefficient` and `exponent` denoting the rational number `coefficient · 10^exponent`
(`Decimal.toRat`). They are in lowest terms: the coefficient does not end in the digit 0, and zero is
`0 · 10^0`. Two decimals are therefore equal exactly when they denote the same number
(`Decimal.toRat_inj`). Two values are equivalent (`Value.Equiv`) when they are equal on numbers, and
agree element by element on arrays, and as finite maps from names to values on objects
(RFC 8259 §1: "An object is an unordered collection of zero or more name/value pairs"). It is
meant for values in which the names within every object are distinct, as they are in every value
that a text denotes; of members that share a name it sees only the first.

## The two parameters of the specification (`Basic.lean`)

The grammar of RFC 8259 is written in Augmented Backus–Naur Form (ABNF, RFC 5234). RFC 8259
leaves two matters undetermined. (§8.2) The ABNF admits a string containing an unpaired
UTF-16 surrogate escape, such as `"\uDEAD"`, which does not encode a Unicode character. (§4) The
names within an object *should* be unique; when they are not, "the behavior of software that
receives such an object is unpredictable." Every relation of the grammar therefore carries a
`Mode`:

* in `strict` mode a surrogate escape is admitted only as part of a proper pair, and the names
  of an object must be pairwise distinct; the denotation of a text is then determined;
* in `liberal` mode the grammar is exactly the ABNF: an unpaired surrogate escape denotes an
  arbitrary scalar value, and an object with repeated names denotes any selection of one member
  per name (`Select`).

(§6) "This specification allows implementations to set limits on the range and precision of numbers
accepted." Every relation also carries `Limits`: an optional bound `maxExp` on the value of an
exponent part without minus sign, and an optional bound `maxFrac` on the number of digits of a
fraction part. `Limits.none` imposes no limit and yields the grammar of the RFC itself.

## Correspondence with the ABNF of RFC 8259

| RFC 8259 production | Definition | File |
|---|---|---|
| `ws = *( %x20 / %x09 / %x0A / %x0D )` | `IsWs`, `Ws` | `Grammar.lean` |
| `DIGIT`, `digit1-9`, `HEXDIG` | `IsDigit`, `IsDigit19`, `IsHexDig` | `Chars.lean` |
| `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` | `IsUnescaped` | `Chars.lean` |
| `escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 )` | `SimpleEscape` | `Chars.lean` |
| `escape %x75 4HEXDIG` | `UEscape`, `hex4` | `Chars.lean` |
| `*char` (with the surrogate rules of §7 and §8.2) | `CharsText` | `Chars.lean` |
| `string = quotation-mark *char quotation-mark` | `StringText` | `Chars.lean` |
| `int = zero / ( digit1-9 *DIGIT )` | `IntText` | `Number.lean` |
| `frac = decimal-point 1*DIGIT` | `FracText` | `Number.lean` |
| `exp = e [ minus / plus ] 1*DIGIT` | `ExpText` | `Number.lean` |
| `number = [ minus ] int [ frac ] [ exp ]` | `NumberText`, value `numeralValue` | `Number.lean` |
| `false`, `null`, `true` | constructors `false_`, `null_`, `true_` of `ValueText` | `Grammar.lean` |
| `value = false / null / true / object / array / number / string` | `ValueText` | `Grammar.lean` |
| `array = begin-array [ value *( value-separator value ) ] end-array` | constructors `arrayEmpty`, `array`; `ElementsText` | `Grammar.lean` |
| `object = begin-object [ member *( value-separator member ) ] end-object`, `member = string name-separator value` | constructors `objectEmpty`, `object`; `MembersText`; `Select` | `Grammar.lean` |
| `JSON-text = ws value ws` | `JsonText`; `IsJsonText` | `Grammar.lean` |

The whitespace of `begin-array = ws %x5B ws` and of the other bracketing productions is placed
exactly as in the ABNF, so that each constructor can be compared with its production by
inspection. The docstring of each constructor quotes the production it formalises.

The number text `[-] I [. F] [e X]` denotes the rational number ±(I + F / 10^|F|) · 10^X, where |F| is
the number of digits of `F` (`numeralValue`). The relation `NumberText L cs d` holds exactly when `cs`
is a number text within the limits `L` and the decimal `d` is that number. For a given text there is
at most one such `d` (`NumberText.unique`, in `JsonSpec.Complete`), so the relation is the graph of a
partial function from texts to decimals; the spellings `1`, `1.0` and `10e-1` denote one decimal. The
sign of a zero has no effect: `-0` denotes the number 0, as `0` does (`numberText_negZero`).

Nothing computes a power of ten whose exponent is taken from the text: `1e10000000000` denotes the
decimal with coefficient 1 and exponent 10000000000. For this reason values contain a `Decimal` and
not a `Rat`. The function that computes the decimal, `Decimal.ofParts`, is proved to give the number
that the text denotes (`Decimal.toRat_ofParts`).

## The grammar of the RFC, transcribed (`Abnf.lean`)

The table above compares relations that also assign values. `Abnf.lean` transcribes the grammar of
the RFC alone, as data: the names of the rules as the RFC spells them, the right-hand side of each in
its order with the line of the RFC beside it (`Abnf.definition`), and the meaning of the notation
according to RFC 5234 (`Abnf.Matches`). The theorem `isJsonText_iff_abnf` (`AbnfEquiv.lean`) says that
`IsJsonText Limits.none cs` holds exactly when the rule `JSON-text` generates `cs`. The rows of the
table have their own theorems: `Abnf.matches_ws`, `Abnf.matches_int`, `Abnf.matches_frac`,
`Abnf.matches_exp`, `Abnf.matches_number`, `Abnf.matches_char`, `Abnf.matches_string`,
`Abnf.matches_value_iff`.

## Escaping (`Chars.lean`)

In §7 the RFC says: "All Unicode characters may be placed within the quotation marks, except for the
characters that MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000
through U+001F)", and "Any character may be escaped." Both are theorems. `MustBeEscaped c` says that
`c` is one of the characters named.

* `unescaped_iff`: a character may stand for itself in a string exactly when it is not one that must
  be escaped. `isUnescaped_iff`: these are the characters of the rule `unescaped`.
* `unicodeEscape_exists`, `unicodeEscape_denotes`: every character has an escape by its code, of six
  characters or, outside the Basic Multilingual Plane, of twelve, and the escape denotes it and
  nothing else (`UnicodeEscape.eq_of_charsText`, in `Determinacy.lean`).
* `CharsText.not_control`: a control character occurs nowhere inside a string.

In particular the solidus `/` may be escaped and need not be (`solidus`). Erratum 5318 to the RFC
would forbid it unescaped; the comment at the head of the last section of `Chars.lean` gives the
reasons for not following it.

## Theorems

* *Modes* (`Weakening.lean`, `Determinacy.lean`). Every strict derivation is a liberal derivation
  (`JsonText.liberal_of_strict`). On a text that has a value in strict mode, every value in liberal
  mode is equivalent to it (`JsonText.liberal_equiv_of_strict`).
* *Limits* (`Weakening.lean`). A JSON text within any limits is a JSON text of RFC 8259 without
  limits (`JsonText.of_limits`, `IsJsonText.of_limits`); `JsonText.weaken` weakens both the mode and
  the limits.
* *Uniqueness* (`Complete.lean`). In strict mode a text denotes at most one value
  (`JsonText.strict_unique_eq`; up to equivalence, `JsonText.strict_unique`). It may have several
  derivations, for the grammar of the RFC is ambiguous in the usual sense: the space of the text ` []`
  belongs to the `ws` of `JSON-text` or to that of `begin-array`. All of them give the same value.
* *Equivalence* (`Value.lean`, `Properties.lean`). `Value.Equiv` is an equivalence
  relation (`Value.Equiv.refl`, `.symm`, `.trans`). The order of the members of an object with distinct names is immaterial (`Value.equiv_of_perm`).
* *Numbers* (`Decimal.lean`, `Number.lean`, `Properties.lean`). Decimals that denote the same number
  are equal (`Decimal.toRat_inj`), and every decimal is denoted by a number text (`exists_numberText`).
* *Interoperability* (`Interoperability.lean`). The RFC's advice on numbers, which is not part of the
  grammar: the integers in [-(2^53)+1, 2^53-1] (`Decimal.IsInteroperableInteger`) are rounded to
  themselves by software that uses IEEE 754 binary64, the double-precision format of the standard for
  floating-point numbers (`Decimal.IsInteroperableInteger.nearest_iff`); `Decimal.InBinary64Range`
  says that a number is not too large for that format.
* *The values that texts denote* (`Properties.lean`). A value is denoted by some text exactly when
  the names within each of its objects, at every depth, are pairwise distinct
  (`Value.NamesDistinct`, `exists_jsonText_iff`); this holds in either mode and within any limits.
* *Whitespace and escapes* (`Properties.lean`). Whitespace around a text does not change its value
  (`JsonText.ws_append`). The function `Char.ofNat`, which the constructors of `CharsText` use, is
  never applied to a number that is not a scalar value (`UEscape.toNat_ofNat`,
  `toNat_ofNat_surrogateVal`).
* *Decidability* (`Decide.lean`, `Sound.lean`, `Complete.lean`). The computable checker `check m L cs`
  returns a value exactly when the text has a derivation, and is proved both sound (`check_sound`) and
  complete (`check_complete`) against the grammar; hence the instances
  `Decidable (IsJsonText L cs)` (`decidableIsJsonText`) and `Decidable (∃ v, JsonText m L cs v)`
  (`decidableExistsJsonText`), with which `by decide` settles a concrete text. The module
  `JsonSpec.Tests` uses them to certify the specification against a standard test suite.
