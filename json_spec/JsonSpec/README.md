# `JsonLib.Grammar`: the inherent notion of JSON according to RFC 8259

These modules (`JsonLib.Grammar.*` of the package `JsonLib`, opt-in: `import JsonLib.Grammar`)
formalise the grammar of [RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259) and the
values that JSON texts denote. They do not depend on any implementation of a parser or a printer;
in particular they do not import `Lean.Data.Json`. The Lean namespace is `Grammar`. The proofs
that the checker of `Decide.lean` is sound and complete are in the verification package
`JsonLibVerif` of this repository (modules `JsonLibVerif.Grammar.Sound` and
`JsonLibVerif.Grammar.Complete`), as are the example derivations (`JsonLibVerif.Grammar.Examples`).

## Setting

A JSON text is a finite sequence of Unicode scalar values, modelled as `List Char`. (RFC 8259
§8.1 prescribes the UTF-8 encoding for interchange; the encoding is outside the grammar. A Lean
`String` is by construction a valid UTF-8 encoding of the sequence `s.toList`.)

A JSON value is an element of the inductive type `Value` (file `Value.lean`): `null`, a
Boolean, a number, a string, an array (a list of values), or an object (a list of name/value
pairs). Numbers are represented exactly by decimals `⟨mantissa, scale⟩` denoting
`mantissa · 10^(−scale)`; two decimals are equivalent (`Decimal.Equiv`) when they denote the same
rational number. Two values are equivalent (`Value.Equiv`) when they agree up to `Decimal.Equiv`
on numbers, element by element on arrays, and as finite maps from names to values on objects
(RFC 8259 §4: "An object is an unordered collection of zero or more name/value pairs").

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

(§6) "An implementation may set limits on the range and precision of numbers accepted." Every
relation also carries `Limits`: an optional bound `maxExp` on the value of an exponent part
without minus sign, and an optional bound `maxFrac` on the number of digits of a fraction part.
`Limits.none` imposes no limit and yields the grammar of the RFC itself.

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
| `number = [ minus ] int [ frac ] [ exp ]` | `NumberText`, value `Decimal.ofParts` | `Number.lean` |
| `false`, `null`, `true` | constructors `false_`, `null_`, `true_` of `ValueText` | `Grammar.lean` |
| `value = false / null / true / object / array / number / string` | `ValueText` | `Grammar.lean` |
| `array = begin-array [ value *( value-separator value ) ] end-array` | constructors `arrayEmpty`, `array`; `ElementsText` | `Grammar.lean` |
| `object = begin-object [ member *( value-separator member ) ] end-object`, `member = string name-separator value` | constructors `objectEmpty`, `object`; `MembersText`; `Select` | `Grammar.lean` |
| `JSON-text = ws value ws` | `JsonText`; `IsJsonText` | `Grammar.lean` |

The whitespace of `begin-array = ws %x5B ws` and of the other bracketing productions is placed
exactly as in the ABNF, so that each constructor can be compared with its production by
inspection. The docstring of each constructor quotes the production it formalises.

The denotation of a number text `[-] I [. F] [e ±X]` is the decimal with mantissa
`±(digits of I followed by those of F)` and scale `|F|`, shifted by the exponent (`e−X`
increases the scale by `X`; `e+X` with `X ≤ |F|` decreases it by `X`; `e+X` with `X > |F|`
multiplies the mantissa by `10^(X − |F|)` and makes the scale `0`). Any other representative
differs from this one by `Decimal.Equiv` only. The relation `NumberText L cs d` thus holds exactly when
`cs` is a number text within the limits `L` and `d` is that representative; for a given text
there is at most one such `d` (`NumberText.unique`, in `JsonLibVerif.Grammar.Complete`), so the relation is
the graph of a partial function from texts to decimals.

## Theorems (`Value.lean`, `Weakening.lean`, and the package `JsonLibVerif`)

* **S0** (`JsonText.liberal_of_strict`). Every strict derivation is a liberal derivation.
* **S1** (`JsonText.strict_unique`, `JsonText.strict_unique_eq`, in `JsonLibVerif.Grammar.Complete`). The
  strict grammar is unambiguous: two strict derivations of the same text denote the same value,
  up to `Value.Equiv`, and in fact equal values.
* **S2** (`Value.Equiv.refl`, `.symm`, `.trans`; `Decimal.Equiv.refl`, `.symm`, `.trans`).
  `Value.Equiv` and `Decimal.Equiv` are equivalence relations.
* **S4** (`JsonText.of_limits`, `IsJsonText.of_limits`). A JSON text within any limits is a JSON
  text of RFC 8259 without limits; more generally `JsonText.weaken` weakens both the mode and
  the limits.
* **S5** (`check`, `check_sound`, `check_complete`, `decidableIsJsonText`,
  `decidableExistsJsonText`; the checker in `Decide.lean`, the rest in `JsonLibVerif.Grammar.Sound`
  and `JsonLibVerif.Grammar.Complete`).
  Validity is decidable. The computable checker `check m L cs` returns a value exactly when the
  text has a derivation, and is proved both sound and complete against the grammar; hence the
  instances `Decidable (IsJsonText L cs)` and `Decidable (∃ v, JsonText m L cs v)`, with which
  `by decide` settles a concrete text. The module `JsonLibVerif.SpecTests` uses them to certify the
  specification against a standard test suite. S1 is a corollary of completeness.

Not yet proved: **S3** (every value with pairwise distinct object names is denoted by some text).
It is not needed for the theorems about the implementation.
