# `JsonLibVerif`

The verification of the JSON library `JsonLib` of this repository ([`../json_lib`](../json_lib/README.md)) against the
specification `JsonSpec` ([`../json_spec`](../json_spec/README.md)), which formalises
[RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259). It requires both by their relative paths, and Batteries.

## What is proved: `JsonLib` conforms to RFC 8259

[`ChallengeLib.lean`](ChallengeLib.lean) states the main theorems in one short file, without their proofs (`sorry`
stands there on purpose).

`JsonLib.Json.parse` is a JSON parser in the sense of §9 of the RFC (Request for Comments), and
`JsonLib.Json.compress` a JSON generator in the sense of §10. This is proved, with the following declaration of the
choices that the RFC leaves to software (`implDeclaration`, in
[`JsonLibVerif/Definitions.lean`](JsonLibVerif/Definitions.lean)):

| | `JsonLib` |
|---|---|
| limits on numbers | at most `USize.size` digits in a fraction (2^64 on a 64-bit machine); an exponent without minus sign is at most 4300, so `1e4301` is refused, and also `0e4301` |
| limits on size, depth, strings | none; but the compiled parser needs stack for each level of nesting, and fails at a great depth |
| lone surrogates (§8.2) | each is replaced by U+FFFD |
| repeated names (§4) | the last member is kept; names are compared after the replacement |
| numbers | exact, not rounded |
| byte order mark | not ignored: such a text is refused |
| extensions | none |
| what the printer writes | every well-formed datum, with exact numbers, never a repeated name or a lone surrogate |
| not kept, when a text is read and written again | the order of the members, the sign of `-0`, and the form of a number (`1.0` is written as `1`) |

The parser accepts every text within these limits, refuses everything else, and returns what the text says. It does
not tell whether a text that it refuses is not JSON or is beyond a limit: the message names the first problem that the
parser met, and is "exp too large" for `1e4301`, but also for `1e4301x` and `[1e4301`, which are not JSON.
What the printer writes is read in the same way by every conforming parser that takes a `String`, if the text is within
its limits, and up to the rounding of numbers that it declares; the same holds of the bytes of the text and parsers
that take a `ByteArray`. The theorems are
`parse_conforms`, `parse_enforces`, `compress_conforms`, and for bytes `parseBytes_conforms`,
`parseBytes_enforces` and `compressBytes_conforms`, in
[`JsonLibVerif/Theorems.lean`](JsonLibVerif/Theorems.lean); what it means to conform is defined in
[`json_spec/JsonSpec/Spec/Conformance.lean`](../json_spec/JsonSpec/Spec/Conformance.lean). The theorems are about
the functions as they are defined in Lean, not about time, memory or compiled code, and not about the other printer,
`pretty`. Take care: `toString` and string interpolation (`s!"{j}"`) use `pretty`, so they are not verified; to write
JSON with the guarantees stated here, call `compress`.

## What has to be trusted

To know what the main theorems say, read [`JsonLibVerif/Definitions.lean`](JsonLibVerif/Definitions.lean)
(a single file, without theorems) and the definitions of the specification, the directory
[`json_spec/JsonSpec/Spec/`](../json_spec/JsonSpec/Spec). These refer to three short definitions of the
library, in [`json_lib/JsonLib/Basic.lean`](../json_lib/JsonLib/Basic.lean): the types `Json` and
`JsonNumber`, and `JsonNumber.maxExponent`, the bound on exponents that enters the limits of the parser.
The theorems are about the functions
`JsonLib.Json.parse` and `JsonLib.Json.compress`, which need not be read. One function that the
definitions use, `Decimal.normalize`, belongs to the checker of the specification; the theorem
`JsonNumber.toRat_toDecimal` says what it does for the numbers of the library, so it need not be read either.
`JsonLibVerif.Definitions` can be imported without any of the proofs of this package.

## How to check it

```
bash scripts/check_library.sh
```

in this directory checks with `lake comparator` that the package proves exactly the statements of `ChallengeLib.lean`,
with only the axioms `propext`, `Classical.choice` and `Quot.sound`, and has the kernel check the proofs again. It
needs Linux with `bubblewrap`, Python, and the network to fetch Batteries, and works on a temporary copy.

```
lake build
```

in this directory builds `JsonSpec` and `JsonLib`, the module of Batteries that is used, and every module of this
package, and so has Lean check all proofs. No module that is built contains `sorry`, and `native_decide` is not used.
(The corpus theorems of `JsonSpec` are built in `json_spec`.)

## The theorems about values

Beside the theorems on conformance, `JsonLibVerif/Theorems.lean` states the following results about
`JsonLib.Json.parse` and `JsonLib.Json.compress`; their names are in the namespace `Verif`. Conformance is derived
from T1, T2 and T4, and T5 from conformance. T1 says in addition that the returned datum is well-formed, T4 that
members are written in the order of the datum, `compress_numerals` how numbers are written, and `parse_number` which
of the pairs that represent a number the parser returns.

| | Statement |
|---|---|
| **T1** `parse_sound` | whatever the parser accepts is a JSON text within its limits, and the datum returned has the value that the policy `implPolicy` gives to it |
| **T1'** `parse_error_of_not_isJsonText` | the parser rejects every text that is not a JSON text |
| **T2** `parse_ok_of_isJsonText` | the parser accepts every JSON text within its limits |
| **T3** `parse_equiv_of_hasValue` | the parsed datum has *the* value of the text under `implPolicy` |
| **T3'** `parse_equiv_of_strict` | on a text without lone surrogates and repeated names it has the value that every policy gives to the text |
| **T4** `compress_strictText` | the text that the printer writes has, in the strict reading, exactly the value of the datum |
| **T4'** `compress_numerals` | no number is written with a positive exponent |
| **T5** `parse_compress` | printing and parsing back yields an equivalent datum |

**The policy of the library.** RFC 8259 observes that software differs in what it does with a lone
surrogate (§8.2) and with a repeated name (§4). The specification first says what the text contains, which
leaves no choice, and then what a named policy makes of it. The policy of `JsonLib` is
`implPolicy = ⟨.replace, .keepLast⟩`: each lone surrogate is replaced by U+FFFD, and of the members of an
object with the same name the last is kept. Names are compared after the replacement, so that
`{"\uD800": 1, "\uDC00": 2}` is read as an object with one member. T1 therefore determines the value that
the parser returns for every text, up to the order in which the members of an object are listed and the
representation of numbers (`1.0` and `1` are one number and two `JsonNumber`s).

**Bytes.** The parser and the printer work on a `String`. `JsonLibVerif/Theorems/Bytes.lean` states what the
theorems give for bytes in UTF-8 (the 8-bit Unicode Transformation Format), the encoding that §8.1 of the
RFC prescribes. Decoding with `String.fromUTF8?` and then parsing succeeds exactly on the JSON texts within
the limits, and gives the value of the bytes (`parse_sound_bytes`, `parse_ok_of_isJsonBytes`,
`parse_equiv_of_hasValueBytes`). A byte order mark is treated as an error (`not_parse_byteOrderMark`). The
bytes that the printer writes are a JSON text with the value of the datum, without a byte order mark
(`compress_strictBytes`, `compress_not_byteOrderMark`), and reading them gives an equivalent datum,
if the text has at most `USize.size` characters (`parse_compress_bytes`).

The printer theorems hold for every well-formed datum. Lean core's printer, from which JsonLib's
derives, writes some zeros as `0.e-N`, which is not JSON; JsonLib prints them as `0`. See
[`docs/findings/compress-zero-numbers.md`](../docs/findings/compress-zero-numbers.md) at the root
of the repository.

## Modules

| Module | Contents |
|---|---|
| `JsonLibVerif` | The root: imports everything below. |
| `JsonLibVerif.Theorems`, `.Theorems.Bytes` | The main theorems about the parser and the compact printer, for strings and for bytes. |
| `JsonLibVerif.Definitions` | The definitions in which they are stated: the value of a datum (`toValue`), well-formedness (`WF`), the limits and the policy of the library, its declaration and what its data mean (`implDeclaration`, `view`), and the exact number read (`numberOfParts`). |
| `JsonLibVerif.Proofs.*` | The proofs: a calculus of weakest preconditions for `Std.Internal.Parsec` (`.Parsec.*`, usable on its own), the parser (`.Parser.*`), the printer (`.Printer.*`), and conformance derived from them (`.Conformance`). |
| `JsonLibVerif.Tests` | How far the declaration of the library is determined, and that a parser which misreads a name with a lone surrogate does not satisfy T1. |
| `JsonLibVerif.Examples` | Usage examples of the library, checked with `#guard`; see [`JsonLibVerif/Examples/README.md`](JsonLibVerif/Examples/README.md). |

The theorems are in the namespace `Verif`.

## Requiring the package

```toml
[[require]]
name = "JsonLibVerif"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_lib_verif"
rev = "master"
```

A tag may replace the branch name. This brings `JsonSpec`, `JsonLib` and Batteries into the
workspace of the requiring project.
