# `JsonSpec`

The specification of JSON according to [RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259)
(Request for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"),
independent of any implementation. The package has no dependencies: it imports only Lean core.

The theorems about the library `JsonLib` (in the sibling package `JsonLibVerif`) are stated in
terms of the definitions here, so they mean what is intended exactly when these definitions render
the RFC faithfully. **The file to compare with the RFC is
[`JsonSpec/Spec/Rfc8259.lean`](JsonSpec/Spec/Rfc8259.lean)**: it contains the grammar of the RFC, rule by rule, and
beside each rule what it means. The definitions are explained in
[`JsonSpec/README.md`](JsonSpec/README.md), and tested against the JSONTestSuite corpus and by
examples of contents and values, below. [`RFC8259-COVERAGE.md`](RFC8259-COVERAGE.md) goes through the RFC
statement by statement and says which are formalised and which are not yet.

## What it says, in two steps

**What a text says.** To every JSON text the specification assigns exactly one `Content`: null, a
Boolean, a number, a string as the sequence of its UTF-16 code units, an array, or an object with all
its members in the order of the text. (UTF-16 is the 16-bit Unicode Transformation Format; the RFC
refers to its code units in §7, §8.2 and §8.3.) A lone surrogate such as `"\uDEAD"` and a repeated name
are part of the content. `JsonText cs c` states that the text `cs` says `c`, and `JsonText.unique` that it says nothing else.

**What software makes of it.** The RFC observes that software differs in what it does with a lone
surrogate (§8.2) and with a repeated name (§4). A `Policy` names the choice, and turns a content into an
ordinary `Value`, with strings of characters and distinct names, or refuses it:

| | |
|---|---|
| lone surrogates | `reject`, or `replace` each by U+FFFD |
| repeated names | `reject`, `keepFirst` or `keepLast` |

`HasValue p cs v` states that the text `cs` has the value `v` under the policy `p`. The *strict reading*
`StrictText` is the policy that rejects both; on a text that has a value there all policies agree
(`StrictText.hasValue`). This is a statement about policies: software may still differ on the numbers of
such a text (`JsonSpec.Related.Interoperability`), or refuse it for its size or depth.

Software that reports every member, and lone surrogates as they are, returns the content itself. Some
widely used software is neither the one nor the other: `JSON.parse` of JavaScript and the module `json`
of Python keep lone surrogates, but only the last of the members with the same name. No `Policy`
describes them, since the strings of a `Value` consist of characters; a `Treatment` does, which makes the
same choices on the `Content` (below).

Strings are interpreted before names are compared, so that the names of a value are always distinct. This
has a consequence to be aware of: the names of `{"\uD800": 1, "\uDC00": 2}` differ, but both become
U+FFFD when surrogates are replaced, and then the policy for repeated names decides. With `keepLast` a
member is lost although no name is repeated in the text. See the head of `JsonSpec/Spec/Policy.lean`.

**What bytes say.** A text is a sequence of characters; what is stored or transmitted is a sequence of
bytes, which "MUST be encoded using UTF-8" (§8.1; UTF-8 is the 8-bit Unicode Transformation Format).
`JsonBytes bs c` states that the bytes `bs` are the encoding of a text that says `c`, and `HasValueBytes`
and `StrictBytes` are the corresponding notions for values. Every sequence of bytes says at most one thing
(`JsonBytes.unique`), and bytes that are not valid UTF-8 say nothing. For a Lean `String` it makes no
difference whether one speaks of its characters or of its bytes (`jsonBytes_toByteArray`). No JSON text
begins with a byte order mark; what a parser reads that ignores one, as the RFC permits, is
`JsonBytesIgnoringMark`.

**What a parser and a generator are.** `Parser.Conforms P view parse` states that the function `parse` is a
parser in the sense of §9, and `Generator.Conforms` that a function is a generator in the sense of §10. `P`
is the declaration of the parser: its limits (`Limits`), what it does with lone surrogates and
repeated names (`Treatment`), how it rounds numbers, whether it ignores a byte order mark, and its extensions.
A parser that declares nothing accepts every JSON text and nothing else, and returns all that the text says,
with exact numbers. A limit is a promise to accept what is within it; a parser may go beyond, but what it returns
has to be right there too. (That it refuses what is beyond is a separate statement, `Parser.Enforces`.) `view`
says what the data that it returns mean, and a reader has to judge whether this is what users can read from
them. An extension is usually declared by the JSON text as which an input is read (`readsAs`); then all other
choices apply to that text. Any other extension is declared freely, and has to be read with care.

A generator writes neither lone surrogates nor repeated names unless it declares another `Treatment`, and may
declare a rounding if its data are themselves rounded. Rounding to the format binary64, the type `double` of most
languages, is defined as `RoundsToBinary64` (in `JsonSpec/Related/Interoperability.lean`).

Two parsers with the same declaration agree (`Parser.Conforms.agree`). If a parser that refuses lone surrogates
and repeated names accepts a JSON text, every other conforming parser that accepts it reads it in the same way,
up to rounding (`Parser.Conforms.agree_of_strict`). What a generator writes is read back as the same datum (`roundTrip`).

## What a reader must trust

**The directory [`JsonSpec/Spec/`](JsonSpec/Spec), and nothing else.** It holds the definitions of the
specification with their explanations, about 1300 lines, of which some 500 are Lean and the rest
comments, and no theorems. Read its ten files in this order, which
[`JsonSpec/Spec.lean`](JsonSpec/Spec.lean) also gives; each uses only files that precede it. The file to compare
with the RFC is the fourth, `Rfc8259.lean`. Some theorems about the
specification compare it with definitions of [`JsonSpec/Related/`](JsonSpec/Related), and say so.

| | File | Contents |
|---|---|---|
| *What a text says* | | |
| 1 | [`Decimal.lean`](JsonSpec/Spec/Decimal.lean) | Decimal numbers in lowest terms. |
| 2 | [`Utf16.lean`](JsonSpec/Spec/Utf16.lean) | UTF-16 code units: those of a character, and the characters that a sequence of them encodes, with the lone surrogates marked. |
| 3 | [`Content.lean`](JsonSpec/Spec/Content.lean) | The type of what a text says. |
| 4 | [`Rfc8259.lean`](JsonSpec/Spec/Rfc8259.lean) | **The grammar of the RFC, line by line, and beside each rule what it means**: `JsonText`, `IsJsonText`. |
| *What software makes of it* | | |
| 5 | [`Value.lean`](JsonSpec/Spec/Value.lean) | Ordinary JSON values, and their equivalence `Value.Equiv`. |
| 6 | [`Policy.lean`](JsonSpec/Spec/Policy.lean) | The policies on lone surrogates and repeated names; `HasValue`, `StrictText`. |
| *What bytes say* | | |
| 7 | [`Bytes.lean`](JsonSpec/Spec/Bytes.lean) | The encoding in UTF-8, by the table of RFC 3629, and the byte order mark: `JsonBytes`, `HasValueBytes`. Lean's own definition of UTF-8 is proved equal to it and need not be read. |
| *What parsers and generators are* | | |
| 8 | [`Treatment.lean`](JsonSpec/Spec/Treatment.lean) | What software returns for a text, as a content: `Treatment`, `Content.Matches`. |
| 9 | [`Limits.lean`](JsonSpec/Spec/Limits.lean) | The limits that an implementation may set, and the parts of a number (`NumberParts`), by which they can be stated. |
| 10 | [`Conformance.lean`](JsonSpec/Spec/Conformance.lean) | `Parser.Conforms`, `Parser.Enforces` and `Generator.Conforms`. |

No proof can show that the definitions say what the RFC says; a reader has to compare the two. In
`Rfc8259.lean` each rule is quoted from the RFC, with the same rule in the notation of the file below it, and after
an arrow its meaning. The proofs and the reference checker need not be read: they are checked by Lean, whose kernel, with the three axioms
named below, is trusted throughout.

**Other ways to check it.** The directory [`JsonSpec/Related/`](JsonSpec/Related) holds further definitions,
also without theorems, which no definition of the specification uses
([`JsonSpec/Related.lean`](JsonSpec/Related.lean) describes them):

* `Abnf.lean` is a second transcription of the grammar of the RFC, which is in Augmented Backus–Naur Form
  (ABNF, RFC 5234). It has no meanings. It is a check on the first and need not be read:
  `isJsonText_iff_abnf` proves that both admit the same texts, so that the meanings do not change which are valid.
* `StrictReading.lean` describes the strict reading without policies. A reader who needs no other may read it
  in place of `Policy.lean`, since `strictText_iff` proves that the two agree.
* `Strings.lean` states what the prose of the RFC says about escaping and about comparing strings.
* `Utf8.lean` transcribes the grammar that RFC 3629 gives for valid UTF-8. For the question which bytes are
  valid a reader may compare it with that RFC instead of the function `utf8`, since `Rfc3629.utf8Octets_iff`
  proves that the two agree.
* `Numerals.lean` lists the numbers that a content contains. The limits on numbers use a function that finds them
  in the text, `numerals`, and `numerals_denote` proves that it finds exactly these.
* `Interoperability.lean` is advice of the RFC on numbers, not part of the grammar. It also defines
  `RoundsToBinary64`, which has to be read if a parser or a generator names it in its declaration.

## Modules

| Module | Contents |
|---|---|
| `JsonSpec` | The root: imports every module below except the tests. |
| `JsonSpec.Spec`, `JsonSpec.Spec.*` | The definitions of the specification, listed above. |
| `JsonSpec.Related`, `JsonSpec.Related.*` | Definitions beside it: second views, and advice. |
| `JsonSpec.Relations.*` | The grammar once more, as inductive relations that carry limits on numbers (`JsonTextWithin`): a tool for proofs about parsers and printers, proved to say the same as the specification. |
| `JsonSpec.Theorems` | **The main theorems**, stated and explained. |
| `JsonSpec.Checker.Decide` | The reference checker: `JsonSpec.check` computes the content of a text and `JsonSpec.evaluate` its value under a policy, by structurally recursive functions that the kernel can evaluate. |
| `JsonSpec.Checker.Bytes` | The reference checker for bytes: `JsonSpec.checkBytes` and `JsonSpec.evaluateBytes`. |
| `JsonSpec.Checker.Conformance` | Reference parsers for characters and for bytes, `JsonSpec.referenceParse` and `JsonSpec.referenceParseBytes`, for any limits and any treatment. |
| `JsonSpec.Checker.Decimal`, `.Instances` | The decimal of a number text, computed; the conditions of the grammar, decided. |
| `JsonSpec.Proofs.Decimal`, `.Number`, `.Utf16`, `.Chars`, `.Value` | Proofs about the definitions of the files with these names. |
| `JsonSpec.Proofs.Weakening` | Every derivation within limits holds within weaker limits. |
| `JsonSpec.Proofs.Sound`, `.Complete` | The checker is sound and complete for the relations, within any limits on numbers; a text says one thing. |
| `JsonSpec.Proofs.Rfc8259` | The relations say the same as the grammar of the specification; that grammar, without its meanings, is the one of `Abnf.lean`, rule for rule. |
| `JsonSpec.Proofs.Texts` | The same theorems for the specification: a text says one thing and has at most one value under each policy, which characters may be escaped, the checker is right; whence the `Decidable` instances. |
| `JsonSpec.Proofs.Bytes` | The checker for bytes is sound and complete; a sequence of bytes says at most one thing; bytes compared with characters; the byte order mark. |
| `JsonSpec.Proofs.Numerals` | The numbers found in a text are those that it contains; the limits that the relations carry are limits of the specification. |
| `JsonSpec.Proofs.Conformance` | Parsers with the same declaration agree, and all agree with a strict one; writing and then reading gives the datum back, and reading and then writing a text that says the same; data read as values; a parser or a generator for strings, used with a decoder or an encoder, conforms for bytes in a `ByteArray`; every declaration can be satisfied, and the reference parsers conform. |
| `JsonSpec.Proofs.Binary64` | Rounding to binary64 gives exactly one number within the range. |
| `JsonSpec.Proofs.Utf8` | The definition of UTF-8 agrees with that of Lean core and with the grammar of RFC 3629 §4. |
| `JsonSpec.Proofs.AbnfEquiv` | The relations admit exactly the texts of the grammar as `Abnf.lean` transcribes it. |
| `JsonSpec.Proofs.Properties` | Theorems that test the definitions against expectation: every content is said by a text, which values texts have, the strict reading, the agreement of the policies, the order of members, whitespace. |
| `JsonSpec.Proofs.Interoperability` | Interoperable integers are rounded to themselves; the predicates on numbers are decidable. |
| `JsonSpec.Proofs.Lemmas` | Further lemmas about whitespace, used by the proofs about a parser. |
| `JsonSpec.Tests` | The JSONTestSuite corpus: one theorem per file, generated by a command and proved by `decide`, in sixteen parts; examples giving the contents and values of particular texts, written as strings (`.Values`) or as bytes (`.ByteValues`), the checker on small texts (`.Checker`), a few derivations (`.Derivations`), and parsers and generators that conform and others that do not (`.Conformance`); see [`JsonSpec/Tests/README.md`](JsonSpec/Tests/README.md). |

The Lean namespace is `JsonSpec`; the corpus theorems are in `JsonSpec.Tests`. All the theorems
depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The corpus

The directory `JsonSpec/Tests/corpus/` is the `test_parsing` directory of the JSONTestSuite,
fetched by `scripts/fetch_json_test_suite.sh`. For every tested file a theorem states that its
bytes are, or are not, a JSON text encoded in UTF-8, and is proved by `decide`, which
evaluates the checker in the kernel. The theorems are divided over sixteen modules, three hundred
and thirty-six in all, assembled into the summary theorems `JsonSpec.Tests.all_cases` and
`JsonSpec.Tests.all_cases_strict`. One file, five hundred nested arrays, needs 16.5 GB of memory;
its two theorems are in `JsonSpec.Tests.Deep`, which nothing imports and which is built on
demand with

```
lake build JsonSpec.Tests.Deep
```

## Building

```
lake build
```

inside this directory builds the specification, the proofs about the checker and the sixteen
corpus modules (each needs under 2 GB of memory; on a machine with many cores and little memory
they may be built one at a time by name, as `lake build JsonSpec.Tests.Part1`).

## Requiring the package

```toml
[[require]]
name = "JsonSpec"
git = "https://github.com/faenuccio/lean_json_verif"
subDir = "json_spec"
rev = "master"
```

(a tag may replace the branch name), then `import JsonSpec` for the definitions, the checker and the
theorems, or `import JsonSpec.Spec` for the definitions alone, without the checker and the proofs. This
brings no other package into the workspace of the requiring project, and does not build the corpus
theorems, which the root module does not import.
