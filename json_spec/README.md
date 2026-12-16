# `JsonSpec`

The specification of JSON according to [RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259)
(Request for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"),
independent of any implementation. The package has no dependencies: it imports only Lean core.

The theorems about the library `JsonLib` (in the sibling package `JsonLibVerif`) are stated in
terms of the definitions here, so they mean what is intended exactly when these definitions render
the RFC faithfully. The definitions are compared with the productions of the RFC in
[`JsonSpec/README.md`](JsonSpec/README.md), and tested against the JSONTestSuite corpus and by
examples of contents and values, below. [`RFC8259-COVERAGE.md`](RFC8259-COVERAGE.md) goes through the RFC
statement by statement and says which are formalised and which are not yet.

## What it says, in two steps

**What a text says.** To every JSON text the specification assigns exactly one `Content`: null, a
Boolean, a number, a string as the sequence of its UTF-16 code units, an array, or an object with all
its members in the order of the text. (UTF-16 is the 16-bit Unicode Transformation Format; the RFC
refers to its code units in §7, §8.2 and §8.3.) A lone surrogate such as `"\uDEAD"` and a repeated name
are part of the content. `JsonText L cs c` states that the text `cs` says `c`, within the limits `L` on
numbers, and `JsonText.unique` that it says nothing else.

**What software makes of it.** The RFC observes that software differs in what it does with a lone
surrogate (§8.2) and with a repeated name (§4). A `Policy` names the choice, and turns a content into an
ordinary `Value`, with strings of characters and distinct names, or refuses it:

| | |
|---|---|
| lone surrogates | `reject`, or `replace` each by U+FFFD |
| repeated names | `reject`, `keepFirst` or `keepLast` |

`HasValue p L cs v` states that the text `cs` has the value `v` under the policy `p`. The *strict reading*
`StrictText` is the policy that rejects both; on a text that has a value there all policies agree
(`StrictText.hasValue`). This is a statement about policies: software may still differ on the numbers of
such a text (`JsonSpec.Interoperability`), or refuse it for its size or depth.

Software that reports every member, and lone surrogates as they are, returns the content itself. Some
widely used software is neither the one nor the other: `JSON.parse` of JavaScript and the module `json`
of Python keep lone surrogates, but only the last of the members with the same name. No `Policy`
describes them, since the strings of a `Value` consist of characters; they can be described as another
function of the `Content`.

Strings are interpreted before names are compared, so that the names of a value are always distinct. This
has a consequence to be aware of: the names of `{"\uD800": 1, "\uDC00": 2}` differ, but both become
U+FFFD when surrogates are replaced, and then the policy for repeated names decides. With `keepLast` a
member is lost although no name is repeated in the text. See the head of `JsonSpec/Policy.lean`.

**What bytes say.** A text is a sequence of characters; what is stored or transmitted is a sequence of
bytes, which "MUST be encoded using UTF-8" (§8.1; UTF-8 is the 8-bit Unicode Transformation Format).
`JsonBytes L bs c` states that the bytes `bs` are the encoding of a text that says `c`, and `HasValueBytes`
and `StrictBytes` are the corresponding notions for values. Every sequence of bytes says at most one thing
(`JsonBytes.unique`), and bytes that are not valid UTF-8 say nothing. For a Lean `String` it makes no
difference whether one speaks of its characters or of its bytes (`jsonBytes_toByteArray`). No JSON text
begins with a byte order mark; what a parser reads that ignores one, as the RFC permits, is
`JsonBytesIgnoringMark`.

## What a reader must trust

* *For what a text says*: the definitions in `JsonSpec.Content`, `JsonSpec.Utf16` (`utf16`),
  `JsonSpec.Chars`, `JsonSpec.Number`, `JsonSpec.Decimal`, `JsonSpec.Grammar` and `JsonSpec.Basic` (the
  limits).
* *For the values*: in addition those in `JsonSpec.Value`, `JsonSpec.Policy` and the rest of
  `JsonSpec.Utf16` (`characters`). A reader who needs the strict reading only may read `strictText_iff`
  instead of the policies: the strict value of a text is `v` exactly when the text says `v`, with its
  strings in UTF-16, and the names in `v` are distinct. This route needs `Value` and `names`
  (`JsonSpec.Value`), `utf16String`, and from `JsonSpec.Properties` `Value.content` with
  `Value.contents` and `Value.memberContents`, and `Value.NamesDistinct`.
* *For bytes*: in addition `JsonSpec.Bytes`, which defines UTF-8 by the table of RFC 3629 (`utf8`,
  `utf8String`). Lean's own definition of UTF-8 is proved equal to it and need not be read.

The head of each file says which of its definitions have to be read; the theorems may be skipped. No proof
can show that the definitions say what the RFC says; a reader has to compare the two. The relations follow
the rules of the RFC one by one, with the meaning of each alternative beside it. For the question which
texts are admitted the comparison may be made with `JsonSpec.Abnf` instead, a literal transcription of the
grammar of the RFC, since `isJsonText_iff_abnf` proves that it admits the same texts.

For numbers this comes to the grammar (`IsDigit`, `IsDigit19`, `IntText`, `FracText`,
`ExpText`, `NumberText`) with its limits (`Limits.within`), the number that a numeral expresses,
±(I + F / 10^|F|) · 10^X (`digitVal`, `digitsVal`, `numeralValue`), and the number that
a `Decimal` stands for, coefficient · 10^exponent (`Decimal.toRat`). How a decimal is computed from a
text (`Decimal.normalize`, `Decimal.ofParts`) is proved right and need not be read.

Nothing else need be read in order to believe the theorems: not the proofs, including those in the
modules above, and not the reference checker (`JsonSpec.check` and `JsonSpec.evaluate`, in
`JsonSpec.Decide`), which is proved sound and complete. They are checked by Lean, whose kernel, with
the three axioms named below, is trusted throughout.

## Modules

| Module | Contents |
|---|---|
| `JsonSpec` | The root: imports every module below except the corpus theorems. |
| `JsonSpec.Basic` | The parameter of the grammar: the limits on numbers. |
| `JsonSpec.Decimal` | Decimal numbers in lowest terms: equal numbers are equal decimals. |
| `JsonSpec.Utf16` | UTF-16 code units: those of a character, and the characters that a sequence of them encodes, with the lone surrogates marked. |
| `JsonSpec.Content` | What a JSON text says. |
| `JsonSpec.Chars`, `JsonSpec.Number`, `JsonSpec.Grammar` | The grammar of RFC 8259 as relations between texts and what they say: strings, numbers, values and `JsonText`, `IsJsonText`. `JsonSpec.Chars` also states which characters may be escaped and which must be, and how strings are compared (§8.3). |
| `JsonSpec.Value` | Ordinary JSON values, and their equivalence `Value.Equiv`. |
| `JsonSpec.Policy` | The policies on lone surrogates and repeated names, which turn a content into a value; `HasValue`, `StrictText`. |
| `JsonSpec.Bytes` | JSON texts as sequences of bytes: UTF-8, `JsonBytes`, and the byte order mark. |
| `JsonSpec.Utf8Properties` | The definition of UTF-8 agrees with that of Lean core and with the grammar of RFC 3629 §4. |
| `JsonSpec.BytesDecide`, `JsonSpec.BytesProperties` | The reference checker for bytes, `JsonSpec.checkBytes` and `JsonSpec.evaluateBytes`, with the proof that it is sound and complete; a sequence of bytes says at most one thing; bytes compared with characters; the byte order mark. |
| `JsonSpec.Abnf`, `JsonSpec.AbnfEquiv` | The grammar of the RFC transcribed as it stands, in Augmented Backus–Naur Form (ABNF, RFC 5234), and the proof that the relations admit exactly its texts. |
| `JsonSpec.Weakening` | Every derivation within limits holds within weaker limits. |
| `JsonSpec.Decide` | The reference checker: `JsonSpec.check` computes the content of a text and `JsonSpec.evaluate` its value under a policy, by structurally recursive functions that the kernel can evaluate. |
| `JsonSpec.Sound`, `JsonSpec.Complete` | The checker is sound and complete; whence the `Decidable` instances, and the theorems that a text says one thing and has at most one value under each policy. |
| `JsonSpec.Properties` | Theorems that test the definitions against expectation: every content is said by a text, which values texts have, the strict reading, the agreement of the policies, the order of members, whitespace. |
| `JsonSpec.Lemmas` | Further lemmas about whitespace, used by the proofs about a parser. |
| `JsonSpec.Interoperability` | Advice of the RFC, not part of the grammar: the integers on which implementations agree, and the range and rounding of IEEE 754 binary64 (double precision) numbers. |
| `JsonSpec.Derivations` | A few example derivations, checked at compile time. |
| `JsonSpec.Tests` | The JSONTestSuite corpus: one theorem per file, generated by a command and proved by `decide`, in sixteen parts, and examples giving the contents and values of particular texts, written as strings (`JsonSpec.Tests.Values`) or as bytes (`JsonSpec.Tests.ByteValues`); see [`JsonSpec/Tests/README.md`](JsonSpec/Tests/README.md). |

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

(a tag may replace the branch name), then `import JsonSpec`. This brings no other package into
the workspace of the requiring project, and does not build the corpus theorems, which the root
module does not import.
