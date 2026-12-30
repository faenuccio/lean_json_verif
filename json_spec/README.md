# `JsonSpec`

The specification of JSON according to [RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259)
(Request for Comments 8259, "The JavaScript Object Notation (JSON) Data Interchange Format"),
independent of any implementation, and of the standards built on it:

| RFC | Title | The file to compare with the RFC | Coverage |
|---|---|---|---|
| [8259](https://www.rfc-editor.org/rfc/rfc8259) | The JavaScript Object Notation (JSON) Data Interchange Format | [`Spec/Rfc8259.lean`](JsonSpec/Spec/Rfc8259.lean) | [`RFC8259-COVERAGE.md`](RFC8259-COVERAGE.md) |
| [6901](https://www.rfc-editor.org/rfc/rfc6901) | JavaScript Object Notation (JSON) Pointer | [`Spec/Rfc6901.lean`](JsonSpec/Spec/Rfc6901.lean) | [`RFC6901-COVERAGE.md`](RFC6901-COVERAGE.md) |
| [8785](https://www.rfc-editor.org/rfc/rfc8785) | JSON Canonicalization Scheme (JCS) | [`Spec/Rfc8785.lean`](JsonSpec/Spec/Rfc8785.lean) | [`RFC8785-COVERAGE.md`](RFC8785-COVERAGE.md) |
| [7396](https://www.rfc-editor.org/rfc/rfc7396) | JSON Merge Patch | [`Spec/Rfc7396.lean`](JsonSpec/Spec/Rfc7396.lean) | [`RFC7396-COVERAGE.md`](RFC7396-COVERAGE.md) |

Both grammars are written in one reading of ABNF (Augmented Backus–Naur Form, [RFC 5234](https://www.rfc-editor.org/rfc/rfc5234)),
[`Spec/Rfc5234.lean`](JsonSpec/Spec/Rfc5234.lean). Unlike RFC 8259, RFC 6901 has no separate transcription of its grammar
without meanings; its grammar is checked against the prose of the RFC (`text`, `encode`, `decode`) and, for
`array-index`, against `toString`. RFC 8785 has no grammar: it is stated as rules beside its prose, and the text of a
number by the steps of ECMA-262 §7.1.12.1 (10th edition, with its Note 2), as a property of the digits rather than a
method to find them. RFC 7396 has no grammar either: its function `MergePatch`, in pseudocode, is transcribed line by line
as a Lean function on values. The package has no dependencies: it imports only Lean core.

## What is proved

[`ChallengeSpec.lean`](ChallengeSpec.lean) states the main theorems, each with a sentence in plain words and without
its proof (`sorry` stands there on purpose). Among them: a JSON text says exactly one thing; the texts are those of a
second transcription of the grammar, without meanings; the checker is right; parsers that conform to the RFC with the
same declaration of their choices agree on the texts that both accept, if the rounding that they declare leaves no
choice; on the texts that both accept, every conforming parser agrees, up to rounding, with one that refuses lone
surrogates and repeated names; what a generator writes that conforms without declaring anything is read back as the same
datum, up to rounding, by every conforming parser for the same form of text within whose limits it is. For JSON Pointer: the
texts of its grammar are exactly the encoded tokens, so that a text has one list of tokens; the decoding of the RFC gives
their meaning; the evaluation has one result, which does not depend on the declared choice for names that are not unique
where names are distinct. For the JSON Canonicalization Scheme: a number has at most one text, and the binary64 numbers
are exactly those that have one; a value has at most one canonical text, and has one exactly when it is data for the RFC
(no repeated names, binary64 numbers); computable functions find both; the order of §3.2.3 is the lexicographic order on
UTF-16 code units. For JSON Merge Patch: a patch that is no object replaces the target; member by member, a `null` removes
and any other value is merged; a patch cannot set a member to `null`; the order of the members of the result is the one
declared; distinct names stay distinct; a patch applied twice gives what it gives once.
[`JsonSpec/Theorems.lean`](JsonSpec/Theorems.lean)
states these and further theorems with their proofs.

## What has to be trusted

**The directory [`JsonSpec/Spec/`](JsonSpec/Spec).** Nothing else in this package enters the meaning of `Spec`. But a
theorem that a program conforms has to be read with two things that the program supplies: its *declaration*, with what
it names (such as `RoundsToBinary64`, in `Related/`), and its *view*, which says what its data mean. The directory holds
the definitions, about 2250 lines, of which some 810 are Lean and the rest comments, and no theorems. No proof can show that they say what the
RFCs say; a reader has to compare the two. **The files to compare with the RFCs are
[`Rfc8259.lean`](JsonSpec/Spec/Rfc8259.lean), [`Rfc6901.lean`](JsonSpec/Spec/Rfc6901.lean),
[`Rfc8785.lean`](JsonSpec/Spec/Rfc8785.lean) and [`Rfc7396.lean`](JsonSpec/Spec/Rfc7396.lean)**: each quotes each rule of
its grammar, each statement of its prose, or each line of its pseudocode, with
the same rule in Lean below it and its meaning beside it. Each file uses only files that precede it in
this table:

| | File | Contents |
|---|---|---|
| *What a text says* | | |
| 1 | [`Decimal.lean`](JsonSpec/Spec/Decimal.lean) | Decimal numbers in lowest terms. |
| 2 | [`Utf16.lean`](JsonSpec/Spec/Utf16.lean) | UTF-16 code units: those of a character, and the characters that a sequence of them encodes, with the lone surrogates marked. |
| 3 | [`Content.lean`](JsonSpec/Spec/Content.lean) | The type of what a text says. |
| 4 | [`Rfc5234.lean`](JsonSpec/Spec/Rfc5234.lean) | The notation of ABNF (RFC 5234) that the grammars use, and which texts match it: `Rfc5234.Element`, `Rfc5234.Matches`. |
| 5 | [`Rfc8259.lean`](JsonSpec/Spec/Rfc8259.lean) | **The grammar of RFC 8259, line by line, and beside each rule what it means**: `JsonText`, `IsJsonText`. |
| *What software makes of it* | | |
| 6 | [`Value.lean`](JsonSpec/Spec/Value.lean) | Ordinary JSON values, and their equivalence `Value.Equiv`. |
| 7 | [`Policy.lean`](JsonSpec/Spec/Policy.lean) | The policies on lone surrogates and repeated names; `HasValue`, `StrictText`. |
| *What bytes say* | | |
| 8 | [`Bytes.lean`](JsonSpec/Spec/Bytes.lean) | The encoding in UTF-8, by the table of RFC 3629, and the byte order mark: `JsonBytes`, `HasValueBytes`. Lean's own definition of UTF-8 is proved equal to it and need not be read. |
| *What parsers and generators are* | | |
| 9 | [`Treatment.lean`](JsonSpec/Spec/Treatment.lean) | What software returns for a text, as a content: `Treatment`, `Content.Matches`. |
| 10 | [`Limits.lean`](JsonSpec/Spec/Limits.lean) | The limits that an implementation may set, and the parts of a number (`NumberParts`), by which they can be stated. |
| 11 | [`Conformance.lean`](JsonSpec/Spec/Conformance.lean) | `Parser.Conforms`, `Parser.Enforces` and `Generator.Conforms`. |
| *Standards built on JSON* | | |
| 12 | [`Rfc6901.lean`](JsonSpec/Spec/Rfc6901.lean) | **JSON Pointer (RFC 6901)**: its grammar, line by line, with the meaning of each rule; the escapes; the evaluation of a pointer on a `Content`, with the declared choice for names that are not unique: `JsonPointer`, `Rfc6901.Evaluates`, `PointerRefers`. |
| 13 | [`Binary64.lean`](JsonSpec/Spec/Binary64.lean) | The finite binary64 numbers of IEEE 754, as rationals, and rounding to the nearest, ties to even: `IsBinary64`, `RatRoundsToBinary64`, `RoundsToBinary64`. |
| 14 | [`Rfc8785.lean`](JsonSpec/Spec/Rfc8785.lean) | **The JSON Canonicalization Scheme (RFC 8785)**: its input (I-JSON, RFC 7493), the escapes of strings, the text of a number by ECMA-262 §7.1.12.1 with Note 2, the order of names on UTF-16 code units, and the canonical text and bytes: `Rfc8785.InputData`, `Rfc8785.NumberText`, `Rfc8785.Canonical`, `Rfc8785.Canonicalizes`. |
| 15 | [`Rfc7396.lean`](JsonSpec/Spec/Rfc7396.lean) | **JSON Merge Patch (RFC 7396)**: the function `MergePatch` of §2, line by line, on values, with the declared choices for what the RFC leaves open (the order of the members of the result, names repeated in target or patch): `Rfc7396.mergePatch`. |

A file for a further standard on JSON goes into the last part of the table, and its coverage into the table at the top.

Some of the theorems compare the specification with definitions in [`JsonSpec/Related/`](JsonSpec/Related), and say so.
The proofs and the checker need not be read. Lean's kernel is trusted throughout, with the axioms `propext`,
`Classical.choice` and `Quot.sound`.

[`RFC8259-COVERAGE.md`](RFC8259-COVERAGE.md), [`RFC6901-COVERAGE.md`](RFC6901-COVERAGE.md),
[`RFC8785-COVERAGE.md`](RFC8785-COVERAGE.md) and [`RFC7396-COVERAGE.md`](RFC7396-COVERAGE.md) go through the RFCs
statement by statement and say what is formalised and what is not. [`JsonSpec/README.md`](JsonSpec/README.md) explains the definitions and lists what has been proved about them.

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
* `Interoperability.lean` is advice of the RFC on numbers, not part of the grammar. `RoundsToBinary64`, which a
  parser or a generator may name in its declaration, is in `Spec/Binary64.lean`, since RFC 8785 requires it.

## How to check it

```
lake comparator
```

in this directory checks that the package proves exactly the statements of `ChallengeSpec.lean`, with only the three
axioms named above, and has the kernel check the proofs again. It takes less than a minute on a machine with twenty
threads, and needs Linux with `bubblewrap` installed, since it builds the package in a sandbox. The documentation of
the comparator asks for a fresh copy, in which nothing has been built. What it cannot check is whether the definitions
are right.

```
lake build
```

in this directory has Lean check all proofs, and the specification against a standard
test suite (below). Every module is compiled in less than 0.7 GB of memory, most of it the files that it imports.
Under `lake build`, a proof whose evaluation in the kernel needs more than 2 GB stops with an error. This is no general
protection: compiled code (`#eval`, `#guard`, a command) may exceed the limit before `lean` aborts, and the limit does
not hold in the editor or for `lake lean`.

`lake env leanchecker` checks the compiled proofs once more. It needs 0.7 GB with two threads, and more with each
further thread, since it loads the imports again for every module that it checks at the same time. The variable
`LEAN_NUM_THREADS` limits them. It checks every `.olean` file that it finds, also those of modules that no longer exist:
after an update of the sources, remove `.lake/build` and build again first.

## The corpus

The directory `JsonSpec/Tests/corpus/` is the `test_parsing` directory of the JSONTestSuite,
fetched by `scripts/fetch_json_test_suite.sh`. For every file a theorem states that its
bytes are, or are not, a JSON text encoded in UTF-8, and 22 more are about the strict reading: 340 theorems in all, in
the module `JsonSpec.Tests.Corpus`, with the summary theorems `JsonSpec.Tests.all_cases` and
`JsonSpec.Tests.all_cases_strict`. They are proved by `decide +kernel`, which
evaluates the checker in the kernel, except for three files of many brackets. For these the theorem is proved for every
number of brackets, by induction ([`Brackets.lean`](JsonSpec/Tests/Brackets.lean)). Two of the three are too long to be
written out in a theorem, which is then about an expression such as `List.replicate 100000 0x5B`; that its value is
the content of the file is checked when the theorems are generated, and not by the kernel.

## What the specification says, in short

* **A text says one thing**, its `Content`: null, a Boolean, a number, a string as the sequence of its code units in
  UTF-16 (the 16-bit Unicode Transformation Format), an array, or an object with all its members in the order of the
  text. A lone surrogate such as `"\uDEAD"` and a repeated name are part of it. `JsonText cs c` states that the text
  `cs` says `c`.
* **Software makes a value of it.** The RFC observes that software differs in what it does with a lone surrogate (§8.2)
  and with a repeated name (§4). A `Policy` names the choice: to reject lone surrogates or to replace each by U+FFFD, and
  to reject repeated names or to keep the first or the last. `HasValue p cs v` states that `cs` has the value `v` under
  the policy `p`. The *strict reading*, `StrictText`, rejects both, and where it gives a value all policies agree.
* **Bytes** are a JSON text if they encode one in UTF-8 (the 8-bit Unicode Transformation Format, §8.1): `JsonBytes bs c`.
* **A parser** conforms (§9) with respect to a declaration of its choices, `Parser.Conforms P view parse`. One that
  declares nothing accepts every JSON text and nothing else, and returns all that the text says. The declaration can
  name limits, a treatment of lone surrogates and repeated names, the rounding of numbers, whether a byte order mark is
  ignored, and extensions. A limit is a promise to accept what is within it; that the parser refuses the rest is a
  separate statement, `Parser.Enforces`. `view` says what the returned data mean, and a reader has to judge whether
  this is what users can read from them. What conformance does not exclude is shown in
  [`JsonSpec/Tests/Warnings.lean`](JsonSpec/Tests/Warnings.lean).
* **A generator** conforms (§10), `Generator.Conforms`, if it writes every datum as a text that says what the datum
  means. Unless it declares otherwise it writes neither lone surrogates nor repeated names. One that may refuse data,
  for their depth or size, is described on the subtype of the data that it does write.
* **A JSON Pointer** (RFC 6901) is a text of its grammar, `JsonPointer cs ts`, whose meaning is the list `ts` of its
  reference tokens, decoded. Evaluated in what a JSON text says, it refers to a part of it, or to nothing:
  `Rfc6901.Evaluates n c ts r`. The RFC says that evaluation fails where a name is not unique; `n` is the declared
  choice, which software that keeps the first or the last member of a name may declare instead.
* **The canonical text** of a value (RFC 8785) is `Rfc8785.Canonical v cs`: no whitespace, strings with the escapes of
  §3.2.2.2, numbers as ECMAScript writes them (`Rfc8785.NumberText`), and the members of every object sorted by the
  UTF-16 code units of their names. `Rfc8785.Canonicalizes bs out` goes from the bytes of a JSON text to those of its
  canonical form: the text is read strictly, its numbers are rounded to binary64, and the result is written in UTF-8.
* **JSON Merge Patch** (RFC 7396) is `Rfc7396.mergePatch target patch`, the function `MergePatch` of §2, where the target
  may be undefined (`none`). The RFC leaves open the order of the members of the result and what happens to names that
  are repeated; both are declared in `Spec/Rfc7396.lean`, and on values whose names are distinct only the order remains,
  which `Value.Equiv` disregards.

`JSON.parse` of JavaScript and the module `json` of Python keep lone surrogates, but only the last of repeated names. No
`Policy` describes this, since the strings of a `Value` consist of characters; a `Treatment` does, which makes the same
choices on the `Content`.

## Modules

| Module | Contents |
|---|---|
| `JsonSpec` | The root: imports every module below except the tests. |
| `JsonSpec.Spec.*` | The definitions of the specification, listed above. |
| `JsonSpec.Related.*` | Definitions beside it: second views, and advice. |
| `JsonSpec.Theorems` | The main theorems, stated with their proofs and explained. |
| `JsonSpec.Checker.*` | The reference checker: `check` and `evaluate` compute what a text says and its value under a policy (`.Decide`), `checkBytes` and `evaluateBytes` the same for bytes (`.Bytes`), by functions that the kernel can evaluate. Reference parsers for any limits and any treatment (`.Conformance`). The evaluation of a JSON Pointer, `Rfc6901.evaluate` (`.Rfc6901`). The canonical text of RFC 8785, `Rfc8785.canonical?` and `Rfc8785.numberText?` (`.Rfc8785`). |
| `JsonSpec.Relations.*` | The grammar once more, as inductive relations that carry limits on numbers: a tool for proofs about parsers and printers, proved to say the same as the specification. |
| `JsonSpec.Proofs.*` | The proofs. [`JsonSpec/README.md`](JsonSpec/README.md) says which file proves what. |
| `JsonSpec.Tests.*` | The corpus, and examples of contents, values, parsers and generators, and the examples of RFC 6901, RFC 8785 and RFC 7396; see [`JsonSpec/Tests/README.md`](JsonSpec/Tests/README.md). |

The Lean namespace is `JsonSpec`; the corpus theorems are in `JsonSpec.Tests`.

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
