# TODO: `JsonLib`, a standalone verified JSON library

This file tracks the work on a JSON library meant to be used as a component of other software,
with its behaviour verified against RFC 8259 (Request for Comments 8259, "The JavaScript Object
Notation (JSON) Data Interchange Format"). It records what is open and the plan for it.

Last updated: 2026-12-30. Done: the specification `JsonSpec`, the library `JsonLib` with its proofs (`JsonLibVerif`) and its
fuzzer (`JsonFuzz`), designed in `docs/proposals/library-design.md`, the benchmark suite, continuous integration (CI), and
streams of one array (`JsonLib.Stream`, `docs/proposals/streaming.md`). An earlier library of the same name, derived from Lean
core's, is in the history until commit 2bf5f23. The history is in git and in the pull requests.

## Working rules

* Single-line shell commands; no heredocs and no `2>&1`. Run one `lake build` at a time.
* `lake` is run inside a package directory (`json_spec/`, `json_lib/`, `json_lib_verif/`, `json_lib_fuzz/`), as
  `cd <dir> && lake build`. There is no lakefile and no `lean-toolchain` at the root, so `lake -d <dir> build` from there uses
  elan's default toolchain, not the package's.
* Indentation makes a text grow with the square of the depth: write deeply nested data with `indent 0` or compact.
* `autoImplicit = false` throughout.

## Known issues

What is not proved is listed in [`json_lib/README.md`](json_lib/README.md#not-proved), and what differs from the design in §15
of `docs/proposals/library-design.md`. Beside that:

* **`UInt64` and `USize` are written as numbers.** They are read from numbers and from strings, but Lean core, and the earlier
  library, read only strings. So they do not read such data written here.
* **What the earlier library could do and this one cannot:** see "What is missing" in
  [`README.md`](README.md#if-you-used-the-earlier-library); also read a given number of bytes of a stream that stays open
  (`readJson h n`; the bytes can be read first and given to `Doc.parseBytes`). To be added if somebody needs it.
* **`json%` and core:** both libraries have this notation, and core's comes with `import JsonLib`. Ours has `priority := high`. It
  takes everything that core's accepts, with a `JsonLib.Json` as the result, or refuses it with an error (names such as `«a-b»`,
  and `$x:json`); `open JsonLib` is not needed. What only core's parses is core's: antiquotations with `jsonIdent` and `jsonField`
  in a macro, which give a `Lean.Json`, and whatever a later version of core adds. To obtain a `Lean.Json`, write
  `(json% …).toLean` (`JsonLib.Interop`).

## Proposals

In [`docs/proposals/`](docs/proposals/index.md). `library-design.md` has been carried out, and replaces the three of
2026-12-01 (`public-api.md`, `arbitrary-exponents.md`, `spec-coverage.md`), which are about the earlier library.
`next-stage.md` has the stages: the suite of stage A and the library of stage B exist.

## Plan, in order

### 1. Housekeeping

* The settings of the local development tools have stale entries (`bash scripts/*`,
  `python3 scripts/check_copy.py`); the script is now `json_spec/scripts/fetch_json_test_suite.sh`.
* `json_lib/JsonLib/Internal/Valid.lean` (found when #77 was reviewed): the generic helper lemmas (`encode_of_val`, `byte_ofNat_eq`,
  `char_of_nat`, `two_bytes`, `three_bytes`, `four_bytes`, `uget_eq`) are public to every user of `JsonLib`; make them private or give
  them specific names. A few `simp` without `only`; `encode_of_val` unfolds `String.utf8EncodeChar` and breaks if core changes it.
* Clean up the proofs about writing numbers, in `json_lib/JsonLib/Internal/Write.lean` and
  `json_lib_verif/JsonLibVerif/WriteNumber.lean` (found when #64 was reviewed):
  * `pushCut` uses `String.Pos.Raw.extract`, and `extract_go₁`, `extract_go₂` and `extract_digits` unfold its internal
    functions, which may change with any Lean release. Use `String.extract` on valid positions (every byte position of an ASCII
    string is one), proved as `extract_copied` is; it also compiles to the faster `lean_string_utf8_extract_fast`.
  * The library and `json_lib_verif` prove the same things twice: `decimalDigits_eq` and `decimalDigits_toList`,
    `pushPadded_list` and `pushPadded_toList`, `pushHalves_list` and `pushHalves_toList`, `pushMany_list` and
    `pushMany_toList`, `repr_size`/`digits_size` and `utf8ByteSize_digits`/`decimalDigits_size`; `lastDigits` and `padded` are
    the same definition, `toDigits_lastDigits` and `toDigits_split` the same lemma; `repr_toList` restates `Nat.toList_repr`.
    Keep the library's versions.
  * `decimalDigits_word` is a special case of `decimalDigits_eq`; its uses can take the general lemma.
  * The general lemmas about digits (`digit_size`, `digits_size`, `repr_digits`, `lastDigits_length`, `lastDigits_add`,
    `toDigits_lastDigits`) belong in a module of lemmas, not among the writer.
  * Names: `_toList` everywhere in place of `_list`; `pushPadded_18` as `pushPadded_nil`; `pushFixedOnce` and
    `pushScientificBig` after one pattern (`pushFixedBig`).
  * `pushFixedFast` tests `f ≠ 0` twice: first `f = 0`, then whether `c` is a word, would be simpler.
  * The docstring of `pushCut` should say what it appends, as the other `push` functions do; several lines are 132 to 151
    characters long.
  * `pushNumber` still converts a large coefficient twice when `js` is true and the exponent is not negative; only canonical
    writing uses `js`, and it has no large coefficients.

### 2. Toolchain

* Current: `v4.37.0`; no package needs anything beyond the toolchain. CI fails on warnings, and
  checks that the `lean-toolchain` files agree.
* Points of friction: the deriving handlers use Lean's metaprogramming, and some proofs unfold definitions of core.
* Upgrade early and regularly: the cost grows with the amount of proof.

### 3. The specification (`JsonSpec`)

**Goal.** `json_spec` is essentially RFC 8259, formalised: complete in the sense that a parser or
serialiser proved to respect it can be used in critical code. Our library is then proved to
conform. The specification is a package of its own, without dependencies (PR #4).

**State** (reviewed clause by clause in December 2026). The definitions are right: no text was
found that is wrongly accepted, wrongly rejected or given a wrong number. Every text has exactly one
meaning, and the choices that software makes are named policies. Limits, and what it means for a parser or
generator to conform, are defined too (item 6).

**Roadmap**, one pull request each, in this order:

| | Content | Done when |
|---|---|---|
| 1 (done) | **Statements.** The grammar proved equal to the RFC's; which characters may and which must be escaped; tests of the values of texts; a table of every clause of the RFC; corrected quotations | No existing definition has changed |
| 2 (done) | **Numbers.** The value as ±(I + F / 10^\|F\|) · 10^X, a signed exponent, equality of values decidable | A reader has to trust only that formula |
| 3 (done) | **One meaning per text.** Strings as UTF-16 code units, objects with all their members; rejecting, keeping the last member, and so on are named policies applied afterwards | Every text has exactly one meaning; the strict reading is one of the policies, and the parser that misread a lone surrogate no longer satisfies T1 |
| 4 (done) | **Layout.** Definitions to be trusted, checker, and proofs in separate places, as the challenge files of PR 8 need them | Files have moved, nothing else has changed |
| 5 (done) | **Bytes** (§8.1). UTF-8 and the byte order mark | The 25 corpus files that were skipped are tested |
| 6 (done) | **Limits and conformance** (§9, §10). What a conforming parser and generator are, and what they guarantee together | The known bad parsers do not conform, or only by declaring what they do |
| 6b (done) | **One text to audit.** The meaning of each rule written beside the transcribed rule of the RFC (see below); the relations remain as a tool, proved equivalent | An auditor compares one file with the RFC, for validity and meaning |
| 7 (done) | **The library.** A proof that the earlier `JsonLib` conforms; nothing was added to it, since stage B replaced it | The definition of conformance has been tried on a real library |
| 8 (done) | **Refinement of the repository.** What has been proved, stated in one place and checked independently (see below); documents brought into line | A reader finds every claim in one short file, and CI compares it with the proofs |
| 9 (done) | **Final audit** against the RFC, with the corrections it led to | No critical finding is left |

**Decisions** (December 2026):

* *Escaping.* As in §7, any character may be escaped and some characters must be. An unescaped `/`
  stays legal, against erratum 5318, which contradicts the text of §7 and the example in §13.
* *Limits.* The RFC fixes no minimum, so the specification fixes none. An implementation either
  states its limits or is held to the default, which is no limit.
* *The byte order mark.* A parser may ignore one mark at the beginning; its declaration says whether it
  does (item 6). No JSON text begins with a mark, so a generator never writes one. The value that such a
  parser gives to bytes under a policy, the counterpart of `HasValueBytes` for `JsonBytesIgnoringMark`, is
  to be defined in item 6.
* *A text over a limit.* A parser may stop where a limit is exceeded. Item 6 must not require it to
  establish that the rest of the text is JSON.
* *Rounding of numbers and extensions* are permitted by the RFC; an implementation must declare
  them.
* *Licence:* Apache 2.0, as Lean and Mathlib.

**A single specification of validity and meaning** (item 6b, done). `Spec/Rfc8259.lean` has the rules as the RFC
writes them, each with its meaning beside it, and `JsonText` is defined by it. The relations, which were the
specification before, are in `Relations/` as a tool for proofs, and are proved to say the same (`jsonText_iff`).
`Related/Abnf.lean`, the transcription without meanings, remains as a check. Limits are no part of the grammar: those
of the specification are `Limits` (before: `DeclaredLimits`), and the relations carry `NumberLimits`, which are a case of
them (`jsonTextWithin_iff`).

**Policies and conformance** (item 6, done). A `Treatment` applies the two choices, on lone surrogates and on
repeated names, to the content itself and compares names as code units. So one definition of a conforming
parser covers trees, documents that keep everything, and software such as `JSON.parse` of JavaScript (if it
refuses numbers that it would turn into an infinity). A parser that declares nothing returns all that the text
says; a generator that declares nothing writes neither lone surrogates nor repeated names.

**A library conforms** (item 7, done). This was tried on the earlier library (its theorems are in `json_lib_verif/` at commit
2bf5f23). What the trial showed about the definition, which did not have to be changed:

* *Errors.* Its errors were strings, so all were declared as `refused`, and the clause `truthful` said nothing about it. The
  errors of the present library have a type, and the theorems say more.
* *Data that are not well-formed.* Its type `Json` contained some, so conformance was stated on a subtype. The present type has
  none.
* *Bytes.* A parser for strings is used behind a decoder. That it then conforms for bytes is true of every library, and
  is proved in `json_spec` (`JsonSpec.Parser.Conforms.onBytes`, `JsonSpec.Generator.Conforms.onBytes`), for bytes
  in a `ByteArray` only.

**What exactly has been proved** (item 8, done). `json_spec/ChallengeSpec.lean` and `json_lib_verif/ChallengeLib.lean`
state the main theorems, each with `sorry` for its proof. The first imports only the definitions of the specification,
the second modules of the verification, and with them the whole library. `lake build` builds neither.
`lake comparator` checks in CI that the packages prove exactly these statements, with no axioms but `propext`,
`Classical.choice` and `Quot.sound`, and has all the kernels that come with Lean check the proofs (`--paranoid`).

* *No drift.* `JsonSpec/Theorems.lean` states the theorems too, each as an `example` that the theorem proves. So Lean
  compares these statements with the theorems, and the comparator those of the challenge with the same theorems.
  `json_spec/scripts/check_challenge.sh` checks that no theorem of the challenge is missing there, and
  `check_listed.lean` that the challenge files state nothing that `comparator.json` does not list.
* *What it does not show.* The challenge uses the definitions of the specification as they stand. If one of them is
  changed and the proofs still go through, the comparator accepts. Changes in `JsonSpec/Spec/` have to be read.
* *The library.* The sandbox can write to the `.lake` of one package only. So `check_library.sh` compares in a temporary
  copy, in which the three source trees are libraries of one package. `check_trusted.lean` checks that the
  challenge names, in its section "What has to be trusted", all definitions that its statements rest on.

People also read the definitions against the RFC, in parallel. The work does not rely on it: problems
are to be found by extensive reviews and by the tests.

After this stage: [`docs/proposals/next-stage.md`](docs/proposals/next-stage.md). Next are performance (stage C), the precise
benchmarks, and verified assembly as an option (left out for now; it would gain little for the index). Streaming of data larger
than memory is done for the elements of one array (item 6).

At the end, after the precise benchmarks: write a short report that summarises what was achieved in this project, from
notes that are made along the way.

### 4. Proofs still missing

The list is in [`json_lib/README.md`](json_lib/README.md#not-proved). The largest: that derived readers and writers keep to
the stack; a round trip for data that contain maps or a `Json`; `Doc.parseStream` and `Doc.foldLines`; streams of one array
(`ArrayReader`, `foldArray`): the guarantees planned in `docs/proposals/streaming.md` (pieces, agreement, errors, stop). The new
work there is to relate an element read alone to the same bytes inside the whole text, positions included.

### 5. Performance

Stage C of [`docs/proposals/next-stage.md`](docs/proposals/next-stage.md): small pull requests, each measured with
[`bench/`](bench/README.md), and each fast function proved equal to the one that it replaces. The ideas and their order:
[`docs/proposals/performance.md`](docs/proposals/performance.md).

### 6. Public API and user experience

* Hide what is internal. All definitions are public and exposed; the README lists which names are the interface (§15 of the
  design). A check in CI that the public names do not change unnoticed, and that each has a docstring.
* The gaps under "Known issues".
* JSON Pointer (RFC 6901); `find?` with a path of names and indices is there.
* The walk through all values of a document with `foldMembers` still takes 1.15 to 1.35 times as long as through a tree (V1 in
  `docs/proposals/performance.md`): each name is made again. Only a cache of names in `Doc` was tried and left out (V2).
* Elements of an array larger than memory (§13.2 of the design): done in `JsonLib.Stream` (#150, #153), measured in #156 (about
  70 MiB for a 1.35 GB file, 1.16 times as long as the same features as JSON Lines). Its proofs are under item 4.

### 7. Release

* API documentation with doc-gen4: done, with the guarantees rendered by Verso, in `docs/site/`
  (`docs/proposals/api-stage.md` §5.4). Published on GitHub Pages once it is enabled: Settings, Pages, Source: GitHub
  Actions. As of 2026-12-01 doc-gen4 accepts Verso docstrings but renders them by conversion to Markdown (native rendering
  is a TODO in `DocGen4/Output/DocString.lean`), so Verso docstrings may be adopted now without loss.
* A first release: version 0.1.0 and the git tag `v0.1.0`. By default Reservoir (the Lean package
  registry) takes tags of the form `v` and a digit as versions.
* Listing on Reservoir. Checked on 2026-12-18 against its inclusion criteria: the repository is public
  on GitHub and GitHub recognises its licence (Apache 2.0), but Reservoir also needs a
  `lake-manifest.json` at the top of the repository and at least 2 stars. The four packages are in
  subdirectories, so a package at the top is needed. It would require `json_spec` and `json_lib` by
  `path`, which should also work for users who get the repository by git, because they get all of it
  (to be tested). The benchmarks and the fuzzing get `reservoir = false`.

### Upstream

* Core v4.37.0-rc1 has fixed both defects recorded in `docs/findings/`, so no report is needed.
  The issue on the large-exponent panic, leanprover/lean4#13987, was still open on 2026-12-01: a
  comment there would help.
* Core's `setObjVal!` still prints `{j}` literally in its panic message: a small report or fix.

## Open questions

* Which of the missing features above are wanted?
