# TODO: `JsonLib`, a standalone verified JSON library

This file tracks the work on a JSON library meant to be used as a component of other software,
with its behaviour verified against RFC 8259 (Request for Comments 8259, "The JavaScript Object
Notation (JSON) Data Interchange Format"). It records what is open and the plan for it.

Last updated: 2026-12-16. Done: the library `JsonLib`, the specification
`JsonSpec`, theorems T1 to T5 (`JsonLibVerif`), the JSONTestSuite corpus, the examples, the
fuzzer and continuous integration (CI). The history is in git and in the pull requests.

## Working rules

* Single-line shell commands; no heredocs and no `2>&1`. Run one `lake build` at a time.
* `lake` is run inside a package directory (`json_spec/`, `json_lib/`, `json_lib_verif/`,
  `json_lib_fuzz/`), as `cd <dir> && lake build`. There is no lakefile and no `lean-toolchain` at
  the root, so `lake -d <dir> build` from there uses elan's default toolchain, not the package's.
* `JsonSpec.Tests.Deep` needs 16.5 GB and is built only on demand.
* Never run `pretty` on deeply nested objects without a memory limit: its output is quadratic in
  the depth and can exhaust the machine.
* `autoImplicit = false` throughout.

## Known issues

The times and limits below were measured on 2026-12-01 in compiled code (Lean v4.37.0-rc1,
i7-12700) with the draft benchmark of PR #5 (see section 6).

* **Numbers with many digits take quadratic time, to parse and to print** (`natCore` accumulates
  `n * 10 + d`; printing uses `Nat.repr`, and `countDigits` for fractions). An integer of 10^6
  digits takes 39 s to parse, one of 256 000 digits 14 s to print. A denial-of-service vector.
  Core behaves the same.
* **Large exponents are cheap to parse but costly to print.** `1e4300` prints in about 4 ms, so
  an array of 10 000 of them (70 kB) takes 42 s to `compress`.
* **No nesting-depth limit.** The parser overflows the stack at 7 456 506 nested arrays with the
  Lean runtime's default stack of 1 GiB, and at 59 130 with a stack of 8 MiB
  (`LEAN_STACK_SIZE_KB=8192`). Core rejects more than 10 000 levels. The proofs cannot see this.
* **`pretty` of nested objects is quadratic in the depth**, and ran out of memory from depth
  41 175 under a 6 GB cap. Core behaves the same.
* **`fromFloat?` keeps only six decimals** (via `toString x`):
  `fromFloat? 0.1234567890123 = ⟨123457, 6⟩`, `5e-324 ↦ ⟨0, 6⟩`, so `Float` does not round-trip
  through `toJson`/`fromJson?` (confirmed). Same in core.
* `OfScientific JsonNumber` computes `10^e` for a positive exponent, so `json% 1e100000000`
  blows up at elaboration time.
* Minor: every bad escape is reported as "illegal \u escape".
* **`pretty` lists object members in reverse key order** (`render` folds with `::`), while
  `compress` lists them in ascending order. Inherited from core.
* **Missing fields:** decoding an object with a missing field reports the type error of `null`
  (for example "Config.port: Natural number expected") rather than that the field is missing.
* **`Except` has no `BEq` instance** in core, so `#guard r == .ok x` does not work; the examples
  use `.toOption == some x` and `matches .error _`.
* **Streams:** `readJson`/`writeJson` live in `JsonLib.IO.FS.Stream`, so `h.writeJson` dot
  notation does not reach them (core owns `IO.FS.Stream.writeJson`).
* **`json%` and core:** `json%` has `priority := high`, so core's `json%` cannot be used in a
  file importing `JsonLib`; type-directed selection would be nicer.
* **`Std.Internal.Parsec`:** the parser is built on an internal, unstable core API.
* **The exponent cap is a stopgap:** positive exponents above `JsonNumber.maxExponent = 4300` are
  rejected. See "Arbitrary exponents" in section 5.

Fixed since November 2026: zeros printed as `0.e-N` and the panic on huge exponents (PR #2);
`JsonNumber.lt` and `compare` with zero, the slow printing of non-ASCII strings, and the message
of `setObjVal!` (PR #6).

## Proposals

In [`docs/proposals/`](docs/proposals/index.md), written 2026-12-01. None has been adopted as a
whole; the decisions they need are under "Open questions". One part is done, in PR #11: the
`Decimal` of the specification has a signed exponent and is in lowest terms.

* `public-api.md`: inventory of the public surface; internals into `JsonLib.Internal` (public,
  not exposed), proofs via `import all`; structured `ParseError`/`DecodeError`; docs and an API
  dump checked in CI. Feasibility tested on v4.37.0-rc1. About 1.5–3 weeks.
* `arbitrary-exponents.md`: normalised `JsonNumber` with `exponent : Int`, never computing `10^n`
  from the exponent; signed scale in the grammar's `Decimal` (done, PR #11); bounded, fallible
  conversions (`toInt?`, `toLean?`). About 2–3 weeks; best bundled with linear digit conversion and
  the canonical printer.
* `spec-coverage.md`: coverage map; top theorems `parse_exact` (against the value that the checker computes),
  `compress_exact`/`compress_eq_iff`, `JsonNumber.lt_iff`, `LawfulJson` round trips,
  `Json.beq_iff`; error-position theorems; phased plan (fixes and phase 1 need no grammar change).

## Plan, in order

### 1. Housekeeping

* `tests/corpus/` (87 files) has no consumer: keep, use in an example or benchmark, or delete.
* `.claude/settings.json` has stale entries (`bash scripts/*`, `python3 scripts/check_copy.py`);
  the script is now `json_spec/scripts/fetch_json_test_suite.sh`.

### 2. Toolchain

* Current: `v4.37.0`, with the matching Batteries tag. CI fails on warnings, and
  checks that the `lean-toolchain` files and the Batteries `rev` agree.
* **`vcgen` is experimental in this release.** The proofs use it through `Std.WP`, acknowledged by
  `experimental.vcgen = true` in `json_lib_verif/lakefile.toml`. It may change in later releases;
  remove the option once it is stable.
* Points of friction: the proofs `import all` core and `Std` modules and unfold core
  definitions (`Std.Internal.Parsec`, `String.Pos`); `JsonLib/Deriving.lean`
  is an adapted copy of core's handler and must be re-synchronised.
* Upgrade early and regularly: the cost grows with the amount of proof.

### 3. The specification (`JsonSpec`): current priority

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
| 6b | **One text to audit.** The meaning of each rule written beside the transcribed rule of the RFC (see below); the relations remain as a tool, proved equivalent | An auditor compares one file with the RFC, for validity and meaning |
| 7 (done) | **The library.** A proof that `JsonLib`, as it is, conforms; nothing is added to it, since stage B replaces it | The definition of conformance has been tried on a real library |
| 8 | **Refinement of the repository.** What has been proved, stated in one place and checked independently (see below); documents brought into line | A reader finds every claim in one short file, and CI compares it with the proofs |
| 9 | **Final audit** against the RFC, with the corrections it leads to | No critical finding is left |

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
* *The library* keeps its present defaults (the last of repeated names, U+FFFD for a lone
  surrogate, no depth limit). Improving the implementation is a later stage.
* *Licence:* Apache 2.0, as Lean and Mathlib.

**A single specification of validity and meaning** (item 6b). The RFC is written down twice: a literal
transcription of its grammar (`Abnf.lean`), which says which texts are valid, and the relation `JsonText`,
which also says what each text means, with a theorem that they admit the same texts. The RFC itself does
both at once, although it mostly implies the meaning rather than writing it down. The aim is one formal
text that does the same: rules that an auditor can compare with the RFC one by one, each with its meaning
beside it. What was found while doing item 3:

* *The relation could take the place of the transcription.* It now has one relation for each of the
  principal rules, what a text says is never a choice, and no hypothesis negates a relation or looks at
  neighbouring text. What still differs
  from the text of the RFC: sequences written with `*` are relations of their own; `[ … ]` is written as two
  constructors, or in `number` as a disjunction; the eight short escapes share one constructor; characters are given by predicates (`IsUnescaped` excludes
  two characters, where the RFC lists three ranges); the small rules `e`, `minus`, `zero`, `escape` and so
  on are written out where they are used; and the limits `L` run through the relations.
* *Meanings can instead be attached to the transcribed rules.* A prototype gives every element of the
  notation the type of what it means and adds one element, "the meaning of `a`, transformed by `f`". Each
  line of `Abnf.definition` is kept as it is and followed by its meaning, for instance
  `| .member => string ⬝ «name-separator» ⬝ value ⟹ fun (k, _, c) => (k, c)`. It is about a hundred lines,
  including the meaning of the notation, and Lean accepts it. Proved for it: without the meanings it is
  `Abnf.definition`, rule for rule, by `rfl`, and so it admits the same texts. Not yet proved: that it gives
  each text the same content as `JsonText`.
* *Recommendation: the second.* The annotated grammar would be the one text to audit, closest to the RFC,
  and would replace both `Abnf.lean` and the relations as what has to be believed. The relations are far
  more convenient in proofs, and would remain as a tool, proved equivalent and not audited. The limits,
  which are not part of the grammar, would have to be stated apart from it; item 6 redesigns them, so the
  change is best made with that item or directly after it, and before the final audit.

**Policies and conformance** (item 6, done). A `Treatment` applies the two choices, on lone surrogates and on
repeated names, to the content itself and compares names as code units. So one definition of a conforming
parser covers trees, documents that keep everything, and software such as `JSON.parse` of JavaScript (if it
refuses numbers that it would turn into an infinity). A parser that declares nothing returns all that the text
says; a generator that declares nothing writes neither lone surrogates nor repeated names. Left to item 6b: when
the limits leave the grammar, `DeclaredLimits` takes the name `Limits`; the theorem `jsonText_limits_iff` says that
nothing is lost.

**The library conforms** (item 7, done). `Verif.parse_conforms` and `Verif.compress_conforms`, with the declaration
`Verif.implDeclaration`; `JsonLib` was not changed. What the trial showed about the definition, which did not have
to be changed either:

* *Errors.* The errors of the library are strings, so all are declared as `refused`, and the clause `truthful` says
  nothing about it. A library whose errors have a type can claim more.
* *Data that are not well-formed.* The type `Json` contains some (`Json.WF`). The printer conforms on the
  subtype of well-formed data; on all data with a treatment that still refuses lone surrogates, but says nothing
  of repeated names (`Verif.compress_conforms_all`). That the parser returns well-formed data has to be stated
  beside conformance (`Verif.parse_sound`). `JsonSpec.Parser.Conforms.value` asks for distinct names only in the
  datum returned, so it applies to this library, given that the datum is well-formed.
* *The limit on exponents* concerns how a number is written. Neither the text nor the decimal shows it directly, and
  it is stated by the old `Limits`. If item 6b removes these, it needs a relation that gives the parts of a
  number text, such as `Verif.NumberParts`.
* *Bytes.* A parser for strings is used behind a decoder. That it then conforms for bytes is true of every library, and
  is proved in `json_spec` (`JsonSpec.Parser.Conforms.onBytes`, `JsonSpec.Generator.Conforms.onBytes`), for bytes
  in a `ByteArray` only.

**What exactly has been proved: `Challenge.lean`** (PR 8). A file states the main theorems, each with
`sorry` for its proof, importing only the definitions that have to be trusted. `lake comparator`,
part of Lean since v4.35.0, then checks in CI that our proofs establish exactly these statements, use
only the permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), and are accepted by the
kernel. One file for the specification (the grammar is the RFC's, every text has one meaning, the
checker is right) and one for the library (T1 to T5, conformance). A reader then reads the
challenge file and what it imports, and nothing else. Everything that file imports is trusted, so PR 4
has to separate definitions from proofs accordingly, in `json_lib_verif` too (`Json.toValue`,
`Json.WF`). Points to check: the tool asks for a clean build and for `bubblewrap`; whether the
other kernels (`--paranoid`) are affordable. The file for the library is kept small, since the library
is to be replaced; its final form comes with stage B.

People also read the definitions against the RFC, in parallel. The work does not rely on it: problems
are to be found by extensive reviews and by the tests.

After this stage: [`docs/proposals/next-stage.md`](docs/proposals/next-stage.md), in order a
benchmark suite, an implementation without built-in limits, performance, verified assembly as an
option, the precise benchmarks, and streaming, of which the easy part comes earlier.

### 4. Specification coverage

Goal: theorems that determine the behaviour of the library completely.

* **`parse` exactly, not up to equivalence.** T1 determines the value returned for every text, the last of
  repeated names and U+FFFD for a lone surrogate included, up to the order of members and the
  representation of numbers. State and prove the exact datum.
* **The mantissa and exponent of every number in a document.** Since PR #11 a value contains the
  number and not its spelling, so T1 no longer fixes the pairs inside arrays and objects;
  `parse_number` fixes the pair for a text that is a single number, and `num_exact` for the parser
  function that reads every number. State it for whole documents: a syntax tree that keeps the sign, digits
  and exponent of each number, and the theorem that `parse` returns the conversion of that tree.
* **`compress` exactly.** Its output is valid and round-trips, but the exact text (member order,
  escaping, number format) is not stated. Promote the existing result "`compress` equals a
  structural reference printer" to a main theorem, or target a canonical form such as RFC 8785
  (the JSON Canonicalization Scheme, JCS), adapted to decimal numbers.
* **Errors.** Currently only `∃ msg`. Specify at least the position reported (for example the
  first character at which the text can no longer be valid).
* **Limits.** Restate T1/T2 with the new limits (digits, depth), so that acceptance is exactly
  characterised.
* **Not yet verified:**
  * `pretty` (needs a theory of `Std.Format`, or a simpler pretty-printer of our own);
  * `ToJson`/`FromJson`: `fromJson? (toJson x) = .ok x` for the built-in and derived instances;
  * `BEq`/`Hash` lawful (replace `partial beq'`/`hash'` with structural definitions);
  * `Interop` round trip (`ofLean (toLean j) = j` up to object well-formedness);
  * number conversions (`toFloat`, `fromFloat?`);
  * streams (`readJson`, `writeJson`);
  * the bound on printed length, restated over `JsonLib`.

### 5. Correctness fixes (with the proofs updated)

* Linear-time digit conversion: read digits in blocks of 19 into a `UInt64`, or split the digit
  string in half recursively (with GMP, the arbitrary-precision arithmetic library behind `Nat`,
  close to linear). Prove it equal to the current conversion so that the proofs carry over.
* A digit limit and a depth limit, reported as parse errors, matching the new grammar limits.
* Print numbers in canonical scientific form (`1.5e-288` rather than `0.00000000015e-289`).
* **Arbitrary exponents.** Investigate whether the 4300 cap on positive exponents can be dropped
  altogether. Idea: give `JsonNumber` a signed exponent (`mantissa · 10^exponent` with
  `exponent : Int`) and never materialise `10^n`: parsing stores the exponent; printing in
  scientific form costs time linear in the text; comparison and equality look at signs, digit
  counts and exponents before any multiplication; `toFloat` saturates to 0 or infinity. What
  remains to bound is only the number of digits in the exponent itself (its `Nat` value is
  computed digit by digit). Questions: which operations would still need `10^n` (`BEq`
  and `Hash` normalisation, `Interop` with core's `JsonNumber`, which has a `Nat` exponent)? The
  `Decimal` of the specification already has a signed exponent, and computing it takes no power of
  ten. This changes the type, so `toValue` and the number theorems change; it subsumes "decide on
  positive exponents and on a signed exponent in `JsonNumber`".
* Fix the member order of `pretty`.

### 6. Performance

* **Benchmark first:** our own general-purpose suite, with one point for each strength a library can
  have, against core's `Lean.Json` and industry-standard libraries (decided 2026-12-16; see
  [`docs/proposals/next-stage.md`](docs/proposals/next-stage.md), stage A). PR #5 stays open for
  reference only.
  * From the draft: on the standard files `JsonLib` and core are within about 10 % of each other
    (parsing at 45, 186 and about 300 MB/s). Run every case in a child process with a memory cap.
* **Then optimise**, after the grammar has stopped changing: parse bytes directly rather than
  through `Parsec` and `String.Iterator`; a fast path for strings without escapes; cheaper
  number parsing; check the object representation (`TreeMap`) and the printer's buffer handling.
* **Keep the verification:** each optimised function is proved equal to the verified one
  (refinement), so T1 to T5 transfer unchanged.
* **Specify performance** to some extent: at least linear-time bounds on adversarial inputs, or a
  cost model.

### 7. Public API and user experience

* **A limited, deliberate public API.** Today almost everything in `JsonLib` is
  `@[expose] public section`, because the proofs unfold the bodies: parser internals (`strCore`,
  `natCore`, …), printer internals (`escapeAux`, `CompressWorkItemQueue`, …), `countDigits`, the
  `Parsec` order instances. Decide what users get (the `Json` and `JsonNumber` types and their
  accessors, `parse`, `compress`, `pretty`, `ToJson`/`FromJson` and deriving, `json%`, streams,
  the opt-in `Interop`) and make everything else private or internal (for example
  in an `Internal` namespace, not `public`). The proofs then reach the internals with
  `import all`, as they already do for core.
* **Clearly documented.** A docstring on every public declaration, including what is
  guaranteed and which theorem guarantees it; a single page (README or doc-gen4 entry page)
  listing the public API; nothing undocumented public. Consider a lint or CI check that every
  public declaration has a docstring and that the public surface does not change unnoticed.
* **Good error messages.**
  * Parse errors: give the position as line and column as well as offset, say what was
    expected and what was found, and use distinct messages for each kind of failure (including
    the limits: too many digits, nesting too deep, exponent too large). Consider a structured
    error type (position and kind) with a `toString`, instead of a bare `String`.
  * Decode (`FromJson`) errors: the path to the failing field (for example `config.servers[2].port`),
    "missing field" distinct from "wrong type", and the name of the expected type.
* **Theorems about the public API.** State the guarantees in terms of public declarations only,
  so that a user can read and rely on them without knowing the internals (and so that internals
  can change, for example for performance, without changing the statements). This includes
  theorems about errors: `parse` fails exactly on texts that are not JSON within the limits,
  and the reported position is where the text stops being a prefix of a JSON text; decoding
  reports the path of a field that is actually wrong. Collect them in one module (the present
  `JsonLibVerif.Theorems`) that doubles as the specification of the public API.
* `Repr Json` and `DecidableEq Json`; a `BEq`/`DecidableEq` helper for `Except`, or document the
  idiom.
* JSON Pointer (RFC 6901) and convenient chains of `getObjVal?`.
* A better stream API, and type-directed `json%`.
* Streaming or incremental parsing, if wanted.

### 8. Release

* API documentation with doc-gen4. As of 2026-12-01 doc-gen4 accepts Verso docstrings but
  renders them by conversion to Markdown (native rendering is a TODO in
  `DocGen4/Output/DocString.lean`), so Verso docstrings may be adopted now without loss.
* Versioning and packaging for Reservoir (the Lean package registry). Publishing requires
  changing the verification's `[[require]]`s of `JsonLib` and `JsonSpec` from `path` to `git` with
  `subDir` and a tag (or a Reservoir scope).

### Upstream

* Core v4.37.0-rc1 has fixed both defects recorded in `docs/findings/`, so no report is needed.
  The issue on the large-exponent panic, leanprover/lean4#13987, was still open on 2026-12-01: a
  comment there would help.
* Core's `setObjVal!` still prints `{j}` literally in its panic message: a small report or fix.
* Consider contributing the `partial_fixpoint` versions of core's parser and printer.

## Open questions

* Exact output of `compress`: RFC 8785 (JCS), or a canonical form of our own?
* The values of the new limits (digits, depth): fixed defaults, or parameters of `parse`?
* The public API: exactly which declarations, and a structured error type or strings?
* The internals of `JsonLib`: public in a namespace `JsonLib.Internal`, or private?
* Arbitrary exponents in the library: worth the change of `JsonNumber`'s type? If so,
  normalised, so that `=` is numeric equality, or keeping the spelling of the input?
