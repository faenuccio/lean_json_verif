# TODO: `JsonLib`, a standalone verified JSON library

This file tracks the restructuring of the repository into a JSON library meant to be used as a
component of other software, with its behaviour verified against RFC 8259 (Request for Comments
8259, "The JavaScript Object Notation (JSON) Data Interchange Format"). It records what has been
decided, what is done, and what remains, in enough detail for someone else to continue the work.

Last updated: 2026-10-07. Work happens on branch `jsonlib` (off `master`). Toolchain
`leanprover/lean4:v4.34.0-rc1`.

## Working rules

* **Do not commit.** The repository owner commits. Never push.
* The project's permission rules deny `git switch`, `git checkout`, `git reset`, `git rebase`,
  `git merge`, `git branch -d/-D`, `git push` and `rm -rf`. Files from another branch are
  retrieved with `git show <branch>:<path> > <path>`, one file at a time, and listings with
  `git ls-tree -r <branch> --name-only`. Files are removed with `git rm`.
* Use single-line shell commands: no `cd`, no heredocs and no `2>&1` in commands that need
  approval. Prefer the file tools for writing files, since shell quoting of Lean strings is error-prone.
* Do not run several `lake build`s at once. The machine has 31 GB of RAM, of which about 9 GB is
  usually free.
* `autoImplicit = false` throughout: declare `universe` variables and binders explicitly.

## Background

The earlier work (branch `core`) verified the JSON parser and printer of Lean core
(`Lean.Data.Json`). It proved five main theorems, T1 to T5, by patching the toolchain so that those
functions have defining equations. It found a bug in core: `0.00000000000` prints as the invalid
`0.e-1` (see `docs/findings/`).

The aim now is a JSON library that gives **the best possible experience to someone using it as a
component of their own software**, with verified behaviour as its distinguishing feature.
Everything is judged against that aim.

## Decisions

* **Reproduce everything rather than reuse core's types.** If the library kept `Lean.Json`, the
  obvious calls (`j.compress`, `toString j`, `#eval j`) would silently run core's unverified and
  buggy printer. Owning the type also allows fixing the number representation later, and giving
  decode errors a location. The library therefore has its own `Json`, `JsonNumber`, `ToJson`,
  `FromJson`, parser, printers, `json%` syntax, deriving handlers and stream helpers.
* **Same names as core, distinguished by namespace:** `JsonLib.Json`, `JsonLib.ToJson`,
  `JsonLib.toJson`, `JsonLib.fromJson?`, and so on. Anyone who knows core already knows the API.
  Users who open both namespaces write
  `open Lean hiding Json ToJson toJson FromJson fromJson?`. (`toJSON` was rejected: a
  difference only in case reads as a typo.)
* **Keep the `json%` keyword.** It now has higher parser priority than core's (see "Changes not
  in the original plan" below).
* **Interoperability with core is a feature, and opt-in.** `JsonLib.Interop` converts to and
  from `Lean.Json`. It is not imported by the root module `JsonLib`.
* **The verified definitions live in the library itself.** The recursive functions use
  `partial_fixpoint` (the parser functions and `compress.go`) or well-founded recursion (`render`
  and `countDigits`). This needs no patched toolchain. The compiled code is identical to that of a
  `partial def` (the intermediate representation, IR, was checked).
* **Stage 1 preserves behaviour.** No bugs are fixed in Stage 1, so that the verification ports
  by renaming alone. The ported proofs are the regression test showing that the refactored code
  is exactly the code that was verified. There is **no** differential test against core's
  `Lean.Json`: the owner has no interest in comparing the two libraries.
* **The module system is used everywhere.** Every `.lean` file is a `module`. Declarations are in
  a `public section` (`@[expose] public section` where proofs or `decide` need to unfold the
  bodies), and re-exported imports are `public import`. Elaboration-time code uses `meta`.
* The renames `JsonSpec → JsonGrammar` and `LeanJsonVerif → JsonVerif` happen in Stage 1.
* `JsonSpecTests` is taken from `core`, whose split into 16 parts keeps memory per part low
  enough to build.
* The deriving handler is in the root module, because `deriving ToJson` should work on day one.

## Target layout

| `lean_lib` | Namespace | Contents | State |
|---|---|---|---|
| `JsonGrammar` (was `JsonSpec`) | `JsonGrammar` | RFC 8259 grammar, values, decision procedure | done |
| `JsonSpecTests` | `JsonSpecTests` | JSONTestSuite corpus, one generated theorem per file | done |
| `JsonLib` | `JsonLib` | **the product**: types, parser, printers, classes, syntax, deriving, streams | done |
| `JsonExamples` | `JsonExamples` | usage examples, one topic per file, checked with `#guard` | done |
| `JsonVerif` (was `LeanJsonVerif`) | `JsonVerif` | theorems about `JsonLib.Json.parse` and `JsonLib.Json.compress` | **to do (S1.7)** |

`JsonLib` files:

| File | Namespace | Notes |
|---|---|---|
| `JsonLib/Basic.lean` | `JsonLib.JsonNumber`, `JsonLib.Json` | `@[expose] public section`; `countDigits` public and well-founded |
| `JsonLib/Parsec/Order.lean` | `Std.Internal.Parsec` | flat order, CCPO (chain-complete partial order) and `MonoBind` instances for `Parsec`; `Inhabited (Sigma String.Pos)` |
| `JsonLib/TreeMapWf.lean` | `Std.TreeMap.Raw`, `Std.DTreeMap.Internal.Impl` | `sizeOf` lemmas for well-founded recursion through objects |
| `JsonLib/Parser.lean` | `JsonLib.Json.Parser`, `JsonLib.Json` | `@[expose]`; six `partial_fixpoint` functions |
| `JsonLib/Printer.lean` | `JsonLib.Json` | `@[expose]`; `render` well-founded, `compress.go` `partial_fixpoint`; helpers public |
| `JsonLib/FromToJson*.lean` | `JsonLib`, `JsonLib.Json` | classes and instances, as in core |
| `JsonLib/Elab.lean` | `JsonLib.Json` | `json%`, syntax category `jsonLib`, `priority := high` |
| `JsonLib/Deriving.lean` | `JsonLib.Elab.Deriving.FromToJson` | adapted copy of core's handler; `public meta section` |
| `JsonLib/Stream.lean` | `JsonLib.IO.FS.Stream` | `readJson`, `writeJson` |
| `JsonLib/Interop.lean` | `JsonLib.Json`, `JsonLib.JsonNumber` | `toLean`, `ofLean`, low-priority bridge instances; **not** in the root module |
| `JsonLib.lean` | root | imports Stream, Printer, Parser, FromToJson, Elab, Deriving |

## Stage 1: status

### Done

**S1.0 Branch.** `jsonlib` created by the owner.

**S1.1 Equations for `JsonLib`'s definitions.**
* `JsonImpl/ParsecOrder.lean` was moved to `JsonLib/Parsec/Order.lean`, which is now
  `@[expose] public section`. The `Inhabited (Sigma String.Pos)` instance had sat after the
  section's `end` and was therefore private; it was moved inside.
* `JsonImpl/TreeMapWf.lean` was moved to `JsonLib/TreeMapWf.lean` and made a public module.
* Parser: `strCore`, `natCore`, `natCoreNumDigits`, `arrayCore`, `objectCore` and `anyCore` are
  `def … partial_fixpoint` with bodies unchanged.
* Printer: `render` is well-founded on `sizeOf`. Its `renderKV` binding is inlined, because the
  preprocessing of well-founded definitions does not unfold `let`. `compress.go` is
  `partial_fixpoint`. `escapeTable`, `escapeAux`, `needEscape`, `CompressWorkItemKind` and
  `CompressWorkItemQueue` (with its operations) are public. `prelude` was dropped.
* Basic: `countDigits` (with `loop`) is public, with `termination_by n` and `decreasing_by omega`.
  `fromPositiveFloat!` was made public, because the exposed `fromFloat?` calls it.
* Checked from an importing file: `Json.Parser.hexChar.eq_1`, `natCore.eq_1`, `anyCore.eq_1`,
  `strCore.fixpoint_induct`, `compress.go.eq_1`, `render.eq_def`, `JsonNumber.toString.eq_2`,
  `JsonNumber.countDigits.loop.induct`, `escapeAux.eq_1` and `needEscape.go.eq_1` all exist.
  (`decide` does not evaluate the well-founded `countDigits`; this is expected and harmless.)
* `private partial def beq'`/`hash'` were left alone (Stage 2).

**S1.2 Deriving handler.** `JsonLib/Deriving.lean`, adapted from
`~/.elan/toolchains/leanprover--lean4---v4.34.0-rc1/src/lean/Lean/Elab/Deriving/FromToJson.lean`:
* The class names are `` ``JsonLib.ToJson `` and `` ``JsonLib.FromJson ``, and every name inside
  quotations is fully qualified.
* It uses `initialize` and the trace classes `Elab.Deriving.jsonLibToJson`/`jsonLibFromJson`.
* It has `public meta import` of `Lean.Elab.Deriving.Basic`/`Util` and a `public meta section`,
  which is required for importers to see the handler.
* `(ctx : Deriving.Context)` is qualified to avoid an ambiguity.
* Error messages use `privateToUserName`, so that structures declared in a module (and hence
  private) are not shown with mangled names.
* Checked: it coexists with core's handler (`deriving JsonLib.ToJson, Lean.ToJson` on the same type).

**S1.3 Interop.** `JsonLib/Interop.lean`:
* `JsonNumber.toLean/ofLean`.
* `Json.toLean/ofLean`, by well-founded recursion on `sizeOf`. Objects are converted through
  `toList` and rebuilt with `ofList`.
* `instance (priority := low) [Lean.ToJson α] : JsonLib.ToJson α` and the same for `FromJson`.
* The lakefile lists it in `globs` so that it is built although the root does not import it.
* Round-trip lemmas are Stage 2.

**S1.4 Lakefile and removal of `JsonImpl`.**
* `JsonImpl/`, `JsonImpl.lean`, `scripts/check_copy.py` and `scripts/diff_copy.sh` were removed
  with `git rm`.
* `lakefile.toml` lists `JsonGrammar`, `JsonSpecTests`, `JsonLib` (globs `JsonLib`,
  `JsonLib.Interop`), `JsonExamples` and `JsonVerif`, all in `defaultTargets`. There is no
  executable.
* `tests/corpus/` (87 files) is kept for now; it has no consumer any more (owner's call: keep, or
  use it in an example, or delete).

**S1.5 Renames and modules for the grammar and the tests.**
* `git mv JsonSpec JsonGrammar` and `JsonSpec.lean → JsonGrammar.lean`. `JsonSpec` was replaced
  by `JsonGrammar` everywhere except in `JsonSpecTests`, using `perl -pi -e
  's/JsonSpec(?!Tests)/JsonGrammar/g'`, over the grammar, the tests, `docs/` and `README.md`.
* `JsonSpecTests.lean`, `Command.lean`, `Deep.lean`, `Expected.lean`, `README.md` and
  `Part1..16.lean` were taken from `core`. The corpus (`JsonSpecTests/corpus/`, 320 files) was
  already on master.
* Every grammar and test file is a module, converted by a script that inserts `module` after the
  header comment, makes the imports `public` and adds `@[expose] public section`.
* `JsonSpecTests/Command.lean` has `public meta import Lean`,
  `public meta import JsonSpecTests.Expected` and `public meta section`.
* Core's `Nat.ofDigitChars` (used by `JsonGrammar.digitsVal`) is not exposed. Every module that
  evaluates the checker therefore has `import all Init.Data.Nat.ToString`: `JsonGrammar/Decide.lean`,
  `JsonGrammar/Examples.lean`, every `Part*.lean` and `Deep.lean`. Do not redefine `digitsVal`:
  the parser proofs rely on `digitsVal_eq : digitsVal ds = Nat.ofDigitChars 10 ds 0 := rfl`.
* Checked: all 16 parts build (each in about 1 to 5 seconds); `corpus.length = 290`,
  `strictCorpus.length = 21`, 311 theorems in all; `all_cases_1` depends only on `propext`,
  `Classical.choice` and `Quot.sound`. `Deep` (the 500-nested-arrays file, 16.5 GB) is not
  imported by the root and has not been built.

**S1.6 `JsonExamples`.** `JsonExamples.lean` and the topic files `Basics`, `Numbers`, `Instances`,
`Deriving`, `Syntax`, `Files`, `Errors` and `Interop`, plus `README.md`. All build and every
`#guard` passes. Each file has `import JsonLib` and `meta import JsonLib`, because `#guard`/`#eval`
compile their term as `meta` code.

### Changes not in the original plan

* **`json%` has `priority := high`** (`JsonLib/Elab.lean`). `JsonLib.Deriving` imports
  `Lean.Elab.Deriving.*`, which loads core's `Lean.Data.Json` and its `json%`. Without the
  priority, every untyped `json% …` in a file importing `JsonLib` would be ambiguous. With it,
  `json%` in such a file always builds a `JsonLib.Json`; core's `json%` cannot be used there, and
  `(json% …).toLean` (with `JsonLib.Interop`) gives a core value. A nicer solution (choosing
  according to the expected type) is possible later.
* **`meta import` in modules.** Users whose files are modules need only `import JsonLib` for
  definitions, instances and `deriving`. `#eval`/`#guard` additionally need `meta import JsonLib`.
* Others are listed under S1.1 to S1.5 above (`fromPositiveFloat!` public, `import all
  Init.Data.Nat.ToString`, `privateToUserName` in deriving errors).

### Remaining

**S1.7 Port the verification to `JsonVerif`.** Not started. (An attempt to fetch the files was
interrupted before running; `JsonVerif/` does not exist, and master's broken `LeanJsonVerif/` is
still there.)

1. Fetch `core`'s complete verification:
   `mkdir -p JsonVerif/Json JsonVerif/Parsec JsonVerif/Parser JsonVerif/Printer`, then for each
   of `Basic Json/Value Parsec/Rest Parsec/WP Parser/Number Parser/String Parser/Value
   Printer/Compress Printer/Escape Printer/Number Printer/Text Theorems` run
   `git show core:LeanJsonVerif/<f>.lean > JsonVerif/<f>.lean`, and
   `git show core:LeanJsonVerif.lean > JsonVerif.lean`. Do **not** fetch
   `LeanJsonVerif/TreeMapWf.lean`: it is replaced by `JsonLib.TreeMapWf`. Sizes on `core`:
   about 6,950 lines in total; the largest files are `Parser/Value` (1,456 lines), `Parser/String` (1,240),
   `Parser/Number` (699) and `Printer/Number` (676).
2. `git rm -r -q LeanJsonVerif LeanJsonVerif.lean` (master's broken half-port).
3. Mechanical renaming, in this order:
   * `Lean.Json.Parser` → `JsonLib.Json.Parser` (about 45 occurrences);
   * `Lean.JsonNumber` → `JsonLib.JsonNumber` (about 42);
   * the remaining `Lean.Json` → `JsonLib.Json` (about 246);
   * `namespace Lean.Json` → `namespace JsonLib.Json` (in `Json/Value.lean` and
     `Printer/Compress.lean`);
   * `open Lean …` → `open JsonLib …` where it was opened for JSON names;
   * the imports `Lean.Data.Json.*` → `JsonLib.*`, and `LeanJsonVerif.TreeMapWf` →
     `JsonLib.TreeMapWf`;
   * namespace and imports `LeanJsonVerif` → `JsonVerif`;
   * `JsonSpec` → `JsonGrammar` (use the `(?!Tests)` regex).
   Unqualified `JsonNumber` (17 uses) resolves once `JsonLib` is open.
4. `JsonVerif/Basic.lean`: the abbreviations `parse`/`compress` point to
   `JsonLib.Json.parse`/`JsonLib.Json.compress`.
5. Private names: remove the three `open private … from Lean.Data.Json.*` lines (JsonLib's
   helpers are public now). Replace the one for `skipWs` (in `Parsec/Rest.lean`) with
   `import all Std.Internal.Parsec.String`. Drop `import Batteries.Tactic.OpenPrivate` if it is
   no longer used, and check whether any other Batteries import is still needed.
6. Make every file a module, with the conversion script described in S1.5 (it inserts `module`,
   makes the imports `public` and adds `@[expose] public section`; rewrite it if it is gone). Some
   proofs may need `import all JsonLib.<Module>` or `import all Init.Data.Nat.ToString` where
   exposure is not enough.
7. The proofs unfold `hexChar`, `finishSurrogatePair`, `escapedChar`, `lookahead`, `numSign`,
   `JsonNumber.shiftl/shiftr/fromInt/toString`, `countDigits(.loop)`, `escapeAux`,
   `needEscape(.go)`, `escapeTable`, `renderString` and `compress.go`. These have the same names
   and bodies in `JsonLib` as on `core`, so differences should be limited to name resolution.
8. `lake build JsonVerif`, one module at a time if memory is tight. Fix what remains (expected:
   name-resolution slips, `@[expose]`/`import all` gaps, and the fact that core's `Lean.Json`
   objects are `Std.TreeMap.Raw String Json` with `compare`, as JsonLib's are).
9. Check: `#print axioms` for `JsonVerif.parse_sound`, `parse_error_of_not_isJsonText`,
   `parse_ok_of_isJsonText`, `parse_equiv_of_strict`, `compress_jsonText` and `parse_compress`
   shows only `propext`, `Classical.choice` and `Quot.sound`; and
   `grep -rn sorry JsonLib JsonGrammar JsonVerif JsonExamples` finds nothing except comments.

**S1.8 CI and documentation.**
* `.github/workflows/lean_action_ci.yml`: a single `lake build` of the default targets (which
  includes `JsonExamples`, so every `#guard` runs in CI). Remove the steps for the copy check and
  the executable. Keep `JsonSpecTests.Deep` out of CI (it needs 16.5 GB).
* `README.md`: the new structure table; the theorem table, now about `JsonLib`; a section
  "Using the library" (installation through Lake, `import JsonLib`, the `open Lean hiding …`
  idiom, `meta import` for `#eval` in modules, a pointer to `JsonExamples/`); a findings section
  pointing to `docs/findings/`.
* New `JsonLib/README.md`: a map of the API; what is verified (parser, `compress`); what is not
  (`pretty`/`render`, `BEq`/`Hashable`, `FromJson`/`ToJson`, deriving, streams).
* Update the references to `JsonImpl`, `LeanJsonVerif` and `JsonSpec` in `docs/` (`JsonSpec` is
  already renamed there; check `JsonImpl` and `LeanJsonVerif`).

**Final verification of Stage 1.**
1. `lake build` builds every default target without errors.
2. `JsonSpecTests` builds (311 theorems).
3. No `sorry`; standard axioms only for T1 to T5.
4. `JsonExamples` builds with every `#guard` passing.
5. A scratch file importing both `Lean.Data.Json` and `JsonLib` compiles, with
   `deriving JsonLib.ToJson` and `json%` working.
6. The CI workflow is checked by reading it (the owner pushes).

## Issues found so far (for later stages)

* **`0.e-N`:** `JsonNumber.toString` prints a zero mantissa with scale above ten as `0.e-N`,
  which is invalid JSON (inherited from core; `docs/findings/`). The printer theorems assume
  `PrintableNumbers` because of this.
* **`pretty` lists object members in reverse key order** (`render` folds with `::`), while
  `compress` lists them in ascending order. Inherited from core.
* **Missing fields:** decoding an object with a missing field reports the type error of `null`
  (for example "Config.port: Natural number expected") rather than that the field is missing.
* **`Except` has no `BEq` instance** in core, so `#guard r == .ok x` does not work; the examples
  use `.toOption == some x` and `matches .error _`. Consider providing a `BEq`/`DecidableEq`
  helper or documenting the idiom.
* **Streams:** `readJson`/`writeJson` live in `JsonLib.IO.FS.Stream`, so `h.writeJson` dot
  notation does not reach them (core owns `IO.FS.Stream.writeJson`). Find a better API.
* **`json%` and core:** see "Changes not in the original plan" above; type-directed selection
  would be nicer.

## Later stages (outline)

**Stage 2: correctness fixes, with the proofs updated.**
* Fix `0.e-N` (zero mantissa) in `JsonNumber.toString`.
* Print numbers in canonical scientific form (`1.5e-288` rather than `0.00000000015e-289`).
* Decide on positive exponents and on a signed exponent in `JsonNumber`. This changes the type,
  so `toValue` and the number theorems change.
* Then remove `PrintableNumbers` from T4/T5 and re-prove them.
* Replace `partial beq'`/`hash'` with structural definitions and prove `BEq` lawful.
* Restate the bound on printed length over `JsonLib`.
* Prove the round-trip lemmas of `Interop` (`ofLean (toLean j) = j` up to object well-formedness).
* Fix the member order of `pretty`.

**Stage 3: user experience.**
* `FromJson` errors with the path to the failing field, and "missing field" messages.
* `Repr Json` and `DecidableEq Json`.
* Verify `pretty` (needs a theory of `Std.Format`, or a simpler pretty-printer of our own).
* JSON Pointer (RFC 6901) and convenient chains of `getObjVal?`.
* Streaming or incremental parsing, if wanted.
* Packaging for Reservoir (the Lean package registry): versioning and a documentation site.
* A better stream API, and type-directed `json%`.

**Upstream.**
* Report the `0.e-N` bug to lean4, with the reproduction from `docs/findings/`.
* Consider contributing the `partial_fixpoint` versions of core's parser and printer.

## Risks

* Exposure: a proof may need a body that is not exposed. Remedy: `import all <Module>` in that
  proof module; for `decide`, `import all` the module that defines the stuck function.
* A deriving handler registered with `initialize` cannot be used in the module that defines it.
  The examples import `JsonLib`, which is fine.
* Each `JsonSpecTests` part needs some memory; build them one at a time if memory is short. Keep
  `Deep` out of the default targets.
