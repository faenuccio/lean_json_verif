/-
# The command generating one theorem per test file

`json_spec_tests "<directory>" <proof>` reads, at elaboration time, every `.json` file of the
directory and elaborates for each one a theorem stating that the text is, or is not, a JSON text
according to `JsonSpec`, the formalisation of RFC 8259 (Request for Comments 8259, "The
JavaScript Object Notation (JSON) Data Interchange Format"). The expected outcome comes from
`JsonSpec.Tests.Expected`. Nothing is written by hand: the corpus is the single source of truth.
The command runs when the module that contains it is compiled. Lake does not know that the module
depends on the files of the corpus, so a change to them alone does not cause a new compilation:
after refetching the corpus, remove `.lake/build` (a fresh checkout, as in continuous integration,
always compiles everything).

For a file `<name>.json` with text `t`, the theorem `JsonSpec.Tests.<name>` states

* `JsonSpec.IsJsonText JsonSpec.Limits.none t.toList`, or its negation, according to the
  expectation (the grammar of the RFC itself, without limits on numbers);
* and, for the implementation-defined files with an expectation for the strict reading, the theorem
  `JsonSpec.Tests.<name>_strict` states `∃ v, JsonSpec.StrictText JsonSpec.Limits.none t.toList v`
  (the text has a value under the policy that rejects lone surrogates and repeated names) or its
  negation.

The text is embedded as a string literal, so the theorem is about exactly the bytes of the file
(a Lean `String` is by construction the UTF-8 (Unicode Transformation Format, 8-bit) encoding of
`t.toList`). Files whose bytes are not valid UTF-8 are outside the model (RFC 8259 §8.1 places
the encoding outside the grammar); they are skipped, logged, and must be listed in
`JsonSpec.Tests.Expected`, otherwise a warning is issued.

Two summary declarations are generated as well: `JsonSpec.Tests.corpus` (and `strictCorpus`) list
`(file name, text, expected)` for every tested file, and the theorems `JsonSpec.Tests.all_cases`
(and `all_cases_strict`) state that the expectation holds for every entry of the list, each
proved by a single `decide` through the decidability instances of `JsonSpec.Proofs.Complete`.

The proof term is a parameter of the command; the part modules supply `by decide`, which
evaluates the checker `JsonSpec.check`, or `JsonSpec.evaluate`, in the kernel, sound and complete by
`JsonSpec.Proofs.Sound` and `JsonSpec.Proofs.Complete`.
-/
module

public meta import Lean
public import JsonSpec.Proofs.Complete
public meta import JsonSpec.Tests.Expected

public meta section

open Lean Elab Command

namespace JsonSpec.Tests

/-- One test file to be turned into a theorem. -/
structure Case where
  /-- The file name, with its extension. -/
  fileName : String
  /-- The declaration name of the theorem (without the `_strict` suffix). -/
  declName : Name
  /-- The text of the file. -/
  text : String
  /-- Whether the text is expected to be a JSON text. -/
  valid : Bool
  /-- Whether the text is expected to have a value in the strict reading, when tested. -/
  strict : Option Bool

/-- The declaration name of the theorem for a test file: `JsonSpec.Tests.<stem>`, where the stem
(the file name without `.json`) is taken verbatim as one atomic component. Stems made of letters,
digits and `_` give ordinary names (`JsonSpec.Tests.y_array_empty`); the others are written with
guillemets (`JsonSpec.Tests.«n_number_1.0e-»`). Taking the stem verbatim keeps the map from files
to theorems injective (the corpus contains both `n_number_1.0e-.json` and `n_number_1.0e+.json`). -/
def declNameOf (fileName : String) : Name :=
  `JsonSpec.Tests ++ Name.mkSimple ((System.FilePath.mk fileName).fileStem.getD fileName)

/-- Resolve the directory named in the command: first relative to the directory of the source
file being elaborated (so that `"corpus"` names the directory next to the part modules whatever
the current directory is: under `lake build` of this package, under the build of a package that
depends on it, or in the editor), then relative to the current directory. -/
def resolveDir (dir : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := dir
  let file ← getFileName
  if let some parent := (System.FilePath.mk file).parent then
    let q := parent / p
    if ← q.isDir then return q
  if ← p.isDir then return p
  throwError "json_spec_tests: directory '{dir}' not found (tried relative to the directory of \
    '{file}' and relative to the current directory)"

/-- The statement that the text is (or is not) a JSON text. -/
def validStatement (lit : TSyntax `term) (expected : Bool) : CommandElabM (TSyntax `term) :=
  if expected then `(JsonSpec.IsJsonText JsonSpec.Limits.none ($lit).toList)
  else `(¬ JsonSpec.IsJsonText JsonSpec.Limits.none ($lit).toList)

/-- The statement that the text has (or has not) a value in the strict reading. -/
def strictStatement (lit : TSyntax `term) (expected : Bool) : CommandElabM (TSyntax `term) :=
  if expected then `(∃ v, JsonSpec.StrictText JsonSpec.Limits.none ($lit).toList v)
  else `(¬ ∃ v, JsonSpec.StrictText JsonSpec.Limits.none ($lit).toList v)

/-- The largest file for which a theorem is generated. The statements are proved by `decide`,
which evaluates `JsonSpec.check` in the kernel; the cost grows with the length of the text, and
two files of the corpus (a hundred thousand and a quarter of a million bytes of unbalanced
brackets) are far beyond what the kernel can reduce in reasonable time and memory. They are
skipped and named in `README.md` (next to this file). Every other file of the corpus is well under this
bound. -/
def maxDecidableBytes : Nat := 10000

/-- Files whose theorems need exceptional resources. `i_structure_500_nested_arrays.json`, five
hundred nested arrays, makes `decide` evaluate the checker to depth five hundred in the kernel,
which takes 16.5 GB of memory and four and a half minutes on sixteen cores — beyond the memory of
the runners of GitHub Actions (16 GB), whereas every other file of the corpus is cheap. The parts
(`json_spec_tests part k of n …`) skip these files; `json_spec_tests heavy …` generates their
theorems alone, in `Deep.lean`, which is built on demand. -/
def heavyFiles : List String := ["i_structure_500_nested_arrays.json"]

/-- A string literal carrying exactly `s`. -/
def strLit (s : String) : TSyntax `term := ⟨Syntax.mkStrLit s⟩

/-- `json_spec_tests "<directory>" <proof>`: for every `.json` file of the directory, elaborate the
theorem that its text is or is not a JSON text according to `JsonSpec`, with `<proof>` (typically
`by decide`) as proof term. See the file header.

`json_spec_tests part <k> of <n> "<directory>" <proof>`, with `1 ≤ k ≤ n`, does the same for the
files whose index in the sorted list of tested files (the files of `heavyFiles` set apart) is
congruent to `k − 1` modulo `n`, and names the summary declarations `corpus_k`, `strictCorpus_k`,
`all_cases_k` and `all_cases_strict_k`. The proofs of a file are held in memory until the file is
written, so the corpus is divided over several modules, each elaborating one part; the whole
`corpus` and `all_cases` are then assembled in `Tests.lean` from the parts.

`json_spec_tests heavy "<directory>" <proof>` generates the theorems of the files of `heavyFiles`
alone, with the summary declarations `corpus_heavy`, `strictCorpus_heavy`, `all_cases_heavy` and
`all_cases_strict_heavy`. -/
syntax (name := jsonSpecTests)
  "json_spec_tests " (&"part " num &" of " num)? (&"heavy ")? str term : command

@[command_elab jsonSpecTests]
def elabJsonSpecTests : CommandElab
  | `(json_spec_tests $[part $k?:num of $n?:num]? $[heavy%$heavy?]? $dir:str $proof:term) => do
    let heavy := heavy?.isSome
    let part? : Option (Nat × Nat) ← match k?, n? with
      | some k, some n =>
        let k := k.getNat
        let n := n.getNat
        unless 1 ≤ k ∧ k ≤ n do
          throwError "json_spec_tests: 'part {k} of {n}' requires 1 ≤ {k} ≤ {n}"
        if heavy then
          throwError "json_spec_tests: 'part' and 'heavy' cannot be combined"
        pure (some (k, n))
      | _, _ => pure none
    let dirPath ← resolveDir dir.getString
    let entries ← (dirPath.readDir : IO _)
    let fileNames := (entries.map (·.fileName)).filter (·.endsWith ".json") |>.qsort (· < ·)
    -- Stale entries in the expectation table.
    for name in skippedNonUtf8 ++ iExpected.map (·.1) do
      unless fileNames.contains name do
        logWarning m!"json_spec_tests: '{name}' is listed in JsonSpec.Tests.Expected but is not \
          in '{dirPath}'"
    let mut cases : Array Case := #[]
    let mut skipped : Array String := #[]
    let mut tooLarge : Array String := #[]
    let mut unknown : Array String := #[]
    let mut seen : Std.HashMap Name String := {}
    for name in fileNames do
      let bytes ← IO.FS.readBinFile (dirPath / name)
      let expectation := expected name
      match String.fromUTF8? bytes with
      | none =>
        skipped := skipped.push name
        logInfo m!"json_spec_tests: skipped '{name}': not valid UTF-8 (outside the model)"
        if expectation matches .test .. then
          logWarning m!"json_spec_tests: '{name}' is not valid UTF-8 but JsonSpec.Tests.Expected \
            does not list it as skipped"
      | some text =>
        if bytes.size > maxDecidableBytes then
          tooLarge := tooLarge.push name
          logInfo m!"json_spec_tests: skipped '{name}': {bytes.size} bytes, beyond the size at \
            which the decision procedure can be evaluated by the kernel"
        else
        match expectation with
        | .skip =>
          logWarning m!"json_spec_tests: '{name}' is listed as not valid UTF-8 in \
            JsonSpec.Tests.Expected, but it is; no theorem generated"
          unknown := unknown.push name
        | .unknown =>
          logWarning m!"json_spec_tests: no expectation for '{name}'; no theorem generated"
          unknown := unknown.push name
        | .test valid strict =>
          let declName := declNameOf name
          if let some other := seen[declName]? then
            throwError "json_spec_tests: '{name}' and '{other}' both yield the declaration \
              name '{declName}'"
          seen := seen.insert declName name
          -- The literal must carry the text exactly.
          unless (strLit text).raw.isStrLit? == some text do
            throwError "json_spec_tests: the text of '{name}' does not survive as a string literal"
          cases := cases.push { fileName := name, declName, text, valid, strict }
    -- The files needing exceptional resources are set apart: `heavy` selects them alone, and
    -- otherwise they are excluded. Then the selection of a part, taken from the sorted list of
    -- the remaining tested files, so that the parts together cover it exactly once.
    cases := cases.filter fun c => heavyFiles.contains c.fileName == heavy
    let total := cases.size
    if let some (k, n) := part? then
      let mut selected : Array Case := #[]
      let mut i := 0
      for c in cases do
        if i % n == k - 1 then selected := selected.push c
        i := i + 1
      cases := selected
    -- One theorem per case (two when the strict reading is tested).
    let mut nStrict := 0
    for c in cases do
      let lit := strLit c.text
      let id := mkIdent (`_root_ ++ c.declName)
      let stmt ← validStatement lit c.valid
      elabCommand (← `(theorem $id : $stmt := $proof))
      if let some b := c.strict then
        nStrict := nStrict + 1
        let idS := mkIdent (`_root_ ++ c.declName.appendAfter "_strict")
        let stmtS ← strictStatement lit b
        elabCommand (← `(theorem $idS : $stmtS := $proof))
    -- The summary: the corpus as data, and one theorem over the whole list.
    let entry (c : Case) (b : Bool) : CommandElabM (TSyntax `term) :=
      `(($(strLit c.fileName), $(strLit c.text), $(quote b)))
    let validEntries ← cases.mapM fun c => entry c c.valid
    let strictCases := cases.filterMap fun c => c.strict.map (c, ·)
    let strictEntries ← strictCases.mapM fun (c, b) => entry c b
    -- Declaration names are passed as `mkIdent` antiquotations: written literally in a quotation
    -- they would receive hygiene scopes. For a part they carry the suffix `_k`.
    let suffix := if heavy then "_heavy" else match part? with | some (k, _) => s!"_{k}" | none => ""
    let summaryId (s : String) : Ident := mkIdent (`_root_.JsonSpec.Tests ++ Name.mkSimple (s ++ suffix))
    let corpusId := summaryId "corpus"
    let strictCorpusId := summaryId "strictCorpus"
    let allCasesId := summaryId "all_cases"
    let allCasesStrictId := summaryId "all_cases_strict"
    elabCommand (← `(
      /-- Every tested file of the corpus, as `(file name, text, whether it is a JSON text)`. -/
      def $corpusId : List (String × String × Bool) := [$validEntries,*]))
    elabCommand (← `(
      /-- The files with an expectation for the strict reading, as `(file name, text, expected outcome)`. -/
      def $strictCorpusId : List (String × String × Bool) := [$strictEntries,*]))
    elabCommand (← `(
      /-- The expectation holds for every entry of the corpus list. -/
      theorem $allCasesId : ∀ p ∈ $corpusId,
          (JsonSpec.IsJsonText JsonSpec.Limits.none p.2.1.toList ↔ p.2.2 = true) := $proof))
    elabCommand (← `(
      /-- The expectation holds for every entry of the strict corpus list. -/
      theorem $allCasesStrictId : ∀ p ∈ $strictCorpusId,
          ((∃ v, JsonSpec.StrictText JsonSpec.Limits.none p.2.1.toList v) ↔ p.2.2 = true) :=
        $proof))
    let partMsg :=
      if heavy then m!" (files set apart as heavy: {cases.size})"
      else match part? with
        | some (k, n) => m!" (part {k} of {n}: {cases.size} of the {total} tested files, the \
            heavy files set apart)"
        | none => m!" (the heavy files set apart)"
    logInfo m!"json_spec_tests: {fileNames.size} files in '{dirPath}'{partMsg}: \
      {cases.size + nStrict} theorems generated ({cases.size} of validity, {nStrict} of \
      the strict reading), {skipped.size} files skipped (not valid UTF-8), {tooLarge.size} skipped \
      (too large), {unknown.size} files without expectation"
  | _ => throwUnsupportedSyntax

end JsonSpec.Tests
