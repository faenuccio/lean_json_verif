/-
# The command generating one theorem per test file

`json_spec_tests "<directory>" <proof>` reads, at elaboration time, every `.json` file of the
directory and elaborates for each one a theorem stating that its bytes are, or are not, a JSON text
according to `JsonSpec`, the formalisation of RFC 8259 (Request for Comments 8259, "The
JavaScript Object Notation (JSON) Data Interchange Format"). The expected outcome comes from
`JsonSpec.Tests.Expected`. Nothing is written by hand: the corpus is the single source of truth.
The command runs when the module that contains it is compiled. Lake does not know that the module
depends on the files of the corpus, so a change to them alone does not cause a new compilation:
after refetching the corpus, remove `.lake/build` (a fresh checkout, as in continuous integration,
always compiles everything).

For a file `<name>.json` with bytes `bs`, the theorem `JsonSpec.Tests.<name>` states

* `JsonSpec.IsJsonBytes bs`, or its negation, according to the expectation: the
  bytes are the encoding in UTF-8 (the 8-bit Unicode Transformation Format) of a text of the grammar of
  the RFC, without limits on numbers;
* and, for the implementation-defined files with an expectation for the strict reading, the theorem
  `JsonSpec.Tests.<name>_strict` states `∃ v, JsonSpec.StrictBytes bs v`
  (the bytes have a value under the policy that rejects lone surrogates and repeated names) or its
  negation.

The bytes are embedded as a list of numerals, such as `[0x5B, 0x5D]`, so the theorem is about exactly what
is in the file, whether or not it is valid UTF-8. The docstring of the theorem shows the text, if there is
one.

The proof term is a parameter of the command; `Corpus.lean` supplies `by decide +kernel`, which
evaluates the checker `JsonSpec.checkBytes`, or `JsonSpec.evaluateBytes`, in the kernel; they are sound
and complete by `JsonSpec.checkBytes_iff` and `JsonSpec.evaluateBytes_iff`.

**Files with a proof of their own.** After the general proof, lines `| "<file>" := <proof>` give other proofs for single
files. A file that is too long to be written out as a list of numerals gets a line
`| "<file>" = <bytes> := <proof>`, where `<bytes>` is a shorter expression for its content, such as
`List.replicate 100000 0x5B`. The theorem is then about this expression. That its value is the content of the
file is checked by the command, which computes it with compiled code and compares the two; the kernel does not see the
file. For the other files, too, it is the command and not the kernel that reads the file and writes the numerals.

Two summary declarations are generated as well: `JsonSpec.Tests.corpus` (and `strictCorpus`) list
`(file name, bytes, expected)` for every tested file, and the theorems `JsonSpec.Tests.all_cases`
(and `all_cases_strict`) state that the expectation holds for every entry of the list. They are put together from the
theorems of the single files, so that nothing is evaluated twice.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Eval
public import JsonSpec.Proofs.Bytes
public meta import JsonSpec.Tests.Expected

public meta section

open Lean Elab Command

namespace JsonSpec.Tests

/-- The declaration name of the theorem for a test file: `JsonSpec.Tests.<stem>`, where the stem
(the file name without `.json`) is taken verbatim as one atomic component. Stems made of letters,
digits and `_` give ordinary names (`JsonSpec.Tests.y_array_empty`); the others are written with
guillemets (`JsonSpec.Tests.«n_number_1.0e-»`). Taking the stem verbatim keeps the map from files
to theorems injective (the corpus contains both `n_number_1.0e-.json` and `n_number_1.0e+.json`). -/
def declNameOf (fileName : String) : Name :=
  `JsonSpec.Tests ++ Name.mkSimple ((System.FilePath.mk fileName).fileStem.getD fileName)

/-- Resolve the directory named in the command: first relative to the directory of the source
file being elaborated (so that `"corpus"` names the directory next to `Corpus.lean` whatever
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

/-- The statement that the bytes are (or are not) a JSON text. -/
def validStatement (lit : TSyntax `term) (expected : Bool) : CommandElabM (TSyntax `term) :=
  if expected then `(JsonSpec.IsJsonBytes $lit)
  else `(¬ JsonSpec.IsJsonBytes $lit)

/-- The statement that the bytes have (or have not) a value in the strict reading. -/
def strictStatement (lit : TSyntax `term) (expected : Bool) : CommandElabM (TSyntax `term) :=
  if expected then `(∃ v, JsonSpec.StrictBytes $lit v)
  else `(¬ ∃ v, JsonSpec.StrictBytes $lit v)

/-- The longest file whose bytes are written out as a list of numerals. A longer one has to be given by an
expression (see the file header). -/
def maxLiteralBytes : Nat := 10000

/-- The files of the corpus directory that are not tests. Anything else whose name does not end in
`.json` produces a warning, so that no test file is overlooked because of its name. -/
def otherFiles : List String := ["LICENSE", "SOURCE.txt"]

/-- A string literal carrying exactly `s`. -/
def strLit (s : String) : TSyntax `term := ⟨Syntax.mkStrLit s⟩

/-- A byte as a hexadecimal numeral with two digits, such as `0x5B`. -/
def byteLit (b : UInt8) : TSyntax `term :=
  let digit (n : Nat) : Char := (Nat.digitChar n).toUpper
  ⟨Syntax.mkNumLit (String.ofList ['0', 'x', digit (b.toNat / 16), digit (b.toNat % 16)])⟩

/-- The list of the bytes of an array. -/
def bytesLit (bytes : ByteArray) : CommandElabM (TSyntax `term) :=
  let elems := bytes.data.map byteLit
  `([$elems,*])

/-- The value of an expression for the content of a file, computed by compiled code. -/
unsafe def evalBytesUnsafe (e : TSyntax `term) : CommandElabM (List UInt8) :=
  liftTermElabM <| Term.evalTerm (List UInt8) (mkApp (mkConst ``List [0]) (mkConst ``UInt8)) e

@[implemented_by evalBytesUnsafe]
opaque evalBytes (e : TSyntax `term) : CommandElabM (List UInt8)

/-- A line of the command about a single file: an expression for its bytes, or none, if they are to be
written out; the proof; and the proof for the strict reading, if that is tested. -/
syntax fileProof := "| " str (" = " term)? " := " term (", " term)?

/-- `json_spec_tests "<directory>" <proof>`: for every `.json` file of the directory, elaborate the
theorem that its bytes are or are not a JSON text according to `JsonSpec`, with `<proof>` (typically
`by decide +kernel`) as proof term, and the summary declarations `corpus`, `strictCorpus`, `all_cases` and
`all_cases_strict`. Lines `| "<file>" = <bytes> := <proof>, <proof for the strict reading>` may follow, for files with a
proof of their own, one line for each; `= <bytes>` and the second proof are optional, and the second is refused if the
file has no expectation for the strict reading. See the file header. -/
syntax (name := jsonSpecTests) "json_spec_tests " str term fileProof* : command

/-- One test file to be turned into a theorem. -/
structure Case where
  /-- The file name, with its extension. -/
  fileName : String
  /-- The declaration name of the theorem (without the `_strict` suffix). -/
  declName : Name
  /-- The bytes of the file, as they stand in the theorem. -/
  bytes : TSyntax `term
  /-- Whether the bytes are expected to be a JSON text. -/
  valid : Bool
  /-- Whether the bytes are expected to have a value in the strict reading, when tested. -/
  strict : Option Bool
  /-- The proof of the theorem. -/
  proof : TSyntax `term
  /-- The proof for the strict reading. -/
  strictProof : TSyntax `term
  /-- The docstring of the theorem: what the file contains, in readable form. -/
  doc : String

@[command_elab jsonSpecTests]
def elabJsonSpecTests : CommandElab
  | `(json_spec_tests $dir:str $proof:term $fileProofs:fileProof*) => do
    let dirPath ← resolveDir dir.getString
    let entries ← (dirPath.readDir : IO _)
    let fileNames := (entries.map (·.fileName)).filter (·.endsWith ".json") |>.qsort (· < ·)
    -- Every entry of the directory is a test or known not to be one.
    for entry in entries do
      unless fileNames.contains entry.fileName || otherFiles.contains entry.fileName do
        logWarning m!"json_spec_tests: unexpected file '{entry.fileName}' in '{dirPath}': it is not \
          tested, since its name does not end in '.json'"
    -- Stale entries in the table.
    for (name, _) in iExpected do
      unless fileNames.contains name do
        logWarning m!"json_spec_tests: '{name}' is listed in JsonSpec.Tests.iExpected but is not \
          in '{dirPath}'"
    -- The files with a proof of their own.
    let mut own : Std.HashMap String (Option (TSyntax `term) × TSyntax `term × TSyntax `term) := {}
    for line in fileProofs do
      let `(fileProof| | $file:str $[= $bytes?:term]? := $p:term $[, $strict?:term]?) := line
        | throwUnsupportedSyntax
      unless fileNames.contains file.getString do
        throwErrorAt file "json_spec_tests: '{file.getString}' is not in '{dirPath}'"
      if own.contains file.getString then
        throwErrorAt file "json_spec_tests: there is already a line for '{file.getString}'"
      if let some s := strict? then
        unless expected file.getString matches .test _ (some _) do
          throwErrorAt s "json_spec_tests: '{file.getString}' has no expectation for the strict reading, so \
            this proof would not be used"
      own := own.insert file.getString (bytes?, p, strict?.getD proof)
    let mut cases : Array Case := #[]
    let mut notUtf8 := 0
    let mut unknown := 0
    let mut seen : Std.HashMap Name String := {}
    for name in fileNames do
      let .test valid strict := expected name
        | logWarning m!"json_spec_tests: no expectation for '{name}'; no theorem generated"
          unknown := unknown + 1
      let content ← IO.FS.readBinFile (dirPath / name)
      let declName := declNameOf name
      if let some other := seen[declName]? then
        throwError "json_spec_tests: '{name}' and '{other}' both yield the declaration name '{declName}'"
      seen := seen.insert declName name
      let text? := String.fromUTF8? content
      if text?.isNone then notUtf8 := notUtf8 + 1
      let (bytes?, proof, strictProof) := own.getD name (none, proof, proof)
      let (bytes, doc) ← match bytes? with
        | some e =>
          -- The link between the theorem and the file.
          unless (← evalBytes e) == content.data.toList do
            throwErrorAt e "json_spec_tests: this is not the content of '{name}'"
          pure (e, s!"`{name}`, {content.size} bytes.")
        | none =>
          if content.size > maxLiteralBytes then
            throwError "json_spec_tests: '{name}' has {content.size} bytes, too many to be written out; \
              add a line '| \"{name}\" = <bytes> := <proof>'"
          pure (← bytesLit content, match text? with
            | some text => s!"`{name}`, with the text {text.quote}."
            | none => s!"`{name}`, whose bytes are not valid UTF-8.")
      cases := cases.push { fileName := name, declName, bytes, valid, strict, proof, strictProof, doc }
    let strictCases := cases.filterMap fun c => c.strict.map (c, ·)
    -- One theorem per case (two when the strict reading is tested).
    for c in cases do
      elabCommand (← `(theorem $(mkIdent (`_root_ ++ c.declName)) : $(← validStatement c.bytes c.valid) := $c.proof))
      addDocStringCore c.declName c.doc
    for (c, b) in strictCases do
      let name := c.declName.appendAfter "_strict"
      elabCommand (← `(theorem $(mkIdent (`_root_ ++ name)) : $(← strictStatement c.bytes b) := $c.strictProof))
      addDocStringCore name c.doc
    -- The summary: the corpus as data, and one theorem over the whole list.
    let entry (c : Case) (b : Bool) : CommandElabM (TSyntax `term) :=
      `(($(strLit c.fileName), $(c.bytes), $(quote b)))
    -- Declaration names are passed as `mkIdent` antiquotations: written literally in a quotation
    -- they would receive hygiene scopes.
    let summaryId (s : Name) : Ident := mkIdent (`_root_.JsonSpec.Tests ++ s)
    let corpusId := summaryId `corpus
    let strictCorpusId := summaryId `strictCorpus
    elabCommand (← `(
      /-- Every file of the corpus, as `(file name, bytes, whether they are a JSON text)`. -/
      def $corpusId : List (String × List UInt8 × Bool) := [$(← cases.mapM fun c => entry c c.valid),*]))
    elabCommand (← `(
      /-- The files with an expectation for the strict reading, as `(file name, bytes, expected outcome)`. -/
      def $strictCorpusId : List (String × List UInt8 × Bool) :=
        [$(← strictCases.mapM fun (c, b) => entry c b),*]))
    -- The step for one entry, from the theorem of its file, which says that the bytes are or are not such.
    let step (name : Name) (b : Bool) : CommandElabM (TSyntax `tactic) :=
      let h := mkIdent (`_root_ ++ name)
      if b then `(tactic| refine List.forall_mem_cons.mpr ⟨iff_of_true $h rfl, ?_⟩)
      else `(tactic| refine List.forall_mem_cons.mpr ⟨iff_of_false $h Bool.false_ne_true, ?_⟩)
    let allSteps (list : Ident) (steps : Array (TSyntax `tactic)) : CommandElabM (Array (TSyntax `tactic)) :=
      return #[← `(tactic| unfold $list:ident)] ++ steps ++ #[← `(tactic| exact List.forall_mem_nil _)]
    let steps ← allSteps corpusId (← cases.mapM fun c => step c.declName c.valid)
    let strictSteps ← allSteps strictCorpusId
      (← strictCases.mapM fun (c, b) => step (c.declName.appendAfter "_strict") b)
    elabCommand (← `(
      /-- The expectation holds for every entry of the corpus list. -/
      theorem $(summaryId `all_cases) : ∀ p ∈ $corpusId,
          (JsonSpec.IsJsonBytes p.2.1 ↔ p.2.2 = true) := by $[$steps]*))
    elabCommand (← `(
      /-- The expectation holds for every entry of the strict corpus list. -/
      theorem $(summaryId `all_cases_strict) : ∀ p ∈ $strictCorpusId,
          ((∃ v, JsonSpec.StrictBytes p.2.1 v) ↔ p.2.2 = true) := by $[$strictSteps]*))
    logInfo m!"json_spec_tests: {fileNames.size} files in '{dirPath}': \
      {cases.size + strictCases.size} theorems generated ({cases.size} of validity, {strictCases.size} of \
      the strict reading; {notUtf8} of the files are not valid UTF-8), {unknown} files without expectation"
  | _ => throwUnsupportedSyntax

end JsonSpec.Tests
