/-
Differential test: the copy `JsonImpl` against the toolchain's `Lean.Data.Json`.

For every file of the corpus directory (by default `tests/corpus`), both parsers are run on
its contents. They must agree on acceptance; when both accept, the data must be equal (by the
toolchain's `BEq Json`), the two `compress` printers and the two `pretty` printers must agree
on both data, and the copy must parse its own `compress` output back to a datum with the same
`compress` output.

Usage: `lake exe lean_json_verif [directory]`; exit status 0 if there is no disagreement.
-/
import Lean.Data.Json
import JsonImpl

open Lean

def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Compare the toolchain's parser and printers with the copies on one text. -/
def check (name : String) (s : String) : IO Bool := do
  let a := Lean.Json.parse s
  let b := JsonImpl.Json.parse s
  match a, b with
  | .ok ja, .ok jb =>
    let okData := ja == jb
    let okCompress := Lean.Json.compress ja == JsonImpl.Json.compress jb
    let okCompress' := Lean.Json.compress jb == JsonImpl.Json.compress ja
    let okPretty := Lean.Json.pretty ja == JsonImpl.Json.pretty jb
    -- Structural equality after a round trip is not to be expected: the number `1.0` is parsed
    -- to `⟨10, 1⟩`, printed as `1` and parsed again to `⟨1, 0⟩`. The printed texts must agree.
    let okRoundTrip := match JsonImpl.Json.parse (JsonImpl.Json.compress jb) with
      | .ok j' => JsonImpl.Json.compress j' == JsonImpl.Json.compress jb
      | .error _ => false
    let ok := okData && okCompress && okCompress' && okPretty && okRoundTrip
    unless ok do
      IO.eprintln s!"DISAGREEMENT {name}: data={okData} compress={okCompress} \
        compress'={okCompress'} pretty={okPretty} roundTrip={okRoundTrip}"
    pure ok
  | .error _, .error _ => pure true
  | .ok _, .error e => do
    IO.eprintln s!"DISAGREEMENT {name}: the toolchain accepts, the copy rejects ({e})"
    pure false
  | .error e, .ok _ => do
    IO.eprintln s!"DISAGREEMENT {name}: the copy accepts, the toolchain rejects ({e})"
    pure false

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "tests/corpus"
  let entries ← dir.readDir
  let entries := entries.qsort (fun a b => a.fileName < b.fileName)
  let mut failures := 0
  let mut accepted := 0
  let mut texts := 0
  let mut skipped := 0
  for e in entries do
    if e.path.extension != some "json" then continue
    -- A text that is not valid UTF-8 is not a sequence of Unicode scalar values, so it is
    -- outside the model (RFC 8259 §8.1 puts the encoding outside the grammar) and outside the
    -- domain of the parsers, which take a `String`.
    match String.fromUTF8? (← IO.FS.readBinFile e.path) with
    | none => skipped := skipped + 1
    | some s =>
      texts := texts + 1
      let ok ← check e.fileName s
      if isOk (Lean.Json.parse s) then accepted := accepted + 1
      unless ok do failures := failures + 1
  IO.println s!"{texts} texts, {accepted} accepted by the toolchain parser, \
    {failures} disagreements between the toolchain and the copy, \
    {skipped} files skipped (not valid UTF-8)"
  pure (if failures == 0 then 0 else 1)
