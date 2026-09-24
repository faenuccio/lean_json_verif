/-
Dump of the behaviour of the toolchain's JSON parser and compressed printer on a corpus.

For every `.json` file of the directory given as argument (by default `tests/corpus`), in
alphabetical order, one line is printed: the file name, then `ok` and the text written by
`Lean.Json.compress` for the parsed datum when `Lean.Json.parse` accepts the file, or `error`
and the parser's message when it does not. A file that is not valid UTF-8 is reported as skipped:
such a text is not a sequence of Unicode scalar values, so it is outside the domain of the
parser, which takes a `String`. A final line gives the counts.

This file imports nothing but `Lean.Data.Json`, so that

  lean +<toolchain> --run Main.lean <directory>

executes it under any toolchain. `scripts/compare_toolchains.sh` executes it under the released
toolchain and under the patched one and compares the outputs, which must be identical.
-/
import Lean.Data.Json

open Lean

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "tests/corpus"
  let entries ← dir.readDir
  let entries := entries.qsort (fun a b => a.fileName < b.fileName)
  let mut texts := 0
  let mut accepted := 0
  let mut skipped := 0
  for e in entries do
    if e.path.extension != some "json" then continue
    match String.fromUTF8? (← IO.FS.readBinFile e.path) with
    | none =>
      skipped := skipped + 1
      IO.println s!"{e.fileName}\tskipped (not valid UTF-8)"
    | some s =>
      texts := texts + 1
      match Json.parse s with
      | .ok j =>
        accepted := accepted + 1
        IO.println s!"{e.fileName}\tok\t{Json.compress j}"
      | .error msg =>
        IO.println s!"{e.fileName}\terror\t{msg}"
  IO.println s!"{texts} texts, {accepted} accepted, {texts - accepted} rejected, {skipped} skipped"
  pure 0
