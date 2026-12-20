/-
# Check that the examples in README.md are those that Lean checks

Every block of Lean code in the README has to stand, line for line, in `JsonLibVerif/Guide.lean`, which is compiled with the
proofs, and there as code: not inside a comment or a string. The only exception is a block that begins with `import`, which
a file can have at its head only. It does not check that the guide is compiled; `lake build` in json_lib_verif does that.

Usage, with Lean core only (no package has to be built):

    lean --run check_guide.lean README GUIDE

`check_guide.sh` runs it on the files of this repository, from anywhere.
-/
import Lean.Data.Json
open Lean

/-- A character that can be part of a name, as for Lean's own parser, `'`, `!` and `?` included. -/
def nameChar (c : Char) : Bool := isIdRest c

/-- A character of a word, for the quote of a raw string. -/
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_' || isLetterLike c || isSubScriptAlnum c

inductive Kind where
  | char | raw | string | line | block
  deriving BEq

/-- The token that begins at `i`: a character, a raw string, a string, a line comment or the beginning of a block comment, and
where it ends. A character or a string may contain the signs of a comment, so these are recognised too. A quote after a letter,
a digit or another quote belongs to a name, as in `c'`. At one place the first of these that fits wins. -/
def tokenAt (t : Array Char) (i : Nat) : Option (Kind × Nat) :=
  let before := if i = 0 then none else t[i - 1]?
  -- `'x'`, or `'\` followed by anything but a newline, up to the first `'` that follows.
  let char : Option (Kind × Nat) :=
    if t[i]? == some '\'' && !(before.any nameChar) then
      match t[i + 1]? with
      | some '\\' =>
        let rec upToQuote (k : Nat) (fuel : Nat) : Option Nat :=
          match fuel with
          | 0 => none
          | fuel + 1 =>
            match t[k]? with
            | none => none
            | some '\n' => none
            | some _ => if t[k + 1]? == some '\'' then some (k + 2) else upToQuote (k + 1) fuel
        (upToQuote (i + 2) t.size).map (Kind.char, ·)
      | some c => if c != '\n' && t[i + 2]? == some '\'' then some (Kind.char, i + 3) else none
      | none => none
    else none
  -- `r"..."`, `r#"..."#`, ...
  let raw : Option (Kind × Nat) :=
    if t[i]? == some 'r' && !(before.any wordChar) then
      let rec hashes (k : Nat) (fuel : Nat) : Nat :=
        match fuel with
        | 0 => k
        | fuel + 1 => if t[k]? == some '#' then hashes (k + 1) fuel else k
      let afterHashes := hashes (i + 1) t.size
      let h := afterHashes - (i + 1)
      if t[afterHashes]? == some '"' then
        let rec close (k : Nat) (fuel : Nat) : Option Nat :=
          match fuel with
          | 0 => none
          | fuel + 1 =>
            match t[k]? with
            | none => none
            | some c =>
              if c == '"' && (List.range h).all (fun n => t[k + 1 + n]? == some '#') then some (k + 1 + h)
              else close (k + 1) fuel
        (close (afterHashes + 1) t.size).map (Kind.raw, ·)
      else none
    else none
  let string : Option (Kind × Nat) :=
    if t[i]? == some '"' then
      let rec upToClose (k : Nat) (fuel : Nat) : Option Nat :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match t[k]? with
          | none => none
          | some '"' => some (k + 1)
          | some '\\' => if k + 1 < t.size then upToClose (k + 2) fuel else none
          | some _ => upToClose (k + 1) fuel
      (upToClose (i + 1) t.size).map (Kind.string, ·)
    else none
  let line : Option (Kind × Nat) :=
    if t[i]? == some '-' && t[i + 1]? == some '-' then
      let rec toEnd (k : Nat) (fuel : Nat) : Nat :=
        match fuel with
        | 0 => k
        | fuel + 1 => if k < t.size && t[k]? != some '\n' then toEnd (k + 1) fuel else k
      some (Kind.line, toEnd i t.size)
    else none
  let block : Option (Kind × Nat) :=
    if t[i]? == some '/' && t[i + 1]? == some '-' then some (Kind.block, i + 2) else none
  char <|> raw <|> string <|> line <|> block

/-- The first token at or after `i`. -/
def searchToken (t : Array Char) (i : Nat) : Option (Nat × Kind × Nat) :=
  let rec go (k : Nat) (fuel : Nat) : Option (Nat × Kind × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 => if k >= t.size then none else
      match tokenAt t k with
      | some (kind, e) => some (k, kind, e)
      | none => go (k + 1) fuel
  go i t.size

/-- Where a block comment that begins before `i` ends, or none if it does not end. Comments nest. -/
def blockEnd (t : Array Char) (i : Nat) : Option Nat :=
  let rec go (k : Nat) (depth : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if k + 1 >= t.size then none
      else if t[k]? == some '/' && t[k + 1]? == some '-' then go (k + 2) (depth + 1) fuel
      else if t[k]? == some '-' && t[k + 1]? == some '/' then
        if depth = 1 then some (k + 2) else go (k + 2) (depth - 1) fuel
      else go (k + 1) depth fuel
  go i 1 t.size

/-- The comments, strings and characters of a Lean file, each as `(start, end)`, or none if a comment does not end. -/
def notCode (t : Array Char) : Option (Array (Nat × Nat)) := Id.run do
  let mut spans := #[]
  let mut pos := 0
  repeat
    match searchToken t pos with
    | none => break
    | some (start, kind, e) =>
      pos := e
      if kind == .block then
        match blockEnd t pos with
        | none => return none
        | some e' => pos := e'
      spans := spans.push (start, pos)
  return some spans

/-- Whether `needle` stands in `t` at `i`. -/
def standsAt (t needle : Array Char) (i : Nat) : Bool :=
  i + needle.size <= t.size && (List.range needle.size).all fun n => t[i + n]! == needle[n]!

/-- The places where `needle` stands in `t`. -/
def findAll (t needle : Array Char) : List Nat :=
  (List.range t.size).filter fun i => t[i]? == needle[0]? && standsAt t needle i

/-- The lines of a text, each with its line break. -/
def linesKeep (s : String) : List String :=
  let parts := s.splitOn "\n"
  (parts.dropLast.map (· ++ "\n")) ++ (if parts.getLast! == "" then [] else [parts.getLast!])

def main (args : List String) : IO UInt32 := do
  let [readmePath, guidePath] := args
    | throw (IO.userError "Usage: lean --run check_guide.lean README GUIDE")
  let readme ← IO.FS.readFile readmePath
  let guide := (← IO.FS.readFile guidePath).toList.toArray
  let some spans := notCode guide
    | IO.eprintln "Guide.lean: a comment does not end"; return 1
  /- Whether `code` stands in the guide from the beginning of a line on, where neither end is inside a comment. (A block may
  begin or end with a whole comment.) -/
  let stands (code : String) : Bool :=
    let needle := ("\n" ++ code).toList.toArray
    (findAll guide needle).any fun place =>
      let start := place + 1
      let finish := start + code.length
      !(spans.any fun (s, e) => (s < start && start < e) || (s < finish && finish < e))
  let inGuide (text : String) : Bool := !(findAll guide ("\n" ++ text).toList.toArray).isEmpty
  -- The blocks "```lean", the lines up to a line that is "```", and the number of the first line of each.
  let lines := readme.splitOn "\n"
  let mut blocks : Array (Nat × String) := #[]
  let mut i := 0
  while i < lines.length do
    if lines[i]! == "```lean" && i + 1 < lines.length then
      match (lines.drop (i + 1)).findIdx? (· == "```") with
      | none => break
      | some n =>
        let body := (lines.drop (i + 1)).take n
        blocks := blocks.push (i + 2, String.join (body.map (· ++ "\n")))
        i := i + 1 + n + 1
    else i := i + 1
  let mut failed := 0
  for (line, code) in blocks do
    if code.startsWith "import " || stands code then continue
    failed := failed + 1
    if inGuide code then
      IO.println s!"README.md, line {line}: this block stands in Guide.lean only inside a comment or a string"
      continue
    -- The first line after which the block is no longer in the guide.
    let codeLines := linesKeep code
    let good := ((List.range codeLines.length).filter fun n => inGuide (String.join (codeLines.take n))).foldl max 0
    IO.println s!"README.md, line {line + good}: not in Guide.lean: {(codeLines[good]!).trimAsciiEnd.toString}"
  if blocks.isEmpty then
    IO.eprintln "README.md: no Lean code found"; return 1
  if failed != 0 then
    IO.eprintln s!"{failed} of {blocks.size} blocks of code differ from Guide.lean"; return 1
  IO.println s!"README.md: all {blocks.size} blocks of code are in Guide.lean"
  return 0
