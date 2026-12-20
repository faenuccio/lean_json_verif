/-
# Check a file of statements without proofs against the `comparator.json` beside it

`lake comparator` passes over a theorem that its configuration does not list, so a reader could take for proved what
nobody has compared. This script refuses a file in which anything stands that is not listed. Comments are removed
first. Then every line has to be indented, or to begin in one of these ways and no other:

    module
    public import M             the modules M have to be those given on the command line
    public section
    open JsonSpec
    theorem N                   the names N have to be those in `comparator.json`
    def N

and there have to be as many words `sorry` as names. It does not compare statements; `lake comparator` does.

Usage, with Lean core only (no package has to be built):

    lean --run check_listed.lean DIRECTORY CHALLENGE SOLUTION IMPORT...

`check_challenge.sh` and `json_lib_verif/scripts/check_library.sh` run it.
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

def slice (t : Array Char) (a b : Nat) : String := String.ofList (t.extract a b).toList

/-- The text without its comments; a block comment leaves a space, a line comment nothing, and a character or a string `_`
(what a literal says does not matter here). `none` if a comment does not end. -/
def withoutComments (text : String) : Option String := Id.run do
  let t := text.toList.toArray
  let mut code := ""
  let mut pos := 0
  repeat
    match searchToken t pos with
    | none => break
    | some (start, kind, e) =>
      code := code ++ slice t pos start
      pos := e
      if kind == .block then
        match blockEnd t pos with
        | none => return none
        | some e' =>
          pos := e'
          code := code ++ " "
      else if kind != .line then
        code := code ++ "_"
  return some (code ++ slice t pos t.size)

/-- Python's `repr` of what a JSON value becomes there, for the messages. -/
partial def pyRepr : Json → String
  | .null => "None"
  | .bool b => if b then "True" else "False"
  | .num n => toString n
  | .str s => "'" ++ s ++ "'"
  | .arr a => "[" ++ ", ".intercalate (a.toList.map pyRepr) ++ "]"
  | .obj o => "{" ++ ", ".intercalate (o.toList.map fun (k, v) => "'" ++ k ++ "': " ++ pyRepr v) ++ "}"

/-- What follows `p` at the beginning of `l`. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | a :: p, b :: l => if a == b then stripPrefix p l else none

/-- The runs of characters for which `sep` is false. -/
def splitWords (sep : Char → Bool) (l : List Char) : List String :=
  let (cur, out) := l.foldl (init := ([], [])) fun (cur, out) c =>
    if sep c then (if cur.isEmpty then ([], out) else ([], String.ofList cur.reverse :: out)) else (c :: cur, out)
  (if cur.isEmpty then out else String.ofList cur.reverse :: out).reverse

/-- `theorem N` or `def N`, where `N` is a run of characters other than white space and `:({[`, followed by white space or the end. -/
def declaration? (line : String) : Option (String × String) :=
  [("theorem", "theorem ".toList), ("def", "def ".toList)].findSome? fun (kind, prefixed) => do
    let rest ← stripPrefix prefixed line.toList
    let name := rest.takeWhile fun (c : Char) => !(c.isWhitespace || ":({[".contains c)
    let following : List Char := rest.drop name.length
    if name.isEmpty || !(following.isEmpty || (following.head!).isWhitespace) then none
    else some (kind, String.ofList name)

/-- `public import M` with nothing but white space after `M`. -/
def publicImport? (line : String) : Option String := do
  let rest ← stripPrefix "public import ".toList line.toList
  let m := rest.takeWhile fun (c : Char) => !c.isWhitespace
  if m.isEmpty || !((rest.drop m.length).all Char.isWhitespace) then none else some (String.ofList m)

def sortedStrings (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

def dedup (l : List String) : List String := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def main (args : List String) : IO UInt32 := do
  let (directory, challenge, solution, allowedImports) ←
    match args with
    | d :: c :: s :: rest => pure (d, c, s, rest)
    | _ => throw (IO.userError "Usage: lean --run check_listed.lean DIRECTORY CHALLENGE SOLUTION IMPORT...")
  let mut failures : Array String := #[]
  let source ← IO.FS.readFile (System.FilePath.mk directory / (challenge ++ ".lean"))
  let some code := withoutComments source
    | IO.eprintln s!"{challenge}.lean: a comment does not end"; return 1
  let mut theorems : Array String := #[]
  let mut defs : Array String := #[]
  let mut imports : Array String := #[]
  for line in code.splitOn "\n" do
    if line.trimAscii.isEmpty || line.toList.head? == some ' ' then continue
    if let some (kind, name) := declaration? line then
      if kind == "theorem" then theorems := theorems.push name else defs := defs.push name
    else if let some m := publicImport? line then
      imports := imports.push m
    else if !["module", "public section", "open JsonSpec"].contains line.trimAsciiEnd.toString then
      failures := failures.push s!"a line that begins in no permitted way: {line}"
  let words := splitWords (fun c => c.isWhitespace || ":;,(){}[]⟨⟩".contains c) code.toList
  let count (w : String) := (words.filter (· == w)).length
  let names := theorems.toList ++ defs.toList
  for (kind, declared) in [("theorem", theorems), ("def", defs)] do
    if count kind != declared.size then
      failures := failures.push s!"{count kind} times the word '{kind}', but {declared.size} names after it"
  if count "import" != imports.size then
    failures := failures.push s!"{count "import"} times the word 'import', but {imports.size} imports"
  if count "sorry" != names.length || names.isEmpty then
    failures := failures.push s!"{names.length} names, but {count "sorry"} times 'sorry'"
  for word in ["axiom", "lemma", "example", "instance", "abbrev", "opaque", "sorryAx", "admit", "native_decide"] do
    if words.contains word then failures := failures.push s!"the word '{word}'"
  if sortedStrings imports.toList != sortedStrings allowedImports then
    failures := failures.push s!"the imports are {" ".intercalate imports.toList}, and not {" ".intercalate allowedImports}"
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile (System.FilePath.mk directory / "comparator.json")))
  let value (key : String) : Json := (config.getObjVal? key).toOption.getD Json.null
  let shown (j : Json) : String := match j with | .str s => s | j => pyRepr j
  let expected : List (String × Json) :=
    [("challenge_module", Json.str challenge), ("solution_module", Json.str solution),
     ("permitted_axioms", Json.arr #["propext", "Classical.choice", "Quot.sound"])]
  for (key, want) in expected do
    if value key != want then
      failures := failures.push s!"comparator.json: {key} is {shown (value key)}, and not {shown want}"
  for (declared, key) in [(theorems, "theorem_names"), (defs, "definition_names")] do
    let kind := if key == "theorem_names" then "theorem" else "def"
    let listed : List String := match value key with
      | .arr a => a.toList.filterMap fun j => match j with | .str s => some s | _ => none
      | _ => []
    for name in sortedStrings (dedup declared.toList |>.filter (!listed.contains ·)) do
      failures := failures.push s!"not listed in comparator.json: {name}"
    for name in sortedStrings (dedup listed |>.filter (!declared.contains ·)) do
      failures := failures.push s!"listed in comparator.json, but not in the file: {name}"
    if (dedup listed).length != listed.length || (dedup declared.toList).length != declared.size then
      failures := failures.push s!"a name occurs twice ({kind})"
  for failure in failures do
    IO.println s!"{challenge}.lean: {failure}"
  if !failures.isEmpty then return 1
  IO.println s!"{challenge}.lean: {theorems.size} theorems and {defs.size} definitions, all listed in comparator.json"
  return 0
