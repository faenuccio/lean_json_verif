/-
`lake exe logs [FILE]`: the errors in a log in JSON Lines (one JSON text in each line), from the file or from the standard
input. A line is shown if its level is "error" or its HTTP status is 500 or more. Each line is parsed into a document, and only
the values that are looked at are decoded; no tree is built. Lines that are not JSON are counted and reported.
-/
import JsonLib
open JsonLib

structure Http where
  method : String
  path : String
  status : Nat
  deriving FromJson

structure Tally where
  shown : Nat := 0
  bad : Nat := 0

/-- The string at `path`, or `none` if there is none or it is no string. -/
def text? (d : Doc) (path : Array PathSegment) : Option String :=
  match d.root.find? path with
  | .ok (some n) => n.str?.toOption
  | _ => none

/-- The member `http`, as typed data. A missing member is no error; a malformed one is. -/
def http? (d : Doc) : Except String (Option Http) :=
  match d.root.get? "http" with
  | .ok (some n) => (FromJson.read n).map some |>.mapError (toString ·.locate)
  | .ok none => .ok none
  | .error e => .error (toString e.locate)

def step (t : Tally) (line : Nat) : Except ParseError Doc → IO Tally
  | .error e => do
    IO.eprintln s!"not JSON: {e}"
    return { t with bad := t.bad + 1 }
  | .ok d => do
    match http? d with
    | .error e =>
      IO.eprintln s!"bad request: {e}"
      return { t with bad := t.bad + 1 }
    | .ok http =>
      let failed := http.any (·.status ≥ 500)
      unless text? d #["level"] == some "error" || failed do return t
      let request := match http with
        | some h => s!" [{h.method} {h.path} {h.status}]"
        | none => ""
      IO.println s!"{line} {(text? d #["time"]).getD "?"} {(text? d #["msg"]).getD ""}{request}"
      return { t with shown := t.shown + 1 }

/-- Logs come from others: no line may be longer than 1 MB. -/
def options : ReadOptions where
  limits := { maxBytes := some 1_000_000 }

def main (args : List String) : IO Unit := do
  let t ← match args with
    | [path] => Doc.foldLinesOfFile path step {} options
    | _ => do Doc.foldLines (← IO.getStdin) step {} options (blocks := true)
  IO.println s!"{t.shown} shown, {t.bad} bad"
