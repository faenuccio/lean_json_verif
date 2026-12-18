/-
`lake exe orders FILE…`: decode each file as the body of a request that places an order, as a web service would, and print
the status and the body of the answer. An error is answered in JSON, with a message, the place as a JSON Pointer (RFC 6901), and
the line and column, so that the client can show where its request is wrong.
-/
import JsonLib
open JsonLib

/-- A quantity of at least 1. The check is in the reader, so that its error has a place too. -/
structure Quantity where
  count : Nat

instance : FromJson Quantity where
  read n := do
    let k ← n.nat?
    if k = 0 then n.fail (.custom "the quantity must be at least 1") else return ⟨k⟩

structure Line where
  sku : String
  quantity : Quantity := ⟨1⟩
  deriving FromJson

inductive Delivery where
  | pickup
  | courier (address : String)
  deriving FromJson

@[json_strict]
structure Order where
  customer : String
  lines : Array Line
  delivery : Delivery := .pickup
  note? : Option String
  deriving FromJson

/-- The body of a request comes from anybody. -/
def options : ReadOptions where
  repeatedNames := .reject
  limits := { maxBytes := some 4096, maxDepth := some 8 }

/-- An error as JSON: the message, the place as a JSON Pointer, and line and column where there is one. -/
def problem (message : String) (place : Pointer) (pos : Option Position) : Json :=
  match pos with
  | some p => json% {"error": (message), "at": (toString place), "line": (p.line), "column": (p.column)}
  | none => json% {"error": (message), "at": (toString place)}

/-- The status and the body of the answer. -/
def answer (body : ByteArray) : Nat × Json :=
  match fromBytes? Order body options with
  | .ok o =>
    let items := o.lines.foldl (fun s l => s + l.quantity.count) 0
    (201, json% {"customer": (o.customer), "items": (items)})
  | .error (.parse { kind := .overLimit .bytes _, .. }) => (413, json% {"error": "the request is too large"})
  | .error (.parse e) => (400, problem e.kind.describe .root (some e.pos))
  | .error (.decode e) => (422, problem e.kind.describe e.pointer e.pos)

def main (args : List String) : IO Unit := do
  for path in args do
    let (status, body) := answer (← IO.FS.readBinFile path)
    IO.println s!"{path}: {status} {body}"
