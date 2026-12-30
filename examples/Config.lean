/-
`lake exe config BASE [OVERRIDE…]`: read the configuration of a service, and print it with every default filled in, or the
error with its place. Each override file changes the members that it names, also inside objects.
-/
import JsonLib
open JsonLib

inductive Level where
  | debug | info | warn | error
  deriving FromJson, ToJson

/-- `@[json_strict]` holds for the type that has it only. Without it here, a misspelt `"prot"` inside `database` would be
ignored and the port would take its default. -/
@[json_strict]
structure Database where
  host : String
  port : Nat := 5432
  user : String
  deriving FromJson, ToJson

/-- `@[json_strict]`: a misspelt name at the top is an error, not a default taken in silence. -/
@[json_strict]
structure Config where
  name : String
  database : Database
  level : Level := .info
  workers : Nat := 4
  timeout? : Option Float
  tags : Array String := #[]
  deriving FromJson, ToJson

/-- A configuration is small; more is a mistake or an attack. A name given twice in one object is an error: by default
the last one would count. -/
def options : ReadOptions where
  repeatedNames := .reject
  limits := { maxBytes := some 65536, maxDepth := some 16 }

/-- `over` on top of `base`: objects are merged member by member, anything else is replaced. -/
partial def merge (base over : Json) : Json :=
  match base, over with
  | .obj .., .obj .. =>
    over.members.foldl (init := base) fun acc (k, v) =>
      let merged := match acc.get? k with | some b => merge b v | none => v
      (acc.set k merged).getD acc
  | _, _ => over

/-- A configuration is a local file, so it is read whole; `maxBytes` bounds the parser. A service that receives bodies from
others bounds what it reads first, as `Orders.lean` does. -/
def parseFile (path : System.FilePath) : IO Json := do
  match Json.parseBytes (← IO.FS.readBinFile path) options with
  | .ok j => return j
  | .error e => throw (.userError s!"{path}: {e}")

def load : List System.FilePath → IO Config
  | [] => throw (.userError "usage: config BASE [OVERRIDE…]")
  -- One file: read directly into the type, so that an error has its line and column. Read whole, as in `parseFile`.
  | [path] => do
    match fromBytes? Config (← IO.FS.readBinFile path) options with
    | .ok c => return c
    | .error e => throw (.userError s!"{path}: {e}")
  -- Several: merge the trees first. An error then has a path, but no line and column.
  | base :: overrides => do
    let mut j ← parseFile base
    for path in overrides do j := merge j (← parseFile path)
    match fromJson? Config j with
    | .ok c => return c
    | .error e => throw (.userError s!"{base} with {overrides}: {e}")

def main (args : List String) : IO UInt32 := do
  try
    let c ← load (args.map System.FilePath.mk)
    IO.println (toJsonString c { layout := .indent })
    return 0
  catch e =>
    IO.eprintln e
    return 1
