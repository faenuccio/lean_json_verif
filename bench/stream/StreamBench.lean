/-
# One large array, element by element

The features of a GeoJSON FeatureCollection, read into a typed record: by `foldArrayOfFile`, as JSON Lines with
`Doc.foldLinesOfFile`, and as the whole text with `fromBytes?`. `lines` writes the JSON Lines file from the collection.
-/
import JsonLib
open JsonLib

/-- A building footprint: a polygon and two properties. -/
structure Geometry where
  type : String
  coordinates : Array (Array (Array Float))
  deriving FromJson

structure Props where
  release : Nat
  capture_dates_range : String
  deriving FromJson

structure Feature where
  type : String
  geometry : Geometry
  properties : Props
  deriving FromJson

structure Collection where
  type : String
  features : Array Feature
  deriving FromJson

/-- The points of a feature, so that the decoded values are used. -/
def points (x : Feature) : Nat := x.geometry.coordinates.foldl (fun s r => s + r.size) 0

/-- Accepts every element and keeps nothing: the element is still checked. -/
structure Nothing where
instance : FromJson Nothing := ⟨fun _ => .ok ⟨⟩, none⟩

def ms (t0 t1 : Nat) : Float := (t1 - t0).toFloat / 1e6

def fold (α : Type) [FromJson α] (path : String) (o : StreamOptions) (f : α → Nat) : IO String := do
  let t0 ← IO.monoNanosNow
  let r ← foldArrayOfFile α path (fun (n, p) x => pure (.yield (n + 1, p + f x))) (0, 0) o
  let t1 ← IO.monoNanosNow
  return match r with
    | .ok (.complete (n, p) _ others) => s!"complete {n} elements, {p} points, others {others.map (·.1)}, {ms t0 t1} ms"
    | .ok (.stopped (n, _) _) => s!"stopped after {n}, {ms t0 t1} ms"
    | .error e => s!"error {e}, {ms t0 t1} ms"

def main (args : List String) : IO UInt32 := do
  let target (t : String) : StreamOptions := { target := if t = "root" then .root else .member t }
  match args with
  | ["typed", t, path] => IO.println (← fold Feature path (target t) points); return 0
  | ["json", t, path] => IO.println (← fold Json path (target t) fun _ => 0); return 0
  | ["check", t, path] => IO.println (← fold Nothing path (target t) fun _ => 0); return 0
  | ["whole", path] =>
    let t0 ← IO.monoNanosNow
    let a ← IO.FS.readBinFile path
    match fromBytes? Collection a with
    | .ok c =>
      let p := c.features.foldl (fun s x => s + points x) 0
      IO.println s!"whole {c.features.size} elements, {p} points, {ms t0 (← IO.monoNanosNow)} ms"
    | .error e => IO.println s!"error {e}"
    return 0
  | ["jsonl", path] =>
    let t0 ← IO.monoNanosNow
    let (n, p, bad) ← Doc.foldLinesOfFile path (fun (n, p, bad) _ r => pure <|
      match r.toOption.bind fun d => (d.decode? Feature).toOption with
      | some x => (n + 1, p + points x, bad)
      | none => (n, p, bad + 1)) (0, 0, 0)
    IO.println s!"jsonl {n} elements, {p} points, {bad} refused, {ms t0 (← IO.monoNanosNow)} ms"
    return 0
  | ["lines", t, path, out] =>
    IO.FS.withFile out .write fun h => do
      let r ← foldArrayOfFile Json path (fun n (x : Json) => do h.write (x.writeBytes.push 10); pure (.yield (n + 1))) 0 (target t)
      match r with
      | .ok (.complete n _ _) => IO.println s!"wrote {n} lines"
      | _ => throw (.userError "the collection could not be read")
    return 0
  | _ =>
    IO.println "usage: streambench typed|json|check root|MEMBER FILE | whole FILE | jsonl FILE | lines root|MEMBER FILE OUT"
    return 2
