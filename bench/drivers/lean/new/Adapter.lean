import Harness
import JsonLibNew

/-! # The new library: `Doc.parse`, the tree from the index, and typed reading without a tree

The library does not write yet. The tasks that write are therefore not to be run: choose
`--tasks validate read read-use read-typed lookup`.
-/

namespace Bench

open JsonLib

/-! ## Typed data, in the shape that deriving is to generate -/

structure Record.Slots where
  id : Nat := 0
  name : Nat := 0
  email : Nat := 0
  active : Nat := 0
  score : Nat := 0
  tags : Nat := 0

instance : FromJson Record where
  read n := do
    let s ← n.foldMembers (fun (s : Record.Slots) k v => do
      if k.is "id" then return { s with id := ← k.choose s.id v }
      else if k.is "name" then return { s with name := ← k.choose s.name v }
      else if k.is "email" then return { s with email := ← k.choose s.email v }
      else if k.is "active" then return { s with active := ← k.choose s.active v }
      else if k.is "score" then return { s with score := ← k.choose s.score v }
      else if k.is "tags" then return { s with tags := ← k.choose s.tags v }
      else return s) {}
    return {
      id := ← n.fieldAt Nat "id" s.id
      name := ← n.fieldAt String "name" s.name
      email := ← n.fieldAt (Option String) "email" s.email
      active := ← n.fieldAt Bool "active" s.active
      score := ← n.fieldAt Float "score" s.score
      tags := ← n.fieldAt (Array String) "tags" s.tags }

structure Geometry.Slots where
  type : Nat := 0
  coordinates : Nat := 0

instance : FromJson Geometry where
  read n := do
    let s ← n.foldMembers (fun (s : Geometry.Slots) k v => do
      if k.is "type" then return { s with type := ← k.choose s.type v }
      else if k.is "coordinates" then return { s with coordinates := ← k.choose s.coordinates v }
      else return s) {}
    return {
      type := ← n.fieldAt String "type" s.type
      coordinates := ← n.fieldAt (Array (Array (Float × Float))) "coordinates" s.coordinates }

instance : FromJson Properties where
  read n := do
    let s ← n.foldMembers (fun s k v => if k.is "name" then k.choose s v else .ok s) 0
    return { name := ← n.fieldAt String "name" s }

structure Feature.Slots where
  type : Nat := 0
  properties : Nat := 0
  geometry : Nat := 0

instance : FromJson Feature where
  read n := do
    let s ← n.foldMembers (fun (s : Feature.Slots) k v => do
      if k.is "type" then return { s with type := ← k.choose s.type v }
      else if k.is "properties" then return { s with properties := ← k.choose s.properties v }
      else if k.is "geometry" then return { s with geometry := ← k.choose s.geometry v }
      else return s) {}
    return {
      type := ← n.fieldAt String "type" s.type
      properties := ← n.fieldAt Properties "properties" s.properties
      geometry := ← n.fieldAt Geometry "geometry" s.geometry }

structure Canada.Slots where
  type : Nat := 0
  features : Nat := 0

instance : FromJson Canada where
  read n := do
    let s ← n.foldMembers (fun (s : Canada.Slots) k v => do
      if k.is "type" then return { s with type := ← k.choose s.type v }
      else if k.is "features" then return { s with features := ← k.choose s.features v }
      else return s) {}
    return {
      type := ← n.fieldAt String "type" s.type
      features := ← n.fieldAt (Array Feature) "features" s.features }

def typed (α : Type) [FromJson α] : Typed α where
  read bytes := (fromBytes? α bytes).mapError toString
  write _ := "writing is not implemented"

/-! ## The tree -/

partial def digest (tree : Json) (d : Digest) : Digest :=
  match tree with
  | .null => d.null
  | .bool value => d.bool value
  | .num value => d.number value.toFloat
  | .str text => d.string text
  | .arr elements => elements.foldl (fun d element => digest element d) d.array
  | .obj names values => (names.keys.zip values).foldl (fun d (name, value) => digest value (d.name name)) d.object

/-- `read` has already decoded all strings and converted all numbers to `JsonNumber`. The coefficient is a
`Nat`; `Use.decimal` takes an `Int`, and to make one of it would allocate. -/
partial def use (tree : Json) (u : Use) : Use :=
  match tree with
  | .null => u.value
  | .bool value => u.bool value
  | .num value =>
    { u with values := u.values + 1, numbers := u.numbers + value.coeff.toUInt64 + value.exp.natAbs.toUInt64 }
  | .str text => u.string text
  | .arr elements => elements.foldl (fun u element => use element u) u.value
  | .obj names values =>
    values.foldl (fun u value => use value u) (names.keys.foldl (fun u name => u.name name) u.value)

/-- The string at a place, from the index: nothing else is decoded. -/
def lookup (bytes : ByteArray) (path : List String) : Except String String := do
  let d ← (Doc.parse bytes).mapError toString
  let mut n := d.root
  for key in path do
    let next := if n.kind == .array then n.at? key.toNat! else n.get? key
    match next with
    | .ok (some m) => n := m
    | .ok none => throw s!"no member {key}"
    | .error e => throw (toString e)
  n.str?.mapError toString

def library : Library Json where
  validate := some fun bytes => (Doc.parse bytes).isOk
  read bytes := (Json.parseBytes bytes).mapError toString
  write _ := "writing is not implemented"
  writeIndented _ := "writing is not implemented"
  lookup
  update _ _ _ := .error "writing is not implemented"
  digest
  use
  records := typed (Array Record)
  record := typed Record
  canada := typed Canada

end Bench
