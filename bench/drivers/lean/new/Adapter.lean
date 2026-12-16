import Harness
import JsonLibNew

/-! # The new library, in two modes

* `tree`: `Json.parseBytes`, and writing of trees;
* `document`: `Doc.parse`, whose values are decoded when they are asked for, and typed reading, which uses
  no tree.

A document has no writer. Typed writing uses no tree either, so it stands with the document.
-/

namespace Bench

open JsonLib

@[inline] def Use.number (u : Use) (n : JsonNumber) : Use :=
  { u with values := u.values + 1, numbers := u.numbers + n.coeff.toUInt64 + n.exp.natAbs.toUInt64 }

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

/-! Writing member by member. -/

open Internal in
instance : ToJson Record where
  toJson x := .obj ⟨#["id", "name", "email", "active", "score", "tags"], by decide⟩ #[toJson x.id, toJson x.name, toJson x.email, toJson x.active, toJson x.score, toJson x.tags]
  append x out :=
    let out := out.push '{'
    let out := ToJson.append x.id (appendHead true "id" 0 out)
    let out := ToJson.append x.name (appendHead true "name" 1 out)
    let out := ToJson.append x.email (appendHead true "email" 2 out)
    let out := ToJson.append x.active (appendHead true "active" 3 out)
    let out := ToJson.append x.score (appendHead true "score" 4 out)
    let out := ToJson.append x.tags (appendHead true "tags" 5 out)
    out.push '}'
  append_eq x out := by
    simp only [ToJson.append_eq]
    rw [appendTo_obj,
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_end (by simp)]
    rfl

open Internal in
instance : ToJson Geometry where
  toJson x := .obj ⟨#["type", "coordinates"], by decide⟩ #[toJson x.type, toJson x.coordinates]
  append x out :=
    let out := out.push '{'
    let out := ToJson.append x.type (appendHead true "type" 0 out)
    let out := ToJson.append x.coordinates (appendHead true "coordinates" 1 out)
    out.push '}'
  append_eq x out := by
    simp only [ToJson.append_eq]
    rw [appendTo_obj,
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_end (by simp)]
    rfl

open Internal in
instance : ToJson Properties where
  toJson x := .obj ⟨#["name"], by decide⟩ #[toJson x.name]
  append x out :=
    let out := out.push '{'
    let out := ToJson.append x.name (appendHead true "name" 0 out)
    out.push '}'
  append_eq x out := by
    simp only [ToJson.append_eq]
    rw [appendTo_obj,
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_end (by simp)]
    rfl

open Internal in
instance : ToJson Feature where
  toJson x := .obj ⟨#["type", "properties", "geometry"], by decide⟩ #[toJson x.type, toJson x.properties, toJson x.geometry]
  append x out :=
    let out := out.push '{'
    let out := ToJson.append x.type (appendHead true "type" 0 out)
    let out := ToJson.append x.properties (appendHead true "properties" 1 out)
    let out := ToJson.append x.geometry (appendHead true "geometry" 2 out)
    out.push '}'
  append_eq x out := by
    simp only [ToJson.append_eq]
    rw [appendTo_obj,
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_end (by simp)]
    rfl

open Internal in
instance : ToJson Canada where
  toJson x := .obj ⟨#["type", "features"], by decide⟩ #[toJson x.type, toJson x.features]
  append x out :=
    let out := out.push '{'
    let out := ToJson.append x.type (appendHead true "type" 0 out)
    let out := ToJson.append x.features (appendHead true "features" 1 out)
    out.push '}'
  append_eq x out := by
    simp only [ToJson.append_eq]
    rw [appendTo_obj,
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_step (by simp) (.inr (by simp)),
      appendRest_end (by simp)]
    rfl

def typed (α : Type) [ToJson α] [FromJson α] : Typed α where
  read bytes := (fromBytes? α bytes).mapError toString
  write := some toJsonString

/-! ## Options -/

/-- Options as the suite writes them, such as `names=reject` and `depth=10`. -/
def readOptions (options : List String) : Except String ReadOptions :=
  options.foldlM (init := {}) fun o option =>
    match option.splitOn "=" with
    | ["names", "reject"] => .ok { o with repeatedNames := .reject }
    | ["names", "keepFirst"] => .ok { o with repeatedNames := .keepFirst }
    | ["surrogates", "reject"] => .ok { o with loneSurrogates := .reject }
    | ["surrogates", "replace"] => .ok { o with loneSurrogates := .replace }
    | ["bytes", n] => .ok { o with limits.maxBytes := n.toNat? }
    | ["depth", n] => .ok { o with limits.maxDepth := n.toNat? }
    | ["digits", n] => .ok { o with limits.maxDigits := n.toNat? }
    | ["length", n] => .ok { o with limits.maxStringLength := n.toNat? }
    | _ => .error s!"unknown option {option}"

/-! ## The tree -/

namespace Tree

partial def digest (tree : Json) (d : Digest) : Digest :=
  match tree with
  | .null => d.null
  | .bool value => d.bool value
  | .num value => d.number value.toFloat
  | .str text => d.string text
  | .arr elements => elements.foldl (fun d element => digest element d) d.array
  | .obj names values => values.foldl (fun d value => digest value d) (names.keys.foldl Digest.name d.object)

partial def use (tree : Json) (u : Use) : Use :=
  match tree with
  | .null => u.value
  | .bool value => u.bool value
  | .num value => u.number value
  | .str text => u.string text
  | .arr elements => elements.foldl (fun u element => use element u) u.value
  | .obj names values => values.foldl (fun u value => use value u) (names.keys.foldl Use.name u.value)

def member (tree : Json) (key : String) : Except String Json :=
  (match tree with
    | .arr _ => tree.at? key.toNat!
    | _ => tree.get? key).elim (.error s!"no member {key}") .ok

/-- Replace the value at a place, in the arrays of the tree. -/
def set (tree : Json) (path : List String) (value : Json) : Json :=
  match path, tree with
  | [], _ => value
  | key :: path, .arr elements =>
    let i := key.toNat!
    let element := elements[i]!
    .arr ((elements.set! i .null).set! i (set element path value))
  | key :: path, .obj names values =>
    let i := (names.keys.idxOf? key).getD 0
    let element := values[i]!
    .obj names ((values.set! i .null).set! i (set element path value))
  | _, _ => tree

def read (bytes : ByteArray) : Except String Json := (Json.parseBytes bytes).mapError toString

def library : Library Json where
  read
  readWith := some fun options => do
    let o ← readOptions options
    return fun bytes => (Json.parseBytes bytes o).mapError toString
  write := some fun tree => tree.write
  writeIndented := some fun tree => tree.write { layout := .indent 2 }
  lookup bytes path := do
    match ← path.foldlM member (← read bytes) with
    | .str text => return text
    | _ => throw "not a string"
  update := some fun bytes path value => return (set (← read bytes) path (.str value)).write
  digest
  use

end Tree

/-! ## The document -/

namespace Document

variable {d : Doc}

/-- The sums of a node; errors do not occur in the inputs, and would give wrong sums. -/
partial def digest (n : d.Node) (s : Digest) : Except d.Error Digest := do
  match n.kind with
  | .null => return s.null
  | .bool => return s.bool (← n.bool?)
  | .number => return s.number (← n.num?).toFloat
  | .string => return s.string (← n.str?)
  | .array => n.foldElems (fun s element => digest element s) s.array
  | .object => n.foldMembers (fun s name value => do digest value (s.name (← name.str?))) s.object

/-- Every string and name is decoded and every number converted to `JsonNumber`, as in the tree. -/
partial def use (n : d.Node) (u : Use) : Except d.Error Use := do
  match n.kind with
  | .null => return u.value
  | .bool => return u.bool (← n.bool?)
  | .number => return u.number (← n.num?)
  | .string => return u.string (← n.str?)
  | .array => n.foldElems (fun u element => use element u) u.value
  | .object => n.foldMembers (fun u name value => do use value (u.name (← name.str?))) u.value

def read (bytes : ByteArray) : Except String Doc := (Doc.parse bytes).mapError toString

def lookup (bytes : ByteArray) (path : List String) : Except String String := do
  let d ← read bytes
  let path := path.toArray.map fun key => if key.all Char.isDigit then .index key.toNat! else .name key
  match d.root.find? path with
  | .ok (some n) => n.str?.mapError toString
  | .ok none => throw "no such member"
  | .error e => throw (toString e)

def library : Library Doc where
  read
  readWith := some fun options => do
    let o ← readOptions options
    return fun bytes => (Doc.parse bytes o).mapError toString
  lookup
  digest document s := (digest document.root s).toOption.getD {}
  use document u := (use document.root u).toOption.getD {}
  records := some (typed (Array Record))
  record := some (typed Record)
  canada := some (typed Canada)

end Document

/-- The mode stands at the end of the library's name. -/
def main (arguments : List String) : IO UInt32 :=
  match arguments.head?.map (·.splitOn "-" |>.getLast!) with
  | some "tree" => run Tree.library arguments
  | some "document" => run Document.library arguments
  | _ => do IO.eprintln "the library's name must end in -tree or -document"; return 64

end Bench
