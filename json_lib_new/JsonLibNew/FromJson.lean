/-
# Typed reading

A reader goes from a node to a datum; there is no tree. For a structure the members are gone through once:
the entry of the value of each field is kept (`Doc.Node.choose` decides between repeated names), and then
the fields are decoded with `Doc.Node.fieldAt`. This is what deriving generates (`Deriving.lean`).
-/
module

public import JsonLibNew.Json

@[expose] public section

namespace JsonLib

universe u

/-- Types that are read from JSON. `deriving FromJson` makes an instance for a structure or inductive type. -/
class FromJson (α : Type u) where
  /-- The datum that the node says, or an error. -/
  read : {d : Doc} → d.Node → d.Decode α
  /-- The value of a field of this type that is absent; `none`: the field is required. -/
  onMissing : Option α := none

namespace Doc.Node

variable {d : Doc}

/-- Decode the field `name` of the object `n`, whose value has the entry `p`, or is absent if `p = 0`. -/
@[inline] def fieldAt (n : d.Node) (α : Type) [FromJson α] (name : String) (p : Nat)
    (default? : Option α := FromJson.onMissing) : d.Decode α := fun z =>
  if p = 0 then
    match default? with
    | some a => .ok a
    | none => n.fail (.missingField name)
  else FromJson.read (d := d) ⟨p⟩ z

/-- Decode a field, for readers written by hand. If it is absent, `default?` is taken, or else `FromJson.onMissing`. Each
call goes through the members. -/
def field (n : d.Node) (α : Type) [FromJson α] (name : String) (default? : Option α := none) : d.Decode α := fun z =>
  match n.get? name with
  | .ok m => n.fieldAt α name (m.elim 0 (·.entry)) (default?.or FromJson.onMissing) z
  | .error e => .error e

/-- Decode the elements of an array. -/
@[inline] def readArray (n : d.Node) (α : Type) [FromJson α] : d.Decode (Array α) := fun z =>
  n.foldElems (fun xs m => match FromJson.read m z with | .ok x => .ok (xs.push x) | .error e => .error e) #[]

/-- JSON has no numbers for the infinities and NaN ("not a number"); strings stand for them. -/
def floatNamed? (n : d.Node) : Option Float :=
  if n.code = Internal.kString then
    if n.is "Infinity" then some Float.inf
    else if n.is "-Infinity" then some (-Float.inf)
    else if n.is "NaN" then some Float.nan
    else none
  else none

end Doc.Node

/-! ## Instances -/

@[always_inline] instance : FromJson Bool := ⟨fun n _ => n.bool?, none⟩
@[always_inline] instance : FromJson String := ⟨fun n _ => n.str?, none⟩
@[always_inline] instance : FromJson Nat := ⟨fun n => n.nat?, none⟩
@[always_inline] instance : FromJson Int := ⟨fun n => n.int?, none⟩
/-- A number, or one of the strings `"Infinity"`, `"-Infinity"` and `"NaN"`. The accessor `float?` takes only numbers. -/
@[always_inline] instance : FromJson Float where
  read n _ := match n.float? with
    | .ok x => .ok x
    | .error e => match n.floatNamed? with | some x => .ok x | none => .error e
@[always_inline] instance : FromJson JsonNumber := ⟨fun n _ => n.num?, none⟩
@[always_inline] instance : FromJson Json := ⟨fun n _ => n.toJson, none⟩

instance : FromJson UInt64 where
  read n _ := do
    match (← n.num?).toUInt64? with
    | some x => .ok x
    | none => n.fail (.outOfRange "UInt64")

instance : FromJson Int64 where
  read n _ := do
    match (← n.num?).toInt64? with
    | some x => .ok x
    | none => n.fail (.outOfRange "Int64")

@[always_inline] instance {α : Type} [FromJson α] : FromJson (Array α) := ⟨fun n => n.readArray α, none⟩

@[always_inline] instance {α : Type} [FromJson α] : FromJson (List α) where
  read n z := match n.readArray α z with | .ok xs => .ok xs.toList | .error e => .error e

/-- `null` is `none`. -/
@[always_inline] instance {α : Type} [FromJson α] : FromJson (Option α) where
  read n z := if n.isNull then .ok none else
    match FromJson.read n z with | .ok x => .ok (some x) | .error e => .error e
  onMissing := some none

/-- An array of two. -/
@[always_inline] instance {α β : Type} [FromJson α] [FromJson β] : FromJson (α × β) where
  read {d} n z :=
    if n.code = Internal.kArray then
      let p := n.entry + 2
      let q := Internal.after d.index p
      if p < n.second ∧ q < n.second ∧ Internal.after d.index q = n.second then
        match FromJson.read (d := d) ⟨p⟩ z with
        | .ok x => match FromJson.read (d := d) ⟨q⟩ z with
          | .ok y => .ok (x, y)
          | .error e => .error e
        | .error e => .error e
      else match n.elems? with
        | .ok ms => n.fail (.wrongLength 2 ms.size)
        | .error e => .error e
    else n.wrongType "array"

/-! ## From a text -/

/-- Read a datum from a JSON text.

**Untrusted input**: without `maxZeros`, a number such as `1e1000000000` in the place of an `Int` or `Nat` becomes an
integer of about 400 MB; larger exponents exhaust the memory. The theorems do not cover this. -/
def fromBytes? (α : Type) [FromJson α] (input : ByteArray) (o : ReadOptions := {})
    (maxZeros : Option Nat := none) : Except ReadError α :=
  match Doc.parse input o with
  | .error e => .error (.parse e)
  | .ok d =>
    match FromJson.read d.root maxZeros with
    | .ok x => .ok x
    | .error e => .error (.decode e.locate)

/-- Read a datum from a JSON text: `fromBytes?` for a `String`, with the same warning for untrusted input. -/
def fromString? (α : Type) [FromJson α] (input : String) (o : ReadOptions := {})
    (maxZeros : Option Nat := none) : Except ReadError α := fromBytes? α input.toUTF8 o maxZeros

end JsonLib
