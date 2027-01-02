/-
# The smaller integers, and `Unit`

The readers of `FromJson.lean` and the instances of `ToJson.lean` for the other fixed-size integers. `Unit` is the empty
object, as in Lean's core library.
-/
module

public import JsonLib.Fields
public import JsonLib.ToJson
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

/-- An integer in the range `0 ≤ i < 2^bits`, or if `signed` in the range `-2^bits ≤ i < 2^bits`, written as the option `integers`
says. -/
@[json_internal] def Doc.Node.intOfBits? {d : Doc} (n : d.Node) (bits : Nat) (signed : Bool) (type : String) : Except d.Error Int :=
  match n.intNum? type with
  | .error e => .error e
  | .ok x =>
    match (Internal.JsonNumber.toIntOfBits? x) bits with
    | some i => if signed ∨ 0 ≤ i then .ok i else n.fail (.outOfRange type)
    | none => n.fail (.outOfRange type)

/-- A natural number below `2^bits`, written as the option `integers` says. -/
@[json_internal] def Doc.Node.natOfBits? {d : Doc} (n : d.Node) (bits : Nat) (type : String) : Except d.Error Nat :=
  match n.intNum? type with
  | .error e => .error e
  | .ok x => match (Internal.JsonNumber.toNatOfBits? x) bits with
    | some k => .ok k
    | none => n.fail (.outOfRange type)

instance : FromJson UInt8 := ⟨fun n => (n.natOfBits? 8 "UInt8").map .ofNat, none⟩
instance : FromJson UInt16 := ⟨fun n => (n.natOfBits? 16 "UInt16").map .ofNat, none⟩
instance : FromJson UInt32 := ⟨fun n => (n.natOfBits? 32 "UInt32").map .ofNat, none⟩
/-- A number, or the string of its digits, as for `UInt64`. -/
instance : FromJson USize := ⟨fun n => n.natOrDigits? System.Platform.numBits "USize" (·.toUSize?) .ofNat, none⟩
instance : FromJson Int8 := ⟨fun n => (n.intOfBits? 7 true "Int8").map .ofInt, none⟩
instance : FromJson Int16 := ⟨fun n => (n.intOfBits? 15 true "Int16").map .ofInt, none⟩
instance : FromJson Int32 := ⟨fun n => (n.intOfBits? 31 true "Int32").map .ofInt, none⟩
instance : FromJson ISize := ⟨fun n => (n.intOfBits? (System.Platform.numBits - 1) true "ISize").map .ofInt, none⟩

instance : ToJson UInt8 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson UInt16 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson UInt32 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson USize := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson Int8 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson Int16 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson Int32 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson ISize := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩

/-- Internal, not part of the interface, and may change: as `Option α`. A derived writer leaves a field of such a type out for `none`. -/
instance {α : Type} [ToJson α] : ToJson (Internal.OptionField α) := inferInstanceAs (ToJson (Option α))

instance : FromJson Unit where
  read n := match n.allMembers? with
    | .ok ms => if h : 0 < ms.size then ms[0].1.fail (.unknownField ms[0].1.display) else .ok ()
    | .error e => .error e

instance : ToJson Unit := { toJson := fun _ => .obj ⟨#[], by simp⟩ #[] }

end JsonLib
