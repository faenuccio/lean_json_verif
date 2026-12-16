/-
# The smaller integers, and `Unit`

The readers of `FromJson.lean` and the instances of `ToJson.lean` for the other fixed-size integers. `Unit` is the empty
object, as in Lean's core library.
-/
module

public import JsonLibNew.FromJson
public import JsonLibNew.ToJson

@[expose] public section

namespace JsonLib

/-- An integer in the range `0 ≤ i < 2^bits`, or if `signed` in the range `-2^bits ≤ i < 2^bits`. -/
def Doc.Node.intOfBits? {d : Doc} (n : d.Node) (bits : Nat) (signed : Bool) (type : String) : Except d.Error Int :=
  match n.num? with
  | .error e => .error e
  | .ok x =>
    match x.toIntOfBits? bits with
    | some i => if signed ∨ 0 ≤ i then .ok i else n.fail (.outOfRange type)
    | none => n.fail (.outOfRange type)

instance : FromJson UInt8 := ⟨fun n _ => (n.intOfBits? 8 false "UInt8").map (.ofNat ·.toNat), none⟩
instance : FromJson UInt16 := ⟨fun n _ => (n.intOfBits? 16 false "UInt16").map (.ofNat ·.toNat), none⟩
instance : FromJson UInt32 := ⟨fun n _ => (n.intOfBits? 32 false "UInt32").map (.ofNat ·.toNat), none⟩
instance : FromJson USize := ⟨fun n _ => (n.intOfBits? System.Platform.numBits false "USize").map (.ofNat ·.toNat), none⟩
instance : FromJson Int8 := ⟨fun n _ => (n.intOfBits? 7 true "Int8").map .ofInt, none⟩
instance : FromJson Int16 := ⟨fun n _ => (n.intOfBits? 15 true "Int16").map .ofInt, none⟩
instance : FromJson Int32 := ⟨fun n _ => (n.intOfBits? 31 true "Int32").map .ofInt, none⟩
instance : FromJson ISize := ⟨fun n _ => (n.intOfBits? (System.Platform.numBits - 1) true "ISize").map .ofInt, none⟩

instance : ToJson UInt8 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson UInt16 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson UInt32 := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson USize := ⟨fun n => toJson n.toNat, fun n => ToJson.append n.toNat, fun _ => ToJson.append_eq _⟩
instance : ToJson Int8 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson Int16 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson Int32 := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩
instance : ToJson ISize := ⟨fun n => toJson n.toInt, fun n => ToJson.append n.toInt, fun _ => ToJson.append_eq _⟩

instance : FromJson Unit where
  read n _ := match n.allMembers? with
    | .ok ms => if h : 0 < ms.size then n.fail (.unknownField (ms[0].1.str?.toOption.getD "")) else .ok ()
    | .error e => .error e

instance : ToJson Unit := { toJson := fun _ => .obj ⟨#[], by simp⟩ #[] }

end JsonLib
