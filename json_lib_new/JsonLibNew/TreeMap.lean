/-
# Maps with strings as keys

`Std.TreeMap String α` is an object. It is read from the members in any order and written in the order of the keys.
-/
module

public import Std.Data.TreeMap
public import JsonLibNew.FromJson
public import JsonLibNew.ToJson

@[expose] public section

namespace JsonLib

namespace Internal

/-- Take the member with the nodes `k` and `v` into the map from names to the entries of their values. The option for
repeated names decides between this value and an earlier one. -/
@[inline] def noteMember {d : Doc} (at_ : Std.TreeMap String Nat) (k v : d.Node) : Except d.Error (Std.TreeMap String Nat) :=
  match k.str? with
  | .error e => .error e
  | .ok s =>
    match k.choose (at_.getD s 0) v with
    | .ok p => .ok (at_.insert s p)
    | .error e => .error e

/-- Decode the value with the entry `p`, for the key `k`. -/
@[inline] def decodeMember {α : Type} [FromJson α] (d : Doc) (z : Option Nat) (m : Std.TreeMap String α) (k : String) (p : Nat) :
    Except d.Error (Std.TreeMap String α) :=
  match FromJson.read (d := d) ⟨p⟩ z with
  | .ok x => .ok (m.insert k x)
  | .error e => .error e

/-- Append the members from `i` on and the closing brace. -/
@[specialize] def appendMembers {α : Type} [ToJson α] (xs : @& Array (String × α)) (i : Nat) (out : String) : String :=
  if h : i < xs.size then appendMembers xs (i + 1) (ToJson.append xs[i].2 (appendHead true xs[i].1 i out))
  else out.push '}'
termination_by xs.size - i

theorem appendMembers_eq {α : Type} [ToJson α] {xs : Array (String × α)} {i : Nat} {out : String} :
    appendMembers xs i out = appendRest true (xs.map (·.1)) (xs.map fun x => toJson x.2) i out := by
  fun_induction appendMembers xs i out with
  | case1 i out h ih =>
    refine Eq.trans ih ?_
    rw [appendRest_step (i := i) (by simpa using h) (.inr (by simpa using h)), ToJson.append_eq, Array.getElem_map]
    congr 3
    simp [h]
  | case2 i out h => rw [appendRest_end (by simpa using h)]; rfl

end Internal

/-- All members, whatever their names. A name with a lone surrogate that the option `loneSurrogates` does not replace is an
error. The values are decoded in the order of the keys, so the error is that of the first key whose value is wrong. -/
instance {α : Type} [FromJson α] : FromJson (Std.TreeMap String α) where
  read {d} n z :=
    match n.foldMembers Internal.noteMember ({} : Std.TreeMap String Nat) with
    | .error e => .error e
    | .ok at_ => at_.foldlM (Internal.decodeMember d z) {}

/-- The members are in the order of the keys. -/
instance {α : Type} [ToJson α] : ToJson (Std.TreeMap String α) where
  toJson m :=
    .obj ⟨m.toArray.map (·.1), by
      rw [Std.TreeMap.map_fst_toArray_eq_keysArray, ← Std.TreeMap.toArray_keys]; exact Std.TreeMap.nodup_keys⟩
      (m.toArray.map fun x => toJson x.2)
  append m out := Internal.appendMembers m.toArray 0 (out.push '{')
  append_eq _ _ := Internal.appendMembers_eq

end JsonLib
