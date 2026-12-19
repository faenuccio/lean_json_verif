/-
# Maps with strings as keys

`Std.TreeMap String α` is an object. It is read from the members in any order and written in the order of the keys.
-/
module

public import Std.Data.TreeMap
public import JsonLib.FromJson
public import JsonLib.ToJson

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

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
@[inline] def decodeMember {α : Type} [FromJson α] (d : Doc) (m : Std.TreeMap String α) (k : String) (p : Nat) :
    Except d.Error (Std.TreeMap String α) :=
  match FromJson.read (d := d) (Internal.node d p) with
  | .ok x => .ok (m.insert k x)
  | .error e => .error e

/-- Append the members and the closing brace. What goes from one member to the next is the text, and whether it has no member
yet. -/
@[specialize] def appendMap {α : Type} [ToJson α] (m : @& Std.TreeMap String α) (out : String) : String :=
  (m.foldl (fun (first, out) k x =>
    (false, ToJson.append x ((pushString false (if first then out else out.push ',') k).push ':'))) (true, out)).2.push '}'

theorem appendMap_eq {α : Type} [ToJson α] {m : Std.TreeMap String α} {out : String} :
    appendMap m out = appendRest true (m.toArray.map (·.1)) (m.toArray.map fun x => toJson x.2) 0 out := by
  rw [appendMap, Std.TreeMap.foldl_eq_foldl_toArray, ← Array.foldl_toList]
  generalize m.toArray = xs
  have go : ∀ (k i : Nat) (out : String), xs.size - i ≤ k →
      ((xs.toList.drop i).foldl (fun (s : Bool × String) x =>
        (false, ToJson.append x.2 ((pushString false (if s.1 then s.2 else s.2.push ',') x.1).push ':')))
        (decide (i = 0), out)).2.push '}' = appendRest true (xs.map (·.1)) (xs.map fun x => toJson x.2) i out := by
    intro k
    induction k with
    | zero =>
      intro i out h
      rw [List.drop_eq_nil_of_le (by simp; omega), appendRest_end (by simp; omega)]; rfl
    | succ k ih =>
      intro i out h
      by_cases hi : i < xs.size
      · rw [appendRest_step (i := i) (by simpa using hi) (.inr (by simpa using hi)), ← ih (i + 1) _ (by omega),
          List.drop_eq_getElem_cons (by simpa using hi), List.foldl_cons]
        simp [appendHead, ToJson.append_eq, hi]
      · rw [List.drop_eq_nil_of_le (by simp; omega), appendRest_end (by simp; omega)]; rfl
  exact go _ 0 out (Nat.le_refl _)

end Internal

/-- All members, whatever their names. A name with a lone surrogate that the option `loneSurrogates` does not replace is an
error. The values are decoded in the order of the keys, so the error is that of the first key whose value is wrong. -/
instance {α : Type} [FromJson α] : FromJson (Std.TreeMap String α) where
  read {d} n :=
    match n.foldMembers Internal.noteMember ({} : Std.TreeMap String Nat) with
    | .error e => .error e
    | .ok at_ => at_.foldlM (Internal.decodeMember d) {}

/-- The members are in the order of the keys. -/
instance {α : Type} [ToJson α] : ToJson (Std.TreeMap String α) where
  toJson m :=
    .obj ⟨m.toArray.map (·.1), by
      rw [Std.TreeMap.map_fst_toArray_eq_keysArray, ← Std.TreeMap.toArray_keys]; exact Std.TreeMap.nodup_keys⟩
      (m.toArray.map fun x => toJson x.2)
  append m out := Internal.appendMap m (out.push '{')
  append_eq _ _ := Internal.appendMap_eq

end JsonLib
