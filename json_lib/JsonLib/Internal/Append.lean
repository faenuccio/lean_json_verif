/-
# Writing in parts

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`appendTo` writes the compact text of a tree that exists. Here it is shown that this is the same as writing the parts
one after the other, so that the instances of `ToJson` can write data without building a tree.
-/
module

public import JsonLib.Write

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- No whitespace. `js`: numbers as ECMAScript writes them. -/
def compactSpace (js : Bool) : Space := { (Internal.Layout.space Layout.compact) with js }

/-- The compact text of the elements from `i` on and the end, of an array or an object that nothing is around. -/
def appendRest (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (out : String)
    (js : Bool := false) : String :=
  Id.run (writeFrom pure (compactSpace js) false isObject names values i 1 .nil out)

/-- What stands before the element `i`. -/
@[inline] def appendHead (isObject : Bool) (name : String) (i : Nat) (out : String) : String :=
  let out := if i = 0 then out else out.push ','
  if isObject then (pushString false out name).push ':' else out

/-- The compact text does not depend on the depth, and what is around an array or object is written after it. -/
theorem writeFrom_compact {js : Bool} : ∀ (k : Nat) {o : Bool} {ns : Array String} {vs : Array Json} {i d : Nat} {rest : Around}
    {out : String}, sizeOf (vs.toList.drop i) + rest.remaining ≤ k →
    Id.run (writeFrom pure (compactSpace js) false o ns vs i d rest out) =
      match rest with
      | .nil => appendRest o ns vs i out js
      | .cons o' ns' vs' i' rest' =>
        Id.run (writeFrom pure (compactSpace js) false o' ns' vs' i' (d - 1) rest' (appendRest o ns vs i out js)) := by
  intro k
  induction k with
  | zero =>
    intro o ns vs i d rest out h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro o ns vs i d rest out hk
    have s1 : ∀ d, (compactSpace js).first d = "" := fun _ => rfl
    have s2 : ∀ d, (compactSpace js).next d = "" := fun _ => rfl
    have s3 : ∀ d, (compactSpace js).last d = "" := fun _ => rfl
    have hr : rest.remaining ≥ (Around.nil).remaining := by simp [Around.remaining]
    unfold appendRest
    rw [writeFrom, writeFrom]
    simp only [pure_bind, s1, s2, s3, String.append_empty, ite_self]
    split
    · next h =>
      have hs := sizeOf_drop h.1
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [ih (by simp only [Around.remaining]; omega), ih (by simp only [Around.remaining] at hr ⊢; omega)]
        simp only
        rw [ih (by omega), ih (rest := .nil) (by omega)]
        cases rest <;> rfl
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [ih (by simp only [Around.remaining]; omega), ih (by simp only [Around.remaining] at hr ⊢; omega)]
        simp only
        rw [ih (by omega), ih (rest := .nil) (by omega)]
        cases rest <;> rfl
      · rw [ih (by omega), ih (rest := .nil) (by omega)]
    · cases rest <;> rfl

/-- One element, or member, is written by itself. -/
theorem appendRest_value {js o : Bool} {ns : Array String} {vs : Array Json} {i : Nat} {out : String} (h : i < vs.size)
    (hn : o = false ∨ i < ns.size) : appendRest o ns vs i out js = appendRest o ns vs (i + 1)
      (Id.run (writeValue pure (compactSpace js) false vs[i] (appendHead o (ns.getD i "") i out))) js := by
  have s1 : ∀ d, (compactSpace js).first d = "" := fun _ => rfl
  have s2 : ∀ d, (compactSpace js).next d = "" := fun _ => rfl
  have s4 : (compactSpace js).colon = "" := rfl
  rw [appendRest, writeFrom]
  simp only [pure_bind, s1, s2, s4, String.append_empty]
  rw [dite_eq_left ⟨h, hn⟩]
  unfold writeValue
  have e : ∀ {o : Bool} {ns : Array String} {vs : Array Json} {i d : Nat} {rest : Around} {out : String},
      _ := fun {o ns vs i d rest out} => writeFrom_compact (js := js) _ (o := o) (ns := ns) (vs := vs) (i := i) (d := d)
        (rest := rest) (out := out) (Nat.le_refl _)
  show Id.run _ = _
  unfold appendHead
  generalize (if o = true then _ else _ : String) = out'
  split
  · next hes => rw [hes]; simp only; rw [e]; simp only; rw [e, e]
  · next hes => rw [hes]; simp only; rw [e]; simp only; rw [e, e]
  · next h1 h2 =>
    rw [e]
    simp only
    rfl

theorem appendRest_step {o : Bool} {ns : Array String} {vs : Array Json} {i : Nat} {out : String} (h : i < vs.size)
    (hn : o = false ∨ i < ns.size) : appendRest o ns vs i out =
      appendRest o ns vs (i + 1) (vs[i].appendTo (appendHead o (ns.getD i "") i out)) := appendRest_value h hn

theorem appendRest_end {js o : Bool} {ns : Array String} {vs : Array Json} {i : Nat} {out : String}
    (h : ¬ (i < vs.size ∧ (o = false ∨ i < ns.size))) :
    appendRest o ns vs i out js = out.push (if o then '}' else ']') := by
  have s3 : ∀ d, (compactSpace js).last d = "" := fun _ => rfl
  rw [appendRest, writeFrom]
  simp only [pure_bind, s3, String.append_empty, ite_self]
  rw [dite_eq_right h]
  rfl

theorem appendTo_arr (vs : Array Json) (out : String) :
    (Json.arr vs).appendTo out = appendRest false #[] vs 0 (out.push '[') := rfl

theorem appendTo_obj (ns : Names) (vs : Array Json) (out : String) :
    (Json.obj ns vs).appendTo out = appendRest true ns.keys vs 0 (out.push '{') := rfl

end JsonLib.Internal
