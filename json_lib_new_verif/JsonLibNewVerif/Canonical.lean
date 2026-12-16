/-
# The canonical text

`writeCanonical_inj`: where two trees have canonical texts, these are equal exactly if the trees are (`==`).
`writeCanonical_canonical`: the text follows the rules of RFC 8785 (JCS, JSON Canonicalization Scheme), which
`CanonicalText` states. `writeCanonical_exists`: there is such a text exactly if all numbers are shortest forms of floats.
-/
module

public import JsonLibNewVerif.Equal
public import JsonLibNewVerif.WriteValid
public import JsonLibNewVerif.OfFloat
public import JsonLibNew.Canonical
public import JsonSpec.Related.Numerals
import all Init.Data.Repr

public section

namespace JsonLib

open JsonSpec Internal

namespace Internal

/-! ## The order of names -/

theorem utf16Units_eq (s : String) : utf16Units s = utf16String s.toList := by
  unfold utf16Units utf16String utf16
  rfl

theorem utf16Units_inj {s t : String} : utf16Units s = utf16Units t ↔ s = t := by
  rw [utf16Units_eq, utf16Units_eq, utf16String_inj, toList_inj]

/-- The names stand in the order of their UTF-16 code units, and none is repeated. -/
@[expose] def Ascending {α : Type} (ms : List (String × α)) : Prop :=
  ms.Pairwise fun a b => utf16String a.1.toList < utf16String b.1.toList

variable {ks ks' : List String} {vs ws ws' : List Json}

theorem zip_nodup (h : ks.Nodup) : ((ks.zip vs).map (·.1)).Nodup := by
  refine h.sublist ?_
  clear h
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih => cases vs with
    | nil => simp
    | cons v vs => exact (ih (vs := vs)).cons_cons k

theorem sortMembers_le : (sortMembers ks vs).Pairwise fun a b => utf16Units a.1 ≤ utf16Units b.1 := by
  unfold sortMembers
  rw [List.pairwise_map]
  have h := List.pairwise_mergeSort (le := fun a b : (List UInt16 × String) × Json => decide (a.1.1 ≤ b.1.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _)
    ((ks.map fun k => (utf16Units k, k)).zip vs)
  refine h.imp_of_mem fun {a b} ha hb hab => ?_
  have key : ∀ m ∈ ((ks.map fun k => (utf16Units k, k)).zip vs).mergeSort fun a b => decide (a.1.1 ≤ b.1.1),
      m.1.1 = utf16Units m.1.2 := by
    intro m hm
    have hm := (List.mergeSort_perm _ _).mem_iff.1 hm
    rw [zip_map_fst] at hm
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm
    rfl
  rw [← key a ha, ← key b hb]
  exact of_decide_eq_true hab

theorem eq_of_name {ms : List (String × Json)} (h : (ms.map (·.1)).Nodup) {a b : String × Json} (ha : a ∈ ms)
    (hb : b ∈ ms) (he : a.1 = b.1) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  have := (h.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).1
    (by simpa using he)
  subst this; rfl

theorem sortMembers_ascending (h : ks.Nodup) : Ascending (sortMembers ks vs) := by
  have hn := sortMembers_nodup (vs := vs) h
  have hn' : (sortMembers ks vs).Pairwise fun a b => a.1 ≠ b.1 := by
    rw [List.Nodup, List.pairwise_map] at hn; exact hn
  refine (sortMembers_le.and hn').imp fun {a b} ⟨h1, h2⟩ => ?_
  rw [← utf16Units_eq, ← utf16Units_eq]
  refine Std.lt_of_le_of_ne h1 fun h => h2 (utf16Units_inj.1 h)

/-- The order does not depend on the order before. -/
theorem sortMembers_congr (h : ks.Nodup) (h' : ks'.Nodup) (he : ∀ m, m ∈ ks.zip ws ↔ m ∈ ks'.zip ws') :
    sortMembers ks ws = sortMembers ks' ws' := by
  have nd : ∀ {ms : List (String × Json)}, (ms.map (·.1)).Nodup → ms.Nodup := fun h => by
    rw [List.Nodup, List.pairwise_map] at h
    exact h.imp fun h e => h (congrArg _ e)
  have hp : (sortMembers ks ws).Perm (sortMembers ks' ws') :=
    (sortMembers_perm ks ws).trans (((List.perm_ext_iff_of_nodup (nd (zip_nodup h)) (nd (zip_nodup h'))).2 he).trans
      (sortMembers_perm ks' ws').symm)
  refine List.Perm.eq_of_pairwise (le := fun a b => utf16Units a.1 ≤ utf16Units b.1) ?_ sortMembers_le sortMembers_le hp
  intro a b ha hb h1 h2
  exact eq_of_name (sortMembers_nodup h) ha (hp.mem_iff.2 hb) (utf16Units_inj.1 (Std.le_antisymm h1 h2))

theorem sortedObject_congr {ns ns' : Names} {ws ws' : Array Json}
    (he : sortMembers ns.keys.toList ws.toList = sortMembers ns'.keys.toList ws'.toList) :
    sortedObject ns ws = sortedObject ns' ws' := by
  unfold sortedObject
  simp only [he]

end Internal

/-! ## The model -/

mutual
/-- The tree with sorted members, if all its numbers are shortest forms of floats. -/
@[expose] def Json.canon? : Json → Option Json
  | .arr ⟨es⟩ => (Json.canons? es).map fun ws => .arr ws.toArray
  | .obj ns ⟨vs⟩ => (Json.canonMembers? ns.keys.toList vs).map fun ws => sortedObject ns ws.toArray
  | .num n => if n.isShortest then some (.num n) else none
  | .null => some .null
  | .bool b => some (.bool b)
  | .str s => some (.str s)

@[expose] def Json.canons? : List Json → Option (List Json)
  | [] => some []
  | v :: vs => match Json.canon? v, Json.canons? vs with
    | some w, some ws => some (w :: ws)
    | _, _ => none

/-- The values that have a name. -/
@[expose] def Json.canonMembers? (ks : List String) : List Json → Option (List Json)
  | [] => some []
  | v :: vs => match ks with
    | [] => some []
    | _ :: ks => match Json.canon? v, Json.canonMembers? ks vs with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

namespace Internal

open Json (canon? canons? canonMembers?)

/-! ## The loop -/

@[expose] def tail? (o : Bool) (ns : Names) (vs : Array Json) (i : Nat) : Option (List Json) :=
  if o then canonMembers? (ns.keys.toList.drop i) (vs.toList.drop i) else canons? (vs.toList.drop i)

@[expose] def container (o : Bool) (ns : Names) (ws : Array Json) : Json := if o then sortedObject ns ws else .arr ws

/-- What becomes of `v` in what is around it. -/
@[expose] def Rebuilt.finish : Rebuilt → Json → Option Json
  | .nil, v => some v
  | .cons o ns vs i done rest, v => (tail? o ns vs i).bind fun ws => rest.finish (container o ns (done.push v ++ ws.toArray))

/-- One element. -/
theorem tail?_step {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} (h : i < vs.size)
    (hn : o = false ∨ i < ns.keys.size) : tail? o ns vs i =
      (canon? vs[i]).bind fun w => (tail? o ns vs (i + 1)).map (w :: ·) := by
  have hd : vs.toList.drop i = vs[i] :: vs.toList.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by simpa using h)]; simp
  unfold tail?
  cases o with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [hd, canons?]
    cases canon? vs[i] <;> cases canons? (vs.toList.drop (i + 1)) <;> rfl
  | true =>
    have hk : i < ns.keys.size := hn.resolve_left (by simp)
    have : ns.keys.toList.drop i = ns.keys[i] :: ns.keys.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp
    simp only [ite_true]
    rw [hd, this, canonMembers?]
    cases canon? vs[i] <;> cases canonMembers? (ns.keys.toList.drop (i + 1)) (vs.toList.drop (i + 1)) <;> rfl

theorem tail?_end {o : Bool} {ns : Names} {vs : Array Json} {i : Nat}
    (h : ¬ (i < vs.size ∧ (o = false ∨ i < ns.keys.size))) : tail? o ns vs i = some [] := by
  unfold tail?
  by_cases hv : i < vs.size
  · have hd : vs.toList.drop i = vs[i] :: vs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hv)]; simp
    cases o with
    | false => exact absurd ⟨hv, .inl rfl⟩ h
    | true =>
      have : ns.keys.toList.drop i = [] := List.drop_eq_nil_of_le (by simp [hv] at h ⊢; exact h)
      simp only [ite_true]
      rw [hd, this, canonMembers?]
  · have : vs.toList.drop i = [] := List.drop_eq_nil_of_le (by simp at hv ⊢; exact hv)
    rw [this]
    cases o <;> simp [canons?, canonMembers?]

theorem canonicalFrom_eq : ∀ (k : Nat) {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} {done : Array Json}
    {rest : Rebuilt}, sizeOf (vs.toList.drop i) + rest.remaining ≤ k →
    (canonicalFrom o ns vs i done rest).toOption =
      (tail? o ns vs i).bind fun ws => rest.finish (container o ns (done ++ ws.toArray)) := by
  intro k
  induction k with
  | zero =>
    intro o ns vs i done rest h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro o ns vs i done rest hk
    unfold canonicalFrom
    split
    · next h =>
      have hs := sizeOf_drop h.1
      rw [tail?_step h.1 h.2]
      -- an element that is done
      have one : ∀ w, canon? vs[i] = some w →
          (canonicalFrom o ns vs (i + 1) (done.push w) rest).toOption =
            ((canon? vs[i]).bind fun w => (tail? o ns vs (i + 1)).map (w :: ·)).bind fun ws =>
              rest.finish (container o ns (done ++ ws.toArray)) := by
        intro w hw
        rw [ih (by omega), hw]
        cases tail? o ns vs (i + 1) with
        | none => rfl
        | some ws => simp
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [ih (by simp only [Rebuilt.remaining]; omega), hes]
        obtain ⟨es⟩ := es
        simp only [tail?, Bool.false_eq_true, ite_false, List.drop_zero, canon?]
        cases canons? es with
        | none => rfl
        | some ws =>
          simp only [Option.bind_some, Option.map_some, Rebuilt.finish, container, Bool.false_eq_true, ite_false, tail?]
          generalize (if o = true then _ else _ : Option (List Json)) = t
          cases t <;> simp
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [ih (by simp only [Rebuilt.remaining]; omega), hes]
        obtain ⟨vs'⟩ := vs'
        simp only [tail?, ite_true, List.drop_zero, canon?]
        cases canonMembers? ns'.keys.toList vs' with
        | none => rfl
        | some ws =>
          simp only [Option.bind_some, Option.map_some, Rebuilt.finish, container, ite_true, tail?]
          generalize (if o = true then _ else _ : Option (List Json)) = t
          cases t <;> simp
      · next n hes =>
        split
        · next hn => exact one _ (by rw [hes, canon?, ite_eq_left hn])
        · next hn => rw [hes, canon?, ite_eq_right hn]; rfl
      · next h1 h2 h3 =>
        refine one _ ?_
        generalize vs[i] = v at h1 h2 h3 ⊢
        cases v with
        | arr es => exact absurd rfl (h1 es)
        | obj ns vs => exact absurd rfl (h2 ns vs)
        | num n => exact absurd rfl (h3 n)
        | _ => rfl
    · next h =>
      rw [tail?_end h]
      simp only [Option.bind_some]
      cases rest with
      | nil => cases o <;> simp [Rebuilt.finish, container, Except.toOption]
      | cons o' ns' vs' i' done' rest' =>
        simp only
        rw [ih (by simp only [Rebuilt.remaining] at hk; omega)]
        simp [Rebuilt.finish, container]

end Internal

namespace Json

/-- **The loop computes the model.** -/
theorem canonical?_eq (j : Json) : j.canonical?.toOption = canon? j := by
  unfold canonical?
  split
  · next es =>
    rw [canonicalFrom_eq _ (Nat.le_refl _)]
    obtain ⟨es⟩ := es
    simp only [tail?, Bool.false_eq_true, ite_false, List.drop_zero, canon?]
    cases canons? es <;> simp [Rebuilt.finish, container]
  · next ns vs =>
    rw [canonicalFrom_eq _ (Nat.le_refl _)]
    obtain ⟨vs⟩ := vs
    simp only [tail?, ite_true, List.drop_zero, canon?]
    cases canonMembers? ns.keys.toList vs <;> simp [Rebuilt.finish, container]
  · next n => rw [canon?]; split <;> rfl
  · next h1 h2 h3 =>
    cases j with
    | arr es => exact absurd rfl (h1 es)
    | obj ns vs => exact absurd rfl (h2 ns vs)
    | num n => exact absurd rfl (h3 n)
    | _ => rfl

/-- To prove something for a tree, assume it for its elements. -/
theorem induction_mem {P : Json → Prop} (null : P .null) (bool : ∀ b, P (.bool b)) (num : ∀ n, P (.num n))
    (str : ∀ s, P (.str s)) (arr : ∀ es : Array Json, (∀ v ∈ es.toList, P v) → P (.arr es))
    (obj : ∀ (ns : Names) (vs : Array Json), (∀ v ∈ vs.toList, P v) → P (.obj ns vs)) : ∀ j, P j
  | .null => null
  | .bool b => bool b
  | .num n => num n
  | .str s => str s
  | .arr ⟨es⟩ => arr _ fun v hv => by
    have := List.sizeOf_lt_of_mem (as := es) hv
    exact induction_mem null bool num str arr obj v
  | .obj ns ⟨vs⟩ => obj _ _ fun v hv => by
    have := List.sizeOf_lt_of_mem (as := vs) hv
    exact induction_mem null bool num str arr obj v
termination_by j => sizeOf j
decreasing_by all_goals simp_wf; omega

end Json

namespace Internal

open Json (canon? canons? canonMembers?)

variable {ks ks' : List String} {vs vs' : List Json}

/-! ## The elements of the model -/

theorem canons?_spec : ∀ vs : List Json, match canons? vs with
    | some ws => vs.length = ws.length ∧
        ∀ (i : Nat) (v w : Json), vs[i]? = some v → ws[i]? = some w → canon? v = some w
    | none => ∃ v ∈ vs, canon? v = none
  | [] => by simp [canons?]
  | v :: vs => by
    have ih := canons?_spec vs
    rw [canons?]
    cases hv : canon? v with
    | none => exact ⟨v, List.mem_cons_self, hv⟩
    | some w =>
      cases hs : canons? vs with
      | none =>
        rw [hs] at ih
        obtain ⟨u, hu, h⟩ := ih
        exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      | some ws =>
        rw [hs] at ih
        refine ⟨by simp [ih.1], fun i a b ha hb => ?_⟩
        cases i with
        | zero => cases ha; cases hb; exact hv
        | succ i => exact ih.2 i a b ha hb

theorem canonMembers?_spec : ∀ (ks : List String) (vs : List Json), match canonMembers? ks vs with
    | some ws => (∀ (k : String) (w : Json), (k, w) ∈ ks.zip ws ↔ ∃ v, (k, v) ∈ ks.zip vs ∧ canon? v = some w) ∧
        ∀ m ∈ ks.zip vs, canon? m.2 ≠ none
    | none => ∃ m ∈ ks.zip vs, canon? m.2 = none
  | ks, [] => by simp [canonMembers?]
  | [], v :: vs => by simp [canonMembers?]
  | k :: ks, v :: vs => by
    have ih := canonMembers?_spec ks vs
    rw [canonMembers?]
    cases hv : canon? v with
    | none => exact ⟨(k, v), List.mem_cons_self, hv⟩
    | some w =>
      cases hs : canonMembers? ks vs with
      | none =>
        rw [hs] at ih
        obtain ⟨u, hu, h⟩ := ih
        exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      | some ws =>
        rw [hs] at ih
        refine ⟨fun k' w' => ?_, fun m hm => ?_⟩
        · simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
          rw [ih.1]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨u, hu, h⟩)
            · exact ⟨v, .inl ⟨rfl, rfl⟩, hv⟩
            · exact ⟨u, .inr hu, h⟩
          · rintro ⟨u, ⟨rfl, rfl⟩ | hu, h⟩
            · rw [hv] at h; cases h; exact .inl ⟨rfl, rfl⟩
            · exact .inr ⟨u, hu, h⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · rw [hv]; simp
          · exact ih.2 m hm

/-! ## Objects as maps -/

theorem mems_eq (ks : List String) (vs : List Json) :
    mems ks vs = (ks.zip vs).map fun m => (m.1.toList, m.2.value) := by
  unfold mems; rw [List.zip_map]; rfl

theorem lookup_iff (hn : ks.Nodup) {k : String} {x : Value} :
    Value.lookup (mems ks vs) k.toList = some x ↔ ∃ v, (k, v) ∈ ks.zip vs ∧ v.value = x := by
  constructor
  · intro h
    have := Value.mem_of_lookup_eq_some h
    rw [mems_eq] at this
    obtain ⟨⟨k', v⟩, hm, e⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq, toList_inj] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨v, hm, rfl⟩
  · rintro ⟨v, hm, rfl⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hi
    rw [lookup_mems hn h1, h2]; rfl

theorem equiv_obj (hn : ks.Nodup) (hn' : ks'.Nodup) :
    Value.Equiv (.object (mems ks vs)) (.object (mems ks' vs')) ↔
      (∀ k v, (k, v) ∈ ks.zip vs → ∃ v', (k, v') ∈ ks'.zip vs' ∧ Value.Equiv v.value v'.value) ∧
      (∀ k v', (k, v') ∈ ks'.zip vs' → ∃ v, (k, v) ∈ ks.zip vs ∧ Value.Equiv v.value v'.value) := by
  constructor
  · intro h
    cases h with | object hd h =>
    constructor
    · intro k v hv
      have h1 := (lookup_iff hn).2 ⟨v, hv, rfl⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hd _).1 (by rw [h1]; rfl))
      obtain ⟨v', hv', rfl⟩ := (lookup_iff hn').1 hx
      exact ⟨v', hv', h _ _ _ h1 hx⟩
    · intro k v hv
      have h1 := (lookup_iff hn').2 ⟨v, hv, rfl⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hd _).2 (by rw [h1]; rfl))
      obtain ⟨v', hv', rfl⟩ := (lookup_iff hn).1 hx
      exact ⟨v', hv', h _ _ _ hx h1⟩
  · rintro ⟨h1, h2⟩
    refine .object (fun k => ⟨fun h => ?_, fun h => ?_⟩) fun k x x' hx hx' => ?_
    · obtain ⟨_, s, _, rfl, _⟩ := lookup_mems_some h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨v, hv, rfl⟩ := (lookup_iff hn).1 hx
      obtain ⟨v', hv', _⟩ := h1 _ _ hv
      rw [(lookup_iff hn').2 ⟨v', hv', rfl⟩]; rfl
    · obtain ⟨_, s, _, rfl, _⟩ := lookup_mems_some h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨v, hv, rfl⟩ := (lookup_iff hn').1 hx
      obtain ⟨v', hv', _⟩ := h2 _ _ hv
      rw [(lookup_iff hn).2 ⟨v', hv', rfl⟩]; rfl
    · obtain ⟨_, s, _, rfl, _⟩ := lookup_mems_some (by rw [hx]; rfl)
      obtain ⟨v, hv, rfl⟩ := (lookup_iff hn).1 hx
      obtain ⟨v', hv', he⟩ := h1 _ _ hv
      rw [(lookup_iff hn').2 ⟨v', hv', rfl⟩] at hx'
      cases hx'; exact he

theorem sortedObject_value (ns : Names) (ws : Array Json) : (sortedObject ns ws).value =
    .object ((sortMembers ns.keys.toList ws.toList).map fun m => (m.1.toList, m.2.value)) := by
  unfold sortedObject
  simp only [Json.value_obj, List.map_map]
  generalize sortMembers ns.keys.toList ws.toList = ms
  congr 1
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa using ih

theorem obj_value (ns : Names) (vs : Array Json) : (Json.obj ns vs).value = .object (mems ns.keys.toList vs.toList) :=
  Json.value_obj ns vs

theorem sorted_zip (ms : List (String × Json)) : (ms.map (·.1)).zip (ms.map (·.2)) = ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ih]

/-! ## The model keeps the meaning, and depends only on it -/

theorem canon?_equiv (j : Json) : ∀ {w : Json}, canon? j = some w → Value.Equiv w.value j.value := by
  induction j using Json.induction_mem with
  | null | bool | str => intro w h; rw [canon?] at h; cases h; exact .refl _
  | num n =>
    intro w h
    rw [canon?] at h
    split at h <;> cases h
    exact .refl _
  | arr es ih =>
    intro w h
    obtain ⟨es⟩ := es
    have hs := canons?_spec es
    rw [canon?] at h
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hw] at hs
    rw [equiv_arr, same_iff]
    exact ⟨hs.1.symm, fun i a b ha hb => ih b (List.mem_of_getElem? hb) (hs.2 i b a hb ha)⟩
  | obj ns vs ih =>
    intro w h
    obtain ⟨vs⟩ := vs
    have hs := canonMembers?_spec ns.keys.toList vs
    rw [canon?] at h
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hw] at hs
    have hp := sortMembers_perm ns.keys.toList ws
    unfold sortedObject
    rw [obj_value, obj_value, equiv_obj (Names.distinct _) ns.distinct]
    simp only [sorted_zip]
    constructor
    · intro k w hk
      obtain ⟨v, hv, e⟩ := (hs.1 k w).1 (hp.mem_iff.1 hk)
      exact ⟨v, hv, ih v (List.of_mem_zip hv).2 e⟩
    · intro k v hv
      obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 (hs.2 _ hv)
      exact ⟨w, hp.mem_iff.2 ((hs.1 k w).2 ⟨v, hv, e⟩), ih v (List.of_mem_zip hv).2 e⟩

theorem canon?_congr (a : Json) : ∀ {b : Json}, Value.Equiv a.value b.value → canon? a = canon? b := by
  have scalar : ∀ {a b : Json}, scalarEqual a b = true → (∀ es, a ≠ .arr es) → (∀ ns vs, a ≠ .obj ns vs) →
      canon? a = canon? b := by
    intro a b h h1 h2
    cases a with
    | arr es => exact absurd rfl (h1 es)
    | obj ns vs => exact absurd rfl (h2 ns vs)
    | _ => cases b <;> simp_all [scalarEqual]
  induction a using Json.induction_mem with
  | null | bool | str | num =>
    intro b h
    exact scalar ((scalarEqual_iff (by intros; contradiction) (by intros; contradiction)).2 h)
      (by intros; simp) (by intros; simp)
  | arr as ih =>
    intro b h
    have : ∃ bs, b = .arr bs := by
      rw [Json.value_arr] at h
      cases b with
      | arr bs => exact ⟨bs, rfl⟩
      | obj ns vs => rw [Json.value_obj] at h; cases h
      | _ => rw [Json.value] at h; cases h
    obtain ⟨bs, rfl⟩ := this
    rw [equiv_arr] at h
    obtain ⟨as⟩ := as
    obtain ⟨bs⟩ := bs
    rw [canon?, canon?]
    congr 1
    simp only at h ih
    clear scalar
    induction as generalizing bs with
    | nil => cases bs with
      | nil => rfl
      | cons b bs => exact h.elim
    | cons a as ih' => cases bs with
      | nil => exact h.elim
      | cons b bs =>
        rw [canons?, canons?, ih a List.mem_cons_self h.1,
          ih' (fun v hv _ h => ih v (List.mem_cons_of_mem _ hv) h) bs h.2]
  | obj ns vs ih =>
    intro b h
    have : ∃ ns' vs', b = .obj ns' vs' := by
      rw [Json.value_obj] at h
      cases b with
      | obj ns vs => exact ⟨ns, vs, rfl⟩
      | arr bs => rw [Json.value_arr] at h; cases h
      | _ => rw [Json.value] at h; cases h
    obtain ⟨ns', vs', rfl⟩ := this
    rw [obj_value, obj_value, equiv_obj ns.distinct ns'.distinct] at h
    obtain ⟨vs⟩ := vs
    obtain ⟨vs'⟩ := vs'
    have h1 := canonMembers?_spec ns.keys.toList vs
    have h2 := canonMembers?_spec ns'.keys.toList vs'
    rw [canon?, canon?]
    have ih : ∀ {k v v'}, (k, v) ∈ ns.keys.toList.zip vs → Value.Equiv v.value v'.value → canon? v = canon? v' :=
      fun hm => ih _ (List.of_mem_zip hm).2
    cases e1 : canonMembers? ns.keys.toList vs with
    | none =>
      rw [e1] at h1
      obtain ⟨⟨k, v⟩, hm, hv⟩ := h1
      obtain ⟨v', hm', he⟩ := h.1 k v hm
      cases e2 : canonMembers? ns'.keys.toList vs' with
      | none => rfl
      | some ws' => rw [e2] at h2; exact absurd ((ih hm he).symm.trans hv) (h2.2 _ hm')
    | some ws =>
      rw [e1] at h1
      cases e2 : canonMembers? ns'.keys.toList vs' with
      | none =>
        rw [e2] at h2
        obtain ⟨⟨k, v'⟩, hm', hv⟩ := h2
        obtain ⟨v, hm, he⟩ := h.2 k v' hm'
        exact absurd ((ih hm he).trans hv) (h1.2 _ hm)
      | some ws' =>
        rw [e2] at h2
        simp only [Option.map_some, Option.some.injEq]
        refine sortedObject_congr (sortMembers_congr ns.distinct ns'.distinct fun ⟨k, w⟩ => ?_)
        rw [h1.1, h2.1]
        constructor
        · rintro ⟨v, hm, hv⟩
          obtain ⟨v', hm', he⟩ := h.1 k v hm
          exact ⟨v', hm', (ih hm he).symm.trans hv⟩
        · rintro ⟨v', hm', hv⟩
          obtain ⟨v, hm, he⟩ := h.2 k v' hm'
          exact ⟨v, hm, (ih hm he).trans hv⟩

theorem canonicalSpace_ok : canonicalSpace.Ok :=
  have h := Layout.compact.space_ok
  ⟨h.first, h.next, h.last, h.colon⟩

end Internal

namespace Json

open Internal

theorem writeCanonical_ok {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ w, canon? j = some w ∧ s.toList = w.text canonicalSpace false 0 := by
  unfold writeCanonical at h
  have e := j.canonical?_eq
  split at h
  · next w hw =>
    cases h
    rw [hw] at e
    exact ⟨w, e.symm, by rw [writeValue_toList]; simp⟩
  · cases h

/-- **It is a JSON text with the value of the tree.** -/
theorem writeCanonical_strict {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v, StrictText s.toList v ∧ Value.Equiv v j.value := by
  obtain ⟨w, hw, e⟩ := writeCanonical_ok h
  refine ⟨w.value, strictText_iff.2 ⟨?_, value_namesDistinct w⟩, canon?_equiv j hw⟩
  rw [e]
  have := Json.text_valueText canonicalSpace_ok false 0 w
  exact (show JsonTextWithin .none _ _ from ⟨[], _, [], .nil, .nil, by rw [List.nil_append, List.append_nil], this⟩).jsonText

/-- **Theorem 10.** Two canonical texts are equal exactly if the trees are. -/
theorem writeCanonical_inj {a b : Json} {s t : String} (ha : a.writeCanonical = .ok s) (hb : b.writeCanonical = .ok t) :
    s = t ↔ (a == b) = true := by
  rw [beq_iff]
  constructor
  · rintro rfl
    obtain ⟨v, h1, h2⟩ := writeCanonical_strict ha
    obtain ⟨v', h3, h4⟩ := writeCanonical_strict hb
    cases HasValue.unique h1 h3
    exact h2.symm.trans h4
  · intro h
    obtain ⟨w, hw, e⟩ := writeCanonical_ok ha
    obtain ⟨w', hw', e'⟩ := writeCanonical_ok hb
    rw [canon?_congr a h, hw'] at hw
    cases hw
    rw [← toList_inj, e, e']

end Json

/-! ## When there is a canonical text -/

open JsonNumber (ofFloat? ofFloat?_zeros ofFloat?_toFloat ofFloat?_digits)

namespace Internal

open Json (canon? canons? canonMembers?)

theorem isShortest_iff {n : JsonNumber} : n.isShortest = true ↔ ∃ x, ofFloat? x = some n := by
  unfold JsonNumber.isShortest
  rw [decide_eq_true_iff]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => ?_⟩
  by_cases hx : x = -0.0
  · subst hx
    rw [ofFloat?_zeros.2] at h; cases h
    decide +kernel
  · rw [ofFloat?_toFloat h hx, h]

theorem mem_numbersElements {d : Decimal} : ∀ {vs : List Json},
    d ∈ Content.numbersElements (Value.contents (vs.map Json.value)) ↔ ∃ v ∈ vs, d ∈ v.value.content.numbers
  | [] => by simp [Value.contents, Content.numbersElements]
  | v :: vs => by simp [Value.contents, Content.numbersElements, mem_numbersElements (vs := vs)]

theorem mem_numbersMembers {d : Decimal} : ∀ {ms : List (String × Json)},
    d ∈ Content.numbersMembers (Value.memberContents (ms.map fun m => (m.1.toList, m.2.value))) ↔
      ∃ m ∈ ms, d ∈ m.2.value.content.numbers
  | [] => by simp [Value.memberContents, Content.numbersMembers]
  | m :: ms => by simp [Value.memberContents, Content.numbersMembers, mem_numbersMembers (ms := ms)]

theorem canon?_isSome (j : Json) : canon? j ≠ none ↔
    ∀ d ∈ j.value.content.numbers, ∃ x n, ofFloat? x = some n ∧ n.decimal = d := by
  induction j using Json.induction_mem with
  | null | bool | str => simp [canon?, Json.value, Value.content, Content.numbers]
  | num n =>
    simp only [canon?, Json.value, Value.content, Content.numbers, List.mem_singleton, forall_eq,
      JsonNumber.decimal_inj, exists_eq_right, ← isShortest_iff]
    split <;> simp [*]
  | arr es ih =>
    obtain ⟨es⟩ := es
    have hs := canons?_spec es
    rw [canon?, Json.value_arr, Value.content, Content.numbers]
    simp only [mem_numbersElements]
    cases e : canons? es with
    | none =>
      rw [e] at hs
      obtain ⟨v, hv, h⟩ := hs
      refine ⟨fun h => absurd rfl h, fun h' => absurd h ((ih v hv).2 fun d hd => h' d ⟨v, hv, hd⟩)⟩
    | some ws =>
      rw [e] at hs
      refine ⟨fun _ d ⟨v, hv, hd⟩ => (ih v hv).1 ?_ d hd, fun _ => by simp⟩
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      have : i < ws.length := hs.1 ▸ (List.getElem?_eq_some_iff.1 hi).1
      rw [hs.2 i v ws[i] hi (List.getElem?_eq_getElem this)]; simp
  | obj ns vs ih =>
    obtain ⟨vs⟩ := vs
    have hs := canonMembers?_spec ns.keys.toList vs
    rw [canon?, obj_value, mems_eq, Value.content, Content.numbers]
    simp only [mem_numbersMembers]
    cases e : canonMembers? ns.keys.toList vs with
    | none =>
      rw [e] at hs
      obtain ⟨m, hm, h⟩ := hs
      refine ⟨fun h => absurd rfl h, fun h' => absurd h ((ih m.2 (List.of_mem_zip hm).2).2 fun d hd => h' d ⟨m, hm, hd⟩)⟩
    | some ws =>
      rw [e] at hs
      exact ⟨fun _ d ⟨m, hm, hd⟩ => (ih m.2 (List.of_mem_zip hm).2).1 (hs.2 m hm) d hd, fun _ => by simp⟩

end Internal

/-- **There is a canonical text exactly if each number of the value is the shortest form of a float.** -/
theorem Json.writeCanonical_exists {j : Json} : (∃ s, j.writeCanonical = .ok s) ↔
    ∀ d ∈ j.value.content.numbers, ∃ x n, ofFloat? x = some n ∧ n.decimal = d := by
  rw [← canon?_isSome, ← canonical?_eq]
  unfold writeCanonical
  cases j.canonical? <;> simp [Except.toOption]

/-! ## The rules of RFC 8785 -/

/-- One character of a string (§3.2.2.2): the two-character escapes for `"`, `\` and five control characters, `\u00` and
two lower-case digits for the other control characters, and all else as it is. -/
@[expose] def canonicalChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
  else if c = '\x08' then ['\\', 'b'] else if c = '\t' then ['\\', 't'] else if c = '\n' then ['\\', 'n']
  else if c = '\x0c' then ['\\', 'f'] else if c = '\r' then ['\\', 'r']
  else if c.toNat < 0x20 then ['\\', 'u', '0', '0', Nat.digitChar (c.toNat / 16), Nat.digitChar (c.toNat % 16)]
  else [c]

@[expose] def canonicalString (s : List Char) : List Char := '"' :: s.flatMap canonicalChar ++ ['"']

/-- A number (§3.2.2.3), as `Number::toString` of ECMAScript writes it: the digits `s` of the number and the position `n` of
the point, counted from the first digit. -/
@[expose] def ecmaScriptNumber (s : List Char) (n : Int) : List Char :=
  if s.length ≤ n ∧ n ≤ 21 then s ++ List.replicate (n.toNat - s.length) '0'
  else if 0 < n ∧ n ≤ 21 then s.take n.toNat ++ '.' :: s.drop n.toNat
  else if -6 < n ∧ n ≤ 0 then '0' :: '.' :: List.replicate (-n).toNat '0' ++ s
  else s.take 1 ++ (if s.length = 1 then [] else '.' :: s.drop 1) ++
    'e' :: (if 0 < n then '+' else '-') :: Nat.toDigits 10 (n - 1).natAbs

/-- **The canonical text of a value by RFC 8785.** The digits of a number are those of the shortest form of a float, about
which see `ofFloat?_shortest` and `ofFloat?_nearest`; the names in an object ascend by their UTF-16 code units
(§3.2.3). -/
inductive CanonicalText : Value → List Char → Prop
  | null : CanonicalText .null ['n', 'u', 'l', 'l']
  | true_ : CanonicalText (.bool true) ['t', 'r', 'u', 'e']
  | false_ : CanonicalText (.bool false) ['f', 'a', 'l', 's', 'e']
  | number {x : Float} {n : JsonNumber} (h : ofFloat? x = some n) :
      CanonicalText (.number n.decimal) ((if n.neg then ['-'] else []) ++
        ecmaScriptNumber (Nat.toDigits 10 n.coeff) ((Nat.toDigits 10 n.coeff).length + n.exp))
  | string (s : List Char) : CanonicalText (.string s) (canonicalString s)
  | array {vs : List Value} {ts : List (List Char)} (hl : vs.length = ts.length)
      (h : ∀ (i : Nat) (v : Value) (t : List Char), vs[i]? = some v → ts[i]? = some t → CanonicalText v t) :
      CanonicalText (.array vs) ('[' :: List.intercalate [','] ts ++ [']'])
  | object {ms : List (List Char × Value)} {ts : List (List Char)} (hl : ms.length = ts.length)
      (h : ∀ (i : Nat) (m : List Char × Value) (t : List Char), ms[i]? = some m → ts[i]? = some t → CanonicalText m.2 t)
      (sorted : ms.Pairwise fun a b => utf16String a.1 < utf16String b.1) :
      CanonicalText (.object ms)
        ('{' :: List.intercalate [','] (List.zipWith (fun m t => canonicalString m.1 ++ ':' :: t) ms ts) ++ ['}'])

namespace Internal

open Json (canon? canons? canonMembers?)

theorem escapedText_canonical (c : Char) : escapedText false c = canonicalChar c := by
  by_cases h : 0x20 ≤ c.toNat
  · have ne : ∀ d : Char, d.toNat < 0x20 → c ≠ d := by rintro d hd rfl; omega
    unfold escapedText canonicalChar
    simp [h, Nat.not_lt.2 h, ne '\x08' (by decide), ne '\t' (by decide), ne '\n' (by decide), ne '\x0c' (by decide),
      ne '\r' (by decide)]
  · have key : ∀ n < 0x20, escapedText false (Char.ofNat n) = canonicalChar (Char.ofNat n) := by decide +kernel
    have := key c.toNat (by omega)
    rwa [Char.ofNat_toNat] at this

theorem stringText_canonical (s : String) : stringText false s = canonicalString s.toList := by
  unfold stringText canonicalString
  rw [show escapedText false = canonicalChar from funext escapedText_canonical]

/-- The digits, with a point before the last `f`. -/
theorem fixedText_split {c f : Nat} (hf : 0 < f) (h : f < (Nat.toDigits 10 c).length) :
    fixedText c f = (Nat.toDigits 10 c).take ((Nat.toDigits 10 c).length - f) ++
      '.' :: (Nat.toDigits 10 c).drop ((Nat.toDigits 10 c).length - f) := by
  have hc : 10 ^ f ≤ c := Nat.le_of_not_lt fun h' => by
    have := (length_toDigits_le hf).2 h'; omega
  have e := toDigits_split hf hc
  have hl := congrArg List.length e
  rw [List.length_append, padded_length hf (Nat.mod_lt _ (Nat.pow_pos (by decide)))] at hl
  have hl : (Nat.toDigits 10 c).length - f = (Nat.toDigits 10 (c / 10 ^ f)).length := by omega
  rw [hl, fixedText, ite_eq_right (by omega), e, List.take_left, List.drop_left]

theorem numberText_canonical (n : JsonNumber) (h : (Nat.toDigits 10 n.coeff).length ≤ 21) : numberText n true =
    (if n.neg then ['-'] else []) ++
      ecmaScriptNumber (Nat.toDigits 10 n.coeff) ((Nat.toDigits 10 n.coeff).length + n.exp) := by
  have hk : 0 < (Nat.toDigits 10 n.coeff).length := Nat.length_toDigits_pos
  have tiny : ∀ f, Tiny n.coeff f ↔ (Nat.toDigits 10 n.coeff).length + 6 ≤ f := by
    intro f
    unfold Tiny
    by_cases hf : 6 < f
    · rw [← length_toDigits_le (by omega)]; omega
    · omega
  have sci : ∀ x : Int, (Nat.toDigits 10 n.coeff).length + x ≤ -6 ∨ 21 < (Nat.toDigits 10 n.coeff).length + x →
      scientificText n.coeff x =
        ecmaScriptNumber (Nat.toDigits 10 n.coeff) ((Nat.toDigits 10 n.coeff).length + x) := by
    intro x hx
    unfold scientificText ecmaScriptNumber
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have e : x + ((Nat.toDigits 10 n.coeff).length - 1 : Nat) = (Nat.toDigits 10 n.coeff).length + x - 1 := by omega
    simp only [e]
    have e1 : fixedText n.coeff ((Nat.toDigits 10 n.coeff).length - 1) = (Nat.toDigits 10 n.coeff).take 1 ++
        (if (Nat.toDigits 10 n.coeff).length = 1 then [] else '.' :: (Nat.toDigits 10 n.coeff).drop 1) := by
      by_cases h1 : (Nat.toDigits 10 n.coeff).length = 1
      · rw [ite_eq_left h1, h1, fixedText, ite_eq_left rfl, List.append_nil, List.take_of_length_le (by omega)]
      · rw [ite_eq_right h1, fixedText_split (by omega) (by omega),
          show (Nat.toDigits 10 n.coeff).length - ((Nat.toDigits 10 n.coeff).length - 1) = 1 by omega]
    rw [e1]
    by_cases h0 : 0 < (Nat.toDigits 10 n.coeff).length + x
    · have : ¬ (Nat.toDigits 10 n.coeff).length + x - 1 < 0 := by omega
      simp only [h0, this, ite_true, ite_false]
    · have : (Nat.toDigits 10 n.coeff).length + x - 1 < 0 := by omega
      simp only [h0, this, ite_true, ite_false]
  unfold numberText signText
  congr 1
  by_cases he : 0 ≤ n.exp
  · rw [ite_eq_left he]
    by_cases h' : (Nat.toDigits 10 n.coeff).length + n.exp.toNat ≤ 21
    · rw [ite_eq_left ⟨by omega, .inr h'⟩, ecmaScriptNumber, ite_eq_left (by omega)]
      congr 2; omega
    · rw [ite_eq_right (by simp only [reduceCtorEq, false_or]; omega)]
      exact sci _ (by omega)
  · rw [ite_eq_right he]
    by_cases ht : Tiny n.coeff n.exp.natAbs
    · rw [ite_eq_left ht]
      rw [tiny] at ht
      exact sci _ (by omega)
    · rw [ite_eq_right ht]
      rw [tiny] at ht
      unfold ecmaScriptNumber
      rw [ite_eq_right (by omega)]
      by_cases hp : 0 < (Nat.toDigits 10 n.coeff).length + n.exp
      · rw [ite_eq_left (by omega), fixedText_split (by omega) (by omega)]
        rw [show (Nat.toDigits 10 n.coeff).length - n.exp.natAbs = ((Nat.toDigits 10 n.coeff).length + n.exp).toNat by
          omega]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have hc : n.coeff < 10 ^ n.exp.natAbs := (length_toDigits_le (by omega)).1 (by omega)
        rw [fixedText, ite_eq_right (by omega), Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, padded]
        rw [show n.exp.natAbs - (Nat.toDigits 10 n.coeff).length =
          (-((Nat.toDigits 10 n.coeff).length + n.exp)).toNat by omega, Nat.toDigits_zero]
        rfl

/-! ### Without whitespace -/

theorem compact_before (d : Nat) (first : Bool) : canonicalSpace.before d first = if first then [] else [','] := by
  cases first <;> rfl

theorem compact_closing (d : Nat) (first : Bool) (c : Char) : canonicalSpace.closing d first c = [c] := by
  cases first <;> rfl

theorem elementsText_compact (d : Nat) : ∀ (vs : List Json) (first : Bool),
    Json.elementsText canonicalSpace false d first vs = (if first ∨ vs = [] then [] else [',']) ++
      List.intercalate [','] (vs.map fun v => v.text canonicalSpace false d) ++ [']']
  | [], first => by simp [Json.elementsText, compact_closing, List.intercalate]
  | v :: vs, first => by
    rw [Json.elementsText, elementsText_compact d vs false, compact_before]
    cases vs <;> cases first <;> simp [List.intercalate]

theorem membersText_compact (d : Nat) : ∀ (ms : List (String × Json)) (first : Bool),
    Json.membersText canonicalSpace false d first (ms.map (·.1)) (ms.map (·.2)) =
      (if first ∨ ms = [] then [] else [',']) ++ List.intercalate [','] (ms.map fun m =>
        canonicalString m.1.toList ++ ':' :: m.2.text canonicalSpace false d) ++ ['}']
  | [], first => by simp [Json.membersText, compact_closing, List.intercalate]
  | m :: ms, first => by
    rw [List.map_cons, List.map_cons, Json.membersText, membersText_compact d ms false, compact_before,
      stringText_canonical, show canonicalSpace.colon.toList = [] from rfl]
    cases ms <;> cases first <;> simp [List.intercalate]

theorem canon?_text (j : Json) : ∀ {w : Json}, canon? j = some w → ∀ d,
    CanonicalText w.value (w.text canonicalSpace false d) := by
  induction j using Json.induction_mem with
  | null => intro w h d; cases h; exact .null
  | bool b => intro w h d; cases h; cases b <;> constructor
  | str s =>
    intro w h d; cases h
    rw [Json.text, stringText_canonical]; exact .string _
  | num n =>
    intro w h d
    rw [canon?] at h
    split at h
    · next hs =>
      cases h
      obtain ⟨x, hx⟩ := isShortest_iff.1 hs
      have := (length_toDigits_le (n := n.coeff) (k := 17) (by decide)).2 (ofFloat?_digits hx)
      rw [Json.text, show canonicalSpace.js = true from rfl, numberText_canonical n (by omega)]
      exact .number hx
    · cases h
  | arr es ih =>
    intro w h d
    obtain ⟨es⟩ := es
    have hs := canons?_spec es
    rw [canon?] at h
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hw] at hs
    rw [Json.value_arr, Json.text, elementsText_compact]
    refine .array (by simp) fun i v t hv ht => ?_
    rw [List.getElem?_map] at hv ht
    obtain ⟨w, hi, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [hi] at ht; cases ht
    have : i < es.length := hs.1 ▸ (List.getElem?_eq_some_iff.1 hi).1
    exact ih es[i] (List.getElem_mem _) (hs.2 i _ w (List.getElem?_eq_getElem this) hi) _
  | obj ns vs ih =>
    intro w h d
    obtain ⟨vs⟩ := vs
    have hs := canonMembers?_spec ns.keys.toList vs
    rw [canon?] at h
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hw] at hs
    have hp := sortMembers_perm ns.keys.toList ws
    have ha := sortMembers_ascending (vs := ws) ns.distinct
    rw [sortedObject_value]
    unfold sortedObject
    simp only [Json.text]
    generalize sortMembers ns.keys.toList ws = ms at hp ha
    rw [membersText_compact]
    have e : (ms.map fun m => canonicalString m.1.toList ++ ':' :: m.2.text canonicalSpace false (d + 1)) =
        List.zipWith (fun m t => canonicalString m.1 ++ ':' :: t) (ms.map fun m => (m.1.toList, m.2.value))
          (ms.map fun m => m.2.text canonicalSpace false (d + 1)) := by
      rw [List.zipWith_map, List.zipWith_self]
    rw [e]
    refine .object (by simp) (fun i m t hm ht => ?_) (by rw [List.pairwise_map]; exact ha)
    rw [List.getElem?_map] at hm ht
    obtain ⟨m, hi, rfl⟩ := Option.map_eq_some_iff.1 hm
    rw [hi] at ht; cases ht
    obtain ⟨v, hv, hc⟩ := (hs.1 m.1 m.2).1 (hp.mem_iff.1 (List.mem_of_getElem? hi))
    exact ih v (List.of_mem_zip hv).2 hc _

end Internal

/-- **The text follows the rules of RFC 8785**, for a value equivalent to that of the tree. -/
theorem Json.writeCanonical_canonical {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v, Value.Equiv v j.value ∧ CanonicalText v s.toList := by
  obtain ⟨w, hw, e⟩ := writeCanonical_ok h
  exact ⟨w.value, canon?_equiv j hw, e ▸ canon?_text j hw 0⟩

end JsonLib
