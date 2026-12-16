/-
# Equality of trees

`Json.beq_iff`: `a == b` says exactly that `a` and `b` mean the same JSON value, in the sense of the specification
(`Value.Equiv`: the order of members does not matter). `Json.hash_eq`: then their hashes are equal.
-/
module

public import JsonLibNew.Equal
public import JsonLibNewVerif.Conforms

public section

namespace JsonLib

open JsonSpec

namespace Internal

/-! ## Equal in pairs -/

/-- The trees of two lists are equal in pairs. -/
@[expose] def Same : List Json → List Json → Prop
  | [], [] => True
  | v :: vs, w :: ws => Value.Equiv v.value w.value ∧ Same vs ws
  | _, _ => False

theorem same_iff : ∀ {vs ws : List Json}, Same vs ws ↔ vs.length = ws.length ∧
    ∀ (i : Nat) (v w : Json), vs[i]? = some v → ws[i]? = some w → Value.Equiv v.value w.value
  | [], [] => by simp [Same]
  | [], _ :: _ | _ :: _, [] => by simp [Same]
  | v :: vs, w :: ws => by
    rw [Same, same_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by simp [h2], fun i v' w' hv hw => ?_⟩
      cases i with
      | zero => simp at hv hw; exact hv ▸ hw ▸ h1
      | succ i => exact h3 i v' w' (by simpa using hv) (by simpa using hw)
    · rintro ⟨h1, h2⟩
      exact ⟨h2 0 v w rfl rfl, by simpa using h1, fun i v' w' hv hw => h2 (i + 1) v' w' (by simpa using hv) (by simpa using hw)⟩

theorem equiv_arr {as bs : Array Json} :
    Value.Equiv (Json.arr as).value (Json.arr bs).value ↔ Same as.toList bs.toList := by
  rw [Json.value_arr, Json.value_arr, same_iff]
  constructor
  · intro h
    cases h with
    | array hl h =>
      refine ⟨by simpa using hl, fun i v w hv hw => ?_⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hw
      have := h i (by simpa using hi) (by simpa using hi')
      rwa [List.getElem_map, List.getElem_map] at this
  · rintro ⟨hl, h⟩
    refine .array (by simpa using hl) fun i hi hi' => ?_
    rw [List.length_map] at hi hi'
    simpa using h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')

/-! ## Members by their position -/

/-- The value of an object. -/
@[expose] def mems (ks : List String) (vs : List Json) : List (List Char × Value) :=
  (ks.map String.toList).zip (vs.map Json.value)

theorem lookup_mems : ∀ {ks : List String} {vs : List Json}, ks.Nodup → ∀ {i : Nat} {k : String}, ks[i]? = some k →
    Value.lookup (mems ks vs) k.toList = (vs[i]?).map Json.value
  | [], _, _, _, _, h => by simp at h
  | k' :: ks, [], _, _, _, _ => by simp [mems, Value.lookup]
  | k' :: ks, v :: vs, hn, i, k, hi => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.1 hn
    rw [mems, List.map_cons, List.map_cons, List.zip_cons_cons, Value.lookup_cons]
    cases i with
    | zero => simp at hi; subst hi; simp
    | succ i =>
      have hi : ks[i]? = some k := by simpa using hi
      have : k' ≠ k := by rintro rfl; exact hm (List.mem_of_getElem? hi)
      rw [ite_eq_right (by simpa [toList_inj] using this)]
      simpa [mems] using lookup_mems (vs := vs) hn hi

/-- A name that is found stands at some position. -/
theorem lookup_mems_some {ks : List String} {vs : List Json} {k : List Char} (h : (Value.lookup (mems ks vs) k).isSome) :
    ∃ (i : Nat) (s : String) (v : Json), k = s.toList ∧ ks[i]? = some s ∧ vs[i]? = some v := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  have hm := Value.mem_of_lookup_eq_some hv
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  rw [mems, List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map] at hi
  obtain ⟨⟨s, h1, h2⟩, ⟨w, h3, _⟩⟩ := And.imp Option.map_eq_some_iff.1 Option.map_eq_some_iff.1 hi
  exact ⟨i, s, w, h2.symm, h1, h3⟩

/-- The values `ws` stand under the names `ks`, in this order, in the object with the members `ks'`, `vs'`. -/
@[expose] def Aligned (ks ks' : List String) (vs' ws : List Json) : Prop :=
  ∀ (i : Nat) (w : Json), ws[i]? = some w → ∃ (k : String) (j : Nat), ks[i]? = some k ∧ ks'[j]? = some k ∧ vs'[j]? = some w

variable {ks ks' : List String} {vs vs' ws : List Json}

/-- The names that have a value. -/
theorem mem_take {n : Nat} {k : String} (l : List String) : k ∈ l.take n ↔ ∃ i, i < n ∧ l[i]? = some k := by
  rw [List.mem_iff_getElem?]
  refine exists_congr fun i => ?_
  rw [List.getElem?_take]
  by_cases h : i < n <;> simp [h]

theorem dom_iff (hn : ks.Nodup) {k : String} :
    (Value.lookup (mems ks vs) k.toList).isSome ↔ k ∈ ks.take vs.length := by
  rw [mem_take]
  constructor
  · intro h
    obtain ⟨i, s, v, e, h1, h2⟩ := lookup_mems_some h
    cases toList_inj.1 e
    exact ⟨i, (List.getElem?_eq_some_iff.1 h2).1, h1⟩
  · rintro ⟨i, hi, h⟩
    rw [lookup_mems hn h, List.getElem?_eq_getElem hi]; rfl

theorem equiv_dom (hn : ks.Nodup) (hn' : ks'.Nodup)
    (h : Value.Equiv (.object (mems ks vs)) (.object (mems ks' vs'))) (k : String) :
    k ∈ ks.take vs.length ↔ k ∈ ks'.take vs'.length := by
  cases h with | object hd _ => rw [← dom_iff hn, ← dom_iff hn']; exact hd _

theorem equiv_length (hn : ks.Nodup) (hn' : ks'.Nodup) (hl : vs.length ≤ ks.length) (hl' : vs'.length ≤ ks'.length)
    (h : Value.Equiv (.object (mems ks vs)) (.object (mems ks' vs'))) : vs.length = vs'.length := by
  have h1 := List.Nodup.length_le_of_subset (hn.sublist (List.take_sublist vs.length ks))
    (fun k hk => (equiv_dom hn hn' h k).1 hk)
  have h2 := List.Nodup.length_le_of_subset (hn'.sublist (List.take_sublist vs'.length ks'))
    (fun k hk => (equiv_dom hn hn' h k).2 hk)
  simp only [List.length_take] at h1 h2
  omega

/-- With the values of the second object in the order of the first, the objects are equal if the values are. -/
theorem equiv_aligned (hn : ks.Nodup) (hn' : ks'.Nodup) (hl : vs.length ≤ ks.length) (hl' : vs'.length ≤ ks'.length)
    (e : vs.length = vs'.length) (hw : ws.length = vs.length) (ha : Aligned ks ks' vs' ws) :
    Value.Equiv (.object (mems ks vs)) (.object (mems ks' vs')) ↔ Same vs ws := by
  rw [same_iff]
  constructor
  · intro h
    refine ⟨hw.symm, fun i v w hv hw => ?_⟩
    obtain ⟨k, j, h1, h2, h3⟩ := ha i w hw
    cases h with
    | object _ h => exact h k.toList _ _ (by rw [lookup_mems hn h1, hv]; rfl) (by rw [lookup_mems hn' h2, h3]; rfl)
  · rintro ⟨_, h⟩
    have sub : ∀ k, k ∈ ks.take vs.length → k ∈ ks'.take vs'.length := by
      intro k hk
      obtain ⟨i, hi, hk⟩ := (mem_take ks).1 hk
      obtain ⟨k', j, h1, h2, h3⟩ := ha i _ (List.getElem?_eq_getElem (hw ▸ hi))
      rw [hk] at h1; cases h1
      exact (mem_take ks').2 ⟨j, (List.getElem?_eq_some_iff.1 h3).1, h2⟩
    have dom : ∀ k, k ∈ ks.take vs.length ↔ k ∈ ks'.take vs'.length := by
      refine fun k => ⟨sub k, fun hk => Classical.byContradiction fun hk' => ?_⟩
      have := List.Nodup.length_le_of_subset (l₁ := k :: ks.take vs.length)
        (List.nodup_cons.2 ⟨hk', hn.sublist (List.take_sublist _ _)⟩)
        (l₂ := ks'.take vs'.length) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hk
          · exact sub x hx)
      simp only [List.length_cons, List.length_take] at this
      omega
    constructor
    · intro k
      constructor
      · intro hk
        obtain ⟨_, s, _, rfl, _, _⟩ := lookup_mems_some hk
        exact (dom_iff hn').2 ((dom s).1 ((dom_iff hn).1 hk))
      · intro hk
        obtain ⟨_, s, _, rfl, _, _⟩ := lookup_mems_some hk
        exact (dom_iff hn).2 ((dom s).2 ((dom_iff hn').1 hk))
    · intro k v v' hv hv'
      obtain ⟨i, s, x, rfl, h1, h2⟩ := lookup_mems_some (by rw [hv]; rfl)
      have hi : i < ws.length := hw ▸ (List.getElem?_eq_some_iff.1 h2).1
      obtain ⟨k', j, h3, h4, h5⟩ := ha i _ (List.getElem?_eq_getElem hi)
      rw [h1] at h3; cases h3
      rw [lookup_mems hn h1, h2] at hv; cases hv
      rw [lookup_mems hn' h4, h5] at hv'; cases hv'
      exact h i _ _ h2 (List.getElem?_eq_getElem hi)

/-! ## The alignment -/

theorem positions_spec {ks : Array String} (hn : ks.toList.Nodup) (i : Nat) (found : Std.TreeMap String Nat)
    (h : ∀ (k : String) (j : Nat), found[k]? = some j ↔ j < i ∧ ks[j]? = some k) (k : String) (j : Nat) :
    (positions ks i found)[k]? = some j ↔ ks[j]? = some k := by
  fun_induction positions ks i found with
  | case1 i found hi ih =>
    refine ih fun k j => ?_
    rw [Std.TreeMap.getElem?_insert]
    simp only [Std.compare_eq_iff_eq]
    split
    · next e =>
      subst e
      constructor
      · intro e; cases e; exact ⟨Nat.lt_succ_self _, by simp [hi]⟩
      · rintro ⟨_, h2⟩
        have : ks.toList[i]? = ks.toList[j]? := by simp [h2, hi]
        rw [(List.Nodup.getElem?_inj (by simpa using hi) hn).1 this]
    · next e =>
      rw [h]
      refine and_congr_left fun h2 => ⟨fun h => by omega, fun h => ?_⟩
      have : j ≠ i := by rintro rfl; rw [Array.getElem?_eq_getElem hi] at h2; exact e (Option.some.inj h2)
      omega
  | case2 i found hi =>
    rw [h]
    refine and_iff_right_of_imp fun h => ?_
    have := (Array.getElem?_eq_some_iff.1 h).1
    omega

theorem idxOf?_spec {ks : Array String} (hn : ks.toList.Nodup) (k : String) (j : Nat) :
    ks.idxOf? k = some j ↔ ks[j]? = some k := by
  have hidx : ks.idxOf? k = ks.toList.findIdx? (· == k) := by
    obtain ⟨l⟩ := ks
    simp [List.idxOf?]
  rw [hidx, List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨h1, h2, _⟩
    simp at h1 h2
    simp [h1, h2]
  · intro h
    obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.1 h
    refine ⟨by simpa using h1, by simpa using h2, fun m hm hm' => ?_⟩
    have : ks.toList[m]? = ks.toList[j]? := by
      have : ks[m]'(by omega) = k := by simpa using hm'
      simp [h, show m < ks.size by omega, this]
    have := (List.Nodup.getElem?_inj (by simp; omega) hn).1 this
    omega

theorem collect_spec {find : String → Option Nat} {ks ks' : Array String} {vs' : Array Json}
    (hf : ∀ (k : String) (j : Nat), find k = some j ↔ ks'[j]? = some k) {i n : Nat} {acc : Array Json} (hn : n ≤ ks.size) (hi : i ≤ n)
    (ha : acc.size = i) (hacc : Aligned ks.toList ks'.toList vs'.toList acc.toList) :
    match collect find vs' ks i n acc with
    | some r => r.size = n ∧ Aligned ks.toList ks'.toList vs'.toList r.toList
    | none => ∃ (m : Nat) (k : String), m < n ∧ ks[m]? = some k ∧ ∀ j : Nat, ks'[j]? = some k → vs'[j]? = none := by
  fun_induction collect find vs' ks i n acc with
  | case1 i acc h v hv ih =>
    obtain ⟨j, hj, hv'⟩ := Option.bind_eq_some_iff.1 hv
    refine ih h.2 (by simp [ha]) ?_
    intro m w hw
    rw [Array.toList_push, List.getElem?_append] at hw
    split at hw
    · exact hacc m w hw
    · next hm =>
      rw [Array.length_toList] at hm hw
      have : m = i := by
        have := (List.getElem?_eq_some_iff.1 hw).1
        simp at this; omega
      subst this
      rw [ha, Nat.sub_self] at hw
      cases hw
      exact ⟨ks[m], j, by simp [h.1], by simpa using (hf _ _).1 hj, by simpa using hv'⟩
  | case2 i acc h hv =>
    refine ⟨i, ks[i], h.2, by simp [h.1], fun j hj => ?_⟩
    rw [Option.bind_eq_none_iff] at hv
    exact hv j ((hf _ _).2 hj)
  | case3 i acc h => exact ⟨by omega, hacc⟩

theorem named_size (ks : Array String) (vs : Array Json) : (named ks vs).size ≤ ks.size := by
  unfold named; split
  · rw [Array.size_extract]; omega
  · omega

theorem zip_take {α β : Type} : ∀ (ks : List α) (vs : List β), ks.zip (vs.take ks.length) = ks.zip vs
  | [], _ | _ :: _, [] => by simp
  | k :: ks, v :: vs => by simp [zip_take ks vs]

theorem value_named (ns : Names) (vs : Array Json) :
    (Json.obj ns vs).value = .object (mems ns.keys.toList (named ns.keys vs).toList) := by
  rw [Json.value_obj, mems]
  unfold named
  split
  · rw [← zip_take _ (vs.toList.map Json.value)]
    simp [List.map_take]
  · rfl

/-- **`align`**: two objects are equal if it succeeds and returns equal values. -/
theorem align_spec (ns ns' : Names) (vs vs' : Array Json) :
    match align ns.keys vs ns'.keys vs' with
    | some (as, bs) => as.size = bs.size ∧
        (Value.Equiv (Json.obj ns vs).value (Json.obj ns' vs').value ↔ Same as.toList bs.toList)
    | none => ¬ Value.Equiv (Json.obj ns vs).value (Json.obj ns' vs').value := by
  rw [value_named, value_named]
  have hl := named_size ns.keys vs
  have hl' := named_size ns'.keys vs'
  have hn := ns.distinct
  have hn' := ns'.distinct
  unfold align
  simp only
  generalize named ns.keys vs = vs at hl ⊢
  generalize named ns'.keys vs' = vs' at hl' ⊢
  generalize ns.keys = ks at hl hn ⊢
  generalize ns'.keys = ks' at hl' hn' ⊢
  split
  · next as bs h =>
    split at h
    · cases h
    next e =>
    have e : vs.size = vs'.size := Classical.not_not.1 e
    split at h
    · next hk =>
      cases h
      have hk := eq_of_beq hk
      subst hk
      refine ⟨e, equiv_aligned hn hn' (by simpa using hl) (by simpa using hl') (by simpa using e) (by simpa using e.symm) ?_⟩
      unfold Aligned
      intro i w hw
      have hi := (List.getElem?_eq_some_iff.1 hw).1
      rw [Array.length_toList] at hi
      exact ⟨ks[i], i, by simp [show i < ks.size by omega], by simp [show i < ks.size by omega], hw⟩
    · obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 h
      cases e'
      have key : bs.size = vs.size ∧ Aligned ks.toList ks'.toList vs'.toList bs.toList := by
        split at hr
        · have := collect_spec (ks := ks) (vs' := vs') (find := fun k => ks'.idxOf? k) (idxOf?_spec hn') hl (Nat.zero_le _)
            (acc := #[]) rfl (fun i w h => by simp at h)
          rwa [hr] at this
        · have := collect_spec (ks := ks) (vs' := vs') (find := fun k => (positions ks' 0 {})[k]?)
            (positions_spec hn' 0 {} (by simp)) hl (Nat.zero_le _) (acc := #[]) rfl (fun i w h => by simp at h)
          rwa [hr] at this
      exact ⟨key.1.symm, equiv_aligned hn hn' (by simpa using hl) (by simpa using hl') (by simpa using e)
        (by simpa using key.1) key.2⟩
  · next h =>
    intro hq
    have e := equiv_length hn hn' (by simpa using hl) (by simpa using hl') hq
    rw [Array.length_toList, Array.length_toList] at e
    rw [ite_eq_right (by simp [e])] at h
    split at h
    · cases h
    rw [Option.map_eq_none_iff] at h
    have key : ∃ (m : Nat) (k : String), m < vs.size ∧ ks[m]? = some k ∧ ∀ j : Nat, ks'[j]? = some k → vs'[j]? = none := by
      split at h
      · have := collect_spec (ks := ks) (vs' := vs') (find := fun k => ks'.idxOf? k) (idxOf?_spec hn') hl (Nat.zero_le _)
          (acc := #[]) rfl (fun i w h => by simp at h)
        rwa [h] at this
      · have := collect_spec (ks := ks) (vs' := vs') (find := fun k => (positions ks' 0 {})[k]?)
          (positions_spec hn' 0 {} (by simp)) hl (Nat.zero_le _) (acc := #[]) rfl (fun i w h => by simp at h)
        rwa [h] at this
    obtain ⟨m, k, h1, h2, h3⟩ := key
    obtain ⟨j, hj, hk⟩ := (mem_take _).1 ((equiv_dom hn hn' hq k).1 ((mem_take _).2 ⟨m, by simpa using h1, by simpa using h2⟩))
    have := h3 j (by simpa using hk)
    rw [Array.length_toList] at hj
    simp at this; omega

/-! ## The loop -/

theorem scalarEqual_iff {a b : Json} (h1 : ∀ es es', a = .arr es → b = .arr es' → False)
    (h2 : ∀ ks vs ks' vs', a = .obj ks vs → b = .obj ks' vs' → False) :
    scalarEqual a b = true ↔ Value.Equiv a.value b.value := by
  have key : ∀ {v w : Value}, Value.Equiv v w → (∀ d, v = .number d → w = .number d) ∧ (∀ s, v = .string s → w = .string s) ∧
      (∀ b, v = .bool b → w = .bool b) := by
    intro v w h
    cases h <;> simp
  cases a <;> cases b <;>
    first
    | exact (h1 _ _ rfl rfl).elim
    | exact (h2 _ _ _ _ rfl rfl).elim
    | skip
  all_goals try simp only [Json.value_arr, Json.value_obj]
  all_goals try simp only [Json.value]
  all_goals try (simp only [scalarEqual, Bool.false_eq_true, false_iff]; intro h; cases h; done)
  · exact ⟨fun _ => .null, fun _ => rfl⟩
  · simp only [scalarEqual, beq_iff_eq]
    exact ⟨fun h => h ▸ .bool _, fun h => by have := (key h).2.2 _ rfl; simp at this; exact this.symm⟩
  · simp only [scalarEqual, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .number _, fun h => by
      have := (key h).1 _ rfl
      rw [Value.number.injEq, JsonNumber.decimal_inj] at this; exact this.symm⟩
  · simp only [scalarEqual, beq_iff_eq]
    exact ⟨fun h => h ▸ .string _, fun h => by
      have := (key h).2.1 _ rfl
      rw [Value.string.injEq, toList_inj] at this; exact this.symm⟩

@[expose] def Pairs.Equal : Pairs → Prop
  | .nil => True
  | .cons as bs i rest => Same (as.toList.drop i) (bs.toList.drop i) ∧ rest.Equal

@[expose] def Pairs.Sized : Pairs → Prop
  | .nil => True
  | .cons as bs _ rest => as.size = bs.size ∧ rest.Sized

theorem equalPairs_iff : ∀ (n : Nat) {as bs : Array Json} {i : Nat} {rest : Pairs},
    sizeOf (as.toList.drop i) + rest.remaining ≤ n → as.size = bs.size → rest.Sized →
    (equalPairs as bs i rest = true ↔ Same (as.toList.drop i) (bs.toList.drop i) ∧ rest.Equal) := by
  intro n
  induction n with
  | zero =>
    intro as bs i rest h
    have : 0 < sizeOf (as.toList.drop i) := by cases as.toList.drop i <;> simp <;> omega
    omega
  | succ n ih =>
    intro as bs i rest hn hs hr
    rw [equalPairs.eq_def]
    split
    · next h =>
      have e := sizeOf_drop' h.1
      have hd : ∀ {as : Array Json} (h : i < as.size), as.toList.drop i = as[i] :: as.toList.drop (i + 1) := by
        intro as h
        rw [List.drop_eq_getElem_cons (by simpa using h)]; simp
      rw [hd h.1, hd h.2, Same]
      split
      · next es es' h1 h2 =>
        rw [h1] at e ⊢
        rw [h2, equiv_arr]
        split
        · next hl =>
          rw [ih (rest := .cons as bs (i + 1) rest) (by
            obtain ⟨es⟩ := es
            simp [Pairs.remaining] at e ⊢; omega) hl ⟨hs, hr⟩]
          simp [Pairs.Equal, and_assoc]
        · next hl =>
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨⟨h, _⟩, _⟩
          exact hl (by simpa using (same_iff.1 h).1)
      · next ks vs ks' vs' h1 h2 =>
        rw [h1] at e ⊢
        rw [h2]
        have ha := align_spec ks ks' vs vs'
        split
        · next es es' h3 =>
          rw [h3] at ha
          have e1 := align_fst h3
          have e2 := sizeOf_named ks.keys vs
          rw [← e1] at e2
          rw [ih (rest := .cons as bs (i + 1) rest) (by
            obtain ⟨es⟩ := es
            simp [Pairs.remaining] at e e2 ⊢; omega) ha.1 ⟨hs, hr⟩, ha.2]
          simp [Pairs.Equal, and_assoc]
        · next h3 =>
          rw [h3] at ha
          simp only [Bool.false_eq_true, false_iff]
          exact fun h => ha h.1.1
      · next h1 h2 =>
        have hq := scalarEqual_iff h1 h2
        split
        · next hb => rw [ih (by omega) hs hr]; simp [hq.1 hb]
        · next hb =>
          simp only [Bool.false_eq_true, false_iff]
          exact fun h => hb (hq.2 h.1.1)
    · next h =>
      rw [List.drop_eq_nil_of_le (as := as.toList) (by simp; omega), List.drop_eq_nil_of_le (as := bs.toList) (by simp; omega)]
      simp only [Same, true_and]
      cases rest with
      | nil => simp [Pairs.Equal]
      | cons as' bs' i' rest => exact ih (by simp only [Pairs.remaining] at hn; omega) hr.1 hr.2

end Internal

open Internal

namespace Json

/-- **`a == b` says that `a` and `b` mean the same JSON value.** -/
theorem beq_iff {a b : Json} : (a == b) = true ↔ Value.Equiv a.value b.value := by
  show equalPairs #[a] #[b] 0 .nil = true ↔ _
  rw [equalPairs_iff _ (as := #[a]) (bs := #[b]) (i := 0) (rest := .nil) (Nat.le_refl _) rfl trivial]
  simp [Same, Pairs.Equal]

instance : EquivBEq Json where
  rfl := beq_iff.2 (.refl _)
  symm h := beq_iff.2 (beq_iff.1 h).symm
  trans h h' := beq_iff.2 ((beq_iff.1 h).trans (beq_iff.1 h'))

end Json

end JsonLib
