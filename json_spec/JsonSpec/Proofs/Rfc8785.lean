/-
# The canonical text: `canonical?` computes `Canonical`

`Rfc8785.canonical?_iff`: the function `Rfc8785.canonical?` (`JsonSpec.Checker.Rfc8785`) computes the canonical text of a
value, `Rfc8785.Canonical`. So a value has at most one canonical text (`Rfc8785.Canonical.unique`), and it has one exactly
when it is in the domain of RFC 8785, `Rfc8785.InputData` (`Rfc8785.exists_canonical_iff`).

`Rfc8785.precedes_iff_lt`: the order of §3.2.3, `Rfc8785.Precedes`, is the order `<` of Lean on lists of code units.
-/
module

public import JsonSpec.Proofs.Rfc8785Numbers
public import JsonSpec.Proofs.Value
public import JsonSpec.Proofs.Utf16

@[expose] public section

namespace JsonSpec.Rfc8785

/-! ## The order of the names -/

theorem precedes_nil_left {b : List UInt16} : Precedes [] b ↔ b ≠ [] := by
  unfold Precedes
  constructor
  · rintro (⟨k, hk, -⟩ | ⟨h, -⟩)
    · exact absurd hk (Nat.not_lt_zero _)
    · intro hb; subst hb; exact absurd h (Nat.lt_irrefl _)
  · intro hb
    refine .inr ⟨?_, rfl⟩
    cases b with
    | nil => exact absurd rfl hb
    | cons => exact Nat.succ_pos _

theorem not_precedes_nil {a : List UInt16} : ¬ Precedes a [] := by
  unfold Precedes
  rintro (⟨k, -, hk, -⟩ | ⟨h, -⟩)
  · exact absurd hk (Nat.not_lt_zero _)
  · exact absurd h (Nat.not_lt_zero _)

theorem precedes_cons_cons {x y : UInt16} {a b : List UInt16} :
    Precedes (x :: a) (y :: b) ↔ x < y ∨ x = y ∧ Precedes a b := by
  unfold Precedes
  constructor
  · rintro (⟨k, ha, hb, ht, hlt⟩ | ⟨hl, he⟩)
    · cases k with
      | zero => exact .inl hlt
      | succ k =>
        simp only [List.take_succ_cons, List.cons.injEq] at ht
        exact .inr ⟨ht.1, .inl ⟨k, by simpa using ha, by simpa using hb, ht.2, hlt⟩⟩
    · simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at hl he
      exact .inr ⟨he.1, .inr ⟨by omega, he.2⟩⟩
  · rintro (hlt | ⟨rfl, ⟨k, ha, hb, ht, hlt⟩ | ⟨hl, he⟩⟩)
    · exact .inl ⟨0, by simp, by simp, rfl, hlt⟩
    · refine .inl ⟨k + 1, by simpa using ha, by simpa using hb, ?_, hlt⟩
      simp only [List.take_succ_cons, ht]
    · refine .inr ⟨by simpa using hl, ?_⟩
      simp only [List.length_cons, List.take_succ_cons]
      rw [← he]

/-- **The order of §3.2.3 is the order of Lean on lists.** -/
theorem precedes_iff_lt {a b : List UInt16} : Precedes a b ↔ a < b := by
  induction a generalizing b with
  | nil => rw [precedes_nil_left, List.nil_lt_iff]
  | cons x a ih =>
    cases b with
    | nil => exact ⟨fun h => absurd h not_precedes_nil, fun h => absurd h (List.not_lt_nil _)⟩
    | cons y b => rw [precedes_cons_cons, List.cons_lt_cons_iff, ih]

/-! ## Arrays and objects -/

/-- The text that `canonical?` gives to a value, or nothing. -/
def text (v : Value) : List Char := (canonical? v).getD []

theorem elements?_eq_some {vs : List Value} {ts : List (List Char)} :
    elements? vs = some ts ↔ (∀ v ∈ vs, (canonical? v).isSome) ∧ ts = vs.map text := by
  induction vs generalizing ts with
  | nil =>
    simp only [elements?, Option.some.injEq, List.not_mem_nil, false_implies, implies_true, true_and, List.map_nil]
    exact eq_comm
  | cons v vs ih =>
    unfold elements?
    constructor
    · intro h
      split at h
      · rename_i t ts' hv hvs
        cases h
        obtain ⟨h1, h2⟩ := ih.1 hvs
        refine ⟨fun w hw => ?_, ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · rw [hv]; rfl
          · exact h1 w hw
        · simp only [List.map_cons, text, hv, Option.getD_some, h2]
      · cases h
    · rintro ⟨h1, rfl⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h1 v List.mem_cons_self)
      rw [ht, ih.2 ⟨fun w hw => h1 w (List.mem_cons_of_mem _ hw), rfl⟩]
      simp only [List.map_cons, text, ht, Option.getD_some]

/-- The name of a member with the text of its value. -/
def memberText (m : List Char × Value) : List Char × List Char := (m.1, text m.2)

theorem members?_eq_some {ms : List (List Char × Value)} {ps : List (List Char × List Char)} :
    members? ms = some ps ↔ (∀ m ∈ ms, (canonical? m.2).isSome) ∧ ps = ms.map memberText := by
  induction ms generalizing ps with
  | nil =>
    simp only [members?, Option.some.injEq, List.not_mem_nil, false_implies, implies_true, true_and, List.map_nil]
    exact eq_comm
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    unfold members?
    constructor
    · intro h
      split at h
      · rename_i t ps' hv hms
        cases h
        obtain ⟨h1, h2⟩ := ih.1 hms
        refine ⟨fun w hw => ?_, ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · rw [hv]; rfl
          · exact h1 w hw
        · simp only [List.map_cons, memberText, text, hv, Option.getD_some, h2]
      · cases h
    · rintro ⟨h1, rfl⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h1 (k, v) List.mem_cons_self)
      rw [ht, ih.2 ⟨fun w hw => h1 w (List.mem_cons_of_mem _ hw), rfl⟩]
      simp only [List.map_cons, memberText, text, ht, Option.getD_some]

/-! ## The sort of the checker -/

section SortBy

variable {α : Type} (key : α → List UInt16)

theorem perm_insertBy (a : α) : ∀ l : List α, (insertBy key a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold insertBy
    split
    · exact List.Perm.refl _
    · exact ((perm_insertBy a l).cons b).trans (List.Perm.swap a b l)

theorem perm_sortBy : ∀ l : List α, (sortBy key l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (perm_insertBy key a _).trans ((perm_sortBy l).cons a)

theorem pairwise_insertBy (a : α) : ∀ l : List α, l.Pairwise (fun a b => key a ≤ key b) →
    (insertBy key a l).Pairwise fun a b => key a ≤ key b
  | [], _ => List.pairwise_singleton _ _
  | b :: l, h => by
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 h
    unfold insertBy
    split
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, h⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hab
      · exact List.le_trans hab (hb c hc)
    · rename_i hab
      have hba : key b ≤ key a := (List.le_total _ _).resolve_left hab
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, pairwise_insertBy a l hl⟩
      rcases List.mem_cons.1 ((perm_insertBy key a l).subset hc) with rfl | hc
      · exact hba
      · exact hb c hc

theorem pairwise_sortBy : ∀ l : List α, (sortBy key l).Pairwise fun a b => key a ≤ key b
  | [] => List.Pairwise.nil
  | a :: l => pairwise_insertBy key a _ (pairwise_sortBy l)

theorem map_insertBy {β : Type} (key' : β → List UInt16) (f : α → β) (h : ∀ a, key' (f a) = key a) (a : α) :
    ∀ l : List α, (insertBy key a l).map f = insertBy key' (f a) (l.map f)
  | [] => rfl
  | b :: l => by
    simp only [insertBy, List.map_cons, h]
    split
    · rfl
    · rw [List.map_cons, map_insertBy key' f h a l]

theorem map_sortBy {β : Type} (key' : β → List UInt16) (f : α → β) (h : ∀ a, key' (f a) = key a) :
    ∀ l : List α, (sortBy key l).map f = sortBy key' (l.map f)
  | [] => rfl
  | a :: l => by
    simp only [sortBy, List.map_cons]
    rw [map_insertBy key key' f h, map_sortBy key' f h l]

end SortBy

theorem sortBy_memberText (ms : List (List Char × Value)) :
    sortBy (fun p => utf16String p.1) (ms.map memberText) =
      (sortBy (fun m => utf16String m.1) ms).map memberText :=
  (map_sortBy _ _ _ (fun _ => rfl) ms).symm

theorem zipWith_text (sorted : List (List Char × Value)) :
    List.zipWith (fun m t => quote m.1 ++ ':' :: t) sorted (sorted.map fun m => text m.2) =
      (sorted.map memberText).map fun p => quote p.1 ++ ':' :: p.2 := by
  induction sorted with
  | nil => rfl
  | cons m ms ih => simp only [List.map_cons, List.zipWith_cons_cons, ih, memberText]

theorem getElem?_map_text {l : List (List Char × Value)} {i : Nat} {m : List Char × Value} {t : List Char}
    (hm : l[i]? = some m) (ht : (l.map fun m => text m.2)[i]? = some t) : t = text m.2 := by
  rw [List.getElem?_map, hm] at ht
  cases ht
  rfl

theorem canonical_of_isSome {v : Value} (ih : ∀ {t}, canonical? v = some t ↔ Canonical v t)
    (h : (canonical? v).isSome) : Canonical v (text v) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [text, ht]
  exact ih.1 ht

/-- Two members of a list whose names are in strict order, with the same name, are the same. -/
theorem eq_of_names_eq {l : List (List Char × Value)}
    (hs : l.Pairwise fun a b => utf16String a.1 < utf16String b.1) :
    ∀ {a b}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
  induction l with
  | nil => intro a b ha; cases ha
  | cons c l ih =>
    intro a b ha hb he
    obtain ⟨hc, hl⟩ := List.pairwise_cons.1 hs
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; have := hc b h2; rw [he] at this; exact absurd this (List.lt_irrefl _)
    · subst h2; have := hc a h1; rw [he] at this; exact absurd this (List.lt_irrefl _)
    · exact ih hl h1 h2 he

/-! ## The canonical text -/

/-- **`canonical?` computes the canonical text.** -/
theorem canonical?_iff {v : Value} {cs : List Char} : canonical? v = some cs ↔ Canonical v cs := by
  induction v using Value.inductionOn generalizing cs with
  | null =>
    constructor
    · rintro ⟨⟩; exact .null
    · rintro ⟨⟩; rfl
  | bool b =>
    cases b
    · constructor
      · rintro ⟨⟩; exact .false_
      · rintro ⟨⟩; rfl
    · constructor
      · rintro ⟨⟩; exact .true_
      · rintro ⟨⟩; rfl
  | number d =>
    constructor
    · intro h; exact .number (numberText?_iff.1 h)
    · rintro ⟨⟩; rename_i h; exact numberText?_iff.2 h
  | string s =>
    constructor
    · rintro ⟨⟩; exact .string s
    · rintro ⟨⟩; rfl
  | array vs ih =>
    constructor
    · intro h
      obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, rfl⟩ := elements?_eq_some.1 hts
      refine .array (List.length_map _).symm fun i v t hv ht => ?_
      rw [List.getElem?_map, hv] at ht
      cases ht
      exact canonical_of_isSome (ih v (List.mem_of_getElem? hv)) (h1 v (List.mem_of_getElem? hv))
    · intro hc
      cases hc with
      | @array _ ts hl h =>
      have hsome : ∀ i (hi : i < vs.length), canonical? vs[i] = some (ts[i]'(hl ▸ hi)) := fun i hi =>
        (ih _ (List.getElem_mem hi)).2 (h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _))
      have h1 : ∀ v ∈ vs, (canonical? v).isSome := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        rw [hsome i hi]; rfl
      have hts : ts = vs.map text := by
        refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
        simp only [List.getElem_map, text, hsome i (by simpa using hi'), Option.getD_some]
      simp only [canonical?, elements?_eq_some.2 ⟨h1, hts⟩, Option.map_some]
  | object ms ih =>
    constructor
    · intro h
      obtain ⟨ps, hps, hobj⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨h1, rfl⟩ := members?_eq_some.1 hps
      unfold objectText? at hobj
      rw [sortBy_memberText] at hobj
      simp only at hobj
      split at hobj
      · rename_i hs
        cases hobj
        have hp : ms.Perm (sortBy (fun m => utf16String m.1) ms) := (perm_sortBy _ _).symm
        rw [List.pairwise_map] at hs
        have hs' : (sortBy (fun m => utf16String m.1) ms).Pairwise fun a b => Precedes (utf16String a.1) (utf16String b.1) :=
          hs.imp fun h => precedes_iff_lt.2 h
        have hc := Canonical.object (ts := (sortBy (fun m => utf16String m.1) ms).map fun m => text m.2) hp hs'
          (List.length_map _).symm fun i m t hm ht => by
            rw [getElem?_map_text hm ht]
            have hm' := (perm_sortBy _ _).subset (List.mem_of_getElem? hm)
            exact canonical_of_isSome (ih m hm') (h1 m hm')
        rw [zipWith_text] at hc
        exact hc
      · cases hobj
    · intro hc
      cases hc with
      | @object _ sorted ts hp hs hl h =>
      have hsome : ∀ i (hi : i < sorted.length), canonical? sorted[i].2 = some (ts[i]'(hl ▸ hi)) := fun i hi =>
        (ih _ (hp.symm.subset (List.getElem_mem hi))).2
          (h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _))
      have h1 : ∀ m ∈ ms, (canonical? m.2).isSome := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hp.subset hm)
        rw [hsome i hi]; rfl
      have hts : ts = sorted.map fun m => text m.2 := by
        refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
        simp only [List.getElem_map, text, hsome i (by simpa using hi'), Option.getD_some]
      have hlt : sorted.Pairwise fun a b => utf16String a.1 < utf16String b.1 :=
        hs.imp fun h => precedes_iff_lt.1 h
      have hsort : sortBy (fun m => utf16String m.1) ms = sorted := by
        refine List.Perm.eq_of_pairwise (le := fun a b => utf16String a.1 ≤ utf16String b.1)
          (fun a b ha hb hab hba => ?_) (pairwise_sortBy _ ms) (hlt.imp fun h => List.le_of_lt h)
          ((perm_sortBy _ _).trans hp)
        have : utf16String a.1 = utf16String b.1 := List.le_antisymm hab hba
        exact eq_of_names_eq hlt (hp.subset ((perm_sortBy _ _).subset ha)) hb (utf16String_inj.1 this)
      subst hts
      have hpw : ((sortBy (fun m => utf16String m.1) ms).map memberText).Pairwise
          fun a b => utf16String a.1 < utf16String b.1 := by
        rw [List.pairwise_map, hsort]; exact hlt
      simp only [canonical?, members?_eq_some.2 ⟨h1, rfl⟩, Option.bind_some, objectText?, sortBy_memberText]
      rw [ite_eq_left hpw, hsort, zipWith_text]

/-- **A value has at most one canonical text.** -/
theorem Canonical.unique {v : Value} {a b : List Char} (ha : Canonical v a) (hb : Canonical v b) : a = b := by
  have := (canonical?_iff.2 ha).symm.trans (canonical?_iff.2 hb)
  cases this; rfl

/-! ## The domain -/

theorem objectText?_isSome {ps : List (List Char × List Char)} :
    (objectText? ps).isSome ↔ (names ps).Nodup := by
  unfold objectText?
  simp only
  have hperm := perm_sortBy (fun p : List Char × List Char => utf16String p.1) ps
  have hsorted := pairwise_sortBy (fun p : List Char × List Char => utf16String p.1) ps
  rw [names, ← (hperm.map _).nodup_iff, List.Nodup, List.pairwise_map]
  generalize sortBy (fun p : List Char × List Char => utf16String p.1) ps = l at hsorted ⊢
  constructor
  · intro h
    split at h
    · rename_i hs
      exact hs.imp fun h he => by rw [he] at h; exact List.lt_irrefl _ h
    · cases h
  · intro h
    have hs : l.Pairwise fun a b => utf16String a.1 < utf16String b.1 := by
      refine List.Pairwise.imp₂ (fun a b hab hne => ?_) hsorted h
      rcases List.le_iff_lt_or_eq.1 hab with hlt | he
      · exact hlt
      · exact absurd (utf16String_inj.1 he) hne
    rw [ite_eq_left hs]; rfl

theorem names_map_memberText (ms : List (List Char × Value)) : names (ms.map memberText) = names ms := by
  simp only [names, List.map_map]; rfl

/-- `canonical?` gives a text exactly to the values of `InputData`. -/
theorem canonical?_isSome {v : Value} : (canonical? v).isSome ↔ InputData v := by
  induction v using Value.inductionOn with
  | null => exact ⟨fun _ => .null, fun _ => rfl⟩
  | bool b => cases b <;> exact ⟨fun _ => .bool _, fun _ => rfl⟩
  | number d =>
    constructor
    · intro h
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 h
      exact .number (exists_numberText_iff.1 ⟨cs, numberText?_iff.1 hcs⟩)
    · rintro ⟨⟩
      rename_i h
      obtain ⟨cs, hcs⟩ := exists_numberText_iff.2 h
      show (numberText? d).isSome
      rw [numberText?_iff.2 hcs]; rfl
  | string s => exact ⟨fun _ => .string s, fun _ => rfl⟩
  | array vs ih =>
    constructor
    · intro h
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨ts, hts, -⟩ := Option.map_eq_some_iff.1 hcs
      exact .array fun v hv => (ih v hv).1 ((elements?_eq_some.1 hts).1 v hv)
    · rintro ⟨⟩
      rename_i h
      show ((elements? vs).map _).isSome
      rw [elements?_eq_some.2 ⟨fun v hv => (ih v hv).2 (h v hv), rfl⟩]; rfl
  | object ms ih =>
    constructor
    · intro h
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨ps, hps, hobj⟩ := Option.bind_eq_some_iff.1 hcs
      obtain ⟨h1, rfl⟩ := members?_eq_some.1 hps
      have hnd := objectText?_isSome.1 (by rw [hobj]; rfl)
      rw [names_map_memberText] at hnd
      exact .object hnd fun m hm => (ih m hm).1 (h1 m hm)
    · rintro ⟨⟩
      rename_i hnd h
      show ((members? ms).bind objectText?).isSome
      rw [members?_eq_some.2 ⟨fun m hm => (ih m hm).2 (h m hm), rfl⟩, Option.bind_some]
      exact objectText?_isSome.2 (by rw [names_map_memberText]; exact hnd)

/-- **A value has a canonical text exactly when it is in the domain of RFC 8785.** -/
theorem exists_canonical_iff {v : Value} : (∃ cs, Canonical v cs) ↔ InputData v := by
  rw [← canonical?_isSome, Option.isSome_iff_exists]
  exact ⟨fun ⟨cs, h⟩ => ⟨cs, canonical?_iff.2 h⟩, fun ⟨cs, h⟩ => ⟨cs, canonical?_iff.1 h⟩⟩

end JsonSpec.Rfc8785
