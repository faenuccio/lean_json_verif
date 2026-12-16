/-
# The order of the members of a tree

`Ordered`: in a tree that is made of a text the members stand in the order in which their names occur first in the text,
whichever of the members with a name is kept. `toJson` is shown to do this in `Build.lean`.
-/
module

public import JsonLibNewVerif.Tree

public section

namespace JsonLib

open JsonSpec

/-- The member `name` that the policy keeps, where it does not refuse repeated names. -/
@[expose] def kept (p : Policy) (ms : List (List UInt16 × Content)) (name : String) : Option Content :=
  ((if p.repeatedNames = .keepLast then ms.reverse else ms).find? fun m =>
    decide (p.loneSurrogates.apply m.1 = some name.toList)).map (·.2)

/-- In `j`, a tree for `c`, the names of each object are those in `c` without the repetitions, in the order in which they occur
first, and the value for each is a tree for the member that the policy keeps. (`List.eraseDups` keeps the first of equal
elements. Nothing is said here about numbers and strings.) -/
inductive Ordered (p : Policy) : Content → Json → Prop
  | scalar {c : Content} {j : Json} (h1 : ∀ cs, c ≠ .array cs) (h2 : ∀ ms, c ≠ .object ms) : Ordered p c j
  | array {cs : List Content} {vs : Array Json} (hl : cs.length = vs.size)
      (h : ∀ i (h : i < cs.length) (h' : i < vs.size), Ordered p cs[i] vs[i]) : Ordered p (.array cs) (.arr vs)
  | object {ms : List (List UInt16 × Content)} {ks : List String} {ns : Names} {vs : Array Json}
      (hk : ms.map (fun m => p.loneSurrogates.apply m.1) = ks.map fun k => some k.toList) (hn : ns.keys.toList = ks.eraseDups)
      (h : ∀ k c j, kept p ms k = some c → (Json.obj ns vs).get? k = some j → Ordered p c j) :
      Ordered p (.object ms) (.obj ns vs)

namespace Internal

/-! ## The names of `selectMembers` -/

theorem mem_names_selectFirst {α β : Type} [DecidableEq α] {ms : List (α × β)} {k : α} :
    k ∈ names (selectFirst ms) ↔ k ∈ names ms := by
  induction ms with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    simp only [names, selectFirst, List.map_cons, List.mem_cons] at ih ⊢
    by_cases e : k = m.1
    · simp [e]
    · simp only [e, false_or]
      rw [← ih]
      simp only [List.mem_map, List.mem_filter]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha.1, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ⟨ha, by subst h; simpa using e⟩, h⟩⟩

theorem names_filter {α β : Type} [DecidableEq α] (ms : List (α × β)) (k : α) :
    names (ms.filter (·.1 ≠ k)) = (names ms).filter (· ≠ k) := by
  unfold names; rw [List.filter_map]; rfl

theorem names_selectFirst_concat {α β : Type} [DecidableEq α] (ms : List (α × β)) (m : α × β) :
    names (selectFirst (ms ++ [m])) = names (selectFirst ms) ++ if m.1 ∈ names ms then [] else [m.1] := by
  induction ms with
  | nil => simp [selectFirst, names]
  | cons p ms ih =>
    have e : ∀ l : List (α × β), names (selectFirst (p :: l)) = p.1 :: (names (selectFirst l)).filter (· ≠ p.1) := by
      intro l; rw [selectFirst, ← names_filter]; rfl
    rw [List.cons_append, e, e, ih, List.filter_append]
    simp only [names, List.map_cons, List.mem_cons, List.cons_append]
    by_cases h1 : m.1 ∈ List.map (·.1) ms
    · simp [h1]
    · simp only [h1, or_false, ite_false]
      by_cases h2 : m.1 = p.1 <;> simp [h2]

theorem selectMembers_names (last : Bool) (ks : Array String) (vs : Array Json) :
    (selectMembers last ks vs).1.toList = names (selectFirst (ks.toList.zip vs.toList)) := by
  rw [selectMembers_eq]
  suffices h : ∀ (l l' : List (String × Json)) s, Selected last l' s → s.1.toList = names (selectFirst l') →
      (l.foldl (selectStep last) s).1.toList = names (selectFirst (l' ++ l)) by
    exact h _ [] _ ⟨rfl, by simp, by simp, fun k _ => by cases last <;> rfl⟩ rfl
  intro l
  induction l with
  | nil => intro l' s _ h; simpa using h
  | cons m l ih =>
    intro l' s hs h
    have := ih (l' ++ [m]) (selectStep last s m) (hs.step m) ?_
    · simpa using this
    rw [names_selectFirst_concat, ← h]
    have hm : m.1 ∈ names l' ↔ m.1 ∈ s.1.toList := by rw [h, mem_names_selectFirst]
    obtain ⟨ks, vs, at_⟩ := s
    unfold selectStep
    cases hk : at_[m.1]? with
    | none =>
      rw [ite_eq_right]
      · simp [hk]
      · rw [hm]
        intro h
        obtain ⟨i, hi⟩ := List.getElem?_of_mem h
        have := (hs.place m.1 i).2 (by simpa using hi)
        rw [hk] at this; cases this
    | some i =>
      rw [ite_eq_left (hm.2 (List.mem_of_getElem? (i := i) (by simpa using (hs.place m.1 i).1 hk)))]
      simp [hk]

theorem names_selectFirst {α β : Type} [DecidableEq α] (ms : List (α × β)) :
    names (selectFirst ms) = (names ms).eraseDups := by
  have filter : ∀ (n : Nat) (l : List α) (a : α), l.length ≤ n → l.eraseDups.filter (· ≠ a) = (l.filter (· ≠ a)).eraseDups := by
    intro n
    induction n with
    | zero => intro l a h; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
    | succ n ih =>
      intro l a h
      cases l with
      | nil => rfl
      | cons b l =>
        have h : l.length ≤ n := by simpa using h
        have e : ∀ c : α, (fun b => !b == c) = fun b => decide (b ≠ c) := fun c => by funext b; by_cases h : b = c <;> simp [h]
        have hb : (l.filter fun x => decide (x ≠ b)).length ≤ n := Nat.le_trans (List.length_filter_le _ _) h
        rw [List.eraseDups_cons, e]
        by_cases hab : b = a
        · subst hab
          rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp), ih _ _ hb, List.filter_filter]
          simp
        · rw [List.filter_cons_of_pos (by simpa using hab), List.filter_cons_of_pos (by simpa using hab), List.eraseDups_cons, e,
            ih _ _ hb, List.filter_filter, List.filter_filter]
          simp only [Bool.and_comm]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have e : (fun b => !b == m.1) = fun b => decide (b ≠ m.1) := by funext b; by_cases h : b = m.1 <;> simp [h]
    rw [selectFirst, show names (m :: (selectFirst ms).filter (·.1 ≠ m.1)) = m.1 :: names ((selectFirst ms).filter (·.1 ≠ m.1)) from rfl,
      names_filter, ih, filter _ _ _ (Nat.le_refl _), show names (m :: ms) = m.1 :: names ms from rfl, List.eraseDups_cons, e]

/-! ## The values of `selectMembers`, as trees -/

/-- The order in which a search finds the member that is kept first. -/
@[expose] def direction (last : Bool) (l : List (String × Json)) : List (String × Json) := if last then l.reverse else l

theorem direction_concat {last : Bool} {l : List (String × Json)} {m : String × Json} {k : String} :
    (direction last (l ++ [m])).find? (·.1 = k) = if last then (if m.1 = k then some m else l.reverse.find? (·.1 = k))
      else (l.find? (·.1 = k)).or (if m.1 = k then some m else none) := by
  unfold direction
  cases last
  · simp [List.find?_append, List.find?_cons, List.find?_nil]
    congr 1
    by_cases h : m.1 = k <;> simp [h]
  · simp [List.find?_cons]
    by_cases h : m.1 = k <;> simp [h]

theorem find?_none_of_lookup {last : Bool} {l : List (String × Json)} {k : String}
    (h : Value.lookup (order last l) k.toList = none) : l.find? (·.1 = k) = none := by
  rw [Value.lookup_eq_none_iff] at h
  rw [List.find?_eq_none]
  intro m hm e
  have e : m.1 = k := by simpa using e
  refine h ?_
  have : member m ∈ order last l := by
    unfold order
    cases last
    · exact List.mem_map_of_mem hm
    · exact List.mem_reverse.2 (List.mem_map_of_mem hm)
  exact e ▸ List.mem_map_of_mem (f := (·.1)) this

/-- The value of each name that `selectMembers` returns is that of the member that a search finds first. -/
theorem selectMembers_find (last : Bool) {ks : Array String} {vs : Array Json} {k : String} {i : Nat} {j : Json}
    (hk : (selectMembers last ks vs).1[i]? = some k) (hj : (selectMembers last ks vs).2[i]? = some j) :
    (direction last (ks.toList.zip vs.toList)).find? (·.1 = k) = some (k, j) := by
  rw [selectMembers_eq] at hk hj
  suffices h : ∀ (l l' : List (String × Json)) s, Selected last l' s →
      (∀ (k : String) (i : Nat) j, s.1[i]? = some k → s.2.1[i]? = some j → (direction last l').find? (·.1 = k) = some (k, j)) →
      ∀ (k : String) (i : Nat) j, (l.foldl (selectStep last) s).1[i]? = some k → (l.foldl (selectStep last) s).2.1[i]? = some j →
        (direction last (l' ++ l)).find? (·.1 = k) = some (k, j) by
    have := h (ks.toList.zip vs.toList) [] (#[], #[], {}) ⟨rfl, by simp, by simp, fun k _ => by cases last <;> rfl⟩
      (fun k i j h => by simp at h) k i j hk hj
    simpa using this
  clear hk hj k i j
  intro l
  induction l with
  | nil => intro l' s _ h; simpa using h
  | cons m l ih =>
    intro l' s hs h
    have := ih (l' ++ [m]) (selectStep last s m) (hs.step m) ?_
    · simpa using this
    obtain ⟨m, v⟩ := m
    obtain ⟨ks, vs, at_⟩ := s
    obtain ⟨h1, h2, _, h4⟩ := hs
    simp only at h1 h2 h4 h
    intro k i j hk hj
    rw [direction_concat]
    unfold selectStep at hk hj
    cases ha : at_[m]? with
    | none =>
      simp only [ha, Array.getElem?_push] at hk hj
      have hl := find?_none_of_lookup (h4 m ha)
      rw [← h1] at hj
      by_cases hi : i = ks.size
      · rw [ite_eq_left hi] at hk hj
        cases hk; cases hj
        cases last <;> simp [hl]
      · rw [ite_eq_right hi] at hk hj
        have hne : m ≠ k := by rintro rfl; rw [(h2 m i).2 hk] at ha; cases ha
        have := h k i j hk hj
        cases last <;> simpa [direction, hne] using this
    | some i0 =>
      simp only [ha] at hk hj
      have h0 := (h2 m i0).1 ha
      cases last
      · have := h k i j hk (by simpa using hj)
        have this : l'.find? (·.1 = k) = some (k, j) := this
        simp [this]
      · simp only [ite_true] at hj ⊢
        by_cases e : m = k
        · subst e
          have : i = i0 := Option.some.inj (((h2 m i).2 hk).symm.trans ha)
          subst this
          have hlt : i < vs.size := by rw [← h1]; exact (Array.getElem?_eq_some_iff.1 hk).1
          simp [hlt] at hj
          simp [hj]
        · have : i ≠ i0 := by rintro rfl; rw [hk] at h0; cases h0; exact e rfl
          rw [ite_eq_right e]
          exact h k i j hk (by simpa [Array.getElem?_setIfInBounds, Ne.symm this] using hj)

/-! ## Members and their trees -/

/-- The names `·.1` and trees `·.2` of the members one by one. -/
inductive MadeOf (p : Policy) : List (List UInt16 × Content) → List (String × Json) → Prop
  | nil : MadeOf p [] []
  | cons {us c s j ms l} : p.loneSurrogates.apply us = some s.toList → Ordered p c j → MadeOf p ms l →
      MadeOf p ((us, c) :: ms) ((s, j) :: l)

variable {p : Policy}

theorem MadeOf.append {ms ms' : List (List UInt16 × Content)} {l l' : List (String × Json)} (h : MadeOf p ms l)
    (h' : MadeOf p ms' l') : MadeOf p (ms ++ ms') (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 ih

theorem MadeOf.reverse {ms : List (List UInt16 × Content)} {l : List (String × Json)} (h : MadeOf p ms l) :
    MadeOf p ms.reverse l.reverse := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih => rw [List.reverse_cons, List.reverse_cons]; exact ih.append (.cons h1 h2 .nil)

theorem MadeOf.names {ms : List (List UInt16 × Content)} {l : List (String × Json)} (h : MadeOf p ms l) :
    ms.map (fun m => p.loneSurrogates.apply m.1) = (l.map (·.1)).map fun k => some k.toList := by
  induction h with
  | nil => rfl
  | cons h1 _ _ ih => rw [List.map_cons, List.map_cons, List.map_cons, ih, h1]

theorem MadeOf.find {ms : List (List UInt16 × Content)} {l : List (String × Json)} (h : MadeOf p ms l) {k k' : String}
    {m : List UInt16 × Content} {j : Json} (hm : ms.find? (fun m => decide (p.loneSurrogates.apply m.1 = some k.toList)) = some m)
    (hj : l.find? (·.1 = k) = some (k', j)) : Ordered p m.2 j := by
  induction h with
  | nil => cases hm
  | @cons us c s v ms l h1 h2 _ ih =>
    rw [List.find?_cons] at hm hj
    simp only [h1, Option.some.injEq, toList_inj] at hm hj
    by_cases e : s = k
    · simp only [e, decide_true] at hm hj
      cases hm; cases hj; exact h2
    · simp only [e, decide_false] at hm hj
      exact ih hm hj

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

theorem find?_of_mem {l : List (String × Json)} (h : (l.map (·.1)).Nodup) {k : String} {j : Json} (hm : (k, j) ∈ l) :
    l.find? (·.1 = k) = some (k, j) := by
  induction l with
  | nil => cases hm
  | cons m l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have : m.1 ≠ k := fun e => h.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hm)
      simp only [this, decide_false]
      exact ih h.2 hm

/-- The object that is made of members and their trees. -/
theorem MadeOf.object {ms : List (List UInt16 × Content)} {ks : Array String} {vs : Array Json} (h : MadeOf p ms (ks.toList.zip vs.toList))
    (hl : ks.size = vs.size) {ns : Names} {ws : Array Json}
    (hr : (ns.keys = ks ∧ ws = vs) ∨ ns.keys = (selectMembers (p.repeatedNames = .keepLast) ks vs).1 ∧
      ws = (selectMembers (p.repeatedNames = .keepLast) ks vs).2) : Ordered p (.object ms) (.obj ns ws) := by
  have hz : (ks.toList.zip vs.toList).map (·.1) = ks.toList := List.map_fst_zip (by simp [hl])
  refine .object h.names ?_ fun k c j hc hj => ?_
  · rw [hz]
    rcases hr with ⟨e, _⟩ | ⟨e, _⟩
    · have := names_selectFirst (ks.toList.zip vs.toList)
      have hd : (JsonSpec.names (ks.toList.zip vs.toList)).Nodup := by
        show ((ks.toList.zip vs.toList).map (·.1)).Nodup
        rw [hz, ← e]; exact ns.distinct
      rw [Value.selectFirst_eq_self hd, show JsonSpec.names (ks.toList.zip vs.toList) = ks.toList from hz] at this
      rw [e]; exact this
    · rw [e, selectMembers_names, names_selectFirst, show JsonSpec.names (ks.toList.zip vs.toList) = ks.toList from hz]
  · unfold kept at hc
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨i, hi, hw⟩ := Option.bind_eq_some_iff.1 (show (ns.keys.idxOf? k).bind (ws[·]?) = some j from hj)
    have hi : ns.keys[i]? = some k := (idxOf?_spec ns.distinct _ _).1 hi
    have hf : (direction (p.repeatedNames = .keepLast) (ks.toList.zip vs.toList)).find? (·.1 = k) = some (k, j) := by
      rcases hr with ⟨e, e'⟩ | ⟨e, e'⟩
      · have hd : ((ks.toList.zip vs.toList).map (·.1)).Nodup := by rw [hz, ← e]; exact ns.distinct
        have hm : (k, j) ∈ ks.toList.zip vs.toList := by
          refine List.mem_of_getElem? (i := i) ?_
          rw [List.getElem?_zip_eq_some]
          exact ⟨by rw [← e]; simpa using hi, by rw [← e']; simpa using hw⟩
        unfold direction
        split
        · exact find?_of_mem (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 hd) (List.mem_reverse.2 hm)
        · exact find?_of_mem hd hm
      · exact selectMembers_find _ (e ▸ hi) (e' ▸ hw)
    by_cases hp : p.repeatedNames = .keepLast
    · simp only [direction, hp, decide_true, ite_true] at hf hm
      exact h.reverse.find hm hf
    · simp only [direction, hp, decide_false, Bool.false_eq_true, ite_false] at hf hm
      exact h.find hm hf

end Internal

end JsonLib
