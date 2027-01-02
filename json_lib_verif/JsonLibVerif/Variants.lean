/-
# Constructors, arrays of a known length, and induction over the size of a node

`Doc.Node.variant` finds the constructor that a node names, `Doc.Node.items` the arguments in an array. With
`FromJsonSpecBelow.intro` a derived instance is proved for a node while it is known for the nodes inside, and
`FromJsonSpecBelow.inside` passes this on to the reader that the derived function uses for them.
-/
module

public import JsonLibVerif.Fields

public section

namespace JsonLib

open JsonSpec Internal

theorem ReadOptions.Tagged.isObject {o : ReadOptions} {c c' : Content} {name : String} (h : o.Tagged c name c') : IsObject c := by
  cases c with
  | object ms => exact ⟨ms, rfl⟩
  | _ => cases h.2

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content} {plain tagged : Array String}

theorem Says.isString (h : n.Says c) (hk : n.code = kString) : ∃ us, c = .string us := by
  rw [h.code] at hk
  cases c with
  | string us => exact ⟨us, rfl⟩
  | bool b => cases b <;> cases hk
  | _ => cases hk

/-- `get?` finds nothing exactly if no member has the name. -/
theorem Says.get?_none {ms : List (List UInt16 × Content)} (h : n.Says (.object ms)) {name : String} :
    n.get? name = .ok none ↔ ∀ m ∈ ms, d.options.text m.1 ≠ some name := by
  have ha := h.get? name
  rw [step_name] at ha
  have e : d.options.member (.object ms) name = some none ↔ d.options.named name ms = [] := by
    unfold ReadOptions.member
    simp only
    generalize d.options.named name ms = l
    cases l with
    | nil => cases d.options.repeatedNames <;> simp
    | cons x l => cases d.options.repeatedNames <;> simp
  have e' : d.options.named name ms = [] ↔ ∀ m ∈ ms, d.options.text m.1 ≠ some name := by
    simp [ReadOptions.named, List.filter_eq_nil_iff]
  rw [← e', ← e]
  constructor
  · intro h; rw [h] at ha; exact Doc.Answers.none ha
  · intro h; rw [h] at ha; exact Doc.Answers.of_none ha

theorem Says.get?_isValue (h : n.Says c) {m : d.Node} {name : String} (hm : n.get? name = .ok (some m)) (hn : d.IsValue n) :
    d.IsValue m := by
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.get?, Node.foldMembers, ite_eq_right hk] at hm; cases hm
  obtain ⟨cs, rfl⟩ := h.isObject hk
  obtain ⟨ms, hms, _, _⟩ := h.allMembers?
  obtain ⟨v, hv, rfl, _⟩ := get?_member hms hm
  exact hn.value hms hv

/-- `get?` succeeds for each of the names. -/
@[expose] def Gets (n : d.Node) : List String → Prop
  | [] => True
  | name :: l => (∃ m, n.get? name = .ok m) ∧ Gets n l

/-- As `entries_exists`, for names that are written out. -/
theorem Says.entries_of_gets (h : n.Says c) {l : List String} {unknown : Option (String → DecodeError.Kind)} (hd : l.Nodup)
    (hc : IsObject c) (hg : Gets n l) (hu : unknown.isSome → d.options.Only c l.toArray) :
    ∃ s, n.entries l.toArray unknown = .ok s := by
  refine h.entries_exists (by simpa using hd) hc (fun i hi => ?_) hu
  have key : ∀ {l : List String}, Gets n l → ∀ s ∈ l, ∃ m, n.get? s = .ok m := by
    intro l
    induction l with
    | nil => intro _ s hs; cases hs
    | cons x l ih =>
      intro h s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h.1
      · exact ih h.2 s hs
  exact key hg _ (by simp)

/-- The number and the place of those that are not 0. -/
theorem one_of_countP {s : Array Nat} (h : s.countP (· != 0) = 1) : s.findIdx (· != 0) < s.size ∧
    s.getD (s.findIdx (· != 0)) 0 ≠ 0 ∧ ∀ i, i ≠ s.findIdx (· != 0) → s.getD i 0 = 0 := by
  obtain ⟨l⟩ := s
  simp only [List.countP_toArray, List.findIdx_toArray, List.size_toArray] at h ⊢
  have get : ∀ i, (l.toArray).getD i 0 = l[i]?.getD 0 := fun i => by simp [Array.getD_eq_getD_getElem?]
  simp only [get]
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.countP_cons] at h
    by_cases hx : x = 0
    · subst hx
      obtain ⟨h1, h2, h3⟩ := ih (by simpa using h) (fun i => by simp [Array.getD_eq_getD_getElem?])
      rw [List.findIdx_cons]
      refine ⟨by simpa using h1, by simpa using h2, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => simpa using h3 i (by simpa using hi)
    · have h0 : l.countP (· != 0) = 0 := by simp [hx] at h; exact List.countP_eq_zero.2 (by simpa using h)
      rw [List.findIdx_cons]
      refine ⟨by simp [hx], by simp [hx], fun i hi => ?_⟩
      cases i with
      | zero => simp [hx] at hi
      | succ i =>
        have := List.countP_eq_zero.1 h0
        cases hl : l[i]? with
        | none => simp [hl]
        | some y => simpa [hl] using this y (List.mem_of_getElem? hl)

theorem countP_of_one {s : Array Nat} {j : Nat} (h1 : s.getD j 0 ≠ 0) (h2 : ∀ i, i ≠ j → s.getD i 0 = 0) :
    s.countP (· != 0) = 1 ∧ s.findIdx (· != 0) = j := by
  obtain ⟨l⟩ := s
  have get : ∀ (l : List Nat) i, (l.toArray).getD i 0 = l[i]?.getD 0 := fun l i => by simp [Array.getD_eq_getD_getElem?]
  simp only [List.countP_toArray, List.findIdx_toArray]
  simp only [get] at h1 h2
  induction l generalizing j with
  | nil => simp at h1
  | cons x l ih =>
    cases j with
    | zero =>
      have hx : x ≠ 0 := by simpa using h1
      have h0 : l.countP (· != 0) = 0 := List.countP_eq_zero.2 fun y hy => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
        have := h2 (i + 1) (by omega)
        simpa [hi] using this
      exact ⟨by rw [List.countP_cons, h0]; simp [hx], by rw [List.findIdx_cons]; simp [hx]⟩
    | succ j =>
      have hx : x = 0 := by simpa using h2 0 (by omega)
      obtain ⟨h3, h4⟩ := ih (by simpa using h1) fun i hi => by simpa using h2 (i + 1) (by omega)
      exact ⟨by rw [List.countP_cons, h3]; simp [hx], by rw [List.findIdx_cons, h4]; simp [hx]⟩

/-- **The constructor found** is right: one of `plain`, and `n` is this string; or one of `tagged`, and `n` is an object with
this one name, whose value is the node returned. -/
theorem Says.variant_ok (h : n.Says c) (hp : tagged.toList.Nodup) {v : Nat × d.Node}
    (hv : n.variant plain tagged = .ok v) : (∃ hi : v.1 < plain.size, Means d.options c plain[v.1]) ∨
      ∃ i, ∃ hi : i < tagged.size, v.1 = plain.size + i ∧ (Internal.Doc.Node.rest v.2) < (Internal.Doc.Node.rest n) ∧
        (d.IsValue n → d.IsValue v.2) ∧ ∃ c', d.options.Tagged c tagged[i] c' ∧ v.2.Says c' := by
  unfold variant at hv
  split at hv
  · next hk =>
    obtain ⟨us, rfl⟩ := h.isString hk
    have hs := h.saysString
    rcases hs.place plain with ⟨h1, h2⟩ | ⟨h1, _⟩
    · simp only [h1, ite_true] at hv
      cases hv
      exact .inl ⟨h1, us, rfl, h2⟩
    · rw [h1] at hv
      simp only [Nat.lt_irrefl, ite_false] at hv
      split at hv <;> cases hv
  · split at hv
    · next hk =>
      obtain ⟨ms, rfl⟩ := h.isObject hk
      split at hv
      · next s hs =>
        obtain ⟨_, h1, h2, h3⟩ := h.entries_ok hp hs
        split at hv
        · next hone =>
          cases hv
          obtain ⟨h4, h5, h6⟩ := one_of_countP hone
          generalize s.findIdx (· != 0) = i at h4 h5 h6
          have hi : i < tagged.size := by omega
          have h7 := h2 i hi
          rw [ofEntry, ite_eq_right h5] at h7
          have h8 := h.get? tagged[i]
          rw [h7, step_name] at h8
          obtain ⟨c', h9, h10⟩ := Doc.Answers.some h8
          refine .inr ⟨i, hi, rfl, h.get?_inside h7, h.get?_isValue h7, c', ⟨?_, h9⟩, h10⟩
          -- a member with another of the names would have an entry
          intro ms' e m hm
          cases e
          obtain ⟨name, hn, h11⟩ := h3 rfl ms rfl m hm
          obtain ⟨l, hl, rfl⟩ := Array.mem_iff_getElem.1 hn
          by_cases hli : l = i
          · subst hli; exact ⟨_, by simp, h11⟩
          · have h12 := h2 l hl
            rw [h6 l hli, ofEntry, ite_eq_left rfl] at h12
            exact absurd h11 (h.get?_none.1 h12 m hm)
        · split at hv <;> cases hv
      · cases hv
    · cases hv

section
variable {v : Nat × d.Node}

/-- What `Says.variant_ok` says about the constructor found. -/
abbrev Found (n : d.Node) (c : Content) (plain tagged : Array String) (v : Nat × d.Node) : Prop :=
  (∃ hi : v.1 < plain.size, Means d.options c plain[v.1]) ∨
    ∃ i, ∃ hi : i < tagged.size, v.1 = plain.size + i ∧ (Internal.Doc.Node.rest v.2) < (Internal.Doc.Node.rest n) ∧
      (d.IsValue n → d.IsValue v.2) ∧ ∃ c', d.options.Tagged c tagged[i] c' ∧ v.2.Says c'

theorem variant_lt (h : Found n c plain tagged v) : v.1 < plain.size + tagged.size := by
  rcases h with ⟨hi, _⟩ | ⟨i, hi, h, _⟩ <;> omega

theorem variant_plain_at (h : Found n c plain tagged v) {i : Nat} (hv : v.1 = i) (hi : i < plain.size) :
    Means d.options c plain[i] := by
  subst hv
  rcases h with ⟨_, h⟩ | ⟨i, _, h, _⟩
  · exact h
  · omega

theorem variant_tagged_at (h : Found n c plain tagged v) {i : Nat} (hv : v.1 = plain.size + i) (hi : i < tagged.size) :
    (Internal.Doc.Node.rest v.2) < (Internal.Doc.Node.rest n) ∧ (d.IsValue n → d.IsValue v.2) ∧
      ∃ c', d.options.Tagged c tagged[i] c' ∧ v.2.Says c' := by
  rcases h with ⟨h, _⟩ | ⟨j, _, h, h'⟩
  · omega
  · cases show j = i by omega
    exact h'

end

theorem next_le {i j : Nat} (h : j ≤ i) (h' : ¬ i = j) : j + 1 ≤ i := by omega
theorem eq_of_le {i j k : Nat} (h : j ≤ i) (h' : i < k) (hk : k = j + 1) : i = j := by omega

theorem variant_plain (hk : n.code = kString) : n.variant plain tagged =
    if n.place plain < plain.size then .ok (n.place plain, n) else match n.str? with
      | .ok s => n.fail (if s ∈ tagged then .constructorForm s true else .unknownConstructor s (plain ++ tagged))
      | .error e => .error e := by
  unfold variant; rw [ite_eq_left hk]; rfl

theorem variant_tagged (hk : n.code = kObject) : n.variant plain tagged =
    match n.entries tagged (some (nameError plain tagged)) with
    | .ok s =>
      if s.countP (· != 0) = 1 then .ok (plain.size + s.findIdx (· != 0), Internal.node d (s.getD (s.findIdx (· != 0)) 0))
      else if tagged.size = 0 then n.wrongType "string"
      else n.fail .notOneName
    | .error e => .error e := by
  unfold variant
  rw [ite_eq_right (by rw [hk]; simp [kObject, kString]), ite_eq_left hk]
  rfl

/-- A constructor without arguments is found where `n` is its name. -/
theorem Says.variant_exists_plain (h : n.Says c) (hp : plain.toList.Nodup) {i : Nat} (hi : i < plain.size)
    (hc : Means d.options c plain[i]) : ∃ v, n.variant plain tagged = .ok v ∧ v.1 = i := by
  obtain ⟨us, rfl, hu⟩ := hc
  have hs := h.saysString
  rw [variant_plain hs.code]
  rcases hs.place plain with ⟨h1, h2⟩ | ⟨_, h1⟩
  · rw [ite_eq_left h1]
    refine ⟨_, rfl, ?_⟩
    have := Option.some.inj (h2.symm.trans hu)
    exact (List.Nodup.getElem_inj hp (hi := by simpa using h1) (hj := by simpa using hi)).1 (by simpa using this)
  · exact absurd hu (h1 _ (Array.getElem_mem hi))

/-- A constructor with arguments is found where `n` is an object with this one name. -/
theorem Says.variant_exists_tagged (h : n.Says c) (hp : tagged.toList.Nodup) {i : Nat} (hi : i < tagged.size) {c' : Content}
    (hc : d.options.Tagged c tagged[i] c') :
    ∃ v, n.variant plain tagged = .ok v ∧ v.1 = plain.size + i ∧ v.2.Says c' ∧ (Internal.Doc.Node.rest v.2) < (Internal.Doc.Node.rest n) := by
  obtain ⟨ms, rfl⟩ := hc.isObject
  rw [variant_tagged h.code]
  have hi' := h.get? tagged[i]
  rw [step_name, hc.2] at hi'
  obtain ⟨m, hm, hm'⟩ := Doc.Answers.of_some hi'
  have others : ∀ l (hl : l < tagged.size), l ≠ i → n.get? tagged[l] = .ok none := fun l hl hli => by
    refine h.get?_none.2 fun m hm e => hli ?_
    obtain ⟨name, hn, h1⟩ := hc.1 ms rfl m hm
    have hn : name = tagged[i] := by simpa using hn
    have := Option.some.inj (e.symm.trans h1)
    exact (List.Nodup.getElem_inj hp (hi := by simpa using hl) (hj := by simpa using hi)).1 (by simpa [← hn] using this)
  obtain ⟨s, hs⟩ := h.entries_exists (unknown := some (nameError plain tagged)) hp ⟨ms, rfl⟩ (fun l hl => by
    by_cases hli : l = i
    · subst hli; exact ⟨_, hm⟩
    · exact ⟨_, others l hl hli⟩) (fun _ ms' e m hm => by
      obtain ⟨name, hn, h1⟩ := hc.1 ms' e m hm
      have hn : name = tagged[i] := by simpa using hn
      exact ⟨name, hn ▸ Array.getElem_mem hi, h1⟩)
  obtain ⟨_, h1, h2, _⟩ := h.entries_ok hp hs
  have h3 := h2 i hi
  rw [hm, ofEntry] at h3
  have h4 : s.getD i 0 ≠ 0 := fun e => by rw [ite_eq_left e] at h3; cases h3
  rw [ite_eq_right h4] at h3
  obtain ⟨h5, h6⟩ := countP_of_one h4 fun l hli => by
    by_cases hl : l < tagged.size
    · have h7 := h2 l hl
      rw [others l hl hli, ofEntry] at h7
      apply Classical.byContradiction; intro h8
      rw [ite_eq_right h8] at h7; cases h7
    · simp [show ¬ l < s.size by omega]
  rw [hs]
  simp only [h5, h6, ite_true]
  cases h3
  exact ⟨_, rfl, rfl, hm', h.get?_inside hm⟩

/-- **The errors of `variant` are true.** -/
theorem Says.variant_holds (h : n.Says c) (hp : tagged.toList.Nodup) (hn : d.IsValue n) {e : d.Error}
    (he : n.variant plain tagged = .error e) : e.Holds := by
  by_cases hk : n.code = kString
  · obtain ⟨us, rfl⟩ := h.isString hk
    have hs := h.saysString
    rw [variant_plain hk] at he
    rcases hs.place plain with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1] at he; cases he
    · rw [ite_eq_right (by omega)] at he
      split at he
      · next s hs' =>
        cases he
        obtain ⟨_, e, hu⟩ := h.str?_ok.1 hs'
        cases e
        have e := (shown_of_string hu).symm
        split
        · exact ⟨⟨⟨us, h, e⟩, fun _ _ _ h1 h2 _ h3 => hn.ne_name h1 h2 h3⟩, hn.contains⟩
        · next ht =>
          refine ⟨⟨us, hs, e, fun t h3 h4 => ?_⟩, hn.contains⟩
          rcases Array.mem_append.1 h3 with h3 | h3
          · exact h2 t h3 h4
          · cases Option.some.inj (h4.symm.trans hu); exact ht h3
      · next hs' => cases he; exact h.str?_holds hn hs'
  · by_cases ho : n.code = kObject
    · obtain ⟨ms, rfl⟩ := h.isObject ho
      rw [variant_tagged ho] at he
      split at he
      · next s hs =>
        obtain ⟨_, h1, h2, h3⟩ := h.entries_ok hp hs
        split at he
        · cases he
        · next h4 =>
          split at he
          · exact wrongType_holds hn (h.not_named hk (by simp)) he
          cases he
          refine ⟨⟨ms, h, ?_⟩, hn.contains⟩
          apply Classical.byContradiction
          intro h5
          obtain ⟨h5, h6⟩ := not_or.1 h5
          obtain ⟨name, h6⟩ := Classical.not_not.1 h6
          obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms h5
          obtain ⟨name', hn', h7⟩ := h3 rfl ms rfl m hm
          cases Option.some.inj ((h6 m hm).symm.trans h7)
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hn'
          refine h4 (countP_of_one (j := i) (fun h0 => ?_) fun l hli => ?_).1
          · have h8 := h2 i hi
            rw [h0, ofEntry, ite_eq_left rfl] at h8
            exact h.get?_none.1 h8 m hm h7
          · by_cases hl : l < tagged.size
            · have h8 := h2 l hl
              rw [h.get?_none.2 fun m hm e => hli ?_, ofEntry] at h8
              · apply Classical.byContradiction; intro h9
                rw [ite_eq_right h9] at h8; cases h8
              · have := Option.some.inj (e.symm.trans (h6 m hm))
                exact (List.Nodup.getElem_inj hp (hi := by simpa using hl) (hj := by simpa using hi)).1 (by simpa using this)
            · simp [show ¬ l < s.size by omega]
      · next e' hs =>
        cases he
        rcases h.entries_error hp hn hs with h1 | ⟨f, hf, ns, hns, m, hm, us, hus, rfl, h1⟩
        · exact h1
        · cases hf
          refine ⟨?_, hn.name hns hm⟩
          unfold nameError Error.IsTrue
          by_cases hpl : shown us ∈ plain
          · simp only [ite_eq_left hpl]; exact ⟨⟨us, hus, rfl⟩, n, ns, hns, m, hm, rfl⟩
          · simp only [ite_eq_right hpl]
            refine ⟨us, hus, rfl, fun t h3 h4 => ?_⟩
            rcases Array.mem_append.1 h3 with h3 | h3
            · exact hpl (shown_of_string h4 ▸ h3)
            · exact h1 t h3 h4
    · unfold variant at he
      rw [ite_eq_right hk, ite_eq_right ho] at he
      refine wrongType_holds hn ?_ he
      split
      · exact h.not_named hk (by simp)
      split
      · exact h.not_named ho (by simp)
      · refine ⟨_, rfl, ?_⟩
        rw [h.code] at hk ho
        rw [h.kind]
        cases c <;> first | exact absurd rfl hk | exact absurd rfl ho | (simp only [kindOfContent]; decide)

/-! ## A single argument -/

section
variable {α : Type} {_ : FromJson α} {m : d.Node} {c' : Content}

theorem Says.read_ok [JsonMeans α] [FromJsonSpecBelow (Internal.Doc.Node.rest n) α] (h : m.Says c') (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)) {x : α}
    (hx : FromJson.read m = .ok x) : Means d.options c' x := FromJsonSpecBelow.reads_ok h hm hx

theorem Says.read_exists [JsonMeans α] [FromJsonSpecBelow (Internal.Doc.Node.rest n) α] (h : m.Says c') (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n))
    (hp : d.PlainIntegers) {x : α} (hx : Means d.options c' x) : ∃ x : α, FromJson.read m = .ok x :=
  FromJsonSpecBelow.reads_exists h hm hp ⟨x, hx⟩

theorem Says.read_holds [FromJsonErrorsBelow (Internal.Doc.Node.rest n) α] (h : m.Says c') (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)) (hn : d.IsValue m)
    {e : d.Error} (he : FromJson.read (α := α) m = .error e) : e.Holds := FromJsonErrorsBelow.read_error h hm hn he
end

/-! ## Arguments in an array -/

/-- The nodes `ms` are those of the `k` elements of the array `n`. -/
structure Items (n : d.Node) (c : Content) (k : Nat) (ms : Array d.Node) : Prop where
  array : ∃ cs, c = .array cs ∧ cs.length = k
  says : ∀ i, i < k → ∀ m₀ : d.Node, ∃ cs c', c = .array cs ∧ cs[i]? = some c' ∧ (ms.getD i m₀).Says c'
  inside : ∀ i, i < k → ∀ m₀ : d.Node, (Internal.Doc.Node.rest (ms.getD i m₀)) < (Internal.Doc.Node.rest n)
  isValue : ∀ i, i < k → ∀ m₀ : d.Node, d.IsValue n → d.IsValue (ms.getD i m₀)

theorem Says.items_ok (h : n.Says c) {k : Nat} {ms : Array d.Node} (hm : n.items k = .ok ms) : Items n c k ms := by
  unfold items at hm
  split at hm
  · next ns hns =>
    split at hm
    · next hk =>
      cases hm
      obtain ⟨cs, rfl⟩ : ∃ cs, c = .array cs := by
        have := (elems?_code hns).1
        rw [h.code] at this
        cases c with
        | array cs => exact ⟨cs, rfl⟩
        | bool b => cases b <;> cases this
        | _ => cases this
      obtain ⟨_, e, h1, h2⟩ := h.elems?
      rw [hns] at e; cases e
      have e : ∀ i (hi : i < k) (m₀ : d.Node), ms.getD i m₀ = ms[i]'(by omega) := fun i hi m₀ => by
        simp [show i < ms.size by omega]
      refine ⟨⟨cs, rfl, by omega⟩, fun i hi m₀ => ⟨cs, cs[i]'(by omega), rfl, List.getElem?_eq_getElem (by omega), ?_⟩,
        fun i hi m₀ => ?_, fun i hi m₀ => ?_⟩
      · rw [e i hi]; exact h2 i (by omega) (by omega)
      · rw [e i hi]; exact h.rest_lt (elems?_inside hns (Array.getElem_mem _))
      · intro hn
        rw [e i hi]; exact hn.element hns (Array.getElem_mem _)
    · cases hm
  · cases hm

theorem Says.items_exists {cs : List Content} (h : n.Says (.array cs)) {k : Nat} (hk : cs.length = k) : ∃ ms, n.items k = .ok ms := by
  obtain ⟨ns, hns, h1, _⟩ := h.elems?
  exact ⟨ns, by unfold items; rw [hns]; simp [h1, hk]⟩

section
variable {α : Type} {_ : FromJson α} {k : Nat} {ms : Array d.Node} {i : Nat} {m₀ : d.Node}

theorem Items.ok [JsonMeans α] [FromJsonSpecBelow (Internal.Doc.Node.rest n) α] (h : Items n c k ms) (hi : i < k) {x : α}
    (hx : FromJson.read (ms.getD i m₀) = .ok x) : MeansItem d.options c k i x := by
  obtain ⟨cs, rfl, h1⟩ := h.array
  obtain ⟨_, c', e, h2, h3⟩ := h.says i hi m₀
  cases e
  exact ⟨cs, rfl, h1, c', h2, FromJsonSpecBelow.reads_ok h3 (h.inside i hi m₀) hx⟩

theorem Items.exists_ [JsonMeans α] [FromJsonSpecBelow (Internal.Doc.Node.rest n) α] (h : Items n c k ms) (hi : i < k) (hp : d.PlainIntegers) {x : α}
    (hx : MeansItem d.options c k i x) : ∃ x : α, FromJson.read (ms.getD i m₀) = .ok x := by
  obtain ⟨_, c', e, h2, h3⟩ := h.says i hi m₀
  obtain ⟨cs, rfl, _, c'', h4, h5⟩ := hx
  cases e
  cases h2.symm.trans h4
  exact FromJsonSpecBelow.reads_exists h3 (h.inside i hi m₀) hp ⟨x, h5⟩

theorem Items.holds [FromJsonErrorsBelow (Internal.Doc.Node.rest n) α] (h : Items n c k ms) (hi : i < k) (hn : d.IsValue n) {e : d.Error}
    (he : FromJson.read (α := α) (ms.getD i m₀) = .error e) : e.Holds := by
  obtain ⟨_, c', _, _, h3⟩ := h.says i hi m₀
  exact FromJsonErrorsBelow.read_error h3 (h.inside i hi m₀) (h.isValue i hi m₀ hn) he
end

/-- If something is right for an element of an array of `k`, the pass over the elements succeeds. -/
theorem Says.items_of_means {α : Type} [JsonMeans α] (h : n.Says c) {k i : Nat} {x : α}
    (hx : MeansItem d.options c k i x) : ∃ ms, n.items k = .ok ms := by
  obtain ⟨cs, rfl, h1, _⟩ := hx
  exact h.items_exists h1

theorem Says.items_holds (h : n.Says c) (hn : d.IsValue n) {k : Nat} {e : d.Error} (he : n.items k = .error e) :
    e.Holds := by
  unfold items at he
  split at he
  · next ns hns =>
    split at he
    · cases he
    · next hk =>
      cases he
      have hc := (elems?_code hns).1
      obtain ⟨cs, rfl⟩ : ∃ cs, c = .array cs := by
        rw [h.code] at hc
        cases c with
        | array cs => exact ⟨cs, rfl⟩
        | bool b => cases b <;> cases hc
        | _ => cases hc
      obtain ⟨_, e, h1, _⟩ := h.elems?
      rw [hns] at e; cases e
      exact ⟨⟨cs, h, h1.symm, hk⟩, hn.contains⟩
  · next hns =>
    cases he
    have hk : n.code ≠ kArray := fun hk => by rw [elems?_starts, ite_eq_left hk] at hns; cases hns
    rw [elems?_starts, ite_eq_right hk] at hns
    exact wrongType_holds hn (h.not_named hk (by simp)) hns

end Doc.Node

/-! ## Derived instances -/

/-- What an instance says about one node. -/
structure ReadsRight (α : Type) [FromJson α] [JsonMeans α] {d : Doc} (n : d.Node) (c : Content) : Prop where
  ok : ∀ {x : α}, FromJson.read n = .ok x → Means d.options c x
  exists_ : d.PlainIntegers → ∀ {x : α}, Means d.options c x → ∃ x : α, FromJson.read n = .ok x

/-- To prove an instance for a node, it may be used for the nodes inside. -/
theorem FromJsonSpecBelow.intro {b : Nat} {α : Type} [FromJson α] [JsonMeans α]
    (hm : (FromJson.onMissing : Option α) = absent) (h : ∀ {d : Doc} {n : d.Node} {c : Content},
    n.Says c → (Internal.Doc.Node.rest n) < b → FromJsonSpecBelow (Internal.Doc.Node.rest n) α → ReadsRight α n c) : FromJsonSpecBelow b α := by
  have key : ∀ k, k ≤ b → FromJsonSpecBelow k α := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have one {d : Doc} {n : d.Node} {c : Content} (h' : n.Says c) (hb : (Internal.Doc.Node.rest n) < k) : ReadsRight α n c :=
        h h' (by omega) (ih _ hb (by omega))
      exact ⟨fun h' hb => (one h' hb).ok, fun h' hb hp ⟨_, hx⟩ => (one h' hb).exists_ hp hx, hm⟩
  exact key b (Nat.le_refl _)

theorem FromJsonErrorsBelow.intro {b : Nat} {α : Type} [FromJson α] (h : ∀ {d : Doc} {n : d.Node} {c : Content},
    n.Says c → (Internal.Doc.Node.rest n) < b → d.IsValue n → FromJsonErrorsBelow (Internal.Doc.Node.rest n) α → ∀ {e : d.Error},
      FromJson.read (α := α) n = .error e → e.Holds) : FromJsonErrorsBelow b α := by
  have key : ∀ k, k ≤ b → FromJsonErrorsBelow k α := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      exact ⟨fun h' hb hn => h h' (by omega) hn (ih _ hb (by omega))⟩
  exact key b (Nat.le_refl _)

section
variable {α : Type} [FromJson α] {d : Doc} {n : d.Node} {go : {d' : Doc} → (m : d'.Node) → (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) → d'.Decode α}

/-- For the nodes inside `n`, the reader used for the parts is the reader itself. -/
theorem FromJsonSpecBelow.inside [JsonMeans α] (h : FromJsonSpecBelow (Internal.Doc.Node.rest n) α) (hm : (absent : Option α) = none)
    (hgo : ∀ {d' : Doc} (m : d'.Node) (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)), go m hm = FromJson.read m) :
    @FromJsonSpecBelow (Internal.Doc.Node.rest n) α (Doc.Decode.inside n go) _ :=
  have e {d' : Doc} {m : d'.Node} (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)) :
      @FromJson.read α (Doc.Decode.inside n go) d' m = FromJson.read m := by
    show (if h : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) then go m h else _) = _
    rw [dite_eq_left hm, hgo]
  @FromJsonSpecBelow.mk _ _ (Doc.Decode.inside n go) _ (fun h' hb x => by rw [e hb]; exact h.reads_ok h' hb)
    (fun h' hb hp hx => by simp only [e hb]; exact h.reads_exists h' hb hp hx) hm.symm

theorem FromJsonErrorsBelow.inside (h : FromJsonErrorsBelow (Internal.Doc.Node.rest n) α)
    (hgo : ∀ {d' : Doc} (m : d'.Node) (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)), go m hm = FromJson.read m) :
    @FromJsonErrorsBelow (Internal.Doc.Node.rest n) α (Doc.Decode.inside n go) :=
  @FromJsonErrorsBelow.mk _ _ (Doc.Decode.inside n go) (fun {d' m _} h' hb hn e he => h.read_error h' hb hn (by
    have he : (if h : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) then go m h else _) = Except.error e := he
    rwa [dite_eq_left hb, hgo] at he))
end

end JsonLib
