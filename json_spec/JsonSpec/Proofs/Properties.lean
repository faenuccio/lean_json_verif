/-
# Properties that the specification ought to have

Theorems by which a reader may test the definitions of `JsonSpec.Spec.Rfc8259` and `JsonSpec.Spec.Policy`
against expectation. That a text says one thing, and has at most one value under each policy, is in
`JsonSpec.Proofs.Texts`.

* Whitespace around a text does not change what it says (`JsonText.ws_append`).
* Every content is said by some text (`Content.exists_jsonText`): nothing in the type `Content` is
  superfluous.
* Under every policy the names within every object of a value are pairwise distinct
  (`Value.NamesDistinct`, `Content.value?_namesDistinct`), and the values that texts have are exactly
  those (`exists_hasValue_iff`).
* The strict reading adds nothing to the text and leaves nothing out: the value `v` is the strict value
  of a text exactly when the text says `v.content`, which is `v` with its strings in UTF-16, and the
  names of `v` are distinct (`strictText_iff`).
* A text that has a value in the strict reading has the same value under every policy
  (`StrictText.hasValue`). This concerns the policies, not all software, which may differ on numbers
  (`JsonSpec.Related.Interoperability`). More generally, the treatment of lone
  surrogates matters only to texts that contain one, and that of repeated names only to texts that
  repeat one (`Content.value?_of_agree`).
* A policy that rejects nothing gives a value to every JSON text (`isJsonText_iff_exists_hasValue`).
* `keepFirst` and `keepLast` keep the first and the last member of each name (`Value.lookup_selectFirst`,
  `Value.lookup_selectLast`).
* The order of the members of an object is immaterial (`Value.equiv_of_perm`).
* Negative zero is zero (`numberText_negZero`), and every decimal is denoted by some number text
  (`exists_numberText`).
-/
module

public import JsonSpec.Proofs.Texts
public import JsonSpec.Proofs.Value
public import JsonSpec.Related.StrictReading

@[expose] public section

namespace JsonSpec

/-! ## Whitespace around a text -/

/-- Whitespace around a text changes neither what it says nor whether its numbers are within limits. -/
theorem JsonTextWithin.ws_append {L : NumberLimits} {cs w w' : List Char} {c : Content} (hw : Ws w) (hw' : Ws w')
    (h : JsonTextWithin L cs c) : JsonTextWithin L (w ++ cs ++ w') c := by
  obtain ⟨w₁, body, w₂, h₁, h₂, rfl, hb⟩ := h
  exact ⟨w ++ w₁, body, w₂ ++ w', JsonSpec.ws_append hw h₁, JsonSpec.ws_append h₂ hw',
    by simp only [List.append_assoc], hb⟩

/-- Whitespace before and after a JSON text does not change what it says. -/
theorem JsonText.ws_append {cs w w' : List Char} {c : Content} (hw : Rfc8259.Matches .ws w ())
    (hw' : Rfc8259.Matches .ws w' ()) (h : JsonText cs c) : JsonText (w ++ cs ++ w') c :=
  jsonText_iff.mpr ((jsonText_iff.mp h).ws_append hw.reading hw'.reading)

/-! ## Objects with distinct names -/

namespace Value

theorem lookup_isSome {ms : List (List Char × Value)} {k : List Char} :
    (lookup ms k).isSome ↔ ∃ v, (k, v) ∈ ms := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, mem_of_lookup_eq_some hv⟩
  · rintro ⟨v, h⟩
    rw [lookup, Option.isSome_map, List.find?_isSome]
    exact ⟨_, h, decide_eq_true rfl⟩

/-- When the names are distinct, the value assigned to a name does not depend on the order of the
members: it is the value of the only member with that name. -/
theorem lookup_eq_some_iff {ms : List (List Char × Value)} (hnd : (names ms).Nodup)
    {k : List Char} {v : Value} : lookup ms k = some v ↔ (k, v) ∈ ms := by
  refine ⟨mem_of_lookup_eq_some, fun h => ?_⟩
  induction ms with
  | nil => cases h
  | cons p ms ih =>
    rw [names, List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · rw [lookup, List.find?_cons_of_pos (by exact decide_eq_true rfl)]
      rfl
    · have hne : p.1 ≠ k := fun e => hnd.1 (List.mem_map.mpr ⟨(k, v), h, e.symm⟩)
      rw [lookup, List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

/-- Two objects with distinct names and the same members, in whatever order, are equivalent. -/
theorem equiv_of_mem_iff {ms ms' : List (List Char × Value)} (h : (names ms).Nodup)
    (h' : (names ms').Nodup) (hmem : ∀ p, p ∈ ms ↔ p ∈ ms') :
    Equiv (.object ms) (.object ms') := by
  have e : ∀ k, lookup ms k = lookup ms' k := fun k => Option.ext fun v => by
    rw [lookup_eq_some_iff h, lookup_eq_some_iff h', hmem]
  refine .object (fun k => by rw [e]) (fun k v v' hv hv' => ?_)
  rw [e, hv'] at hv
  cases hv
  exact .refl _

/-- The order of the members of an object is immaterial: "An object is an unordered collection of
zero or more name/value pairs" (RFC 8259 §1). -/
theorem equiv_of_perm {ms ms' : List (List Char × Value)} (h : (names ms).Nodup)
    (hp : ms.Perm ms') : Equiv (.object ms) (.object ms') :=
  equiv_of_mem_iff h ((hp.map _).nodup_iff.mp h) fun _ => hp.mem_iff

/-! ### The members kept by `keepFirst` and `keepLast` -/

theorem lookup_cons (p : List Char × Value) (ms : List (List Char × Value)) (k : List Char) :
    lookup (p :: ms) k = if p.1 = k then some p.2 else lookup ms k := by
  unfold lookup
  by_cases h : p.1 = k <;> simp [h]

theorem lookup_append (ms ms' : List (List Char × Value)) (k : List Char) :
    lookup (ms ++ ms') k = (lookup ms k).or (lookup ms' k) := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rw [List.cons_append, lookup_cons, lookup_cons, ih]
    split <;> rfl

theorem lookup_eq_none_iff {ms : List (List Char × Value)} {k : List Char} :
    lookup ms k = none ↔ k ∉ names ms := by
  rw [← Option.not_isSome_iff_eq_none, lookup_isSome, names, List.mem_map]
  exact not_congr ⟨fun ⟨v, h⟩ => ⟨_, h, rfl⟩, fun ⟨⟨_, v⟩, h, e⟩ => ⟨v, e ▸ h⟩⟩

theorem lookup_filter_ne {ms : List (List Char × Value)} {k k' : List Char} (h : k' ≠ k) :
    lookup (ms.filter (·.1 ≠ k')) k = lookup ms k := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    by_cases hp : p.1 = k'
    · rw [List.filter_cons_of_neg (by simpa using hp), ih, lookup_cons,
        ite_eq_right fun e => h (hp.symm.trans e)]
    · rw [List.filter_cons_of_pos (by simpa using hp), lookup_cons, lookup_cons, ih]

/-- `selectFirst` keeps, for each name, the value of the first member with that name. -/
theorem lookup_selectFirst (ms : List (List Char × Value)) (k : List Char) :
    lookup (selectFirst ms) k = lookup ms k := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rw [selectFirst, lookup_cons, lookup_cons]
    split
    · rfl
    · rename_i h
      rw [lookup_filter_ne h, ih]

/- The next theorems are about members of any type, since they are used for contents as well. -/

theorem selectFirst_sublist {α β : Type} [DecidableEq α] (ms : List (α × β)) : (selectFirst ms).Sublist ms := by
  induction ms with
  | nil => exact .slnil
  | cons q ms ih => exact .cons_cons _ (List.filter_sublist.trans ih)

theorem mem_of_mem_selectFirst {α β : Type} [DecidableEq α] {ms : List (α × β)} {p : α × β}
    (h : p ∈ selectFirst ms) : p ∈ ms :=
  (selectFirst_sublist ms).mem h

theorem nodup_names_selectFirst {α β : Type} [DecidableEq α] (ms : List (α × β)) :
    (names (selectFirst ms)).Nodup := by
  induction ms with
  | nil => exact List.nodup_nil
  | cons p ms ih =>
    rw [selectFirst, names, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, (List.filter_sublist.map _).nodup ih⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h
    exact (of_decide_eq_true (List.mem_filter.mp hq).2) e

theorem selectFirst_eq_self {α β : Type} [DecidableEq α] {ms : List (α × β)} (h : (names ms).Nodup) :
    selectFirst ms = ms := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [selectFirst, ih h.2, List.filter_eq_self.mpr]
    exact fun q hq => decide_eq_true fun e => h.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hq)

theorem selectLast_sublist {α β : Type} [DecidableEq α] (ms : List (α × β)) : (selectLast ms).Sublist ms := by
  induction ms with
  | nil => exact .slnil
  | cons q ms ih =>
    unfold selectLast
    split
    · exact .cons _ ih
    · exact .cons_cons _ ih

theorem mem_of_mem_selectLast {α β : Type} [DecidableEq α] {ms : List (α × β)} {p : α × β}
    (h : p ∈ selectLast ms) : p ∈ ms :=
  (selectLast_sublist ms).mem h

theorem nodup_names_selectLast {α β : Type} [DecidableEq α] (ms : List (α × β)) :
    (names (selectLast ms)).Nodup := by
  induction ms with
  | nil => exact List.nodup_nil
  | cons p ms ih =>
    unfold selectLast
    split
    · exact ih
    · rename_i hnot
      rw [names, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnot ?_, ih⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨q, mem_of_mem_selectLast hq, hq1⟩

theorem selectLast_eq_self {α β : Type} [DecidableEq α] {ms : List (α × β)} (h : (names ms).Nodup) :
    selectLast ms = ms := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [selectLast, ih h.2]
    exact ite_eq_right h.1

/-- `selectLast` keeps, for each name, the value of the last member with that name, which is the first
when the members are read in reverse. -/
theorem lookup_selectLast (ms : List (List Char × Value)) (k : List Char) :
    lookup (selectLast ms) k = lookup ms.reverse k := by
  induction ms with
  | nil => rfl
  | cons p ms ih =>
    rw [List.reverse_cons, lookup_append, ← ih, selectLast]
    split
    · rename_i h
      cases hk : lookup (selectLast ms) k with
      | some v => rfl
      | none =>
        rw [ih, lookup_eq_none_iff, names, List.map_reverse, List.mem_reverse] at hk
        have hne : p.1 ≠ k := fun e => hk (e ▸ h)
        rw [lookup_cons, ite_eq_right hne]
        rfl
    · rename_i h
      rw [lookup_cons]
      split
      · rename_i e
        have hk : lookup (selectLast ms) k = none := by
          rw [ih, lookup_eq_none_iff, names, List.map_reverse, List.mem_reverse]
          exact e ▸ h
        rw [hk, lookup_cons, ite_eq_left e]
        rfl
      · rename_i e
        rw [lookup_cons, ite_eq_right e]
        exact Option.or_none.symm

end Value

/-! ## The value under a policy

What `Content.value?` gives for each kind of content, as equivalences. -/

theorem mapM_id_eq_some_iff {l : List (Option Char)} {s : List Char} :
    l.mapM id = some s ↔ l = s.map some := by
  induction l generalizing s with
  | nil => cases s <;> simp
  | cons a l ih =>
    rw [List.mapM_cons]
    cases a with
    | none => cases s <;> simp
    | some c =>
      cases h : l.mapM id with
      | none =>
        have hne (t : List Char) : l ≠ t.map some := fun e => by rw [ih.mpr e] at h; cases h
        cases s <;> simp [hne]
      | some t =>
        obtain rfl := ih.mp h
        have hinj (t' : List Char) : t.map some = t'.map some ↔ t = t' :=
          List.map_inj_right fun _ _ => Option.some.inj
        cases s <;> simp [hinj]

/-- A string is accepted by `reject` exactly when it is the encoding of a sequence of characters, which
is then its value. -/
theorem LoneSurrogates.reject_apply_iff {us : List UInt16} {s : List Char} :
    reject.apply us = some s ↔ us = utf16String s :=
  mapM_id_eq_some_iff.trans characters_eq_map_some_iff

/-- A string without lone surrogates is read as the characters that it encodes, under every
policy. -/
theorem LoneSurrogates.apply_utf16String (r : LoneSurrogates) (s : List Char) :
    r.apply (utf16String s) = some s := by
  cases r with
  | reject => exact reject_apply_iff.mpr rfl
  | replace =>
    rw [apply, characters_utf16String, List.map_map]
    exact congrArg some (List.map_id s)

/-- The comparison of code units (§8.3), for two strings that `reject` accepts, is the comparison of
their characters. -/
theorem LoneSurrogates.sameUnits_iff_of_reject {us vs : List UInt16} {s t : List Char}
    (hs : reject.apply us = some s) (ht : reject.apply vs = some t) :
    sameUnits us vs = true ↔ s = t := by
  rw [reject_apply_iff.mp hs, reject_apply_iff.mp ht, sameUnits_utf16String]

theorem RepeatedNames.apply_of_nodup {α β : Type} [DecidableEq α] (r : RepeatedNames) {ms : List (α × β)}
    (h : (names ms).Nodup) : r.apply ms = some ms := by
  cases r with
  | reject => exact ite_eq_left h
  | keepFirst => exact congrArg some (Value.selectFirst_eq_self h)
  | keepLast => exact congrArg some (Value.selectLast_eq_self h)

theorem RepeatedNames.reject_apply_iff {α β : Type} [DecidableEq α] {ms ms' : List (α × β)} :
    reject.apply ms = some ms' ↔ ms = ms' ∧ (names ms').Nodup := by
  rw [apply]
  split
  · rename_i h
    exact ⟨fun e => by cases e; exact ⟨rfl, h⟩, fun ⟨e, _⟩ => congrArg some e⟩
  · rename_i h
    exact ⟨fun e => (nomatch e), fun ⟨e, h'⟩ => absurd (e ▸ h') h⟩

theorem RepeatedNames.apply_nodup {α β : Type} [DecidableEq α] {r : RepeatedNames}
    {ms ms' : List (α × β)} (h : r.apply ms = some ms') : (names ms').Nodup ∧ ∀ p ∈ ms', p ∈ ms := by
  cases r with
  | reject =>
    obtain ⟨rfl, h⟩ := reject_apply_iff.mp h
    exact ⟨h, fun _ hp => hp⟩
  | keepFirst =>
    cases h
    exact ⟨Value.nodup_names_selectFirst _, fun _ => Value.mem_of_mem_selectFirst⟩
  | keepLast =>
    cases h
    exact ⟨Value.nodup_names_selectLast _, fun _ => Value.mem_of_mem_selectLast⟩

theorem RepeatedNames.apply_sublist {α β : Type} [DecidableEq α] {r : RepeatedNames} {ms ms' : List (α × β)}
    (h : r.apply ms = some ms') : ms'.Sublist ms := by
  cases r with
  | reject => exact (reject_apply_iff.mp h).1 ▸ List.Sublist.refl _
  | keepFirst => cases h; exact Value.selectFirst_sublist _
  | keepLast => cases h; exact Value.selectLast_sublist _

namespace Content

theorem loneSurrogates_of_agree {r r' : LoneSurrogates} (h : r = .reject ∨ r = r')
    {us : List UInt16} {s : List Char} (hs : r.apply us = some s) : r'.apply us = some s := by
  rcases h with rfl | rfl
  · rw [LoneSurrogates.reject_apply_iff.mp hs]
    exact r'.apply_utf16String s
  · exact hs

theorem loneSurrogates_total {r : LoneSurrogates} (h : r ≠ .reject) (us : List UInt16) :
    ∃ s, r.apply us = some s := by
  cases r with
  | reject => exact absurd rfl h
  | replace => exact ⟨_, rfl⟩

theorem repeatedNames_total {r : RepeatedNames} (h : r ≠ .reject)
    (ms : List (List Char × Value)) : ∃ ms', r.apply ms = some ms' := by
  cases r with
  | reject => exact absurd rfl h
  | keepFirst | keepLast => exact ⟨_, rfl⟩

theorem value?_string_iff {p : Policy} {us : List UInt16} {v : Value} :
    (string us).value? p = some v ↔ ∃ s, p.loneSurrogates.apply us = some s ∧ v = .string s := by
  simp only [value?, Option.map_eq_some_iff, eq_comm (a := v)]

theorem value?_array_iff {p : Policy} {es : List Content} {v : Value} :
    (array es).value? p = some v ↔ ∃ vs, values? p es = some vs ∧ v = .array vs := by
  simp only [value?, Option.map_eq_some_iff, eq_comm (a := v)]

theorem value?_object_iff {p : Policy} {ms : List (List UInt16 × Content)} {v : Value} :
    (object ms).value? p = some v ↔ ∃ ms₁ ms₂, members? p ms = some ms₁ ∧
      p.repeatedNames.apply ms₁ = some ms₂ ∧ v = .object ms₂ := by
  simp only [value?, Option.map_eq_some_iff, Option.bind_eq_some_iff, eq_comm (a := v)]
  exact ⟨fun ⟨b, ⟨a, h₁, h₂⟩, h₃⟩ => ⟨a, b, h₁, h₂, h₃⟩,
    fun ⟨a, b, h₁, h₂, h₃⟩ => ⟨b, ⟨a, h₁, h₂⟩, h₃⟩⟩

theorem values?_nil_iff {p : Policy} {vs : List Value} : values? p [] = some vs ↔ vs = [] := by
  simp only [values?, Option.some.injEq, eq_comm]

theorem values?_cons_iff {p : Policy} {c : Content} {es : List Content} {vs : List Value} :
    values? p (c :: es) = some vs ↔
      ∃ v vs', c.value? p = some v ∧ values? p es = some vs' ∧ vs = v :: vs' := by
  rw [values?]
  cases c.value? p <;> cases values? p es <;> simp [eq_comm]

theorem members?_nil_iff {p : Policy} {ms : List (List Char × Value)} :
    members? p [] = some ms ↔ ms = [] := by
  simp only [members?, Option.some.injEq, eq_comm]

theorem members?_cons_iff {p : Policy} {k : List UInt16} {c : Content}
    {ms : List (List UInt16 × Content)} {ms' : List (List Char × Value)} :
    members? p ((k, c) :: ms) = some ms' ↔ ∃ s v ms'', p.loneSurrogates.apply k = some s ∧
      c.value? p = some v ∧ members? p ms = some ms'' ∧ ms' = (s, v) :: ms'' := by
  rw [members?]
  cases p.loneSurrogates.apply k <;> cases c.value? p <;> cases members? p ms <;> simp [eq_comm]

/-! ### The choice of policy matters only where there is something to decide -/

mutual

/-- If a policy that rejects lone surrogates, or repeated names, or both, gives a value to a content,
then a policy with any other choice in its place gives the same value. -/
theorem value?_of_agree {p q : Policy}
    (hs : p.loneSurrogates = .reject ∨ p.loneSurrogates = q.loneSurrogates)
    (hn : p.repeatedNames = .reject ∨ p.repeatedNames = q.repeatedNames) :
    ∀ {c : Content} {v : Value}, c.value? p = some v → c.value? q = some v
  | .null, _, h => h
  | .bool _, _, h => h
  | .number _, _, h => h
  | .string _, _, h => by
    obtain ⟨s, h', rfl⟩ := value?_string_iff.mp h
    exact value?_string_iff.mpr ⟨s, loneSurrogates_of_agree hs h', rfl⟩
  | .array _, _, h => by
    obtain ⟨vs, h', rfl⟩ := value?_array_iff.mp h
    exact value?_array_iff.mpr ⟨vs, values?_of_agree hs hn h', rfl⟩
  | .object _, _, h => by
    obtain ⟨ms₁, ms₂, h₁, h₂, rfl⟩ := value?_object_iff.mp h
    refine value?_object_iff.mpr ⟨ms₁, ms₂, members?_of_agree hs hn h₁, ?_, rfl⟩
    rcases hn with hn | hn
    · rw [hn] at h₂
      obtain ⟨rfl, hnd⟩ := RepeatedNames.reject_apply_iff.mp h₂
      exact RepeatedNames.apply_of_nodup _ hnd
    · rwa [← hn]

theorem values?_of_agree {p q : Policy}
    (hs : p.loneSurrogates = .reject ∨ p.loneSurrogates = q.loneSurrogates)
    (hn : p.repeatedNames = .reject ∨ p.repeatedNames = q.repeatedNames) :
    ∀ {es : List Content} {vs : List Value}, values? p es = some vs → values? q es = some vs
  | [], _, h => h
  | _ :: _, _, h => by
    obtain ⟨v, vs, h₁, h₂, rfl⟩ := values?_cons_iff.mp h
    exact values?_cons_iff.mpr ⟨v, vs, value?_of_agree hs hn h₁, values?_of_agree hs hn h₂, rfl⟩

theorem members?_of_agree {p q : Policy}
    (hs : p.loneSurrogates = .reject ∨ p.loneSurrogates = q.loneSurrogates)
    (hn : p.repeatedNames = .reject ∨ p.repeatedNames = q.repeatedNames) :
    ∀ {ms : List (List UInt16 × Content)} {ms' : List (List Char × Value)},
      members? p ms = some ms' → members? q ms = some ms'
  | [], _, h => h
  | (_, _) :: _, _, h => by
    obtain ⟨s, v, ms', h₀, h₁, h₂, rfl⟩ := members?_cons_iff.mp h
    exact members?_cons_iff.mpr ⟨s, v, ms', loneSurrogates_of_agree hs h₀,
      value?_of_agree hs hn h₁, members?_of_agree hs hn h₂, rfl⟩

end

/-- **A content to which the strict policy gives a value has that value under every policy.** -/
theorem value?_of_strict (p : Policy) {c : Content} {v : Value} (h : c.value? .strict = some v) :
    c.value? p = some v :=
  value?_of_agree (.inl rfl) (.inl rfl) h

/-! ### A policy that rejects nothing -/

mutual

theorem exists_value? {p : Policy} (hs : p.loneSurrogates ≠ .reject)
    (hn : p.repeatedNames ≠ .reject) : ∀ c : Content, ∃ v, c.value? p = some v
  | .null => ⟨_, rfl⟩
  | .bool _ => ⟨_, rfl⟩
  | .number _ => ⟨_, rfl⟩
  | .string us =>
    let ⟨s, h⟩ := loneSurrogates_total hs us
    ⟨_, value?_string_iff.mpr ⟨s, h, rfl⟩⟩
  | .array es =>
    let ⟨vs, h⟩ := exists_values? hs hn es
    ⟨_, value?_array_iff.mpr ⟨vs, h, rfl⟩⟩
  | .object ms =>
    let ⟨ms₁, h₁⟩ := exists_members? hs hn ms
    let ⟨ms₂, h₂⟩ := repeatedNames_total hn ms₁
    ⟨_, value?_object_iff.mpr ⟨ms₁, ms₂, h₁, h₂, rfl⟩⟩

theorem exists_values? {p : Policy} (hs : p.loneSurrogates ≠ .reject)
    (hn : p.repeatedNames ≠ .reject) : ∀ es : List Content, ∃ vs, values? p es = some vs
  | [] => ⟨_, rfl⟩
  | c :: es =>
    let ⟨v, h₁⟩ := exists_value? hs hn c
    let ⟨vs, h₂⟩ := exists_values? hs hn es
    ⟨_, values?_cons_iff.mpr ⟨v, vs, h₁, h₂, rfl⟩⟩

theorem exists_members? {p : Policy} (hs : p.loneSurrogates ≠ .reject)
    (hn : p.repeatedNames ≠ .reject) :
    ∀ ms : List (List UInt16 × Content), ∃ ms', members? p ms = some ms'
  | [] => ⟨_, rfl⟩
  | (k, c) :: ms =>
    let ⟨s, h₀⟩ := loneSurrogates_total hs k
    let ⟨v, h₁⟩ := exists_value? hs hn c
    let ⟨ms', h₂⟩ := exists_members? hs hn ms
    ⟨_, members?_cons_iff.mpr ⟨s, v, ms', h₀, h₁, h₂, rfl⟩⟩

end

/-! ### The names of a value are distinct -/

mutual

/-- Under every policy the names within every object of a value are pairwise distinct. -/
theorem value?_namesDistinct {p : Policy} : ∀ {c : Content} {v : Value},
    c.value? p = some v → v.NamesDistinct
  | .null, _, h => by cases h; exact .null
  | .bool _, _, h => by cases h; exact .bool _
  | .number _, _, h => by cases h; exact .number _
  | .string _, _, h => by
    obtain ⟨_, -, rfl⟩ := value?_string_iff.mp h
    exact .string _
  | .array _, _, h => by
    obtain ⟨_, h', rfl⟩ := value?_array_iff.mp h
    exact .array (values?_namesDistinct h')
  | .object _, _, h => by
    obtain ⟨_, _, h₁, h₂, rfl⟩ := value?_object_iff.mp h
    obtain ⟨hnd, hsub⟩ := RepeatedNames.apply_nodup h₂
    exact .object hnd fun m hm => members?_namesDistinct h₁ m (hsub m hm)

theorem values?_namesDistinct {p : Policy} : ∀ {es : List Content} {vs : List Value},
    values? p es = some vs → ∀ v ∈ vs, v.NamesDistinct
  | [], _, h => by cases h; exact fun _ hv => nomatch hv
  | _ :: _, _, h => by
    obtain ⟨_, _, h₁, h₂, rfl⟩ := values?_cons_iff.mp h
    exact List.forall_mem_cons.mpr ⟨value?_namesDistinct h₁, values?_namesDistinct h₂⟩

theorem members?_namesDistinct {p : Policy} : ∀ {ms : List (List UInt16 × Content)}
    {ms' : List (List Char × Value)}, members? p ms = some ms' → ∀ m ∈ ms', m.2.NamesDistinct
  | [], _, h => by cases h; exact fun _ hm => nomatch hm
  | (_, _) :: _, _, h => by
    obtain ⟨_, _, _, -, h₁, h₂, rfl⟩ := members?_cons_iff.mp h
    exact List.forall_mem_cons.mpr ⟨value?_namesDistinct h₁, members?_namesDistinct h₂⟩

end

end Content

/-- Every value that a JSON text has, under whatever policy, has distinct names. -/
theorem HasValue.namesDistinct {p : Policy} {cs : List Char} {v : Value}
    (h : HasValue p cs v) : v.NamesDistinct :=
  let ⟨_, _, hv⟩ := h
  Content.value?_namesDistinct hv

/-- **On a text that has a value in the strict reading all policies agree.** If all strings "are
composed entirely of Unicode characters [UNICODE] (however escaped)" (§8.2) and the names within each
object "are all unique" (§4), then the choice of policy has no effect. -/
theorem StrictText.hasValue {cs : List Char} {v : Value} (h : StrictText cs v)
    (p : Policy) : HasValue p cs v :=
  h.imp fun _ => .imp_right (Content.value?_of_strict p)

/-- A policy that rejects nothing gives a value to every JSON text. -/
theorem isJsonText_iff_exists_hasValue {p : Policy} (hs : p.loneSurrogates ≠ .reject)
    (hn : p.repeatedNames ≠ .reject) {cs : List Char} :
    IsJsonText cs ↔ ∃ v, HasValue p cs v :=
  ⟨fun ⟨c, h⟩ => (c.exists_value? hs hn).imp fun _ hv => ⟨c, h, hv⟩, fun ⟨_, h⟩ => h.isJsonText⟩

/-! ## The strict reading -/

mutual

theorem Content.eq_content_of_value? : ∀ {c : Content} {v : Value},
    c.value? .strict = some v → c = v.content
  | .null, _, h => by cases h; rfl
  | .bool _, _, h => by cases h; rfl
  | .number _, _, h => by cases h; rfl
  | .string _, _, h => by
    obtain ⟨_, h', rfl⟩ := value?_string_iff.mp h
    rw [LoneSurrogates.reject_apply_iff.mp h', Value.content]
  | .array _, _, h => by
    obtain ⟨_, h', rfl⟩ := value?_array_iff.mp h
    rw [Content.eq_contents_of_values? h', Value.content]
  | .object _, _, h => by
    obtain ⟨_, _, h₁, h₂, rfl⟩ := value?_object_iff.mp h
    rw [Content.eq_memberContents_of_members? h₁, (RepeatedNames.reject_apply_iff.mp h₂).1,
      Value.content]

theorem Content.eq_contents_of_values? : ∀ {es : List Content} {vs : List Value},
    values? .strict es = some vs → es = Value.contents vs
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by
    obtain ⟨_, _, h₁, h₂, rfl⟩ := values?_cons_iff.mp h
    rw [Content.eq_content_of_value? h₁, Content.eq_contents_of_values? h₂, Value.contents]

theorem Content.eq_memberContents_of_members? : ∀ {ms : List (List UInt16 × Content)}
    {ms' : List (List Char × Value)}, members? .strict ms = some ms' → ms = Value.memberContents ms'
  | [], _, h => by cases h; rfl
  | (_, _) :: _, _, h => by
    obtain ⟨_, _, _, h₀, h₁, h₂, rfl⟩ := members?_cons_iff.mp h
    rw [LoneSurrogates.reject_apply_iff.mp h₀, Content.eq_content_of_value? h₁,
      Content.eq_memberContents_of_members? h₂, Value.memberContents]

end

theorem Value.values?_contents {p : Policy} {vs : List Value}
    (h : ∀ v ∈ vs, v.content.value? p = some v) : Content.values? p (contents vs) = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.forall_mem_cons.mp h
    exact Content.values?_cons_iff.mpr ⟨v, vs, hv, ih hvs, rfl⟩

theorem Value.members?_memberContents {p : Policy} {ms : List (List Char × Value)}
    (h : ∀ m ∈ ms, m.2.content.value? p = some m.2) :
    Content.members? p (memberContents ms) = some ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := List.forall_mem_cons.mp h
    exact Content.members?_cons_iff.mpr
      ⟨m.1, m.2, ms, LoneSurrogates.apply_utf16String _ _, hm, ih hms, rfl⟩

/-- The content of a value with distinct names has that value under every policy. -/
theorem Value.NamesDistinct.value?_content {v : Value} (h : v.NamesDistinct) (p : Policy) :
    v.content.value? p = some v := by
  induction h with
  | null | bool | number => rfl
  | string s => exact Content.value?_string_iff.mpr ⟨s, LoneSurrogates.apply_utf16String _ _, rfl⟩
  | array _ ih => exact Content.value?_array_iff.mpr ⟨_, Value.values?_contents ih, rfl⟩
  | object hnd _ ih =>
    exact Content.value?_object_iff.mpr
      ⟨_, _, Value.members?_memberContents ih, RepeatedNames.apply_of_nodup _ hnd, rfl⟩

/-- The strict policy is the inverse of `Value.content`: it accepts the contents of the values with
distinct names, and no others. -/
theorem Content.value?_strict_iff {c : Content} {v : Value} :
    c.value? .strict = some v ↔ c = v.content ∧ v.NamesDistinct :=
  ⟨fun h => ⟨eq_content_of_value? h, value?_namesDistinct h⟩, fun ⟨e, h⟩ => e ▸ h.value?_content _⟩

/-- **The strict reading, without reference to a policy.** The strict value of a text is `v` exactly
when the text says `v` itself, with every string in UTF-16 and every member of every object, and the
names of `v` are distinct. -/
theorem strictText_iff {cs : List Char} {v : Value} :
    StrictText cs v ↔ JsonText cs v.content ∧ v.NamesDistinct :=
  ⟨fun ⟨_, h, hv⟩ => by
    obtain ⟨rfl, hnd⟩ := Content.value?_strict_iff.mp hv
    exact ⟨h, hnd⟩, fun ⟨h, hnd⟩ => ⟨_, h, hnd.value?_content _⟩⟩

/-! ## Every content is said by a text, and every value with distinct names is the value of one -/

/-- Every sequence of code units is denoted by some string text: each may be escaped. -/
theorem exists_stringText (us : List UInt16) : ∃ cs, StringText cs us := by
  suffices h : ∃ body, CharsText body us from
    let ⟨body, hb⟩ := h
    ⟨_, body, rfl, hb⟩
  induction us with
  | nil => exact ⟨[], .nil⟩
  | cons u us ih =>
    obtain ⟨body, hb⟩ := ih
    obtain ⟨cs, hcs⟩ := exists_uEscape u.toNat (Nat.le_of_lt_succ u.toNat_lt)
    have := hb.unicode hcs
    rw [UInt16.ofNat_toNat] at this
    exact ⟨cs ++ body, this⟩

theorem isDigit_of_mem_toDigits {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : IsDigit c := by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem IsDigit.isDigit19 {c : Char} (h : IsDigit c) (h0 : c ≠ '0') : IsDigit19 c := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsDigit, IsDigit19, le, ne_eq, ← Char.toNat_inj, Char.reduceToNat] at *
  omega

/-- The decimal digits of a natural number form an `int` production. -/
theorem intText_toDigits (n : Nat) : IntText (Nat.toDigits 10 n) := by
  induction n using Nat.base_induction 10 (by decide) with
  | single k hk =>
    have hd : IsDigit k.digitChar :=
      isDigit_of_mem_toDigits (n := k) (by simp [Nat.toDigits_of_lt_base hk])
    rw [Nat.toDigits_of_lt_base hk]
    by_cases h0 : k.digitChar = '0'
    · rw [h0]
      exact .zero
    · exact .nonzero (hd.isDigit19 h0) fun _ hc => nomatch hc
  | digit k d hd hk ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) hk hd]
    have hval := digitsVal_toDigits k
    generalize Nat.toDigits 10 k = ds at ih hval
    cases ih with
    | zero => exact absurd hval.symm (Nat.ne_of_gt hk)
    | nonzero h₁ h₂ =>
      exact .nonzero h₁ fun c hc =>
        (List.mem_append.mp hc).elim (h₂ c) isDigit_of_mem_toDigits

/-- Every decimal `c · 10^e` is denoted by a number text, namely by `ce-X` if `e = -X` is negative
and otherwise by the digits of `c · 10^e` followed by `e-0`. The text has no fraction and no exponent
without minus sign, and so respects any limits. -/
theorem exists_numberText (L : NumberLimits) (d : Decimal) : ∃ cs, NumberText L cs d := by
  refine ⟨_, .mk (decide (d.coefficient < 0))
    (Nat.toDigits 10 (d.coefficient.natAbs * 10 ^ d.exponent.toNat)) [] []
    ('e' :: '-' :: Nat.toDigits 10 (-d.exponent).toNat)
    (-(digitsVal (Nat.toDigits 10 (-d.exponent).toNat) : Int)) d
    (intText_toDigits _) (.inl ⟨rfl, rfl⟩)
    (.inr (.minus (.inl rfl) Nat.toDigits_ne_nil fun _ hc => isDigit_of_mem_toDigits hc))
    (fun _ _ => Nat.zero_le _) (fun h _ _ => by omega) ?_⟩
  have hc : (if decide (d.coefficient < 0) then -1 else 1) * ((d.coefficient.natAbs : Nat) : Rat) =
      d.coefficient := by
    rw [← Rat.intCast_natCast]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
    · rw [Int.ofNat_natAbs_of_nonpos (by omega), Rat.intCast_neg]
      grind
    · rw [Int.natAbs_of_nonneg (by omega), Rat.one_mul]
  have he : (10 : Rat) ^ d.exponent =
      (10 : Rat) ^ d.exponent.toNat * (10 : Rat) ^ (-((-d.exponent).toNat : Int)) := by
    rw [← Rat.zpow_natCast, ← Decimal.ten_zpow_add]
    congr 1
    omega
  simp only [numeralValue, digitsVal_toDigits, Decimal.toRat]
  rw [← hc, he]
  push_cast
  simp only [digitsVal_nil, List.length_nil]
  grind

/-- Negative zero: the text `-0` denotes the number 0, which is also what `0` denotes. -/
theorem numberText_negZero {L : NumberLimits} {d : Decimal} :
    NumberText L ['-', '0'] d ↔ d = { coefficient := 0, exponent := 0 } := by
  have h : NumberText L ['-', '0'] { coefficient := 0, exponent := 0 } :=
    .ofParts true ['0'] [] [] [] 0 .zero (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

theorem exists_elementsText {L : NumberLimits} : ∀ {es : List Content}, es ≠ [] →
    (∀ c ∈ es, ∃ cs, ValueText L cs c) → ∃ cs, ElementsText L cs es
  | [], hne, _ => absurd rfl hne
  | [c], _, h =>
    let ⟨cs, hc⟩ := h c List.mem_cons_self
    ⟨cs, .single hc⟩
  | c :: _ :: _, _, h =>
    let ⟨_, hc⟩ := h c List.mem_cons_self
    let ⟨_, hes⟩ := exists_elementsText (List.cons_ne_nil _ _)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨_, .cons hc (.of_char _) hes⟩

theorem exists_memberText {L : NumberLimits} {m : List UInt16 × Content}
    (h : ∃ cs, ValueText L cs m.2) : ∃ cs, MemberText L cs m :=
  let ⟨_, hc⟩ := h
  let ⟨_, hk⟩ := exists_stringText m.1
  ⟨_, .mk hk (.of_char _) hc⟩

theorem exists_membersText {L : NumberLimits} : ∀ {ms : List (List UInt16 × Content)},
    ms ≠ [] → (∀ m ∈ ms, ∃ cs, ValueText L cs m.2) → ∃ cs, MembersText L cs ms
  | [], hne, _ => absurd rfl hne
  | [m], _, h =>
    let ⟨_, hm⟩ := exists_memberText (h m List.mem_cons_self)
    ⟨_, .single hm⟩
  | m :: _ :: _, _, h =>
    let ⟨_, hm⟩ := exists_memberText (h m List.mem_cons_self)
    let ⟨_, hms⟩ := exists_membersText (List.cons_ne_nil _ _)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨_, .cons hm (.of_char _) hms⟩

theorem Content.exists_valueText (L : NumberLimits) (c : Content) : ∃ cs, ValueText L cs c := by
  induction c using Content.inductionOn with
  | null => exact ⟨_, .null_⟩
  | bool b =>
    cases b with
    | false => exact ⟨_, .false_⟩
    | true => exact ⟨_, .true_⟩
  | number d => exact (exists_numberText L d).imp fun _ => .number
  | string us => exact (exists_stringText us).imp fun _ => .string
  | array es ih =>
    by_cases hne : es = []
    · subst hne
      exact ⟨_, .array (.empty (.of_char _) (.of_char _))⟩
    · obtain ⟨_, hes⟩ := exists_elementsText hne ih
      exact ⟨_, .array (.elements (.of_char _) hes (.of_char _))⟩
  | object ms ih =>
    by_cases hne : ms = []
    · subst hne
      exact ⟨_, .object (.empty (.of_char _) (.of_char _))⟩
    · obtain ⟨_, hms⟩ := exists_membersText hne ih
      exact ⟨_, .object (.members (.of_char _) hms (.of_char _))⟩

/-- Every content is said by some JSON text within any limits on the way in which numbers are written. -/
theorem Content.exists_jsonTextWithin (L : NumberLimits) (c : Content) : ∃ cs, JsonTextWithin L cs c :=
  let ⟨cs, h⟩ := c.exists_valueText L
  ⟨cs, [], cs, [], Ws.nil, Ws.nil, (List.append_nil cs).symm, h⟩

/-- **Every content is said by some JSON text.** With `JsonText.unique` this makes `JsonText` a function from the
JSON texts onto the type `Content`. The numbers can be written without a fraction and without a positive exponent
(`Content.exists_jsonText_within`, in `JsonSpec.Proofs.Numerals`). -/
theorem Content.exists_jsonText (c : Content) : ∃ cs, JsonText cs c :=
  (c.exists_jsonTextWithin .none).imp fun _ => JsonTextWithin.jsonText

/-- **The values that JSON texts have.** Under any policy, a value is that of some
JSON text exactly when the names within each of its objects are pairwise distinct. -/
theorem exists_hasValue_iff (p : Policy) (v : Value) :
    (∃ cs, HasValue p cs v) ↔ v.NamesDistinct :=
  ⟨fun ⟨_, h⟩ => h.namesDistinct,
    fun h => (v.content.exists_jsonText).imp fun _ hc => ⟨_, hc, h.value?_content p⟩⟩

/-- The same within any limits on the way in which numbers are written. -/
theorem exists_hasValueWithin_iff (p : Policy) (L : NumberLimits) (v : Value) :
    (∃ cs, HasValueWithin p L cs v) ↔ v.NamesDistinct :=
  ⟨fun ⟨_, h⟩ => h.hasValue.namesDistinct,
    fun h => (v.content.exists_jsonTextWithin L).imp fun _ hc => ⟨_, hc, h.value?_content p⟩⟩

end JsonSpec
