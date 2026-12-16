/-
# Properties that the specification ought to have

Theorems by which a reader may test the definitions of `JsonSpec.Value`, `JsonSpec.Chars`,
`JsonSpec.Number` and `JsonSpec.Grammar` against expectation.

* A `\uXXXX` escape, or a surrogate pair, denotes the character with the code it states; the
  function `Char.ofNat`, which returns U+0000 for a number that is no scalar value, is never
  applied to such a number (`UEscape.toNat_ofNat`, `toNat_ofNat_surrogateVal`).
* Negative zero is zero (`numberText_negZero`), and every decimal is denoted by some number text
  (`exists_numberText`).
* Whitespace around a text does not change its value (`JsonText.ws_append`).
* The order of the members of an object is immaterial (`Value.equiv_of_perm`).
* The values denoted by JSON texts are exactly those in which the names within every object are
  pairwise distinct (`Value.NamesDistinct`): every denoted value is such (`JsonText.namesDistinct`)
  and every such value is denoted by some text (`exists_jsonText_iff`).

That liberal mode agrees with strict mode on the texts that strict mode admits is proved in
`JsonSpec.Determinacy`.
-/
module

public import JsonSpec.Complete
public import JsonSpec.Weakening

@[expose] public section

namespace JsonSpec

/-! ## Escapes denote the characters they state -/

theorem hexVal_lt {c : Char} (h : IsHexDig c) : hexVal c < 16 := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsHexDig, IsDigit, le, Char.reduceToNat] at h
  simp only [hexVal, le, Char.reduceToNat]
  split
  · omega
  · split <;> omega

theorem UEscape.lt {u : List Char} {n : Nat} (h : UEscape u n) : n < 0x10000 := by
  obtain ⟨a, b, c, d, -, ha, hb, hc, hd, rfl⟩ := h
  have := hexVal_lt ha
  have := hexVal_lt hb
  have := hexVal_lt hc
  have := hexVal_lt hd
  unfold hex4
  omega

theorem toNat_ofNat_of_isValidChar {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  rw [Char.ofNat, dite_eq_left h]
  rfl

/-- In the constructor `CharsText.unicode` the number `n` is a scalar value, so `Char.ofNat n` is
the character with the code `n`. -/
theorem UEscape.toNat_ofNat {u : List Char} {n : Nat} (h : UEscape u n) (hn : ¬ IsSurrogate n) :
    (Char.ofNat n).toNat = n := by
  apply toNat_ofNat_of_isValidChar
  have := h.lt
  unfold IsSurrogate at hn
  unfold Nat.isValidChar
  omega

/-- In the constructor `CharsText.pair` the number `surrogateVal hi lo` is a scalar value outside
the Basic Multilingual Plane, so `Char.ofNat` yields the character with that code. -/
theorem toNat_ofNat_surrogateVal {hi lo : Nat} (hhi : IsHighSurrogate hi)
    (hlo : IsLowSurrogate lo) :
    (Char.ofNat (surrogateVal hi lo)).toNat = surrogateVal hi lo ∧
      0x10000 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 0x10FFFF := by
  have h : 0x10000 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 0x10FFFF := by
    unfold IsHighSurrogate at hhi
    unfold IsLowSurrogate at hlo
    unfold surrogateVal
    omega
  refine ⟨toNat_ofNat_of_isValidChar ?_, h⟩
  unfold Nat.isValidChar
  omega

/-! ## Whitespace around a text -/

/-- Whitespace before and after a JSON text does not change the value it denotes. -/
theorem JsonText.ws_append {m : Mode} {L : Limits} {cs w w' : List Char} {v : Value} (hw : Ws w)
    (hw' : Ws w') (h : JsonText m L cs v) : JsonText m L (w ++ cs ++ w') v := by
  obtain ⟨w₁, body, w₂, h₁, h₂, rfl, hb⟩ := h
  exact ⟨w ++ w₁, body, w₂ ++ w', JsonSpec.ws_append hw h₁, JsonSpec.ws_append h₂ hw',
    by simp only [List.append_assoc], hb⟩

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

/-- The names within every object of the value, at every depth, are pairwise distinct. -/
inductive NamesDistinct : Value → Prop
  | null : NamesDistinct .null
  | bool (b : Bool) : NamesDistinct (.bool b)
  | number (d : Decimal) : NamesDistinct (.number d)
  | string (s : List Char) : NamesDistinct (.string s)
  | array {vs : List Value} (h : ∀ v ∈ vs, NamesDistinct v) : NamesDistinct (.array vs)
  | object {ms : List (List Char × Value)} (hnd : (names ms).Nodup)
      (h : ∀ p ∈ ms, NamesDistinct p.2) : NamesDistinct (.object ms)

end Value

/-! ### Every denoted value has distinct names -/

theorem Select.nodup {m : Mode} {ms ms' : List (List Char × Value)} (h : Select m ms ms') :
    (names ms').Nodup := by
  cases m with
  | strict => exact h.1 ▸ h.2
  | liberal => exact h.1

theorem Select.subset {m : Mode} {ms ms' : List (List Char × Value)} (h : Select m ms ms') :
    ∀ p ∈ ms', p ∈ ms := by
  cases m with
  | strict => exact fun _ hp => h.1 ▸ hp
  | liberal => exact h.2.1

mutual

theorem ValueText.namesDistinct {m : Mode} {L : Limits} : ∀ {cs : List Char} {v : Value},
    ValueText m L cs v → v.NamesDistinct
  | _, _, .false_ => .bool _
  | _, _, .null_ => .null
  | _, _, .true_ => .bool _
  | _, _, .number _ => .number _
  | _, _, .string _ => .string _
  | _, _, .arrayEmpty .. => .array fun _ hv => nomatch hv
  | _, _, .array _ _ _ _ h => .array (ElementsText.namesDistinct h)
  | _, _, .objectEmpty .. => .object List.nodup_nil fun _ hp => nomatch hp
  | _, _, .object _ _ _ _ h hsel =>
    .object hsel.nodup fun p hp => MembersText.namesDistinct h p (hsel.subset p hp)

theorem ElementsText.namesDistinct {m : Mode} {L : Limits} : ∀ {cs : List Char}
    {vs : List Value}, ElementsText m L cs vs → ∀ v ∈ vs, v.NamesDistinct
  | _, _, .single h => List.forall_mem_singleton.mpr (ValueText.namesDistinct h)
  | _, _, .cons h _ _ ih =>
    List.forall_mem_cons.mpr ⟨ValueText.namesDistinct h, ElementsText.namesDistinct ih⟩

theorem MembersText.namesDistinct {m : Mode} {L : Limits} : ∀ {cs : List Char}
    {ms : List (List Char × Value)}, MembersText m L cs ms → ∀ p ∈ ms, p.2.NamesDistinct
  | _, _, .single _ _ _ h => List.forall_mem_singleton.mpr (ValueText.namesDistinct h)
  | _, _, .cons _ _ _ h _ _ ih =>
    List.forall_mem_cons.mpr ⟨ValueText.namesDistinct h, MembersText.namesDistinct ih⟩

end

/-- Every value denoted by a JSON text, in either mode, has distinct names. -/
theorem JsonText.namesDistinct {m : Mode} {L : Limits} {cs : List Char} {v : Value}
    (h : JsonText m L cs v) : v.NamesDistinct := by
  obtain ⟨_, _, _, _, _, _, hb⟩ := h
  exact hb.namesDistinct

/-! ### Every value with distinct names is denoted by a text -/

/-- Every sequence of characters is denoted by some string text, in both modes. -/
theorem exists_stringText (m : Mode) (t : List Char) : ∃ cs, StringText m cs t := by
  suffices h : ∃ body, CharsText m body t from
    let ⟨body, hb⟩ := h
    ⟨_, body, rfl, hb⟩
  induction t with
  | nil => exact ⟨[], .nil⟩
  | cons c t ih =>
    obtain ⟨body, hb⟩ := ih
    obtain ⟨u, hu⟩ := unicodeEscape_exists c
    exact ⟨u ++ body, hu.cons hb⟩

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
theorem exists_numberText (L : Limits) (d : Decimal) : ∃ cs, NumberText L cs d := by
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
theorem numberText_negZero {L : Limits} {d : Decimal} :
    NumberText L ['-', '0'] d ↔ d = { coefficient := 0, exponent := 0 } := by
  have h : NumberText L ['-', '0'] { coefficient := 0, exponent := 0 } :=
    .ofParts true ['0'] [] [] [] 0 .zero (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  exact ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

theorem exists_elementsText {m : Mode} {L : Limits} : ∀ {vs : List Value}, vs ≠ [] →
    (∀ v ∈ vs, ∃ cs, ValueText m L cs v) → ∃ cs, ElementsText m L cs vs
  | [], hne, _ => absurd rfl hne
  | [v], _, h =>
    let ⟨cs, hv⟩ := h v List.mem_cons_self
    ⟨cs, .single hv⟩
  | v :: _ :: _, _, h =>
    let ⟨_, hv⟩ := h v List.mem_cons_self
    let ⟨_, hvs⟩ := exists_elementsText (List.cons_ne_nil _ _)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨_, .cons hv Ws.nil Ws.nil hvs⟩

theorem exists_membersText {m : Mode} {L : Limits} : ∀ {ms : List (List Char × Value)},
    ms ≠ [] → (∀ p ∈ ms, ∃ cs, ValueText m L cs p.2) → ∃ cs, MembersText m L cs ms
  | [], hne, _ => absurd rfl hne
  | [(k, v)], _, h =>
    let ⟨_, hv⟩ := h (k, v) List.mem_cons_self
    let ⟨_, hk⟩ := exists_stringText m k
    ⟨_, .single hk Ws.nil Ws.nil hv⟩
  | (k, v) :: _ :: _, _, h =>
    let ⟨_, hv⟩ := h (k, v) List.mem_cons_self
    let ⟨_, hk⟩ := exists_stringText m k
    let ⟨_, hms⟩ := exists_membersText (List.cons_ne_nil _ _)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨_, .cons hk Ws.nil Ws.nil hv Ws.nil Ws.nil hms⟩

/-- Every value with distinct names is denoted by some strict text, within any limits. -/
theorem Value.NamesDistinct.exists_valueText (L : Limits) {v : Value} (h : v.NamesDistinct) :
    ∃ cs, ValueText .strict L cs v := by
  induction h with
  | null => exact ⟨_, .null_⟩
  | bool b =>
    cases b with
    | false => exact ⟨_, .false_⟩
    | true => exact ⟨_, .true_⟩
  | number d => exact (exists_numberText L d).imp fun _ => .number
  | string s => exact (exists_stringText .strict s).imp fun _ => .string
  | @array vs _ ih =>
    by_cases hne : vs = []
    · subst hne
      exact ⟨_, .arrayEmpty Ws.nil Ws.nil Ws.nil Ws.nil⟩
    · obtain ⟨_, hvs⟩ := exists_elementsText hne ih
      exact ⟨_, .array Ws.nil Ws.nil Ws.nil Ws.nil hvs⟩
  | @object ms hnd _ ih =>
    by_cases hne : ms = []
    · subst hne
      exact ⟨_, .objectEmpty Ws.nil Ws.nil Ws.nil Ws.nil⟩
    · obtain ⟨_, hms⟩ := exists_membersText hne ih
      exact ⟨_, .object Ws.nil Ws.nil Ws.nil Ws.nil hms ⟨rfl, hnd⟩⟩

/-- **The values that JSON texts denote.** A value is denoted by some JSON text exactly when the
names within each of its objects are pairwise distinct. This holds in either mode and whatever the
limits; in particular a value has a strict text exactly when its names are distinct. -/
theorem exists_jsonText_iff (m : Mode) (L : Limits) (v : Value) :
    (∃ cs, JsonText m L cs v) ↔ v.NamesDistinct := by
  constructor
  · rintro ⟨_, h⟩
    exact h.namesDistinct
  · intro h
    obtain ⟨cs, hcs⟩ := h.exists_valueText L
    have hs : JsonText .strict L cs v :=
      ⟨[], cs, [], Ws.nil, Ws.nil, (List.append_nil cs).symm, hcs⟩
    exact ⟨cs, hs.weaken (by simp [Mode.Le]) (Limits.Weaker.refl L)⟩

end JsonSpec
