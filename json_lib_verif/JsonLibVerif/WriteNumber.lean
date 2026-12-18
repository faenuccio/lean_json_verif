/-
# The text of a number

`pushNumber_toList`: what is appended for a number is `numberText`. `numberText_matches`: this is a number of the
grammar, and denotes exactly the number written.
-/
module

public import JsonLibVerif.Digits
public import JsonLib.Internal.Write
public import JsonSpec.Proofs.Properties

public section

namespace JsonLib.Internal

open JsonSpec

/-! ## Digits -/

theorem toDigits_digits {n : Nat} : ∀ c ∈ Nat.toDigits 10 n, IsDigit c := fun _ h => isDigit_of_mem_toDigits h

theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  rw [digitsVal_eq_ofDigitChars, Nat.ofDigitChars_ten_toDigits]

/-- Digits are determined by their number and what they denote. -/
theorem digits_ext : ∀ {a b : List Char}, (∀ c ∈ a, IsDigit c) → (∀ c ∈ b, IsDigit c) → a.length = b.length →
    digitsVal a = digitsVal b → a = b
  | [], [], _, _, _, _ => rfl
  | c :: a, d :: b, ha, hb, hl, hv => by
    have ha' := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hb' := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hl : a.length = b.length := by simpa using hl
    rw [digitsVal_cons, digitsVal_cons, hl] at hv
    have h1 := digitsVal_lt ha'
    have h2 := digitsVal_lt hb'
    rw [hl] at h1
    have hc := digit_toNat (ha c List.mem_cons_self)
    have hd := digit_toNat (hb d List.mem_cons_self)
    have e : digitVal c = digitVal d := by
      have h := congrArg (· / 10 ^ b.length) hv
      simp only [Nat.mul_comm _ (10 ^ b.length), Nat.mul_add_div (Nat.pow_pos (n := b.length) (by decide : 0 < 10)),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero] at h
      exact h
    rw [e] at hv
    rw [digits_ext ha' hb' hl (by omega)]
    rw [digit_val, digit_val] at e
    rw [Char.toNat_inj.1 (by omega : c.toNat = d.toNat)]

theorem length_toDigits_le {n k : Nat} (h : 0 < k) : (Nat.toDigits 10 n).length ≤ k ↔ n < 10 ^ k :=
  Nat.length_toDigits_le_iff (by decide) h

/-- `n` with at least `w` digits. -/
@[expose] def padded (w n : Nat) : List Char :=
  List.replicate (w - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n

theorem padded_digits {w n : Nat} : ∀ c ∈ padded w n, IsDigit c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rw [List.eq_of_mem_replicate hc]; decide
  · exact toDigits_digits c hc

theorem padded_val {w n : Nat} : digitsVal (padded w n) = n := by
  rw [padded, digitsVal_append, digitsVal_toDigits, digitsVal_zeros fun c hc => List.eq_of_mem_replicate hc]; simp

theorem padded_length {w n : Nat} (hw : 0 < w) (h : n < 10 ^ w) : (padded w n).length = w := by
  have := (length_toDigits_le hw).2 h
  rw [padded, List.length_append, List.length_replicate]; omega

theorem padded_split {w n : Nat} (hw : 0 < w) (h : n < 10 ^ (2 * w)) :
    padded (2 * w) n = padded w (n / 10 ^ w) ++ padded w (n % 10 ^ w) := by
  have hp : 0 < 10 ^ w := Nat.pow_pos (by decide)
  have h1 : n / 10 ^ w < 10 ^ w := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.two_mul])
  have h2 := Nat.mod_lt n hp
  refine digits_ext padded_digits (fun c hc => ?_) ?_ ?_
  · rcases List.mem_append.1 hc with hc | hc <;> exact padded_digits c hc
  · rw [List.length_append, padded_length hw h1, padded_length hw h2, padded_length (by omega) h]; omega
  · rw [digitsVal_append, padded_val, padded_val, padded_val, padded_length hw h2, Nat.div_add_mod']

theorem toDigits_split {w n : Nat} (hw : 0 < w) (h : 10 ^ w ≤ n) :
    Nat.toDigits 10 n = Nat.toDigits 10 (n / 10 ^ w) ++ padded w (n % 10 ^ w) := by
  have hp : 0 < 10 ^ w := Nat.pow_pos (by decide)
  have h2 := Nat.mod_lt n hp
  have hq : 0 < n / 10 ^ w := Nat.div_pos h hp
  have hlq : 0 < (Nat.toDigits 10 (n / 10 ^ w)).length := Nat.length_toDigits_pos
  refine digits_ext toDigits_digits (fun c hc => ?_) ?_ ?_
  · rcases List.mem_append.1 hc with hc | hc
    · exact toDigits_digits c hc
    · exact padded_digits c hc
  · rw [List.length_append, padded_length hw h2]
    have key : ∀ k, 0 < k → ((Nat.toDigits 10 n).length ≤ k + w ↔ (Nat.toDigits 10 (n / 10 ^ w)).length ≤ k) := by
      intro k hk
      rw [length_toDigits_le (by omega), length_toDigits_le hk, Nat.div_lt_iff_lt_mul hp, Nat.pow_add]
    have hlt : w < (Nat.toDigits 10 n).length := by
      rw [← Nat.not_le, length_toDigits_le hw]; omega
    have h1 := (key _ hlq).2 (Nat.le_refl _)
    have h3 := (key ((Nat.toDigits 10 n).length - w) (by omega)).1 (by omega)
    omega
  · rw [digitsVal_append, digitsVal_toDigits, digitsVal_toDigits, padded_val, padded_length hw h2, Nat.div_add_mod']

/-! ## By halves -/

theorem repr_toList (n : Nat) : n.repr.toList = Nat.toDigits 10 n := Nat.toList_repr

theorem utf8ByteSize_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 128) : s.utf8ByteSize = s.toList.length := by
  rw [← String.size_toByteArray, show s.toByteArray.size = s.toByteArray.data.toList.length from Array.length_toList.symm,
    ← utf8String_toList, utf8String_ascii h, List.length_map]

theorem utf8ByteSize_digits {s : String} {n : Nat} (h : s.toList = Nat.toDigits 10 n) :
    s.utf8ByteSize = (Nat.toDigits 10 n).length := by
  rw [utf8ByteSize_ascii, h]
  intro c hc
  rw [h] at hc
  exact digit_ascii (toDigits_digits c hc)

theorem pushMany_toList (c : Char) : ∀ (n : Nat) (out : String),
    (pushMany c n out).toList = out.toList ++ List.replicate n c
  | 0, out => by simp [pushMany]
  | n + 1, out => by rw [pushMany, pushMany_toList c n]; simp [List.replicate_succ]

/-- The powers for two pieces of `w` digits each, and for one piece of `w` digits. -/
theorem Powers.cases' {p : Nat} {ps : List Nat} {w : Nat} (h : Powers (p :: ps) w) : 0 < w ∧ p = 10 ^ w ∧
    ((w = 18 ∧ ps = []) ∨ ∃ v, w = 2 * v ∧ Powers ps v) := by
  have pos : ∀ {ps w}, Powers ps w → 0 < w := by intro ps w h; induction h <;> omega
  refine ⟨pos h, ?_⟩
  generalize e : p :: ps = l at h
  cases h with
  | one => cases e; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | double h => cases e; exact ⟨rfl, .inr ⟨_, rfl, h⟩⟩

theorem Powers.ne_nil {w : Nat} (h : Powers [] w) : False := by
  generalize e : ([] : List Nat) = l at h
  cases h <;> cases e

theorem pushPadded_nil {out : String} {n : Nat} : (pushPadded out n []).toList = out.toList ++ padded 18 n := by
  rw [pushPadded]
  simp only [String.toList_append, pushMany_toList, repr_toList, utf8ByteSize_digits (repr_toList n), padded,
    List.append_assoc]

theorem pushPadded_toList : ∀ {ps : List Nat} {w : Nat}, Powers ps w → ∀ {out : String} {n : Nat}, n < 10 ^ (2 * w) →
    (pushPadded out n ps).toList = out.toList ++ padded (2 * w) n
  | [], _, h, _, _, _ => h.ne_nil.elim
  | p :: ps, w, h, out, n, hn => by
    obtain ⟨hw, hp, hc⟩ := h.cases'
    subst hp
    have h1 : n / 10 ^ w < 10 ^ w := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.two_mul])
    have h2 := Nat.mod_lt n (Nat.pow_pos (n := w) (by decide : 0 < 10))
    rw [pushPadded, padded_split hw hn]
    rcases hc with ⟨rfl, rfl⟩ | ⟨v, rfl, hv⟩
    · rw [pushPadded_nil, pushPadded_nil, List.append_assoc]
    · rw [pushPadded_toList hv h2, pushPadded_toList hv h1, List.append_assoc]

theorem pushHalves_toList : ∀ {ps : List Nat} {w : Nat}, Powers ps w → ∀ {out : String} {n : Nat}, n < 10 ^ (2 * w) →
    (pushHalves out n ps).toList = out.toList ++ Nat.toDigits 10 n
  | [], _, h, _, _, _ => h.ne_nil.elim
  | p :: ps, w, h, out, n, hn => by
    obtain ⟨hw, hp, hc⟩ := h.cases'
    subst hp
    have h1 : n / 10 ^ w < 10 ^ w := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.two_mul])
    have h2 := Nat.mod_lt n (Nat.pow_pos (n := w) (by decide : 0 < 10))
    rw [pushHalves]
    split
    · next h' =>
      rcases hc with ⟨rfl, rfl⟩ | ⟨v, rfl, hv⟩
      · rw [pushHalves, String.toList_append, repr_toList]
      · exact pushHalves_toList hv h'
    · next h' =>
      rw [toDigits_split hw (Nat.le_of_not_lt h')]
      rcases hc with ⟨rfl, rfl⟩ | ⟨v, rfl, hv⟩
      · rw [pushPadded_nil, pushHalves, String.toList_append, repr_toList, List.append_assoc]
      · rw [pushPadded_toList hv h2, pushHalves_toList hv h1, List.append_assoc]

/-- The digits of a number, however long. -/
theorem decimalDigits_toList (n : Nat) : (decimalDigits n).toList = Nat.toDigits 10 n := by
  unfold decimalDigits
  split
  · exact repr_toList n
  · next hn =>
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by decide)
    rw [log2_eq]
    obtain ⟨h, hw⟩ := powers_spec (n := n.log2 / 3 + 1) n.log2 (w := 18) .one rfl
      (by have := Nat.lt_two_pow_self (n := n.log2); omega) rfl
    rw [pushHalves_toList h, String.toList_empty, List.nil_append]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (3 * (n.log2 / 3 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (3 * (n.log2 / 3 + 1)) ≤ 10 ^ (n.log2 / 3 + 1) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) hw)))

theorem decimalDigits_size (n : Nat) : (decimalDigits n).utf8ByteSize = (Nat.toDigits 10 n).length :=
  utf8ByteSize_digits (decimalDigits_toList n)

/-! ## The text -/

/-- `c · 10^(-f)`, with exactly `f` digits after the point. -/
@[expose] def fixedText (c f : Nat) : List Char :=
  if f = 0 then Nat.toDigits 10 c else Nat.toDigits 10 (c / 10 ^ f) ++ '.' :: padded f (c % 10 ^ f)

/-- `c · 10^x` with one digit before the point. -/
@[expose] def scientificText (c : Nat) (x : Int) : List Char :=
  let k := (Nat.toDigits 10 c).length - 1
  let y := x + k
  fixedText c k ++ 'e' :: (if y < 0 then '-' else '+') :: Nat.toDigits 10 y.natAbs

/-- The number `c · 10^(-f)` is less than `10^(-6)`. -/
@[expose] def Tiny (c f : Nat) : Prop := 6 < f ∧ c < 10 ^ (f - 6)

instance (c f : Nat) : Decidable (Tiny c f) := inferInstanceAs (Decidable (_ ∧ _))

@[expose] def signText (neg : Bool) : List Char := if neg then ['-'] else []

/-- The text of a number. It depends on the number only, and on whether it is written as by ECMAScript. -/
@[expose] def numberText (n : JsonNumber) (js : Bool := false) : List Char :=
  signText n.neg ++
    if 0 ≤ n.exp then
      if n.exp ≤ 20 ∧ (js = false ∨ (Nat.toDigits 10 n.coeff).length + n.exp.toNat ≤ 21) then
        Nat.toDigits 10 n.coeff ++ List.replicate n.exp.toNat '0'
      else scientificText n.coeff n.exp
    else if Tiny n.coeff n.exp.natAbs then scientificText n.coeff n.exp
    else fixedText n.coeff n.exp.natAbs

theorem pushFixed_toList (out : String) (c f : Nat) : (pushFixed out c f).toList = out.toList ++ fixedText c f := by
  unfold pushFixed fixedText
  simp only [pow10_eq]
  split
  · rw [String.toList_append, decimalDigits_toList]
  · simp only [String.toList_append, pushMany_toList, String.toList_push, decimalDigits_toList, decimalDigits_size,
      padded, List.append_assoc, List.cons_append, List.nil_append]

theorem pushScientific_toList (out : String) (c : Nat) (x : Int) :
    (pushScientific out c x).toList = out.toList ++ scientificText c x := by
  simp only [pushScientific, scientificText, String.toList_append, pushFixed_toList, decimalDigits_toList,
    decimalDigits_size, List.append_assoc]
  split <;> simp

theorem isTiny_iff {c f : Nat} : isTiny c f = true ↔ Tiny c f := by
  unfold isTiny Tiny
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  split
  · rw [decide_eq_true_eq, pow10_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq, log2_eq]
  refine ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
  have h1 : c < 2 ^ (c.log2 + 1) := Nat.lt_log2_self
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : c.log2 + 1 ≤ f - 6))
    (Nat.pow_le_pow_left (by decide) _))

theorem pushNumber_toList (out : String) (n : JsonNumber) (js : Bool := false) :
    (pushNumber out n js).toList = out.toList ++ numberText n js := by
  have e : (if n.neg then out.push '-' else out).toList = out.toList ++ signText n.neg := by
    unfold signText; split <;> simp
  unfold pushNumber pushParts numberText
  simp only [isTiny_iff, decimalDigits_size]
  generalize (if n.neg then out.push '-' else out) = out' at e ⊢
  repeat' split
  all_goals simp [e, pushFixed_toList, pushScientific_toList, pushMany_toList, decimalDigits_toList]

/-! ## Its meaning -/

theorem toDigits_replicate {c : Nat} (hc : c ≠ 0) : ∀ k, Nat.toDigits 10 c ++ List.replicate k '0' = Nat.toDigits 10 (c * 10 ^ k)
  | 0 => by simp
  | k + 1 => by
    have hp : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide)
    rw [toDigits_split (w := k + 1) (n := c * 10 ^ (k + 1)) (by omega)
      (Nat.le_mul_of_pos_left _ (by omega)), Nat.mul_div_cancel _ hp, Nat.mul_mod_left]
    congr 1
    refine digits_ext (fun c hc => by rw [List.eq_of_mem_replicate hc]; decide) padded_digits ?_ ?_
    · rw [padded_length (by omega) hp, List.length_replicate]
    · rw [padded_val, digitsVal_zeros fun c hc => List.eq_of_mem_replicate hc]

/-- A coefficient with `f` digits after the point, followed by an exponent. -/
theorem fixedText_number {neg : Bool} {c f : Nat} {expPart : List Char} {x : Int} {d : Decimal}
    (hx : (expPart = [] ∧ x = 0) ∨ ExpText expPart x)
    (hd : d.toRat = JsonNumber.sign neg * (c * (10 : Rat) ^ (x - f))) :
    NumberText .none (signText neg ++ fixedText c f ++ expPart) d := by
  unfold fixedText
  split
  · next hf =>
    subst hf
    have := NumberText.mk (L := .none) neg (Nat.toDigits 10 c) [] [] expPart x d (intText_toDigits c) (.inl ⟨rfl, rfl⟩) hx
      (fun _ h => nomatch h) (fun _ _ h => nomatch h) (by
        rw [hd, numeralValue, digitsVal_toDigits]
        simp only [digitsVal, List.foldl_nil, JsonNumber.sign, Int.natCast_zero, Int.sub_zero, List.length_nil]
        grind)
    simpa [signText] using this
  · next hf =>
    have hp : 0 < 10 ^ f := Nat.pow_pos (by decide)
    have hl := padded_length (Nat.pos_of_ne_zero hf) (Nat.mod_lt c hp)
    have := NumberText.mk (L := .none) neg (Nat.toDigits 10 (c / 10 ^ f)) ('.' :: padded f (c % 10 ^ f))
      (padded f (c % 10 ^ f)) expPart x d (intText_toDigits _)
      (.inr ⟨rfl, fun h => hf (by rw [← hl, h]; rfl), padded_digits⟩) hx
      (fun _ h => nomatch h) (fun _ _ h => nomatch h) (by
        have e : (c : Rat) = ((c / 10 ^ f : Nat) : Rat) * (10 : Rat) ^ f + ((c % 10 ^ f : Nat) : Rat) := by
          exact_mod_cast congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod' c (10 ^ f)).symm
        have hz : (10 : Rat) ^ f ≠ 0 := by rw [← Rat.zpow_natCast]; exact Decimal.ten_zpow_ne_zero _
        rw [hd, numeralValue, digitsVal_toDigits, padded_val, hl, Int.sub_eq_add_neg, Decimal.ten_zpow_add,
          Rat.zpow_neg, Rat.zpow_natCast, e]
        unfold JsonNumber.sign
        generalize ((c / 10 ^ f : Nat) : Rat) = a
        generalize ((c % 10 ^ f : Nat) : Rat) = b
        generalize (10 : Rat) ^ f = p at hz ⊢
        generalize (10 : Rat) ^ x = q
        grind)
    simpa [signText] using this

theorem scientificText_number {neg : Bool} {c : Nat} {x : Int} {d : Decimal}
    (hd : d.toRat = JsonNumber.sign neg * (c * (10 : Rat) ^ x)) :
    NumberText .none (signText neg ++ scientificText c x) d := by
  unfold scientificText
  simp only
  rw [← List.append_assoc]
  generalize hk : (Nat.toDigits 10 c).length - 1 = k
  have hne : ∀ n, Nat.toDigits 10 n ≠ [] := fun n => List.ne_nil_of_length_pos Nat.length_toDigits_pos
  refine fixedText_number (x := x + k) (.inr ?_) (by rw [hd]; congr 3; omega)
  split
  · have := ExpText.minus (e := 'e') (.inl rfl) (hne (x + k).natAbs) toDigits_digits
    rw [digitsVal_toDigits] at this
    rw [show -((x + k).natAbs : Int) = x + k by omega] at this
    exact this
  · have := ExpText.plus (e := 'e') (.inl rfl) (hne (x + k).natAbs) toDigits_digits
    rw [digitsVal_toDigits] at this
    rw [show ((x + k).natAbs : Int) = x + k by omega] at this
    exact this

/-- **The text of a number denotes exactly this number.** -/
theorem numberText_numberText (n : JsonNumber) (js : Bool := false) : NumberText .none (numberText n js) n.decimal := by
  have hd := n.toRat_sign
  unfold numberText
  split
  · next h0 =>
    split
    · by_cases hc : n.coeff = 0
      · have hr := n.reduced
        have he : n.exp = 0 := by omega
        have := fixedText_number (neg := n.neg) (c := n.coeff) (f := 0) (expPart := []) (x := 0) (d := n.decimal)
          (.inl ⟨rfl, rfl⟩) (by rw [hd, he]; rfl)
        simpa [fixedText, he] using this
      · have := fixedText_number (neg := n.neg) (c := n.coeff * 10 ^ n.exp.toNat) (f := 0) (expPart := []) (x := 0)
          (d := n.decimal) (.inl ⟨rfl, rfl⟩) (by
            have e : (10 : Rat) ^ n.exp = (10 : Rat) ^ n.exp.toNat := by
              rw [← Rat.zpow_natCast, Int.toNat_of_nonneg h0]
            rw [hd, e]; push_cast; simp)
        rw [toDigits_replicate hc]
        simpa [fixedText] using this
    · exact scientificText_number hd
  · split
    · exact scientificText_number hd
    · have := fixedText_number (neg := n.neg) (c := n.coeff) (f := n.exp.natAbs) (expPart := []) (x := 0) (d := n.decimal)
        (.inl ⟨rfl, rfl⟩) (by rw [hd]; congr 3; omega)
      simpa using this

end JsonLib.Internal
