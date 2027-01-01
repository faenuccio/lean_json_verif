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

/-- The last `f` digits of `n`, as zeros and then the digits of `n % 10^f`. -/
theorem lastDigits_pad {f : Nat} (n : Nat) (hf : 0 < f) :
    lastDigits n f = List.replicate (f - (Nat.toDigits 10 (n % 10 ^ f)).length) '0' ++ Nat.toDigits 10 (n % 10 ^ f) := by
  rw [← lastDigits_mod, lastDigits_eq hf (Nat.mod_lt _ (Nat.pow_pos (by decide)))]

theorem lastDigits_digits {f n : Nat} : ∀ c ∈ lastDigits n f, IsDigit c := by
  intro c hc
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [List.eq_nil_of_length_eq_zero (lastDigits_length 0 n)] at hc
  rw [lastDigits_pad n hf] at hc
  rcases List.mem_append.1 hc with hc | hc
  · rw [List.eq_of_mem_replicate hc]; decide
  · exact toDigits_digits c hc

theorem lastDigits_val {f n : Nat} : digitsVal (lastDigits n f) = n % 10 ^ f := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [List.eq_nil_of_length_eq_zero (lastDigits_length 0 n), Nat.mod_one]
  rw [lastDigits_pad n hf, digitsVal_append, digitsVal_toDigits, digitsVal_zeros fun c hc => List.eq_of_mem_replicate hc]; simp

theorem utf8ByteSize_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 128) : s.utf8ByteSize = s.toList.length := by
  rw [← String.size_toByteArray, show s.toByteArray.size = s.toByteArray.data.toList.length from Array.length_toList.symm,
    ← utf8String_toList, utf8String_ascii h, List.length_map]

/-! ## The text -/

/-- The last `f` digits of `c`: the digits of `c % 10^f`, with zeros in front up to `f` digits. -/
@[expose] def fractionDigits (c f : Nat) : List Char :=
  List.replicate (f - (Nat.toDigits 10 (c % 10 ^ f)).length) '0' ++ Nat.toDigits 10 (c % 10 ^ f)

/-- `c · 10^(-f)`, with exactly `f` digits after the point. -/
@[expose] def fixedText (c f : Nat) : List Char :=
  if f = 0 then Nat.toDigits 10 c else Nat.toDigits 10 (c / 10 ^ f) ++ '.' :: fractionDigits c f

/-- `fixedText` with the digits after the point as the library computes them. -/
theorem fixedText_eq (c f : Nat) :
    fixedText c f = if f = 0 then Nat.toDigits 10 c else Nat.toDigits 10 (c / 10 ^ f) ++ '.' :: lastDigits c f := by
  unfold fixedText
  split
  · rfl
  · next hf => rw [fractionDigits, ← lastDigits_pad c (Nat.pos_of_ne_zero hf)]

/-- `c · 10^x` with one digit before the point. -/
@[expose] def scientificText (c : Nat) (x : Int) : List Char :=
  let k := (Nat.toDigits 10 c).length - 1
  let y := x + k
  fixedText c k ++ 'e' :: (if y < 0 then '-' else '+') :: Nat.toDigits 10 y.natAbs

/-- The number `c · 10^(-f)` is less than `10^(-6)`. -/
@[expose] def Tiny (c f : Nat) : Prop := 6 < f ∧ c < 10 ^ (f - 6)

instance (c f : Nat) : Decidable (Tiny c f) := inferInstanceAs (Decidable (_ ∧ _))

@[expose] def signText (neg : Bool) : List Char := if neg then ['-'] else []

/-- How many zeros at its end an integer may have to be written in plain digits: any number with `none`, at most `z` with `some z`. -/
@[expose] def ZerosFit : Option Nat → Nat → Prop
  | none, _ => True
  | some z, e => e ≤ z

instance : ∀ z e, Decidable (ZerosFit z e)
  | none, _ => inferInstanceAs (Decidable True)
  | some z, e => inferInstanceAs (Decidable (e ≤ z))

/-- An integer of the digits of `c` followed by `e` zeros is written in plain digits: as ECMAScript does (`js`), with at most 21
digits, otherwise with at most `zeros` zeros at its end (the option `plainZeros`). -/
@[expose] def PlainFits (js : Bool) (zeros : Option Nat) (c : Nat) (e : Int) : Prop :=
  if js then e ≤ 20 ∧ (Nat.toDigits 10 c).length + e.toNat ≤ 21 else ZerosFit zeros e.toNat

instance (js : Bool) (zeros : Option Nat) (c : Nat) (e : Int) : Decidable (PlainFits js zeros c e) :=
  inferInstanceAs (Decidable (if js then _ else _))

/-- The text of a number. It depends on the number only, on whether it is written as by ECMAScript, and otherwise on the most
zeros that it may have at its end in plain digits (`WriteOptions.plainZeros`). -/
@[expose] def numberText (n : JsonNumber) (js : Bool := false) (zeros : Option Nat := some 5000) : List Char :=
  signText n.neg ++
    if 0 ≤ n.exp then
      if PlainFits js zeros n.coeff n.exp then
        Nat.toDigits 10 n.coeff ++ List.replicate n.exp.toNat '0'
      else scientificText n.coeff n.exp
    else if Tiny n.coeff n.exp.natAbs then scientificText n.coeff n.exp
    else fixedText n.coeff n.exp.natAbs

theorem pushFixed_fixedText (out : String) (c f : Nat) : (pushFixed out c f).toList = out.toList ++ fixedText c f := by
  rw [fixedText_eq]
  split
  · next hf => rw [pushFixed, ite_eq_left hf, pushDigits, String.toList_append, decimalDigits_eq, Nat.toList_repr]
  · next hf => rw [pushFixed_toList out hf, List.append_assoc]

theorem pushScientific_toList (out : String) (c : Nat) (x : Int) :
    (pushScientific out c x).toList = out.toList ++ scientificText c x := by
  simp only [pushScientific, scientificText, String.toList_append, pushFixed_fixedText, decimalDigits_eq, Nat.toList_repr,
    repr_size, List.append_assoc]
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

theorem plainFits_iff {js : Bool} {zeros : Option Nat} {c : Nat} {x : Int} :
    plainFits js zeros c x = true ↔ PlainFits js zeros c x := by
  unfold plainFits PlainFits
  cases js
  · cases zeros <;> simp [zerosFit, ZerosFit]
  · simp only [ite_true, decide_eq_true_eq]
    refine and_congr_right fun hx => ?_
    rw [pow10_eq, ← Nat.length_toDigits_le_iff (by decide) (by omega)]; omega

theorem pushNumber_toList (out : String) (n : JsonNumber) (js : Bool := false) (zeros : Option Nat := some 5000) :
    (pushNumber out n js zeros).toList = out.toList ++ numberText n js zeros := by
  have e : (if n.neg then out.push '-' else out).toList = out.toList ++ signText n.neg := by
    unfold signText; split <;> simp
  unfold pushNumber pushParts numberText
  simp only [isTiny_iff, plainFits_iff]
  generalize (if n.neg then out.push '-' else out) = out' at e ⊢
  repeat' split
  all_goals simp [e, pushFixed_fixedText, pushScientific_toList, pushMany_toList, decimalDigits_eq, Nat.toList_repr]

/-! ## Its meaning -/

theorem toDigits_replicate {c : Nat} (hc : c ≠ 0) : ∀ k, Nat.toDigits 10 c ++ List.replicate k '0' = Nat.toDigits 10 (c * 10 ^ k)
  | 0 => by simp
  | k + 1 => by
    have hp : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide)
    rw [toDigits_lastDigits (k + 1) (c * 10 ^ (k + 1)) (Nat.le_mul_of_pos_left _ (by omega)), Nat.mul_div_cancel _ hp]
    congr 1
    refine digits_ext (fun c hc => by rw [List.eq_of_mem_replicate hc]; decide) lastDigits_digits ?_ ?_
    · rw [lastDigits_length, List.length_replicate]
    · rw [lastDigits_val, Nat.mul_mod_left, digitsVal_zeros fun c hc => List.eq_of_mem_replicate hc]

/-- A coefficient with `f` digits after the point, followed by an exponent. -/
theorem fixedText_number {neg : Bool} {c f : Nat} {expPart : List Char} {x : Int} {d : Decimal}
    (hx : (expPart = [] ∧ x = 0) ∨ ExpText expPart x)
    (hd : d.toRat = JsonNumber.sign neg * (c * (10 : Rat) ^ (x - f))) :
    NumberText .none (signText neg ++ fixedText c f ++ expPart) d := by
  rw [fixedText_eq]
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
    have hl := lastDigits_length f c
    have := NumberText.mk (L := .none) neg (Nat.toDigits 10 (c / 10 ^ f)) ('.' :: lastDigits c f)
      (lastDigits c f) expPart x d (intText_toDigits _)
      (.inr ⟨rfl, fun h => hf (by rw [← hl, h]; rfl), lastDigits_digits⟩) hx
      (fun _ h => nomatch h) (fun _ _ h => nomatch h) (by
        have e : (c : Rat) = ((c / 10 ^ f : Nat) : Rat) * (10 : Rat) ^ f + ((c % 10 ^ f : Nat) : Rat) := by
          exact_mod_cast congrArg (Nat.cast (R := Rat)) (Nat.div_add_mod' c (10 ^ f)).symm
        have hz : (10 : Rat) ^ f ≠ 0 := by rw [← Rat.zpow_natCast]; exact Decimal.ten_zpow_ne_zero _
        rw [hd, numeralValue, digitsVal_toDigits, lastDigits_val, hl, Int.sub_eq_add_neg, Decimal.ten_zpow_add,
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
theorem numberText_numberText (n : JsonNumber) (js : Bool := false) (zeros : Option Nat := some 5000) :
    NumberText .none (numberText n js zeros) n.decimal := by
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
