/-
# The value of a number text

Facts about the value of a string of digits, and the proof that `Decimal.ofParts` computes the decimal
that `NumberText` describes (`Decimal.toRat_ofParts`, `NumberText.ofParts`).
-/
module

public import JsonSpec.Proofs.Decimal

@[expose] public section

namespace JsonSpec

/-! ## The value of a digit string -/

theorem foldl_digitVal (ds : List Char) (n : Nat) :
    ds.foldl (fun n c => 10 * n + digitVal c) n = n * 10 ^ ds.length + digitsVal ds := by
  unfold digitsVal
  induction ds generalizing n with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih, ih (10 * 0 + _)]
    grind

@[simp] theorem digitsVal_nil : digitsVal [] = 0 := rfl

/-- Positional notation: a digit counts 10^n times its value, where n is the number of digits that
follow it. -/
theorem digitsVal_cons (c : Char) (cs : List Char) :
    digitsVal (c :: cs) = digitVal c * 10 ^ cs.length + digitsVal cs := by
  rw [digitsVal, List.foldl_cons, foldl_digitVal, Nat.mul_zero, Nat.zero_add]

theorem digitsVal_append (a b : List Char) :
    digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b := by
  rw [digitsVal, List.foldl_append, foldl_digitVal]
  rfl

/-- `digitsVal` is the function by which Lean core reads a decimal numeral. -/
theorem digitsVal_eq_ofDigitChars (ds : List Char) : digitsVal ds = Nat.ofDigitChars 10 ds 0 := by
  rw [Nat.ofDigitChars_eq_foldl]
  rfl

/-- Reading the decimal digits of `n` gives `n`. -/
@[simp] theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  rw [digitsVal_eq_ofDigitChars, Nat.ofDigitChars_ten_toDigits]

/-! ## Computing the decimal -/

/-- `Decimal.ofParts` computes the number that the text denotes. -/
theorem Decimal.toRat_ofParts (neg : Bool) (int frac : List Char) (exp : Int) :
    (Decimal.ofParts neg int frac exp).toRat = numeralValue neg int frac exp := by
  have hf : (10 : Rat) ^ frac.length ≠ 0 := by
    rw [← Rat.zpow_natCast]
    exact ten_zpow_ne_zero _
  have hsub : (10 : Rat) ^ (exp - frac.length) = (10 : Rat) ^ exp * ((10 : Rat) ^ frac.length)⁻¹ := by
    rw [Int.sub_eq_add_neg, ten_zpow_add, Rat.zpow_neg, Rat.zpow_natCast]
  rw [Decimal.ofParts, Decimal.toRat_normalize, numeralValue, hsub, Rat.div_def, digitsVal_append]
  cases neg <;> simp <;> push_cast <;> grind

/-- The decimal of a number text is the one that `Decimal.ofParts` computes. -/
theorem Decimal.eq_ofParts_iff {d : Decimal} {neg : Bool} {int frac : List Char} {exp : Int} :
    d = Decimal.ofParts neg int frac exp ↔ d.toRat = numeralValue neg int frac exp := by
  rw [← Decimal.toRat_inj, Decimal.toRat_ofParts]

/-- Every `number` production within the limits denotes the decimal that `Decimal.ofParts`
computes. -/
theorem NumberText.ofParts {L : NumberLimits} (neg : Bool) (int fracPart frac expPart : List Char)
    (exp : Int) (hint : IntText int)
    (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
    (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
    (hfracLimit : Limits.within L.maxFrac frac.length)
    (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat) :
    NumberText L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart)
      (Decimal.ofParts neg int frac exp) :=
  .mk neg int fracPart frac expPart exp _ hint hfrac hexp hfracLimit hexpLimit
    (Decimal.toRat_ofParts ..)

/-! ## The minus sign -/

/-- A minus sign negates the number. -/
theorem numeralValue_neg (int frac : List Char) (exp : Int) :
    numeralValue true int frac exp = -numeralValue false int frac exp := by
  simp [numeralValue, Rat.neg_mul]

end JsonSpec
