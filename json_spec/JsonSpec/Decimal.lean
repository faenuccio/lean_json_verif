/-
# Decimal numbers

The number that a JSON text denotes is a rational number of the form c · 10^e, with integers c and
e. `Decimal` represents these numbers, each in exactly one way, as `Rat` (in Lean core) represents
the rational numbers by fractions in lowest terms. Of the pairs (c, e) with the same value it
admits the one in which c does not end in the digit 0, and for zero the pair (0, 0). Hence two
decimals are equal exactly when they are the same number (`Decimal.toRat_inj`), and equality is
decided by comparing two pairs of integers.

The type `Rat` itself would be simpler and would serve as well for every statement. It is not used
because the fraction that represents 1e10000000000 has ten thousand million digits, whereas the
decimal is the pair (1, 10000000000). Nothing in this package computes a power of ten whose exponent
is taken from a text; `toRat` occurs in statements and is not evaluated.

**What has to be read.** The structure `Decimal` and the function `Decimal.toRat`. The rest of the
file is proofs, and the function `Decimal.normalize`, which is characterised by its theorem
`Decimal.toRat_normalize`.
-/
module

@[expose] public section

namespace JsonSpec

/-- A decimal number `coefficient · 10^exponent`, in lowest terms: see the field `reduced`. Each
number of this form has exactly one representation (`Decimal.toRat_inj`). -/
structure Decimal where
  /-- The digits of the number, with its sign. -/
  coefficient : Int
  /-- The power of ten by which the coefficient is multiplied; it may be negative. -/
  exponent : Int
  /-- The coefficient does not end in the digit 0, unless the number is zero, which is represented
  by `0 · 10^0` only. -/
  reduced : coefficient % 10 ≠ 0 ∨ coefficient = 0 ∧ exponent = 0 := by decide
  deriving DecidableEq

namespace Decimal

/-- The number that a decimal denotes: `coefficient · 10^exponent`. -/
def toRat (d : Decimal) : Rat := (d.coefficient : Rat) * (10 : Rat) ^ d.exponent

instance : Repr Decimal where
  reprPrec d _ := repr d.coefficient ++ " * 10^" ++ reprArg d.exponent

instance : Inhabited Decimal := ⟨{ coefficient := 0, exponent := 0 }⟩

/-! ## Powers of ten -/

theorem ten_zpow_ne_zero (e : Int) : (10 : Rat) ^ e ≠ 0 :=
  Rat.ne_of_gt (Rat.zpow_pos (by decide))

theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = (10 : Rat) ^ a * (10 : Rat) ^ b :=
  Rat.zpow_add (by decide) a b

/-! ## Equal numbers are equal decimals -/

/-- Of two representations of one number, the one with the smaller exponent has a coefficient that
ends in the digit 0, unless the two are the same. -/
theorem eq_of_mul_zpow_eq {c c' e e' : Int} (hle : e ≤ e') (hc : c % 10 ≠ 0)
    (h : (c : Rat) * (10 : Rat) ^ e = c' * (10 : Rat) ^ e') : c = c' ∧ e = e' := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, e' = k + e := ⟨(e' - e).toNat, by omega⟩
  rw [ten_zpow_add, ← Rat.mul_assoc, Rat.zpow_natCast] at h
  have h : c = c' * 10 ^ k := by
    rw [← Rat.intCast_inj]
    push_cast
    have := ten_zpow_ne_zero e
    grind
  cases k with
  | zero => exact ⟨by simpa using h, by omega⟩
  | succ k =>
    rw [h, Int.pow_succ, ← Int.mul_assoc] at hc
    exact absurd (Int.mul_emod_left ..) hc

theorem toRat_eq_zero {d : Decimal} : d.toRat = 0 ↔ d.coefficient = 0 := by
  rw [toRat, Rat.mul_eq_zero, Rat.intCast_eq_zero_iff]
  simp [ten_zpow_ne_zero]

/-- **Two decimals that denote the same number are equal.** -/
theorem toRat_inj {a b : Decimal} : a.toRat = b.toRat ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h0 : a.coefficient = 0 ↔ b.coefficient = 0 := by rw [← toRat_eq_zero, h, toRat_eq_zero]
  obtain ⟨c, e, hr⟩ := a
  obtain ⟨c', e', hr'⟩ := b
  suffices h : c = c' ∧ e = e' by obtain ⟨rfl, rfl⟩ := h; rfl
  simp only at h0
  rcases hr with hc | ⟨rfl, rfl⟩
  · have hc' : c' % 10 ≠ 0 := hr'.elim id fun hz => absurd (h0.mpr hz.1) (by omega)
    rcases Int.le_total e e' with hle | hle
    · exact eq_of_mul_zpow_eq hle hc h
    · exact (eq_of_mul_zpow_eq hle hc' h.symm).imp Eq.symm Eq.symm
  · have hz : c' = 0 := h0.mp rfl
    exact hr'.elim (fun hc' => absurd hz (by omega)) fun hz => ⟨hz.1.symm, hz.2.symm⟩

/-! ## The decimal of a given coefficient and exponent -/

/-- The loop of `normalize`: moves the final zeros of the nonzero coefficient `c` to the exponent,
one at a time. The fuel bounds the number of steps; it makes the recursion structural, so that the
kernel can evaluate it.
The cost is one division for each final zero, hence quadratic in the length of a very long number
that ends in zeros; this concerns only the checker, not what a text denotes. -/
def normalizeLoop : (fuel : Nat) → (c e : Int) → c ≠ 0 → c.natAbs ≤ fuel → Decimal
  | 0, _, _, h0, hf => absurd (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hf)) h0
  | fuel + 1, c, e, h0, hf =>
    if h : c % 10 = 0 then normalizeLoop fuel (c / 10) (e + 1) (by omega) (by omega)
    else { coefficient := c, exponent := e, reduced := .inl h }

/-- The decimal that denotes `c · 10^e` (`toRat_normalize`), for any integers `c` and `e`. It takes
as many steps as `c` has final zeros, whatever the size of `e`. -/
def normalize (c e : Int) : Decimal :=
  if h : c = 0 then { coefficient := 0, exponent := 0 }
  else normalizeLoop c.natAbs c e h (Nat.le_refl _)

theorem toRat_normalizeLoop (fuel : Nat) (c e : Int) (h0 : c ≠ 0) (hf : c.natAbs ≤ fuel) :
    (normalizeLoop fuel c e h0 hf).toRat = c * (10 : Rat) ^ e := by
  induction fuel generalizing c e with
  | zero => omega
  | succ fuel ih =>
    rw [normalizeLoop]
    split
    · rename_i h
      have hc : (c : Rat) = ((c / 10 : Int) : Rat) * 10 := by
        have := congrArg (Int.cast (R := Rat)) (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h))
        simpa using this.symm
      rw [ih, Int.add_comm, ten_zpow_add, Rat.zpow_one, hc, Rat.mul_assoc]
    · rfl

/-- `normalize c e` denotes `c · 10^e`. -/
theorem toRat_normalize (c e : Int) : (normalize c e).toRat = c * (10 : Rat) ^ e := by
  rw [normalize]
  split
  · rename_i h
    simp [h, toRat]
  · exact toRat_normalizeLoop ..

/-- `normalize c e` is the only decimal that denotes `c · 10^e`. -/
theorem eq_normalize_iff {d : Decimal} {c e : Int} :
    d = normalize c e ↔ d.toRat = c * (10 : Rat) ^ e := by
  rw [← toRat_inj, toRat_normalize]

theorem normalize_coefficient_exponent (d : Decimal) :
    normalize d.coefficient d.exponent = d :=
  (eq_normalize_iff.mpr rfl).symm

/-- Final zeros of the coefficient may be moved to the exponent. -/
theorem normalize_mul_ten_pow (c e : Int) (k : Nat) :
    normalize (c * 10 ^ k) e = normalize c (e + k) := by
  rw [eq_normalize_iff, toRat_normalize, Int.add_comm, ten_zpow_add, Rat.zpow_natCast]
  push_cast
  rw [Rat.mul_assoc]

end Decimal

end JsonSpec
