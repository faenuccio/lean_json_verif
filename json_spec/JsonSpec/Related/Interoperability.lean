/-
# Numbers that implementations agree on (RFC 8259 §6)

**This file is advice, not grammar.** Nothing here affects which texts are JSON texts or which
number a text denotes, and no other module uses it. A number that fails the predicates below is a
legal JSON number with an exact value; software that receives it may approximate it or refuse it.

The RFC says:

"Since software that implements IEEE 754 binary64 (double precision) numbers [IEEE754] is generally
available and widely used, good interoperability can be achieved by implementations that expect no
more precision or range than these provide, in the sense that implementations will approximate JSON
numbers within the expected precision. A JSON number such as 1E400 or
3.141592653589793238462643383279 may indicate potential interoperability problems, since it suggests
that the software that created it expects receiving software to have greater capabilities for
numeric magnitude and precision than is widely available.

Note that when such software is used, numbers that are integers and are in the range [-(2**53)+1,
(2**53)-1] are interoperable in the sense that implementations will agree exactly on their numeric
values."

IEEE 754 is the standard for floating-point arithmetic of the Institute of Electrical and
Electronics Engineers; its format binary64 is the type `double` of most programming languages.

* `Decimal.IsInteroperableInteger`: the integers of the last paragraph.
* `Decimal.InBinary64Range`: the number is not too large for binary64 (`1E400` is).
* `IsBinary64`, `IsNearestBinary64`: the finite binary64 numbers, and the one (or, half-way between
  two, the ones) to which a number is rounded.

`IsInteroperableInteger.nearest_iff` is the statement of the last paragraph: rounding such an integer
to the nearest binary64 number gives the integer itself and nothing else. The first two predicates
are decidable, and the decision computes no power of ten whose exponent is the number's, unless that
exponent is known to be small.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec

/-! ## The predicates -/

/-- The number is an integer in the range [-(2^53)+1, 2^53-1], on whose value implementations that
use binary64 agree exactly (RFC 8259 §6). -/
def Decimal.IsInteroperableInteger (d : Decimal) : Prop :=
  ∃ n : Int, d.toRat = n ∧ -(2 ^ 53) + 1 ≤ n ∧ n ≤ 2 ^ 53 - 1

/-- The rational number `x` is a finite number of the format IEEE 754 binary64: `m · 2^e` with an
integer `m` of at most 53 binary digits and -1074 ≤ e ≤ 971. Infinities and the sign of zero are not
represented. -/
def IsBinary64 (x : Rat) : Prop :=
  ∃ m e : Int, x = m * (2 : Rat) ^ e ∧ m.natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971

/-- The least positive number that rounding to the nearest binary64 number takes to infinity. It is
half-way between the largest finite number, 2^1024 - 2^971, and 2^1024. -/
def binary64Overflow : Nat := 2 ^ 1024 - 2 ^ 970

/-- The number is within the range of binary64: rounding it to the nearest binary64 number does not
give an infinity. A number too close to zero, which is rounded to zero, is within the range. -/
def Decimal.InBinary64Range (d : Decimal) : Prop :=
  -(binary64Overflow : Rat) < d.toRat ∧ d.toRat < (binary64Overflow : Rat)

/-- `x` is a finite binary64 number nearest to `q`. Half-way between two such numbers both are
nearest; which of them an implementation takes is left open. For `q` beyond the range of binary64
this is the largest finite number (or the smallest), where IEEE 754 prescribes an infinity. -/
def IsNearestBinary64 (x q : Rat) : Prop :=
  IsBinary64 x ∧ ∀ y, IsBinary64 y → (q - x).abs ≤ (q - y).abs

/-! ## The bound is that of the format -/

/-- The largest finite binary64 number is (2^53 - 1) · 2^971. -/
theorem isBinary64_largest : IsBinary64 (((2 ^ 53 - 1) * 2 ^ 971 : Nat) : Rat) :=
  ⟨2 ^ 53 - 1, 971, by decide +kernel, by decide, by decide, by decide⟩

/-- `binary64Overflow` is half-way between the largest finite number and 2^1024, which is the next
number that 53 binary digits can express and is too large for the format. -/
theorem two_mul_binary64Overflow :
    2 * binary64Overflow = (2 ^ 53 - 1) * 2 ^ 971 + 2 ^ 1024 := by decide +kernel

/-! ## Agreement on integers -/

/-- A number that is itself a binary64 number is rounded to itself only. -/
theorem IsBinary64.nearest_iff {q x : Rat} (hq : IsBinary64 q) : IsNearestBinary64 x q ↔ x = q := by
  constructor
  · rintro ⟨-, h⟩
    have h := h q hq
    rw [Rat.sub_self, Rat.abs_zero] at h
    have := Rat.abs_nonneg (x := q - x)
    have := Rat.abs_eq_zero_iff.mp (Rat.le_antisymm h this)
    grind
  · rintro rfl
    refine ⟨hq, fun y _ => ?_⟩
    rw [Rat.sub_self, Rat.abs_zero]
    exact Rat.abs_nonneg

theorem Decimal.IsInteroperableInteger.isBinary64 {d : Decimal} (h : d.IsInteroperableInteger) :
    IsBinary64 d.toRat := by
  obtain ⟨n, hn, h₁, h₂⟩ := h
  exact ⟨n, 0, by rw [hn, Rat.zpow_zero, Rat.mul_one], by omega, by decide, by decide⟩

/-- "implementations will agree exactly on their numeric values" (RFC 8259 §6): an interoperable
integer is rounded to itself. -/
theorem Decimal.IsInteroperableInteger.nearest_iff {d : Decimal} (h : d.IsInteroperableInteger)
    {x : Rat} : IsNearestBinary64 x d.toRat ↔ x = d.toRat :=
  h.isBinary64.nearest_iff

/-- A binary64 number is a multiple of 2^(-1074). -/
theorem IsBinary64.den_mul {x : Rat} (h : IsBinary64 x) : (x * 2 ^ 1074).den = 1 := by
  obtain ⟨m, e, rfl, -, he, -⟩ := h
  obtain ⟨k, hk⟩ : ∃ k : Nat, e + (1074 : Nat) = k := ⟨(e + 1074).toNat, by omega⟩
  have h2 : (2 : Rat) ^ e * 2 ^ 1074 = ((2 ^ k : Int) : Rat) := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide), hk, Rat.zpow_natCast, Rat.intCast_pow]
    rfl
  rw [Rat.mul_assoc, h2, ← Rat.intCast_mul, Rat.den_intCast]

/-! ## Deciding the predicates -/

namespace Decimal

theorem toRat_of_nonneg {d : Decimal} (h : 0 ≤ d.exponent) :
    d.toRat = ((d.coefficient * 10 ^ d.exponent.toNat : Int) : Rat) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
  rw [toRat, hk, Rat.zpow_natCast, Int.toNat_natCast]
  push_cast
  rfl

/-- A decimal is an integer exactly when its exponent is not negative. -/
theorem toRat_eq_intCast_iff {d : Decimal} {n : Int} :
    d.toRat = n ↔ 0 ≤ d.exponent ∧ d.coefficient * 10 ^ d.exponent.toNat = n := by
  constructor
  · intro h
    have he : 0 ≤ d.exponent := by
      rcases d.reduced with hc | hc
      · refine Int.not_lt.mp fun hlt => ?_
        have := (eq_of_mul_zpow_eq (c' := n) (e' := 0) (Int.le_of_lt hlt) hc
          (by rw [Rat.zpow_zero, Rat.mul_one]; exact h)).2
        omega
      · omega
    exact ⟨he, Rat.intCast_inj.mp ((toRat_of_nonneg he).symm.trans h)⟩
  · rintro ⟨he, rfl⟩
    exact toRat_of_nonneg he

/-- A nonzero multiple of 10^k is at least 10^k in absolute value. -/
theorem pow_le_natAbs_mul {c : Int} (hc : c ≠ 0) {b k : Nat} (h : b ≤ k) :
    10 ^ b ≤ (c * 10 ^ k).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  calc 10 ^ b ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) h
    _ = 1 * 10 ^ k := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Int.natAbs_pos.mpr hc)

/-- The condition on the exponent comes first, so that no large power of ten is computed. -/
theorem isInteroperableInteger_iff (d : Decimal) : d.IsInteroperableInteger ↔
    (0 ≤ d.exponent ∧ d.exponent ≤ 15) ∧
      (d.coefficient * 10 ^ d.exponent.toNat).natAbs < 2 ^ 53 := by
  constructor
  · rintro ⟨n, h, h₁, h₂⟩
    obtain ⟨he, rfl⟩ := toRat_eq_intCast_iff.mp h
    have hlt : (d.coefficient * 10 ^ d.exponent.toNat).natAbs < 2 ^ 53 := by omega
    refine ⟨⟨he, Int.not_lt.mp fun h15 => ?_⟩, hlt⟩
    have hc : d.coefficient ≠ 0 := by have := d.reduced; omega
    have := pow_le_natAbs_mul hc (b := 16) (k := d.exponent.toNat) (by omega)
    omega
  · rintro ⟨⟨he, -⟩, h⟩
    exact ⟨_, toRat_eq_intCast_iff.mpr ⟨he, rfl⟩, by omega, by omega⟩

instance (d : Decimal) : Decidable d.IsInteroperableInteger :=
  decidable_of_iff _ d.isInteroperableInteger_iff.symm

theorem binary64Overflow_le : binary64Overflow ≤ 10 ^ 309 := by decide +kernel

theorem binary64Overflow_pos : 0 < binary64Overflow := by decide +kernel

theorem neg_lt_and_lt_iff_natAbs_lt {z : Int} {b : Nat} :
    -(b : Rat) < z ∧ (z : Rat) < b ↔ z.natAbs < b := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.intCast_lt_intCast, Rat.intCast_lt_intCast]
  omega

/-- Only small powers of ten occur here. For an exponent that is not negative, the power is computed
when the exponent is at most 308; for a negative one, when the exponent does not exceed the number
of binary digits of the coefficient. -/
theorem inBinary64Range_iff (d : Decimal) : d.InBinary64Range ↔
    if 0 ≤ d.exponent then
      d.exponent ≤ 308 ∧ (d.coefficient * 10 ^ d.exponent.toNat).natAbs < binary64Overflow
    else d.coefficient.natAbs.log2 < (-d.exponent).toNat ∨
      d.coefficient.natAbs < binary64Overflow * 10 ^ (-d.exponent).toNat := by
  have hle := binary64Overflow_le
  have hpos := binary64Overflow_pos
  unfold InBinary64Range
  generalize binary64Overflow = b at *
  split
  · rename_i he
    rw [toRat_of_nonneg he, neg_lt_and_lt_iff_natAbs_lt]
    refine ⟨fun h => ⟨Int.not_lt.mp fun h308 => ?_, h⟩, And.right⟩
    have hc : d.coefficient ≠ 0 := by have := d.reduced; omega
    have := pow_le_natAbs_mul hc (b := 309) (k := d.exponent.toNat) (by omega)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans hle this))
  · rename_i he
    obtain ⟨k, hk⟩ : ∃ k : Nat, d.exponent = -(k : Int) := ⟨(-d.exponent).toNat, by omega⟩
    have hk' : (-d.exponent).toNat = k := by omega
    have h10 : (0 : Rat) < 10 ^ k := Rat.pow_pos (by decide)
    have hq : d.toRat * 10 ^ k = d.coefficient := by
      rw [toRat, hk, ← Rat.zpow_natCast, Rat.mul_assoc, ← ten_zpow_add, Int.add_left_neg,
        Rat.zpow_zero, Rat.mul_one]
    have key : (-(b : Rat) < d.toRat ∧ d.toRat < b) ↔ d.coefficient.natAbs < b * 10 ^ k := by
      rw [← neg_lt_and_lt_iff_natAbs_lt, ← hq, Rat.natCast_mul, Rat.natCast_pow, ← Rat.neg_mul]
      exact and_congr (Rat.mul_lt_mul_right h10).symm (Rat.mul_lt_mul_right h10).symm
    rw [key, hk']
    refine ⟨Or.inr, fun h => h.elim (fun hlog => ?_) id⟩
    calc d.coefficient.natAbs < 2 ^ (d.coefficient.natAbs.log2 + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlog
      _ ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) k
      _ = 1 * 10 ^ k := (Nat.one_mul _).symm
      _ ≤ b * 10 ^ k := Nat.mul_le_mul_right _ hpos

instance (d : Decimal) : Decidable d.InBinary64Range :=
  decidable_of_iff _ d.inBinary64Range_iff.symm

end Decimal

end JsonSpec
