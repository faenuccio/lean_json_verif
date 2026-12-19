/-
# The order of numbers

The order of `JsonNumber` is that of the rational numbers that they stand for.
-/
module

public import JsonLibVerif.Numbers
public import JsonLib.Compare

public section

namespace JsonLib.JsonNumber
open JsonLib.Internal.JsonNumber

open JsonSpec

/-- `o` is the order of `p` and `q`. -/
def IsOrder (o : Ordering) (p q : Rat) : Prop :=
  match o with | .lt => p < q | .eq => p = q | .gt => q < p

theorem IsOrder.swap {o : Ordering} {p q : Rat} (h : IsOrder o p q) : IsOrder o.swap q p := by
  cases o with
  | eq => exact Eq.symm h
  | _ => exact h

theorem IsOrder.neg {o : Ordering} {p q : Rat} (h : IsOrder o p q) : IsOrder o (-q) (-p) := by
  cases o <;> simp only [IsOrder] at h ⊢ <;> grind

theorem IsOrder.mul {o : Ordering} {p q r : Rat} (h : IsOrder o p q) (hr : 0 < r) : IsOrder o (p * r) (q * r) := by
  cases o with
  | lt => exact Rat.mul_lt_mul_of_pos_right h hr
  | eq => exact congrArg (· * r) h
  | gt => exact Rat.mul_lt_mul_of_pos_right h hr

theorem isOrder_compare (a b : Nat) : IsOrder (compare a b) a b := by
  cases h : compare a b with
  | lt => exact Rat.natCast_lt_natCast.2 (Nat.compare_eq_lt.1 h)
  | eq => exact congrArg _ (Nat.compare_eq_eq.1 h)
  | gt => exact Rat.natCast_lt_natCast.2 (Nat.compare_eq_gt.1 h)

theorem compareScaled_spec (a d b : Nat) : IsOrder (compareScaled a d b) ((a : Rat) * (10 : Rat) ^ d) b := by
  have e : (a : Rat) * (10 : Rat) ^ d = ((a * 10 ^ d : Nat) : Rat) := by push_cast; rfl
  rw [e]
  unfold compareScaled
  simp only [Internal.log2_eq, Internal.pow10_eq]
  split
  · next h => subst h; rw [Nat.zero_mul]; exact isOrder_compare 0 b
  · next h =>
    split
    · next h' =>
      refine Rat.natCast_lt_natCast.2 ?_
      have h1 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
      have h2 : 2 ^ a.log2 ≤ a := Nat.log2_self_le h
      have h3 : 2 ^ (b.log2 + 1) ≤ 2 ^ (a.log2 + 3 * d) := Nat.pow_le_pow_right (by decide) h'
      have h4 : (2 : Nat) ^ (3 * d) ≤ 10 ^ d := by
        rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) d
      have h5 := Nat.mul_le_mul h2 h4
      rw [← Nat.pow_add] at h5
      omega
    · exact isOrder_compare _ b

theorem compareAbs_spec (a : Nat) (x : Int) (b : Nat) (y : Int) :
    IsOrder (compareAbs a x b y) (a * (10 : Rat) ^ x) (b * (10 : Rat) ^ y) := by
  have key : ∀ {x y : Int} (a : Nat), y ≤ x → (a : Rat) * (10 : Rat) ^ x = a * (10 : Rat) ^ (x - y).toNat * (10 : Rat) ^ y := by
    intro x y a h
    rw [Rat.mul_assoc, ← Rat.zpow_natCast, ← Rat.zpow_add (by decide), show (((x - y).toNat : Nat) : Int) + y = x by omega]
  have pos : ∀ y : Int, (0 : Rat) < (10 : Rat) ^ y := fun y => Rat.zpow_pos (by decide)
  unfold compareAbs
  split
  · next h => rw [key a h]; exact (compareScaled_spec a _ b).mul (pos y)
  · next h => rw [key b (by omega : x ≤ y)]; exact ((compareScaled_spec b _ a).mul (pos x)).swap

variable {m n : JsonNumber}

theorem compare_spec (m n : JsonNumber) : IsOrder (compare m n) m.decimal.toRat n.decimal.toRat := by
  show IsOrder (JsonNumber.compare m n) _ _
  have sgn : ∀ n : JsonNumber, if n.neg then n.decimal.toRat < 0 else 0 ≤ n.decimal.toRat := by
    intro n
    have pos : (0 : Rat) < (10 : Rat) ^ n.exp := Rat.zpow_pos (by decide)
    rw [toRat_sign]
    cases hn : n.neg with
    | true =>
      have : 0 < n.coeff := by have := signed_of_neg hn; simp only [signed, hn, ite_true] at this; omega
      have : (0 : Rat) < n.coeff := by exact_mod_cast this
      have := Rat.mul_pos this pos
      simp only [sign, ite_true]; grind
    | false =>
      have : (0 : Rat) ≤ n.coeff := by exact_mod_cast Nat.zero_le _
      have := Rat.mul_nonneg this (Rat.le_of_lt pos)
      simp only [sign, Bool.false_eq_true, ite_false]; grind
  have hm := sgn m
  have hn := sgn n
  have habs := compareAbs_spec m.coeff m.exp n.coeff n.exp
  have habs' := (compareAbs_spec n.coeff n.exp m.coeff m.exp).neg
  unfold JsonNumber.compare
  split
  · next h h' =>
    rw [toRat_sign, toRat_sign, h, h']
    simpa only [sign, Bool.false_eq_true, ite_false, Rat.one_mul] using habs
  · next h h' =>
    rw [toRat_sign, toRat_sign, h, h']
    simpa only [sign, ite_true, Rat.neg_mul, Rat.one_mul] using habs'
  · next h h' =>
    simp only [h, h', Bool.false_eq_true, ite_true, ite_false] at hm hn
    show _ < _; grind
  · next h h' =>
    simp only [h, h', Bool.false_eq_true, ite_true, ite_false] at hm hn
    show _ < _; grind

/-- **The order** is that of the numbers. -/
theorem compare_lt : compare m n = .lt ↔ m.decimal.toRat < n.decimal.toRat := by
  have h := compare_spec m n
  cases hc : compare m n <;> rw [hc] at h <;> simp only [IsOrder] at h <;> simp <;> grind

theorem compare_gt : compare m n = .gt ↔ n.decimal.toRat < m.decimal.toRat := by
  have h := compare_spec m n
  cases hc : compare m n <;> rw [hc] at h <;> simp only [IsOrder] at h <;> simp <;> grind

theorem compare_eq : compare m n = .eq ↔ m.decimal.toRat = n.decimal.toRat := by
  have h := compare_spec m n
  cases hc : compare m n <;> rw [hc] at h <;> simp only [IsOrder] at h <;> simp <;> grind

theorem lt_iff : m < n ↔ m.decimal.toRat < n.decimal.toRat := compare_lt

theorem le_iff : m ≤ n ↔ m.decimal.toRat ≤ n.decimal.toRat := by
  show (compare m n).isLE = true ↔ _
  have h := compare_spec m n
  cases hc : compare m n <;> rw [hc] at h <;> simp only [IsOrder] at h <;> simp [Ordering.isLE] <;> grind

instance : Std.TransOrd JsonNumber where
  eq_swap {m n} := by
    cases h : compare n m with
    | lt => exact compare_gt.2 (compare_lt.1 h)
    | eq => exact compare_eq.2 (compare_eq.1 h).symm
    | gt => exact compare_lt.2 (compare_gt.1 h)
  isLE_trans {l m n} h h' := le_iff.2 (Rat.le_trans (le_iff.1 h) (le_iff.1 h'))

instance : Std.LawfulEqOrd JsonNumber where
  eq_of_compare h := decimal_inj.1 (Decimal.toRat_inj.1 (compare_eq.1 h))

end JsonLib.JsonNumber
