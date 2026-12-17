/-
# Powers, logarithms and products of words

The functions of `JsonLib.Internal` that stand for `Nat.log2` and for the upper half of a product give the same as the
operations on natural numbers.
-/
module

public import JsonLib.Number

public section

namespace JsonLib.Internal

/-! ## The logarithm -/

theorem shiftRight_toNat {n k : UInt64} (hk : k.toNat < 64) : (n >>> k).toNat = n.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem log2_div {n k : Nat} (h : 2 ^ k ≤ n) : (n / 2 ^ k).log2 + k = n.log2 := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h0 : n ≠ 0 := by omega
  have hd : n / 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.div_pos h hp)
  refine ((Nat.log2_eq_iff h0).2 ⟨?_, ?_⟩).symm
  · rw [Nat.pow_add, ← Nat.le_div_iff_mul_le hp]; exact Nat.log2_self_le hd
  · rw [show (n / 2 ^ k).log2 + k + 1 = (n / 2 ^ k).log2 + 1 + k by omega, Nat.pow_add, ← Nat.div_lt_iff_lt_mul hp]
    exact Nat.lt_log2_self

/-- One step of `logWord`, for a number of at most `2 * k` bits. -/
theorem halfWidth_spec {n k : UInt64} (hk : k.toNat < 64) (hn : n.toNat < 2 ^ (2 * k.toNat)) :
    (n >>> halfWidth n k).toNat.log2 + (halfWidth n k).toNat = n.toNat.log2 ∧
      (n >>> halfWidth n k).toNat < 2 ^ k.toNat ∧ (halfWidth n k).toNat ≤ k.toNat := by
  have hp : 0 < 2 ^ k.toNat := Nat.pow_pos (by decide)
  unfold halfWidth
  split
  · next h =>
    have h := congrArg UInt64.toNat h
    rw [shiftRight_toNat hk, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt hp] at h
    rw [shiftRight_toNat (by decide)]
    simpa using h
  · next h =>
    rw [← UInt64.toNat_inj, shiftRight_toNat hk, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt hp] at h
    rw [shiftRight_toNat hk]
    refine ⟨log2_div (Nat.not_lt.1 h), ?_, Nat.le_refl _⟩
    rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_add, ← Nat.two_mul]; exact hn

theorem logWord_eq (n : UInt64) : logWord n = n.toNat.log2 := by
  unfold logWord
  simp only
  obtain ⟨a1, a2, a3⟩ := halfWidth_spec (n := n) (k := 32) (by decide) n.toNat_lt
  generalize halfWidth n 32 = a at *
  generalize n >>> a = n1 at *
  obtain ⟨b1, b2, b3⟩ := halfWidth_spec (n := n1) (k := 16) (by decide) a2
  generalize halfWidth n1 16 = b at *
  generalize n1 >>> b = n2 at *
  obtain ⟨c1, c2, c3⟩ := halfWidth_spec (n := n2) (k := 8) (by decide) b2
  generalize halfWidth n2 8 = c at *
  generalize n2 >>> c = n3 at *
  obtain ⟨d1, d2, d3⟩ := halfWidth_spec (n := n3) (k := 4) (by decide) c2
  generalize halfWidth n3 4 = d at *
  generalize n3 >>> d = n4 at *
  obtain ⟨e1, e2, e3⟩ := halfWidth_spec (n := n4) (k := 2) (by decide) d2
  generalize halfWidth n4 2 = e at *
  generalize n4 >>> e = n5 at *
  obtain ⟨f1, f2, f3⟩ := halfWidth_spec (n := n5) (k := 1) (by decide) e2
  generalize halfWidth n5 1 = f at *
  generalize n5 >>> f = n6 at *
  have g : n6.toNat.log2 = 0 := by
    rw [Nat.log2_def]; exact ite_eq_right (by have : (2 : Nat) ^ (1 : UInt64).toNat = 2 := rfl; omega)
  have k1 : (32 : UInt64).toNat = 32 := rfl
  have k2 : (16 : UInt64).toNat = 16 := rfl
  have k3 : (8 : UInt64).toNat = 8 := rfl
  have k4 : (4 : UInt64).toNat = 4 := rfl
  have k5 : (2 : UInt64).toNat = 2 := rfl
  have k6 : (1 : UInt64).toNat = 1 := rfl
  simp only [UInt64.toNat_add]
  omega

@[simp] theorem log2_eq (n : Nat) : log2 n = n.log2 := by
  unfold log2
  split
  · next h => rw [logWord_eq, UInt64.toNat_ofNat_of_lt' h]
  · rfl

/-! ## The product -/

theorem mulHigh_eq (a b : UInt64) : (mulHigh a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hand : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hshift : ∀ x : UInt64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := fun x => shiftRight_toNat (by decide)
  unfold mulHigh
  simp only [UInt64.toNat_add, UInt64.toNat_mul, hand, hshift]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  have eA := Nat.div_add_mod A (2 ^ 32)
  have eB := Nat.div_add_mod B (2 ^ 32)
  have a0 := Nat.mod_lt A (show 0 < 2 ^ 32 by decide)
  have b0 := Nat.mod_lt B (show 0 < 2 ^ 32 by decide)
  have a1 : A / 2 ^ 32 < 2 ^ 32 := by omega
  have b1 : B / 2 ^ 32 < 2 ^ 32 := by omega
  generalize A / 2 ^ 32 = A1 at *
  generalize B / 2 ^ 32 = B1 at *
  generalize A % 2 ^ 32 = A0 at *
  generalize B % 2 ^ 32 = B0 at *
  have small : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := fun hx hy =>
    Nat.mul_le_mul (by omega) (by omega)
  have p11 := small a1 b1
  have p10 := small a1 b0
  have p01 := small a0 b1
  have p00 := small a0 b0
  have e : A * B = 2 ^ 64 * (A1 * B1) + 2 ^ 32 * (A1 * B0) + 2 ^ 32 * (A0 * B1) + A0 * B0 := by
    subst eA eB; grind
  rw [e]
  generalize A1 * B1 = P11 at *
  generalize A1 * B0 = P10 at *
  generalize A0 * B1 = P01 at *
  generalize A0 * B0 = P00 at *
  omega

end JsonLib.Internal
