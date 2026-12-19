/-
# Powers, logarithms and products of words

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`10 ^ k` and `2 ^ k` are computed by the library for large integers (GMP) even if the result is 1, which costs about 400
instructions, and `Nat.log2` goes through the bits one by one. The conversions of numbers need them all the time.

In the logic `pow10 k` is `10 ^ k`, and so for `pow2` and `log2`: a proof by computation sees nothing else. The compiled program
takes the fast versions instead, by the theorems marked `csimp`, which prove that they are equal.
-/
module

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Powers -/

/-- `10^0`, …, `10^250`. -/
def powersOfTen : Array Nat := Array.ofFn (n := 251) fun i => 10 ^ i.val
/-- `2^0`, …, `2^64`. -/
def powersOfTwo : Array Nat := Array.ofFn (n := 65) fun i => 2 ^ i.val

/-- `10^k`, from a table where this is possible. -/
def pow10 (k : Nat) : Nat := 10 ^ k
/-- `2^k`, from a table where this is possible. -/
def pow2 (k : Nat) : Nat := 2 ^ k

/-- `pow10`, as it is compiled. -/
@[inline] def pow10Fast (k : Nat) : Nat := if h : k < powersOfTen.size then powersOfTen[k] else 10 ^ k
/-- `pow2`, as it is compiled. -/
@[inline] def pow2Fast (k : Nat) : Nat := if h : k < powersOfTwo.size then powersOfTwo[k] else 2 ^ k

@[csimp] theorem pow10_fast : @pow10 = @pow10Fast := by
  funext k; unfold pow10 pow10Fast powersOfTen; split <;> simp
@[csimp] theorem pow2_fast : @pow2 = @pow2Fast := by
  funext k; unfold pow2 pow2Fast powersOfTwo; split <;> simp

-- Not just `rfl`: then `simp` would rewrite without a proof, and leave the old power in instances of `Decidable`.
@[simp] theorem pow10_eq (k : Nat) : pow10 k = 10 ^ k := Eq.trans rfl rfl
@[simp] theorem pow2_eq (k : Nat) : pow2 k = 2 ^ k := Eq.trans rfl rfl

/-! ## Comparisons

A literal from 2^63 on is a large integer, and a comparison with it a call. The first test here spares it. -/

/-- `n < 2^64`. -/
@[inline] def isWord (n : Nat) : Bool := n ≤ 9223372036854775807 || n < 18446744073709551616
/-- `n < 2^k`. -/
@[inline] def belowPow2 (n k : Nat) : Bool := (63 ≤ k && n ≤ 9223372036854775807) || n < pow2 k
/-- `n ≤ 2^k`. -/
@[inline] def atMostPow2 (n k : Nat) : Bool := (63 ≤ k && n ≤ 9223372036854775807) || n ≤ pow2 k

@[simp] theorem isWord_iff {n : Nat} : isWord n = true ↔ n < 18446744073709551616 := by
  simp only [isWord, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem two_pow_63 {k : Nat} (h : 63 ≤ k) : 9223372036854775808 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by decide) h

@[simp] theorem belowPow2_iff {n k : Nat} : belowPow2 n k = true ↔ n < 2 ^ k := by
  simp only [belowPow2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, pow2_eq]
  refine ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
  have := two_pow_63 h.1; omega

@[simp] theorem atMostPow2_iff {n k : Nat} : atMostPow2 n k = true ↔ n ≤ 2 ^ k := by
  simp only [atMostPow2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, pow2_eq]
  refine ⟨fun h => h.elim (fun h => ?_) id, .inr⟩
  have := two_pow_63 h.1; omega

/-! ## The logarithm -/

/-- `k` if `n` has more than `k` bits, else 0. -/
@[inline] def halfWidth (n k : UInt64) : UInt64 := if n >>> k = 0 then 0 else k

/-- `Nat.log2` of a word, by halves. -/
def logWord (n : UInt64) : Nat :=
  let a := halfWidth n 32
  let n := n >>> a
  let b := halfWidth n 16
  let n := n >>> b
  let c := halfWidth n 8
  let n := n >>> c
  let d := halfWidth n 4
  let n := n >>> d
  let e := halfWidth n 2
  let n := n >>> e
  let f := halfWidth n 1
  (a + b + c + d + e + f).toNat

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

/-- The number of the highest bit; 0 for 0. -/
def log2 (n : Nat) : Nat := n.log2
/-- `log2`, as it is compiled. -/
@[inline] def log2Fast (n : Nat) : Nat := if isWord n then logWord n.toUInt64 else n.log2
@[csimp] theorem log2_fast : @log2 = @log2Fast := by
  funext n
  unfold log2 log2Fast
  split
  · next h => rw [logWord_eq, UInt64.toNat_ofNat_of_lt' (isWord_iff.1 h)]
  · rfl

@[simp] theorem log2_eq (n : Nat) : log2 n = n.log2 := Eq.trans rfl rfl

/-! ## The product -/

/-- `a * b / 2^64`, from the products of the halves. -/
def mulHigh (a b : UInt64) : UInt64 :=
  let a1 := a >>> 32
  let a0 := a &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let u := a1 * b0 + (a0 * b0) >>> 32
  let v := a0 * b1 + (u &&& 0xFFFFFFFF)
  a1 * b1 + u >>> 32 + v >>> 32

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

/-! ## The absolute value of an `Int64` -/

/-- The absolute value; for the least number it is 2^63. -/
@[inline] def magnitude (n : Int64) : UInt64 := if n < 0 then 0 - n.toUInt64 else n.toUInt64

theorem magnitude_toNat (n : Int64) : (magnitude n).toNat = n.toInt.natAbs := by
  have h : n.toInt = if 2 * n.toUInt64.toNat < 2 ^ 64 then (n.toUInt64.toNat : Int) else n.toUInt64.toNat - (2 ^ 64 : Nat) :=
    BitVec.toInt_eq_toNat_cond n.toBitVec
  have hl := n.toUInt64.toNat_lt
  have h0 : n < 0 ↔ n.toInt < 0 := Int64.lt_iff_toInt_lt
  unfold magnitude
  by_cases hn : n < 0
  · rw [ite_eq_left hn, UInt64.toNat_sub, UInt64.toNat_zero]
    have := h0.1 hn
    split at h <;> omega
  · rw [ite_eq_right hn]
    have := mt h0.2 hn
    split at h <;> omega

end JsonLib.Internal
