/-
# Numbers: construction and conversion

`make_toRat`, `ofInt_toRat`: `make` and `ofInt` give the number meant.

*Without a limit* (`toInt?_ok`, `toNat?_ok`, `toRat_eq`): the result is exactly the number, for every number that
is an integer, or a natural number; and the errors say exactly that it is not (`toInt?_error`, `toNat?_error`). There
is no hypothesis about size. That the memory suffices is not stated.

*With a limit* (`toIntUpTo?`, …): the same, with one more outcome. The error `tooManyZeros` is returned exactly
when the number is of the type asked for and needs more zeros than the limit (`*_tooManyZeros`), so it is never
confused with another; and the size of a result is bounded by the digits stored plus the limit (`*_size`).

The fixed-size integers need no limit: `toIntOfBits?_eq`.
-/
module

public import JsonLib.Number
public import JsonSpec.Spec
public import JsonSpec.Proofs.Decimal

public section

namespace JsonLib.JsonNumber
open JsonLib.Internal.JsonNumber

open JsonSpec Internal

/-- The number in the sense of the specification. -/
@[expose] def decimal (n : JsonNumber) : Decimal where
  coefficient := (Internal.JsonNumber.signed n)
  exponent := n.exp
  reduced := by
    obtain ⟨neg, c, e, h⟩ := n
    cases neg <;> simp only [signed] <;> simp at * <;> omega

/-! ## The number of a coefficient and an exponent -/

theorem mul_ten_zpow {c k : Nat} (h : c % 10 ^ k = 0) (x : Int) :
    ((c / 10 ^ k : Nat) : Rat) * (10 : Rat) ^ (x + (k : Nat)) = c * (10 : Rat) ^ x := by
  have e : ((c / 10 ^ k : Nat) : Rat) * (10 : Rat) ^ k = c := by
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
    exact_mod_cast congrArg (Nat.cast (R := Rat)) this
  rw [Decimal.ten_zpow_add, Rat.zpow_natCast]
  conv => rhs; rw [← e]
  grind

theorem stripPowers_eq (k : Nat) (c : Nat) (x : Int) :
    ((stripPowers c x k).1 : Rat) * (10 : Rat) ^ (stripPowers c x k).2 = c * (10 : Rat) ^ x := by
  induction k generalizing c x with
  | zero =>
    rw [stripPowers]
    split
    · next h => exact mul_ten_zpow (k := 1) h x
    · rfl
  | succ k ih =>
    rw [stripPowers]
    simp only [pow10_eq, pow2_eq]
    split
    · next h => rw [ih, mul_ten_zpow h]
    · exact ih c x

/-- The sign as a factor. -/
@[expose] def sign (neg : Bool) : Rat := if neg then -1 else 1

theorem toRat_sign (n : JsonNumber) : n.decimal.toRat = sign n.neg * (n.coeff * (10 : Rat) ^ n.exp) := by
  simp only [Decimal.toRat, decimal, sign, signed]
  cases n.neg <;> simp <;> grind

theorem zero_toRat : zero.decimal.toRat = 0 := by
  rw [toRat_sign]; simp [zero]

theorem stripOne_toRat (neg : Bool) (c : Nat) (x : Int) (h : c ≠ 0) :
    (stripOne neg c x h).decimal.toRat = sign neg * (c * (10 : Rat) ^ x) := by
  induction c using Nat.strongRecOn generalizing x with
  | ind c ih =>
    rw [stripOne]
    split
    · rw [toRat_sign]
    · next h' =>
      rw [ih (c / 10) (by omega), ← mul_ten_zpow (c := c) (k := 1) (by omega) x]
      rfl

theorem makeSlow_toRat (neg : Bool) (c : Nat) (x : Int) :
    (makeSlow neg c x).decimal.toRat = sign neg * (c * (10 : Rat) ^ x) := by
  unfold makeSlow
  split
  · next h => subst h; rw [zero_toRat]; simp
  split
  · exact stripOne_toRat neg c x _
  · have e := stripPowers_eq (log2 (log2 c)) c x
    generalize stripPowers c x (log2 (log2 c)) = r at e
    obtain ⟨c', x'⟩ := r
    dsimp only at e ⊢
    split
    · rw [stripOne_toRat, e]
    · next h =>
      cases Classical.not_not.1 h
      rw [zero_toRat, ← e]; simp

/-- **`make neg c x` is the number `±c · 10^x`.** -/
theorem make_toRat (neg : Bool) (c : Nat) (x : Int) :
    (make neg c x).decimal.toRat = (if neg then -1 else 1) * (c * (10 : Rat) ^ x) := by
  rw [make]
  split
  · rw [toRat_sign]; rfl
  · exact makeSlow_toRat neg c x

/-- **`ofInt i` is the number `i`.** -/
theorem ofInt_toRat (i : Int) : (ofInt i).decimal.toRat = i := by
  rw [ofInt, make_toRat]
  have e : (i : Rat) = (if decide (i < 0) then -1 else 1) * ((i.natAbs : Int) : Rat) := by
    by_cases h : i < 0
    · simp only [h, decide_true, ite_true, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)]; push_cast; grind
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Int.natAbs_of_nonneg (Int.not_lt.1 h)]; grind
  rw [e, Rat.intCast_natCast]; simp

/-! ## Limits -/

/-- The bound allows `k` zeros: at most `maxZeros`, and in any case at most `zeroCap`, `2^32 - 1` (`zeroBound`). -/
@[expose] def Allows (maxZeros : Option Nat) (k : Nat) : Prop := k ≤ zeroBound maxZeros

theorem allows_iff {b : Option Nat} {k : Nat} : Allows b k ↔ (∀ z, b = some z → k ≤ z) ∧ k ≤ zeroCap := by
  unfold Allows zeroBound zeroCap
  cases b with
  | none => simp
  | some z => simp only [Option.some.injEq, forall_eq']; omega

theorem allows_some {z k : Nat} (h : Allows (some z) k) : k ≤ z := (allows_iff.1 h).1 z rfl

theorem allows_none {k : Nat} (h : k ≤ zeroCap) : Allows none k := allows_iff.2 ⟨fun _ e => (nomatch e), h⟩

theorem limited_ok {α : Type} {b : Option Nat} {k : Nat} {v : Unit → α} {x : α} :
    limited b k v = .ok x ↔ x = v () ∧ Allows b k := by
  unfold limited Allows
  by_cases h : k ≤ zeroBound b <;> simp [h, eq_comm]

theorem limited_error {α : Type} {b : Option Nat} {k : Nat} {v : Unit → α} {e : ConvertError} :
    limited b k v = .error e ↔ zeroBound b < k ∧ e = .tooManyZeros (zeroBound b) := by
  unfold limited
  by_cases h : k ≤ zeroBound b <;> simp [h, eq_comm, Nat.not_le.1]
  omega

/-- A number is an integer exactly when its exponent is not negative. -/
theorem toRat_eq_int {n : JsonNumber} {i : Int} :
    n.decimal.toRat = i ↔ 0 ≤ n.exp ∧ i = (Internal.JsonNumber.signed n) * 10 ^ n.exp.toNat := by
  constructor
  · intro h
    have hn : 0 ≤ n.exp := by
      apply Classical.byContradiction; intro hlt
      have hlt : n.exp < 0 := Int.not_le.1 hlt
      rcases n.decimal.reduced with hr | ⟨_, hr⟩
      · have := (Decimal.eq_of_mul_zpow_eq (c' := i) (e' := 0) (Int.le_of_lt hlt) hr (by
          simpa [Decimal.toRat, decimal] using h)).2
        omega
      · exact absurd hr (Int.ne_of_lt hlt)
    refine ⟨hn, ?_⟩
    have e : n.exp = (n.exp.toNat : Int) := (Int.toNat_of_nonneg hn).symm
    rw [Decimal.toRat, show n.decimal.exponent = n.exp from rfl, e, Rat.zpow_natCast] at h
    exact_mod_cast h.symm
  · rintro ⟨hn, rfl⟩
    have e : n.exp = (n.exp.toNat : Int) := (Int.toNat_of_nonneg hn).symm
    rw [Decimal.toRat, show n.decimal.exponent = n.exp from rfl, show n.decimal.coefficient = (Internal.JsonNumber.signed n) from rfl]
    conv => lhs; rw [e]
    rw [Rat.zpow_natCast]
    push_cast
    rfl

/-! ## Integers, with a limit -/

theorem toIntUpTo?_ok {n : JsonNumber} {b : Option Nat} {i : Int} :
    n.toIntUpTo? b = .ok i ↔ n.decimal.toRat = i ∧ Allows b n.exp.toNat := by
  rw [toRat_eq_int, toIntUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  · next h => rw [limited_ok]; simp [Int.not_lt.1 h]

theorem toIntUpTo?_notInteger {n : JsonNumber} {b : Option Nat} :
    n.toIntUpTo? b = .error .notInteger ↔ ¬ ∃ i : Int, n.decimal.toRat = i := by
  simp only [toRat_eq_int, toIntUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  · next h => rw [limited_error]; simp [Int.not_lt.1 h]

theorem toIntUpTo?_tooManyZeros {n : JsonNumber} {b : Option Nat} {z : Nat} :
    n.toIntUpTo? b = .error (.tooManyZeros z) ↔ (∃ i : Int, n.decimal.toRat = i) ∧ z = zeroBound b ∧ z < n.exp.toNat := by
  simp only [toRat_eq_int, toIntUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  · next h =>
    rw [limited_error]; simp only [Int.not_lt.1 h, true_and, exists_eq, ConvertError.tooManyZeros.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩

/-- `k` digits are stored and `z` zeros allowed: the result has at most `k + z` digits. -/
theorem toIntUpTo?_size {n : JsonNumber} {z k : Nat} {i : Int} (h : n.toIntUpTo? (some z) = .ok i)
    (hk : n.coeff < 10 ^ k) : i.natAbs < 10 ^ (k + z) := by
  obtain ⟨h, hz⟩ := toIntUpTo?_ok.1 h
  obtain ⟨_, rfl⟩ := toRat_eq_int.1 h
  have hs : (Internal.JsonNumber.signed n).natAbs = n.coeff := by unfold signed; split <;> simp
  rw [Int.natAbs_mul, hs, Int.natAbs_pow, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (allows_some hz)) (Nat.pow_pos (by decide))

/-! ## Natural numbers, with a limit -/

theorem signed_of_neg {n : JsonNumber} (h : n.neg = true) : (Internal.JsonNumber.signed n) < 0 := by
  have := n.reduced
  simp only [h, signed, ite_true]
  simp only [h, Bool.true_eq_false, false_and, or_false] at this
  omega

theorem toRat_eq_nat {n : JsonNumber} {k : Nat} :
    n.decimal.toRat = k ↔ n.neg = false ∧ 0 ≤ n.exp ∧ k = n.coeff * 10 ^ n.exp.toNat := by
  rw [← Rat.intCast_natCast, toRat_eq_int]
  cases h : n.neg with
  | true =>
    have := Int.mul_neg_of_neg_of_pos (signed_of_neg h) (Int.pow_pos (by decide) : (0 : Int) < 10 ^ n.exp.toNat)
    simp; omega
  | false => simp only [signed, h, Bool.false_eq_true, ite_false, true_and]; norm_cast

theorem toNatUpTo?_ok {n : JsonNumber} {b : Option Nat} {k : Nat} :
    n.toNatUpTo? b = .ok k ↔ n.decimal.toRat = k ∧ Allows b n.exp.toNat := by
  rw [toRat_eq_nat, toNatUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  split
  · next h => simp [h]
  · next h h' => rw [limited_ok]; simp [Int.not_lt.1 h, h']

theorem toNatUpTo?_notInteger {n : JsonNumber} {b : Option Nat} :
    n.toNatUpTo? b = .error .notInteger ↔ ¬ ∃ i : Int, n.decimal.toRat = i := by
  simp only [toRat_eq_int, toNatUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  split
  · next h _ => simp [Int.not_lt.1 h]
  · next h _ => rw [limited_error]; simp [Int.not_lt.1 h]

theorem toNatUpTo?_negative {n : JsonNumber} {b : Option Nat} :
    n.toNatUpTo? b = .error .negative ↔ ∃ i : Int, n.decimal.toRat = i ∧ i < 0 := by
  have hp : (0 : Int) < 10 ^ n.exp.toNat := Int.pow_pos (by decide)
  simp only [toRat_eq_int, toNatUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  split
  · next h h' => simp [Int.not_lt.1 h, Int.mul_neg_of_neg_of_pos (signed_of_neg h') hp]
  · next h h' =>
    rw [limited_error]
    have : 0 ≤ (Internal.JsonNumber.signed n) := by simp [signed, h']
    have := Int.mul_nonneg this (Int.le_of_lt hp)
    simp; omega

theorem toNatUpTo?_tooManyZeros {n : JsonNumber} {b : Option Nat} {z : Nat} :
    n.toNatUpTo? b = .error (.tooManyZeros z) ↔ (∃ k : Nat, n.decimal.toRat = k) ∧ z = zeroBound b ∧ z < n.exp.toNat := by
  simp only [toRat_eq_nat, toNatUpTo?]
  split
  · next h => simp [Int.not_le.2 h]
  split
  · next h => simp [h]
  · next h h' =>
    rw [limited_error]
    simp only [Int.not_lt.1 h, Bool.eq_false_iff.2 h', true_and, exists_eq, ConvertError.tooManyZeros.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩

theorem toNatUpTo?_size {n : JsonNumber} {z k i : Nat} (h : n.toNatUpTo? (some z) = .ok i) (hk : n.coeff < 10 ^ k) :
    i < 10 ^ (k + z) := by
  obtain ⟨h, hz⟩ := toNatUpTo?_ok.1 h
  obtain ⟨_, _, rfl⟩ := toRat_eq_nat.1 h
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (allows_some hz)) (Nat.pow_pos (by decide))

/-! ## Rational numbers -/

theorem toRatUpTo?_ok {n : JsonNumber} {b : Option Nat} {q : Rat} :
    n.toRatUpTo? b = .ok q ↔ q = n.decimal.toRat ∧ Allows b n.exp.natAbs := limited_ok

theorem toRatUpTo?_error {n : JsonNumber} {b : Option Nat} {e : ConvertError} :
    n.toRatUpTo? b = .error e ↔ zeroBound b < n.exp.natAbs ∧ e = .tooManyZeros (zeroBound b) := limited_error

/-! ## Without a limit but `zeroCap`

`none` sets no limit of its own; the cap `zeroCap`, `2^32 - 1` zeros, still holds, so that no power too large for the runtime
is computed. -/

/-- The conversion gives exactly the number, if it is an integer with at most `zeroCap` zeros. -/
theorem toInt?_ok {n : JsonNumber} {i : Int} : n.toInt? = .ok i ↔ n.decimal.toRat = i ∧ n.exp.toNat ≤ zeroCap := by
  rw [toInt?, toIntUpTo?_ok, Allows, zeroBound]

/-- The errors: the number is no integer, or it needs more than `zeroCap` zeros. -/
theorem toInt?_error {n : JsonNumber} {e : ConvertError} :
    n.toInt? = .error e ↔ e = .notInteger ∧ (¬ ∃ i : Int, n.decimal.toRat = i) ∨
      e = .tooManyZeros zeroCap ∧ (∃ i : Int, n.decimal.toRat = i) ∧ zeroCap < n.exp.toNat := by
  cases e with
  | notInteger => rw [toInt?, toIntUpTo?_notInteger]; simp
  | negative => unfold toInt? toIntUpTo? limited; split <;> (try split) <;> simp_all
  | tooManyZeros z => rw [toInt?, toIntUpTo?_tooManyZeros]; simp [zeroBound]; grind

theorem toNat?_ok {n : JsonNumber} {k : Nat} : n.toNat? = .ok k ↔ n.decimal.toRat = k ∧ n.exp.toNat ≤ zeroCap := by
  rw [toNat?, toNatUpTo?_ok, Allows, zeroBound]

/-- The errors: the number is no integer, a negative one, or one that needs more than `zeroCap` zeros. -/
theorem toNat?_error {n : JsonNumber} {e : ConvertError} :
    n.toNat? = .error e ↔ e = .notInteger ∧ (¬ ∃ i : Int, n.decimal.toRat = i) ∨
      e = .negative ∧ (∃ i : Int, n.decimal.toRat = i ∧ i < 0) ∨
      e = .tooManyZeros zeroCap ∧ (∃ k : Nat, n.decimal.toRat = k) ∧ zeroCap < n.exp.toNat := by
  cases e with
  | notInteger => rw [toNat?, toNatUpTo?_notInteger]; simp
  | negative => rw [toNat?, toNatUpTo?_negative]; simp
  | tooManyZeros z => rw [toNat?, toNatUpTo?_tooManyZeros]; simp [zeroBound]; grind

theorem toRat_eq {n : JsonNumber} : n.toRat = n.decimal.toRat := rfl

/-! ## Fixed-size integers -/

/-- The answer is right for every number, without a bound on zeros. -/
theorem toIntOfBits?_eq {n : JsonNumber} {bits : Nat} {i : Int} :
    (Internal.JsonNumber.toIntOfBits? n) bits = some i ↔ n.decimal.toRat = i ∧ -2 ^ bits ≤ i ∧ i < 2 ^ bits := by
  rw [toRat_eq_int, toIntOfBits?]
  split
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨h0, rfl⟩, h1, h2⟩
    have hb : (bits : Int) < n.exp := by omega
    have hs : 1 ≤ (Internal.JsonNumber.signed n).natAbs := by
      have := n.reduced
      unfold signed; split <;> simp <;> omega
    have key : 2 ^ bits < ((Internal.JsonNumber.signed n) * 10 ^ n.exp.toNat).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have e1 : 2 ^ bits < 2 ^ n.exp.toNat := Nat.pow_lt_pow_right (by decide) (by omega)
      have e2 : 2 ^ n.exp.toNat ≤ 10 ^ n.exp.toNat := Nat.pow_le_pow_left (by decide) _
      have e3 := Nat.mul_le_mul_right (10 ^ n.exp.toNat) hs
      simp only [show (10 : Int).natAbs = 10 from rfl]
      omega
    have hc : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by simp
    generalize (Internal.JsonNumber.signed n) * 10 ^ n.exp.toNat = v at *
    omega
  · next h =>
    have h : 0 ≤ n.exp := by omega
    have hb : ((2 ^ bits : Nat) : Int) = 2 ^ bits := by simp
    have hc : ((n.coeff * 10 ^ n.exp.toNat : Nat) : Int) = n.coeff * 10 ^ n.exp.toNat := by simp
    have hw := Nat.two_pow_pos bits
    simp only [h, true_and, pow10_eq, atMostPow2_iff, belowPow2_iff, signed]
    cases n.neg <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.neg_mul, ← hc, ← hb] <;>
      generalize n.coeff * 10 ^ n.exp.toNat = v <;> generalize 2 ^ bits = w at * <;> split <;>
      simp only [Option.some.injEq, reduceCtorEq, false_iff] <;> omega

theorem toNatOfBits?_eq {n : JsonNumber} {bits k : Nat} :
    (Internal.JsonNumber.toNatOfBits? n) bits = some k ↔ n.decimal.toRat = k ∧ k < 2 ^ bits := by
  rw [toRat_eq_nat, toNatOfBits?]
  split
  · next h =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨h0, h1, rfl⟩, h2⟩
    have hb : bits < n.exp.toNat := by simp only [h0, Bool.false_eq_true, false_or] at h; omega
    have hs : 1 ≤ n.coeff := by have := n.reduced; omega
    have e1 : 2 ^ bits < 2 ^ n.exp.toNat := Nat.pow_lt_pow_right (by decide) hb
    have e2 : 2 ^ n.exp.toNat ≤ 10 ^ n.exp.toNat := Nat.pow_le_pow_left (by decide) _
    have e3 := Nat.mul_le_mul_right (10 ^ n.exp.toNat) hs
    rw [Nat.one_mul] at e3
    exact absurd h2 (Nat.not_lt.2 (Nat.le_trans (Nat.le_of_lt e1) (Nat.le_trans e2 e3)))
  · next h =>
    simp only [not_or, Bool.not_eq_true] at h
    simp only [h.1, Int.not_lt.1 h.2.1, true_and, pow10_eq, belowPow2_iff]
    split <;> simp <;> grind

/-- With `f` and `g` inverse to each other in the range. -/
theorem toNatOfBits?_map {α : Type} {f : Nat → α} {g : α → Nat} {bits : Nat} (hr : ∀ x, g x < 2 ^ bits)
    (hg : ∀ x, f (g x) = x) (hf : ∀ k, k < 2 ^ bits → g (f k) = k) {n : JsonNumber} {x : α} :
    ((Internal.JsonNumber.toNatOfBits? n) bits).map f = some x ↔ n.decimal.toRat = g x := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨h1, h2⟩ := toNatOfBits?_eq.1 hk
    rw [hf k h2]; exact h1
  · intro h; exact ⟨_, toNatOfBits?_eq.2 ⟨h, hr x⟩, hg x⟩

theorem toIntOfBits?_map {α : Type} {f : Int → α} {g : α → Int} {bits : Nat} (hr : ∀ x, -2 ^ bits ≤ g x ∧ g x < 2 ^ bits)
    (hg : ∀ x, f (g x) = x) (hf : ∀ i, -2 ^ bits ≤ i → i < 2 ^ bits → g (f i) = i) {n : JsonNumber} {x : α} :
    ((Internal.JsonNumber.toIntOfBits? n) bits).map f = some x ↔ n.decimal.toRat = g x := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h1, h2, h3⟩ := toIntOfBits?_eq.1 hi
    rw [hf i h2 h3]; exact h1
  · intro h; exact ⟨_, toIntOfBits?_eq.2 ⟨h, hr x⟩, hg x⟩

/-! Each conversion gives exactly the number, and fails exactly if the number is none of the type. -/

theorem toUInt8?_eq {n : JsonNumber} {u : UInt8} : n.toUInt8? = some u ↔ n.decimal.toRat = u.toNat :=
  toNatOfBits?_map UInt8.toNat_lt (fun _ => UInt8.ofNat_toNat) fun _ h => UInt8.toNat_ofNat_of_lt' h

theorem toUInt16?_eq {n : JsonNumber} {u : UInt16} : n.toUInt16? = some u ↔ n.decimal.toRat = u.toNat :=
  toNatOfBits?_map UInt16.toNat_lt (fun _ => UInt16.ofNat_toNat) fun _ h => UInt16.toNat_ofNat_of_lt' h

theorem toUInt32?_eq {n : JsonNumber} {u : UInt32} : n.toUInt32? = some u ↔ n.decimal.toRat = u.toNat :=
  toNatOfBits?_map UInt32.toNat_lt (fun _ => UInt32.ofNat_toNat) fun _ h => UInt32.toNat_ofNat_of_lt' h

theorem toUInt64?_eq {n : JsonNumber} {u : UInt64} : n.toUInt64? = some u ↔ n.decimal.toRat = u.toNat :=
  toNatOfBits?_map UInt64.toNat_lt (fun _ => UInt64.ofNat_toNat) fun _ h => UInt64.toNat_ofNat_of_lt' h

theorem toUSize?_eq {n : JsonNumber} {u : USize} : n.toUSize? = some u ↔ n.decimal.toRat = u.toNat :=
  toNatOfBits?_map USize.toNat_lt_two_pow_numBits (fun _ => USize.ofNat_toNat) fun _ h => USize.toNat_ofNat_of_lt' h

theorem toInt8?_eq {n : JsonNumber} {u : Int8} : n.toInt8? = some u ↔ n.decimal.toRat = u.toInt :=
  toIntOfBits?_map (fun u => ⟨u.le_toInt, u.toInt_lt⟩) Int8.ofInt_toInt fun _ h h' => Int8.toInt_ofInt_of_le h h'

theorem toInt16?_eq {n : JsonNumber} {u : Int16} : n.toInt16? = some u ↔ n.decimal.toRat = u.toInt :=
  toIntOfBits?_map (fun u => ⟨u.le_toInt, u.toInt_lt⟩) Int16.ofInt_toInt fun _ h h' => Int16.toInt_ofInt_of_le h h'

theorem toInt32?_eq {n : JsonNumber} {u : Int32} : n.toInt32? = some u ↔ n.decimal.toRat = u.toInt :=
  toIntOfBits?_map (fun u => ⟨u.le_toInt, u.toInt_lt⟩) Int32.ofInt_toInt fun _ h h' => Int32.toInt_ofInt_of_le h h'

theorem toInt64?_eq {n : JsonNumber} {u : Int64} : n.toInt64? = some u ↔ n.decimal.toRat = u.toInt :=
  toIntOfBits?_map (fun u => ⟨u.le_toInt, u.toInt_lt⟩) Int64.ofInt_toInt fun _ h h' => Int64.toInt_ofInt_of_le h h'

theorem toISize?_eq {n : JsonNumber} {u : ISize} : n.toISize? = some u ↔ n.decimal.toRat = u.toInt :=
  toIntOfBits?_map (fun u => ⟨u.two_pow_numBits_le_toInt, u.toInt_lt_two_pow_numBits⟩) ISize.ofInt_toInt
    fun _ h h' => ISize.toInt_ofInt_of_two_pow_numBits_le h h'

/-! ## Whether a number is an integer, and how many digits it has -/

theorem isInteger_iff {n : JsonNumber} : n.isInteger = true ↔ ∃ i : Int, n.decimal.toRat = i := by
  simp only [isInteger, decide_eq_true_eq, toRat_eq_int, exists_and_left, exists_eq, and_true]

theorem digitsFrom_spec (c k : Nat) :
    k ≤ digitsFrom c k ∧ c < 10 ^ digitsFrom c k ∧ ∀ d, k ≤ d → c < 10 ^ d → digitsFrom c k ≤ d := by
  fun_induction digitsFrom c k with
  | case1 k h =>
    simp only [pow10_eq] at h
    exact ⟨Nat.le_refl _, h, fun d hd _ => hd⟩
  | case2 k h ih =>
    simp only [pow10_eq] at h
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨by omega, h2, fun d hd hc => ?_⟩
    rcases Nat.eq_or_lt_of_le hd with rfl | hd'
    · exact absurd hc h
    · exact h3 d hd' hc

/-- `digitCount c` is the least `d` with `c < 10^d`. -/
theorem digitCount_spec (c : Nat) : c < 10 ^ digitCount c ∧ ∀ d, c < 10 ^ d → digitCount c ≤ d := by
  unfold digitCount
  dsimp only
  split
  · obtain ⟨_, h2, h3⟩ := digitsFrom_spec c 0
    exact ⟨h2, fun d hc => h3 d (Nat.zero_le _) hc⟩
  · next h =>
    simp only [pow10_eq] at h
    obtain ⟨_, h2, h3⟩ := digitsFrom_spec c ((c.log2 * 1233) >>> 12)
    refine ⟨h2, fun d hc => ?_⟩
    by_cases hd : (c.log2 * 1233) >>> 12 ≤ d
    · exact h3 d hd hc
    · exact absurd (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))) h

/-- A coefficient other than 0 has at least `digitCount c - 1` digits. -/
theorem digitCount_le {c : Nat} (hc : c ≠ 0) : 0 < digitCount c ∧ 10 ^ (digitCount c - 1) ≤ c := by
  obtain ⟨h1, h2⟩ := digitCount_spec c
  have hp : 0 < digitCount c := by
    apply Nat.pos_of_ne_zero; intro h; rw [h] at h1; omega
  refine ⟨hp, Nat.le_of_not_lt fun h => ?_⟩
  have := h2 _ h
  omega

/-- **The digits of an integer**: where the value of `n` is an integer `i`, also when `n` is written with a fraction or an
exponent (`1.50e2`, `1e3`), `|i| < 10^d` for `d = n.integerDigits`, and `10^(d-1) ≤ |i|` if `i` is not 0: `d` is the number of
digits of `i`. Nothing is said of a number whose value is not an integer. -/
theorem integerDigits_spec {n : JsonNumber} {i : Int} (h : n.decimal.toRat = i) :
    i.natAbs < 10 ^ n.integerDigits.toNat ∧ (i ≠ 0 → 10 ^ (n.integerDigits.toNat - 1) ≤ i.natAbs) := by
  obtain ⟨he, rfl⟩ := toRat_eq_int.1 h
  have hs : (Internal.JsonNumber.signed n).natAbs = n.coeff := by unfold signed; split <;> simp
  have ht : n.integerDigits.toNat = digitCount n.coeff + n.exp.toNat := by unfold integerDigits; omega
  rw [Int.natAbs_mul, hs, Int.natAbs_pow, ht]
  simp only [Int.reduceAbs]
  refine ⟨?_, fun hi => ?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (digitCount_spec _).1 (Nat.le_refl _) (Nat.pow_pos (by decide))
  · have hc : n.coeff ≠ 0 := by
      intro e; apply hi; rw [Int.natAbs_eq_zero.1 (hs.trans e), Int.zero_mul]
    obtain ⟨hp, hle⟩ := digitCount_le hc
    rw [show digitCount n.coeff + n.exp.toNat - 1 = (digitCount n.coeff - 1) + n.exp.toNat by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hle

end JsonLib.JsonNumber
