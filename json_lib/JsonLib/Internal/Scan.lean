/-
# The inner loops

Each has the form `ByteArray → USize → USize`: from a position to a position. The model of a loop over a
class of bytes is `find`, on natural numbers; that loop and model agree is proved in
`JsonLibVerif.Index`.
-/
module

public import JsonLib.Internal.Machine
public import JsonLib.Internal.Packed

@[expose] public section

namespace JsonLib.Internal

theorem usize_le (a : ByteArray) : a.usize.toNat ≤ a.size := by
  simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']
  exact Nat.mod_le _ _

theorem lt_size {a : ByteArray} {i : USize} (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) (usize_le a)

theorem toNat_succ {a : ByteArray} {i : USize} (h : i < a.usize) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.1 h
  have := a.usize.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)

/-- The first position from `i` whose byte is not in the class `p`. -/
def find (p : UInt8 → Bool) (a : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then if p a[i] then find p a (i + 1) else i else i
termination_by a.size - i

/-- The first position from `i` whose byte is not whitespace. -/
def skipWs (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then skipWs a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The first position from `i` whose byte is not a digit. -/
def digitsEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isDigit (a.uget i (lt_size h)) then digitsEnd a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The first position from `i` whose byte does not stand for itself in a string. -/
def plainEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainEnd a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-! ## Plain bytes, eight at a time

`plainEnd` is compiled as `plainEndFast`. The first byte is tested where the function is called, since in text that is not ASCII many
runs of plain bytes are empty. The next 16 are looked at one by one, as most strings are short. After them eight bytes are read as one word,
which the C compiler makes one load. A word that does not pass the test is read again byte by byte, so it only has to be shown that all
bytes of a word that passes are plain. -/

/-- All eight bytes of the word are plain. The highest bit of each byte is looked at: it is set in the byte itself from 0x80 on, and in a
difference if the byte is too small, with or without a borrow from the bytes below. (The word itself in the "or" only makes the proof easier:
from 0x80 on, the bit is also set in one of the last two differences.) -/
@[inline] def allPlain (w : UInt64) : Bool :=
  (w ||| (w - 0x2020202020202020) ||| ((w ^^^ 0x2222222222222222) - 0x0101010101010101)
    ||| ((w ^^^ 0x5C5C5C5C5C5C5C5C) - 0x0101010101010101)) &&& 0x8080808080808080 == 0

/-- Byte `k` of a word. -/
abbrev byteOf (w k : Nat) : Nat := w / 2 ^ (8 * k) % 256

theorem high_of_sub {w k : Nat} (hk : k < 8) (hw : w < 2 ^ 64) :
    (byteOf w k < 0x20 → (2 ^ 64 - 0x2020202020202020 + w) % 2 ^ 64 / 2 ^ (8 * k + 7) % 2 = 1) ∧
    (byteOf w k = 0 → (2 ^ 64 - 0x0101010101010101 + w) % 2 ^ 64 / 2 ^ (8 * k + 7) % 2 = 1) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [byteOf]; omega

theorem byteOf_xor (w c k : Nat) : byteOf (w ^^^ c) k = byteOf w k ^^^ byteOf c k := by
  simp only [byteOf, Nat.xor_div_two_pow, show 256 = 2 ^ 8 from rfl, Nat.xor_mod_two_pow]

theorem isPlain_byteOf {w : UInt64} (h : allPlain w = true) {k : Nat} (hk : k < 8) : isPlain (.ofNat (byteOf w.toNat k)) = true := by
  have hb : ∀ v : Nat, v.testBit (8 * k + 7) = decide (v / 2 ^ (8 * k + 7) % 2 = 1) := fun v => Nat.testBit_eq_decide_div_mod_eq
  have hm : (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true := by
    have : ∀ k < 8, (0x8080808080808080 : UInt64).toNat.testBit (8 * k + 7) = true := by decide +kernel
    exact this k hk
  have hc : ∀ k < 8, byteOf 0x2222222222222222 k = 0x22 ∧ byteOf 0x5C5C5C5C5C5C5C5C k = 0x5C := by decide +kernel
  have h := congrArg (fun v : UInt64 => v.toNat.testBit (8 * k + 7)) (beq_iff_eq.1 h)
  simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, UInt64.toNat_zero,
    Nat.zero_testBit, Bool.or_eq_false_iff, UInt64.toNat_sub, UInt64.toNat_xor] at h
  simp only [hb, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hw := w.toNat_lt
  have e1 : (0x2222222222222222 : UInt64).toNat = 0x2222222222222222 := rfl
  have e2 : (0x5C5C5C5C5C5C5C5C : UInt64).toNat = 0x5C5C5C5C5C5C5C5C := rfl
  have h2 := mt (high_of_sub hk hw).1 h2
  rw [e1] at h3; rw [e2] at h4
  have h3 := mt (high_of_sub hk (Nat.xor_lt_two_pow hw (by decide))).2 h3
  have h4 := mt (high_of_sub hk (Nat.xor_lt_two_pow hw (by decide))).2 h4
  have h1 : byteOf w.toNat k < 0x80 := by
    have : w.toNat / 2 ^ (8 * k + 7) = w.toNat / 2 ^ (8 * k) / 128 := by rw [Nat.div_div_eq_div_mul, Nat.pow_add]
    simp only [byteOf]; omega
  rw [byteOf_xor, (hc k hk).1] at h3
  rw [byteOf_xor, (hc k hk).2] at h4
  have : ∀ b < 0x80, ¬ b < 0x20 → ¬ b ^^^ 0x22 = 0 → ¬ b ^^^ 0x5C = 0 → isPlain (.ofNat b) = true := by decide +kernel
  exact this _ h1 h2 h3 h4

/-- A byte is put on top of a word. -/
theorem toNat_or_shift {x : UInt64} {b : UInt8} {s : UInt64} (hs : s.toNat ≤ 56) (hx : x.toNat < 2 ^ s.toNat) :
    (x ||| b.toUInt64 <<< s).toNat = x.toNat + b.toNat * 2 ^ s.toNat := by
  have hb := b.toNat_lt
  have h1 : b.toNat * 2 ^ s.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 hb)
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 64), UInt8.toNat_toUInt64, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt h1, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- Eight bytes as one word, the first one lowest. -/
@[inline] def word (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 ||| b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40
    ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56

theorem byteOf_word (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ∀ k, (h : k < 8) → byteOf (word b0 b1 b2 b3 b4 b5 b6 b7).toNat k = ([b0, b1, b2, b3, b4, b5, b6, b7][k]'h).toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  have e0 : b0.toUInt64.toNat = b0.toNat := UInt8.toNat_toUInt64 _
  have e1 := toNat_or_shift (b := b1) (s := 8) (by decide) (by rw [e0]; exact h0)
  have e2 := toNat_or_shift (b := b2) (s := 16) (by decide) (by rw [e1, e0]; simp; omega)
  have e3 := toNat_or_shift (b := b3) (s := 24) (by decide) (by rw [e2, e1, e0]; simp; omega)
  have e4 := toNat_or_shift (b := b4) (s := 32) (by decide) (by rw [e3, e2, e1, e0]; simp; omega)
  have e5 := toNat_or_shift (b := b5) (s := 40) (by decide) (by rw [e4, e3, e2, e1, e0]; simp; omega)
  have e6 := toNat_or_shift (b := b6) (s := 48) (by decide) (by rw [e5, e4, e3, e2, e1, e0]; simp; omega)
  have e7 := toNat_or_shift (b := b7) (s := 56) (by decide) (by rw [e6, e5, e4, e3, e2, e1, e0]; simp; omega)
  rw [word, e7, e6, e5, e4, e3, e2, e1, e0]
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [byteOf]; omega

theorem toNat_add {a : ByteArray} {i : USize} {m n : Nat} (hm : m < 2 ^ 32) (h : i < a.usize ∧ .ofNat m ≤ a.usize - i) (hn : n ≤ m) :
    (i + .ofNat n).toNat = i.toNat + n ∧ i.toNat + m ≤ a.usize.toNat := by
  have e : ∀ n ≤ m, (USize.ofNat n).toNat = n := fun n hn => USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)
  have h2 := USize.le_iff_toNat_le.1 h.2
  rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt h.1), e m (Nat.le_refl _)] at h2
  have h3 := USize.lt_iff_toNat_lt.1 h.1
  have h4 := a.usize.toNat_lt_size
  rw [USize.toNat_add, e n hn, Nat.mod_eq_of_lt (by simp only [USize.size] at h4; omega)]
  omega

theorem add_lt_size {a : ByteArray} {i : USize} (h : i < a.usize ∧ 8 ≤ a.usize - i) (n : Nat) (hn : n < 8) :
    (i + .ofNat n).toNat < a.size := by
  have := toNat_add (m := 8) (by decide) h (Nat.le_of_lt hn); have := usize_le a; omega

theorem toNat_add_8 {a : ByteArray} {i : USize} (h : i < a.usize ∧ 8 ≤ a.usize - i) :
    (i + 8).toNat = i.toNat + 8 ∧ i.toNat + 8 ≤ a.usize.toNat := toNat_add (by decide) h (Nat.le_refl _)

/-- `plainEnd`, eight bytes at a time. -/
def plainWords (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize ∧ 8 ≤ a.usize - i then
    have at8 := add_lt_size h
    if allPlain (word (a.uget i (lt_size h.1)) (a.uget (i + 1) (at8 1 (by decide))) (a.uget (i + 2) (at8 2 (by decide)))
      (a.uget (i + 3) (at8 3 (by decide))) (a.uget (i + 4) (at8 4 (by decide))) (a.uget (i + 5) (at8 5 (by decide)))
      (a.uget (i + 6) (at8 6 (by decide))) (a.uget (i + 7) (at8 7 (by decide)))) then plainWords a (i + 8) else plainEnd a i
  else plainEnd a i
termination_by a.size - i.toNat
decreasing_by have := toNat_add_8 h; have := usize_le a; omega

/-- `plainEnd`, but not beyond `m`. -/
def plainTo (a : @& ByteArray) (i m : USize) (hm : m ≤ a.usize) : USize :=
  if h : i < m then if isPlain (a.uget i (lt_size (USize.lt_of_lt_of_le h hm))) then plainTo a (i + 1) m hm else i else i
termination_by a.size - i.toNat
decreasing_by have h := USize.lt_of_lt_of_le h hm; have := lt_size h; have := toNat_succ h; omega

/-- `plainEnd`, one by one for 16 bytes and then in words. Not `@[inline]`, so that the callers stay small. -/
def plainLong (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize ∧ 16 ≤ a.usize - i then
    let j := plainTo a i (i + 16) (USize.le_iff_toNat_le.2 (by
      have := toNat_add (m := 16) (n := 16) (by decide) h (Nat.le_refl _); exact this.1 ▸ this.2))
    if j = i + 16 then plainWords a j else j
  else plainEnd a i

/-- `plainEnd`, as it is compiled. -/
@[inline] def plainEndFast (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainLong a (i + 1) else i else i

/-- Plain bytes can be skipped. -/
theorem plainEnd_skip {a : ByteArray} {k : USize} (hk : k ≤ a.usize) : ∀ (n : Nat) {i : USize}, k.toNat = i.toNat + n →
    (∀ j, i.toNat ≤ j → j < k.toNat → ∀ hj : j < a.size, isPlain a[j] = true) → plainEnd a i = plainEnd a k
  | 0, i, e, _ => by rw [show i = k from USize.toNat_inj.1 (by omega)]
  | n + 1, i, e, h => by
    have hi : i < a.usize := USize.lt_of_lt_of_le (USize.lt_iff_toNat_lt.2 (by omega)) hk
    have h1 := toNat_succ hi
    have hp : isPlain (a.uget i (lt_size hi)) = true := h _ (Nat.le_refl _) (by omega) (lt_size hi)
    rw [plainEnd, dite_eq_left hi, ite_eq_left hp]
    exact plainEnd_skip hk n (by omega) fun j hij => h j (by omega)

theorem plainWords_eq (a : ByteArray) (i : USize) : plainWords a i = plainEnd a i := by
  fun_induction plainWords a i with
  | case1 i h at8 hw ih =>
    obtain ⟨h1, h2⟩ := toNat_add_8 h
    rw [ih, plainEnd_skip (USize.le_iff_toNat_le.2 (h1 ▸ h2)) 8 h1]
    intro j hij hj hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hk : k < 8 := by omega
    have hp := isPlain_byteOf hw hk
    rw [byteOf_word _ _ _ _ _ _ _ _ k hk, UInt8.ofNat_toNat] at hp
    have e := (toNat_add (m := 8) (by decide) h (Nat.le_of_lt hk)).1
    match k, hk with
    | 0, _ => exact hp
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp only [← e]; exact hp
  | _ => rfl

theorem plainTo_eq (a : ByteArray) (i m : USize) (hm : m ≤ a.usize) (hi : i ≤ m) :
    plainEnd a i = if plainTo a i m hm = m then plainEnd a m else plainTo a i m hm := by
  fun_induction plainTo a i m hm with
  | case1 i h hp ih =>
    have h' := USize.lt_of_lt_of_le h hm
    rw [← ih (USize.le_iff_toNat_le.2 (toNat_succ h' ▸ USize.lt_iff_toNat_lt.1 h)), plainEnd.eq_1 a i, dite_eq_left h', ite_eq_left hp]
  | case2 i h hp => rw [ite_eq_right (USize.ne_of_lt h), plainEnd, dite_eq_left (USize.lt_of_lt_of_le h hm), ite_eq_right hp]
  | case3 i h => rw [USize.le_antisymm hi (USize.not_lt.1 h), ite_eq_left rfl]

theorem plainLong_eq (a : ByteArray) (i : USize) : plainLong a i = plainEnd a i := by
  unfold plainLong
  split
  · next h =>
    have h1 := toNat_add (m := 16) (n := 16) (by decide) h (Nat.le_refl _)
    rw [plainTo_eq a i (i + 16) (USize.le_iff_toNat_le.2 (h1.1 ▸ h1.2)) (USize.le_iff_toNat_le.2 (h1.1 ▸ Nat.le_add_right ..))]
    simp only [plainWords_eq]
    split
    · next e => rw [e]
    · rfl
  · rfl

@[csimp] theorem plainEnd_fast : @plainEnd = @plainEndFast := by
  funext a i
  rw [plainEnd]
  simp only [plainEndFast, plainLong_eq]

theorem le_skipWs (a : ByteArray) (i : USize) : i.toNat ≤ (skipWs a i).toNat := by
  fun_induction skipWs a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

theorem le_digitsEnd (a : ByteArray) (i : USize) : i.toNat ≤ (digitsEnd a i).toNat := by
  fun_induction digitsEnd a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

theorem le_plainEnd (a : ByteArray) (i : USize) : i.toNat ≤ (plainEnd a i).toNat := by
  fun_induction plainEnd a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

end JsonLib.Internal
