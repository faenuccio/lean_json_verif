/-
# The machine on lists of bytes

The grammar speaks of lists, the machine reads an array. `feed` is the machine on a list, without the
error; `result_eq_feed` connects the two. The other lemmas are about single bytes and the characters that
they encode.
-/
module

public import JsonLibNewVerif.Index
public import JsonSpec.Spec
public import JsonSpec.Proofs.Utf8
public import JsonSpec.Proofs.Chars

public section

namespace JsonLib.Internal

open JsonSpec

/-- The state after the bytes `bs`, the first of them at position `i`. -/
@[expose] def feed (i : Nat) (s : State) : List UInt8 → Option State
  | [] => some s
  | b :: bs => match step i b s with | .ok s' => feed (i + 1) s' bs | .error _ => none

theorem feed_append (i : Nat) (s : State) (bs bs' : List UInt8) :
    feed i s (bs ++ bs') = (feed i s bs).bind (feed (i + bs.length) · bs') := by
  induction bs generalizing i s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, feed]
    cases step i b s with
    | error => rfl
    | ok s' => simp only [ih, List.length_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]

theorem result_eq_feed (a : ByteArray) (i : Nat) (s : State) (hi : i ≤ a.size) :
    result a i s = (feed i s (a.data.toList.drop i)).bind fun s' => (finish a.size s').toOption := by
  induction hn : a.size - i generalizing i s with
  | zero =>
    have hi : i = a.size := by omega
    subst hi
    rw [result_ge (Nat.le_refl _)]
    rw [List.drop_eq_nil_of_le (show a.data.toList.length ≤ a.size from Nat.le_of_eq Array.length_toList)]
    rfl
  | succ n ih =>
    have h : i < a.size := by omega
    have h' : i < a.data.toList.length := by rw [Array.length_toList]; exact h
    rw [result_lt h, List.drop_eq_getElem_cons h', feed]
    have e : a.data.toList[i] = a[i] := Array.getElem_toList h
    rw [e]
    cases step i a[i] s with
    | error => rfl
    | ok s' => exact ih (i + 1) s' h (by omega)

/-! ## Bytes below 0x80 are characters -/

theorem toNat_ofUInt8 (b : UInt8) : (Char.ofUInt8 b).toNat = b.toNat := by
  simp [Char.ofUInt8, Char.toNat]

theorem utf8_ofUInt8 {b : UInt8} (h : b < 0x80) : utf8 (Char.ofUInt8 b) = [b] := by
  have h : b.toNat < 128 := by simpa [UInt8.lt_iff_toNat_lt] using h
  unfold utf8
  simp only [toNat_ofUInt8]
  rw [ite_eq_left (by omega)]
  simp

theorem isDigit_iff {c : Char} : IsDigit c ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [IsDigit, Char.le_def, UInt32.le_iff_toNat_le]; rfl
theorem isDigit19_iff {c : Char} : IsDigit19 c ↔ 49 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [IsDigit19, Char.le_def, UInt32.le_iff_toNat_le]; rfl
theorem isHexDig_iff {c : Char} : IsHexDig c ↔ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
  simp only [IsHexDig, IsDigit, Char.le_def, UInt32.le_iff_toNat_le]; rfl
theorem isWs_iff {c : Char} : IsWs c ↔ c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 13 := by
  simp only [IsWs, ← Char.toNat_inj]; rfl

theorem isDigit_toNat {b : UInt8} : isDigit b = true ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simp [isDigit, UInt8.le_iff_toNat_le]
theorem isHex_toNat {b : UInt8} : isHex b = true ↔ (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨
    (97 ≤ b.toNat ∧ b.toNat ≤ 102) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 70) := by
  simp [isHex, isDigit, UInt8.le_iff_toNat_le, or_assoc]
theorem isWs_toNat {b : UInt8} : isWs b = true ↔ b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 13 := by
  simp [isWs, ← UInt8.toNat_inj]; omega

/-- A byte below 0x80 stands for a character with the same number. -/
theorem ascii (b : UInt8) (h : b.toNat < 128) : ∃ c : Char, utf8 c = [b] ∧ c.toNat = b.toNat :=
  ⟨_, utf8_ofUInt8 (by simpa [UInt8.lt_iff_toNat_lt] using h), toNat_ofUInt8 b⟩

/-- The encoding of a character below 0x80. -/
theorem utf8_of_lt {c : Char} (h : c.toNat < 128) : utf8 c = [UInt8.ofNat c.toNat] := by
  unfold utf8; rw [ite_eq_left (by omega)]

theorem toNat_ofNat_char {c : Char} (h : c.toNat < 128) : (UInt8.ofNat c.toNat).toNat = c.toNat := by
  simp; omega

end JsonLib.Internal
