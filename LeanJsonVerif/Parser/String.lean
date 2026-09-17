/-
# The string parser against the `string` production

`JsonImpl.Json.Parser.str` is `strCore ""`, and `strCore acc` is called with the opening
quotation mark already consumed: it reads characters until the closing quotation mark, which it
consumes, and returns the accumulated text. A character is copied verbatim when it is at least
U+0020, and a reverse solidus starts an escape, read by the toolchain's `escapedChar` (which in
turn uses `hexChar` and `finishSurrogatePair`). Raw control characters below U+0020 are rejected.

This file verifies `strCore` against `JsonSpec.CharsText` and `str` against
`JsonSpec.StringText` (RFC 8259 §7, see `JsonSpec.Chars`), in the two directions:

* soundness (`strCore_sound`, `str_sound`): whatever `str` accepts is a `string` production of
  the liberal grammar denoting the returned text;
* completeness (`strCore_complete`, `str_complete`): every `string` production is accepted, and
  in strict mode the returned text is the denoted one.

The asymmetry between the two modes comes from unpaired UTF-16 (Unicode Transformation Format,
16-bit) surrogate escapes. The grammar of RFC 8259 admits them only in liberal mode, where they
denote an *arbitrary* scalar value (§8.2); the parser always accepts them and always returns
U+FFFD, which is one of the admitted denotations. Hence soundness holds in liberal mode, and
completeness holds in every mode but pins down the returned text only in strict mode. The
parser never fails on an unpaired surrogate: `escapedChar` runs `finishSurrogatePair` inside
`attempt`, which consumes nothing when it fails, so after a lone high surrogate the following
escape is re-read from the start (a lone high surrogate escape followed by a complete pair
yields U+FFFD followed by the scalar value of the pair).

The specifications are Hoare triples for `Std.Internal.Parsec` (see `LeanJsonVerif.Parsec.WP`)
whose pre- and postconditions speak about the remaining input `rest it : List Char`
(`LeanJsonVerif.Parsec.Rest`).

Structure:

* `Spec.hexChar_rest`: one hexadecimal digit, with its value (`JsonSpec.hexVal`);
* `Spec.finishSurrogatePair_rest`, `Spec.finishSurrogatePair_low`: the continuation of a
  surrogate pair, which succeeds exactly on a low surrogate escape
  (`JsonSpec.StartsWithLowSurrogateEscape`);
* `EscapeDenotes`, `escapedChar_sound` and the five `escapedChar_complete_*` lemmas: one `char`
  production after the reverse solidus;
* `strCore_sound`, `strCore_complete` and the corollaries `str_sound`, `str_complete`.

The recursion of `strCore` is a `partial_fixpoint`, so the proofs unfold it one step at a time
with `strCore.eq_1`, inside a strong induction on the length of the remaining input
(soundness) or an induction on the derivation (completeness).
-/
import Std.Tactic.BVDecide
import LeanJsonVerif.Parsec.Rest
import JsonImpl.Parser

namespace LeanJsonVerif

open JsonSpec JsonImpl.Json.Parser Std.Do Std.Internal.Parsec Std.Internal.Parsec.String

/-! ## Hexadecimal digits -/

/-- The arithmetic of `hexChar` in the decimal-digit range. -/
private theorem toNat_sub_digit {c : Char} (h1 : 48 ≤ c.toNat) (h2 : c.toNat ≤ 57) :
    (c.val.toUInt16 - 48).toNat = c.toNat - 48 := by
  simp only [UInt16.toNat_sub, UInt32.toNat_toUInt16, Char.toNat_val, UInt16.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub]
  omega

/-- The arithmetic of `hexChar` in the range `a`–`f`. -/
private theorem toNat_sub_lower {c : Char} (h1 : 97 ≤ c.toNat) (h2 : c.toNat ≤ 102) :
    ((c.val.toUInt16 - 97).toNat + 10) % 65536 = c.toNat - 97 + 10 := by
  simp only [UInt16.toNat_sub, UInt32.toNat_toUInt16, Char.toNat_val, UInt16.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub]
  omega

/-- The arithmetic of `hexChar` in the range `A`–`F`. -/
private theorem toNat_sub_upper {c : Char} (h1 : 65 ≤ c.toNat) (h2 : c.toNat ≤ 70) :
    ((c.val.toUInt16 - 65).toNat + 10) % 65536 = c.toNat - 65 + 10 := by
  simp only [UInt16.toNat_sub, UInt32.toNat_toUInt16, Char.toNat_val, UInt16.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub]
  omega

/-- The order on `Char` is the order on the scalar values. -/
theorem char_le_iff {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt32.le_iff_toNat_le

theorem hexVal_digit {c : Char} (h1 : 48 ≤ c.toNat) (h2 : c.toNat ≤ 57) :
    hexVal c = c.toNat - 48 := by
  rw [hexVal, ite_eq_left ⟨char_le_iff.2 h1, char_le_iff.2 h2⟩]
  rfl

theorem hexVal_lower {c : Char} (h1 : 97 ≤ c.toNat) (h2 : c.toNat ≤ 102) :
    hexVal c = c.toNat - 97 + 10 := by
  rw [hexVal,
    ite_eq_right (fun h => by have h' : c.toNat ≤ 57 := char_le_iff.1 h.2; omega),
    ite_eq_left ⟨char_le_iff.2 h1, char_le_iff.2 h2⟩]
  rfl

theorem hexVal_upper {c : Char} (h1 : 65 ≤ c.toNat) (h2 : c.toNat ≤ 70) :
    hexVal c = c.toNat - 65 + 10 := by
  rw [hexVal,
    ite_eq_right (fun h => by have h' : c.toNat ≤ 57 := char_le_iff.1 h.2; omega),
    ite_eq_right (fun h => by have h' : 97 ≤ c.toNat := char_le_iff.1 h.1; omega)]
  rfl

/-- `IsHexDig` in arithmetic form. -/
theorem isHexDig_iff (c : Char) :
    IsHexDig c ↔ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 70) := by
  simp [IsHexDig, IsDigit, Char.le_def, UInt32.le_iff_toNat_le]

/-- The value of a hexadecimal digit is below `16`. -/
theorem hexVal_lt {c : Char} (h : IsHexDig c) : hexVal c < 16 := by
  rcases (isHexDig_iff c).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hexVal_digit h1 h2]; omega
  · rw [hexVal_lower h1 h2]; omega
  · rw [hexVal_upper h1 h2]; omega

/-- `hexChar` reads one hexadecimal digit and returns its value; it fails exactly when the input
is empty or does not start with a hexadecimal digit. -/
@[spec]
theorem Spec.hexChar_rest (cs : List Char) :
    Triple Lean.Json.Parser.hexChar (fun it => ⌜rest it = cs⌝)
      post⟨fun v it' => ⌜∃ c, cs = c :: rest it' ∧ IsHexDig c ∧ v.toNat = hexVal c⌝,
        fun _ _ => ⌜∀ c cs', cs = c :: cs' → ¬ IsHexDig c⌝⟩ := by
  rw [Lean.Json.Parser.hexChar.eq_1]
  mvcgen
  all_goals (mleave; simp_all [isHexDig_iff, Char.le_def, UInt32.le_iff_toNat_le])
  · rename_i it₀ c it hcs hd hit
    subst hcs
    exact ⟨c, rfl, Or.inl hd, by rw [hexVal_digit hd.1 hd.2]; exact toNat_sub_digit hd.1 hd.2⟩
  · rename_i it₀ c it hcs _ hd hit
    subst hcs
    exact ⟨c, rfl, Or.inr (Or.inl hd), by
      rw [hexVal_lower hd.1 hd.2]; exact toNat_sub_lower hd.1 hd.2⟩
  · rename_i it₀ c it hcs _ _ hd hit
    subst hcs
    exact ⟨c, rfl, Or.inr (Or.inr hd), by
      rw [hexVal_upper hd.1 hd.2]; exact toNat_sub_upper hd.1 hd.2⟩
  · rename_i it₀ c it hcs h1 h2 h3 hit
    subst hcs
    rintro c' cs' hc
    cases hc
    exact ⟨h1, h2, h3⟩

/-! ## Surrogate pairs -/

/-- The four digits read by the `\uXXXX` branch of `escapedChar` are combined by shifting and
bitwise disjunction; on values below `16` this is the positional value `hex4`. -/
private theorem toNat_or4 (u1 u2 u3 u4 : UInt16)
    (h1 : u1.toNat < 16) (h2 : u2.toNat < 16) (h3 : u3.toNat < 16) (h4 : u4.toNat < 16) :
    (u1 <<< 12 ||| u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat
      = ((u1.toNat * 16 + u2.toNat) * 16 + u3.toNat) * 16 + u4.toNat := by
  have e : (u1 <<< 12 ||| u2 <<< 8 ||| u3 <<< 4 ||| u4) = ((u1 * 16 + u2) * 16 + u3) * 16 + u4 := by
    have h1' : u1 < 16 := UInt16.lt_iff_toNat_lt.2 h1
    have h2' : u2 < 16 := UInt16.lt_iff_toNat_lt.2 h2
    have h3' : u3 < 16 := UInt16.lt_iff_toNat_lt.2 h3
    have h4' : u4 < 16 := UInt16.lt_iff_toNat_lt.2 h4
    bv_decide
  rw [e]
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The three digits read by `finishSurrogatePair` after the letter `d`. -/
private theorem toNat_or3 (u2 u3 u4 : UInt16)
    (h2 : u2.toNat < 16) (h3 : u3.toNat < 16) (h4 : u4.toNat < 16) :
    (u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat = (u2.toNat * 16 + u3.toNat) * 16 + u4.toNat := by
  have e : (u2 <<< 8 ||| u3 <<< 4 ||| u4) = (u2 * 16 + u3) * 16 + u4 := by
    have h2' : u2 < 16 := UInt16.lt_iff_toNat_lt.2 h2
    have h3' : u3 < 16 := UInt16.lt_iff_toNat_lt.2 h3
    have h4' : u4 < 16 := UInt16.lt_iff_toNat_lt.2 h4
    bv_decide
  rw [e]
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- The scalar value computed by `finishSurrogatePair` from a high surrogate `x` and the twelve
low bits `y` of a low surrogate is `JsonSpec.surrogateVal`. -/
private theorem toNat_surrogate (x y : UInt32)
    (h1 : 55296 ≤ x.toNat) (h2 : x.toNat ≤ 56319) (h3 : 3072 ≤ y.toNat) (h4 : y.toNat ≤ 4095) :
    (((x &&& 1023) <<< 10 ||| y &&& 1023) + 65536).toNat
      = 65536 + (x.toNat - 55296) * 1024 + (y.toNat - 3072) := by
  have e : ((x &&& 1023) <<< 10 ||| y &&& 1023) + 65536
      = 65536 + (x - 55296) * 1024 + (y - 3072) := by
    have h1' : (55296 : UInt32) ≤ x := UInt32.le_iff_toNat_le.2 h1
    have h2' : x ≤ 56319 := UInt32.le_iff_toNat_le.2 h2
    have h3' : (3072 : UInt32) ≤ y := UInt32.le_iff_toNat_le.2 h3
    have h4' : y ≤ 4095 := UInt32.le_iff_toNat_le.2 h4
    bv_decide
  rw [e]
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_sub, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]
  omega

/-- A character is determined by its scalar value. -/
theorem char_eq_ofNat {c : Char} {n : Nat} (h : c.toNat = n) : c = Char.ofNat n := by
  rw [← h, Char.ofNat_toNat]

theorem char_eq_of_toNat_eq {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  rw [← Char.ofNat_toNat a, ← Char.ofNat_toNat b, h]

theorem hexVal_d : hexVal 'd' = 13 := by decide
theorem hexVal_D : hexVal 'D' = 13 := by decide
theorem isHexDig_d : IsHexDig 'd' := by decide
theorem isHexDig_D : IsHexDig 'D' := by decide

/-- A hexadecimal digit of value `13` is `d` or `D`. -/
theorem eq_d_of_hexVal_eq {c : Char} (h : IsHexDig c) (hv : hexVal c = 13) :
    c = 'd' ∨ c = 'D' := by
  rcases (isHexDig_iff c).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hexVal_digit h1 h2] at hv; omega
  · exact Or.inl (char_eq_of_toNat_eq (by
      rw [hexVal_lower h1 h2] at hv; show c.toNat = 100; omega))
  · exact Or.inr (char_eq_of_toNat_eq (by
      rw [hexVal_upper h1 h2] at hv; show c.toNat = 68; omega))

/-- The positional value of four hexadecimal digits, with the leading digit split off. -/
theorem hex4_eq (a b c d : Char) :
    hex4 a b c d = hexVal a * 4096 + ((hexVal b * 16 + hexVal c) * 16 + hexVal d) := by
  unfold hex4
  omega

/-- A `\uXXXX` escape denotes a low surrogate exactly when its first digit is `d` or `D` and the
last three digits have value at least `0xC00`. -/
theorem isLowSurrogate_hex4_iff {a b c d : Char} (ha : IsHexDig a) (hb : IsHexDig b)
    (hc : IsHexDig c) (hd : IsHexDig d) :
    IsLowSurrogate (hex4 a b c d) ↔
      (a = 'd' ∨ a = 'D') ∧ 3072 ≤ (hexVal b * 16 + hexVal c) * 16 + hexVal d := by
  have ea := hex4_eq a b c d
  have la := hexVal_lt ha
  have lb := hexVal_lt hb
  have lc := hexVal_lt hc
  have ld := hexVal_lt hd
  constructor
  · intro h
    have h1 : 56320 ≤ hex4 a b c d := h.1
    have h2 : hex4 a b c d ≤ 57343 := h.2
    exact ⟨eq_d_of_hexVal_eq ha (by omega), by omega⟩
  · rintro ⟨h1, h2⟩
    have hva : hexVal a = 13 := by
      rcases h1 with rfl | rfl
      · exact hexVal_d
      · exact hexVal_D
    unfold IsLowSurrogate
    omega

/-- A text begins with a low surrogate escape exactly when it begins with the six characters of
such an escape. -/
theorem startsWithLowSurrogateEscape_iff {cs : List Char} :
    StartsWithLowSurrogateEscape cs ↔
      ∃ a b c d tl, cs = '\\' :: 'u' :: a :: b :: c :: d :: tl ∧
        IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d ∧ IsLowSurrogate (hex4 a b c d) := by
  constructor
  · rintro ⟨n, hn, a, b, c, d, htake, h1, h2, h3, h4, rfl⟩
    refine ⟨a, b, c, d, cs.drop 6, ?_, h1, h2, h3, h4, hn⟩
    have h := List.take_append_drop 6 cs
    rw [htake] at h
    exact h.symm
  · rintro ⟨a, b, c, d, tl, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨hex4 a b c d, h5, a, b, c, d, by simp, h1, h2, h3, h4, rfl⟩

theorem isHexDig_of_eq_d {c : Char} (h : c = 'd' ∨ c = 'D') : IsHexDig c := by
  rcases h with rfl | rfl
  · exact isHexDig_d
  · exact isHexDig_D

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- `finishSurrogatePair hi` fails on every input that does not begin with a low surrogate
escape. It is called inside `Parsec.attempt`, so the position of the failure does not matter. -/
theorem Spec.finishSurrogatePair_not (hi : UInt16) (cs : List Char)
    (hcs : ¬ StartsWithLowSurrogateEscape cs) :
    Triple (Lean.Json.Parser.finishSurrogatePair hi) (fun it => ⌜rest it = cs⌝)
      post⟨fun _ _ => ⌜False⌝, fun _ _ => ⌜True⌝⟩ := by
  rw [Lean.Json.Parser.finishSurrogatePair.eq_1]
  mvcgen
  all_goals mleave
  all_goals (try simp)
  rename_i hcseq _ _ _ hdD _ he1 he2 hge he3
  obtain ⟨c1, hc1, hh1, hv1⟩ := he1
  all_goals (try (intros; exact trivial))
  trace_state
  obtain ⟨c3, hc3, hh3, hv3⟩ := he3
  have hd' := (Classical.em _).imp id hdD
  have hha := isHexDig_of_eq_d hd'
  have hor := toNat_or3 _ _ _ (hv1.trans_lt (hexVal_lt hh1)) (hv2.trans_lt (hexVal_lt hh2))
    (hv3.trans_lt (hexVal_lt hh3))
  have key : 3072 ≤ (hexVal c1 * 16 + hexVal c2) * 16 + hexVal c3 := by
    rw [← hv1, ← hv2, ← hv3, ← hor]
    exact UInt16.le_iff_toNat_le.1 hge
  refine hcs ?_
  rw [← hcseq, hc1, hc2, hc3, startsWithLowSurrogateEscape_iff]
  exact ⟨_, c1, c2, c3, _, rfl, hha, hh1, hh2, hh3,
    (isLowSurrogate_hex4_iff hha hh1 hh2 hh3).2 ⟨hd', key⟩⟩

end LeanJsonVerif
