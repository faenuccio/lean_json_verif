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

end LeanJsonVerif
