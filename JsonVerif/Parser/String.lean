/-
# The string parser against the `string` production

`JsonLib.Json.Parser.str` is `strCore ""`, and `strCore acc` is called with the opening
quotation mark already consumed: it reads characters until the closing quotation mark, which it
consumes, and returns the accumulated text. A character is copied verbatim when it is at least
U+0020, and a reverse solidus starts an escape, read by the parser's `escapedChar` (which in
turn uses `hexChar` and `finishSurrogatePair`). Raw control characters below U+0020 are rejected.

This file verifies `strCore` against `JsonGrammar.CharsText` and `str` against
`JsonGrammar.StringText` (RFC 8259 §7, see `JsonGrammar.Chars`), in the two directions:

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

The specifications are Hoare triples for `Std.Internal.Parsec` (see `JsonVerif.Parsec.WP`)
whose pre- and postconditions speak about the remaining input `rest it : List Char`
(`JsonVerif.Parsec.Rest`).

Structure:

* `Spec.hexChar_rest` (and its total form `Spec.hexChar_cons`): one hexadecimal digit, with its
  value (`JsonGrammar.hexVal`);
* `Spec.finishSurrogatePair_not`, `Spec.finishSurrogatePair_escape` and the two-sided
  `Spec.finishSurrogatePair_strong`: the continuation of a surrogate pair, which succeeds exactly
  on a low surrogate escape (`JsonGrammar.StartsWithLowSurrogateEscape`);
* `EscapeDenotes`, `escapedChar_sound` and the five `escapedChar_complete_*` lemmas: one `char`
  production after the reverse solidus;
* `strCore_sound`, `strCore_complete` and the corollaries `str_sound`, `str_complete`.

The recursion of `strCore` is a `partial_fixpoint`, so the proofs unfold it one step at a time
with `strCore.eq_1`, inside a strong induction on the length of the remaining input
(soundness) or an induction on the derivation (completeness).
-/
module

public import JsonVerif.Parsec.Rest
public import JsonLib.Parser
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace JsonVerif

open JsonGrammar JsonLib.Json.Parser Std.Do Std.Internal.Parsec Std.Internal.Parsec.String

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
    Triple JsonLib.Json.Parser.hexChar (fun it => ⌜rest it = cs⌝)
      post⟨fun v it' => ⌜∃ c, cs = c :: rest it' ∧ IsHexDig c ∧ v.toNat = hexVal c⌝,
        fun _ _ => ⌜∀ c cs', cs = c :: cs' → ¬ IsHexDig c⌝⟩ := by
  rw [JsonLib.Json.Parser.hexChar.eq_1]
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

/-! The three bitwise computations of the parser are reduced to arithmetic on `Nat`. Nothing
here uses `bv_decide`, so that the theorems of this file depend on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. -/

/-- Bitwise disjunction on `Nat` is associative. -/
private theorem nat_or_assoc (a b c : Nat) : a ||| b ||| c = a ||| (b ||| c) := by
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  simp [Nat.testBit_or, Bool.or_assoc]

/-- Disjoining a value below `2 ^ k` with a multiple of `2 ^ k` is addition. -/
private theorem nat_mul_or (k a b : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  have h := Nat.two_pow_add_eq_or_of_lt hb a
  rw [Nat.mul_comm a (2 ^ k)]
  exact h.symm

private theorem nat_or_16 (a b : Nat) (hb : b < 16) : a * 16 ||| b = a * 16 + b := by
  simpa using nat_mul_or 4 a b (by simpa using hb)

private theorem nat_or_256 (a b : Nat) (hb : b < 256) : a * 256 ||| b = a * 256 + b := by
  simpa using nat_mul_or 8 a b (by simpa using hb)

private theorem nat_or_1024 (a b : Nat) (hb : b < 1024) : a * 1024 ||| b = a * 1024 + b := by
  simpa using nat_mul_or 10 a b (by simpa using hb)

private theorem nat_or_4096 (a b : Nat) (hb : b < 4096) : a * 4096 ||| b = a * 4096 + b := by
  simpa using nat_mul_or 12 a b (by simpa using hb)

private theorem toNat_shl12 (u : UInt16) (h : u.toNat < 16) :
    (u <<< 12 : UInt16).toNat = u.toNat * 4096 := by
  rw [UInt16.toNat_shiftLeft]
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  omega

private theorem toNat_shl8 (u : UInt16) (h : u.toNat < 16) :
    (u <<< 8 : UInt16).toNat = u.toNat * 256 := by
  rw [UInt16.toNat_shiftLeft]
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  omega

private theorem toNat_shl4 (u : UInt16) (h : u.toNat < 16) :
    (u <<< 4 : UInt16).toNat = u.toNat * 16 := by
  rw [UInt16.toNat_shiftLeft]
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  omega

/-- The four digits read by the `\uXXXX` branch of `escapedChar` are combined by shifting and
bitwise disjunction; on values below `16` this is the positional value `hex4`. -/
private theorem toNat_or4 (u1 u2 u3 u4 : UInt16)
    (h1 : u1.toNat < 16) (h2 : u2.toNat < 16) (h3 : u3.toNat < 16) (h4 : u4.toNat < 16) :
    (u1 <<< 12 ||| u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat
      = ((u1.toNat * 16 + u2.toNat) * 16 + u3.toNat) * 16 + u4.toNat := by
  have e1 := toNat_shl12 u1 h1
  have e2 := toNat_shl8 u2 h2
  have e3 := toNat_shl4 u3 h3
  rw [UInt16.toNat_or, UInt16.toNat_or, UInt16.toNat_or, e1, e2, e3, nat_or_assoc, nat_or_assoc,
    nat_or_16 _ _ h4, nat_or_256 _ _ (by omega), nat_or_4096 _ _ (by omega)]
  omega

/-- The three digits read by `finishSurrogatePair` after the letter `d`. -/
private theorem toNat_or3 (u2 u3 u4 : UInt16)
    (h2 : u2.toNat < 16) (h3 : u3.toNat < 16) (h4 : u4.toNat < 16) :
    (u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat = (u2.toNat * 16 + u3.toNat) * 16 + u4.toNat := by
  have e2 := toNat_shl8 u2 h2
  have e3 := toNat_shl4 u3 h3
  rw [UInt16.toNat_or, UInt16.toNat_or, e2, e3, nat_or_assoc, nat_or_16 _ _ h4,
    nat_or_256 _ _ (by omega)]
  omega

/-- The scalar value computed by `finishSurrogatePair` from a high surrogate `x` and the twelve
low bits `y` of a low surrogate is `JsonGrammar.surrogateVal`. -/
private theorem toNat_surrogate (x y : UInt32)
    (h1 : 55296 ≤ x.toNat) (h2 : x.toNat ≤ 56319) (h3 : 3072 ≤ y.toNat) (h4 : y.toNat ≤ 4095) :
    (((x &&& 1023) <<< 10 ||| y &&& 1023) + 65536).toNat
      = 65536 + (x.toNat - 55296) * 1024 + (y.toNat - 3072) := by
  have h1023 : (1023 : Nat) = 2 ^ 10 - 1 := by rfl
  have ex : (x &&& 1023 : UInt32).toNat = x.toNat - 55296 := by
    rw [UInt32.toNat_and]
    simp only [UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [h1023, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow]
    omega
  have ey : (y &&& 1023 : UInt32).toNat = y.toNat - 3072 := by
    rw [UInt32.toNat_and]
    simp only [UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [h1023, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow]
    omega
  have esh : ((x &&& 1023) <<< 10 : UInt32).toNat = (x.toNat - 55296) * 1024 := by
    rw [UInt32.toNat_shiftLeft, ex]
    simp only [UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
    omega
  rw [UInt32.toNat_add, UInt32.toNat_or, esh, ey]
  simp only [UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [nat_or_1024 _ _ (by omega)]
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

/-- The tests of `finishSurrogatePair` are written with `!=`; this reads a failed test. -/
private theorem eq_of_not_bne {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : ¬ ((a != b) = true)) : a = b := by
  by_cases hb : a = b
  · exact hb
  · exact absurd (by simp [hb]) h

private theorem eq_or_eq_of_not_bne {α : Type} [BEq α] [LawfulBEq α] {a b c : α}
    (h : ¬ ((((a != b) && (a != c))) = true)) : a = b ∨ a = c := by
  by_cases hb : a = b
  · exact Or.inl hb
  · refine Or.inr ?_
    by_cases hc : a = c
    · exact hc
    · exact absurd (by simp [hb, hc]) h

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
    Triple (JsonLib.Json.Parser.finishSurrogatePair hi) (fun it => ⌜rest it = cs⌝)
      post⟨fun _ _ => ⌜False⌝, fun _ _ => ⌜True⌝⟩ := by
  rw [JsonLib.Json.Parser.finishSurrogatePair.eq_1]
  mvcgen
  all_goals mleave
  -- every failure of `finishSurrogatePair` satisfies the trivial failure condition
  all_goals (try (intros; exact trivial))
  -- the one remaining goal: a success would exhibit a low surrogate escape
  rename_i heq _ _ hbs _ hr1 _ _ hu _ hr2 cd _ hdD _ hr3 u1 _ he1 u2 _ he2 u3 _ _ hge _ _ _ he3
  obtain ⟨c1, hc1, hh1, hv1⟩ := he1
  obtain ⟨c2, hc2, hh2, hv2⟩ := he2
  obtain ⟨c3, hc3, hh3, hv3⟩ := he3
  have hb1 : u1.toNat < 16 := by rw [hv1]; exact hexVal_lt hh1
  have hb2 : u2.toNat < 16 := by rw [hv2]; exact hexVal_lt hh2
  have hb3 : u3.toNat < 16 := by rw [hv3]; exact hexVal_lt hh3
  have hor := toNat_or3 u1 u2 u3 hb1 hb2 hb3
  have key : 3072 ≤ (hexVal c1 * 16 + hexVal c2) * 16 + hexVal c3 := by
    rw [← hv1, ← hv2, ← hv3, ← hor]
    exact Nat.le_of_not_lt (fun hlt => hge (UInt16.lt_iff_toNat_lt.2 hlt))
  have hdD' : cd = 'd' ∨ cd = 'D' := eq_or_eq_of_not_bne hdD
  have hha := isHexDig_of_eq_d hdD'
  refine hcs ?_
  rw [← heq, hr1, eq_of_not_bne hbs, hr2, eq_of_not_bne hu, hr3, hc1, hc2, hc3,
    startsWithLowSurrogateEscape_iff]
  exact ⟨_, c1, c2, c3, _, rfl, hha, hh1, hh2, hh3,
    (isLowSurrogate_hex4_iff hha hh1 hh2 hh3).2 ⟨hdD', key⟩⟩

/-- Total-correctness form of `Spec.hexChar_rest` for an input that starts with a known
hexadecimal digit: `hexChar` then cannot fail. It is not registered as a specification, because
`mvcgen` prefers the registered strongest form `Spec.hexChar_rest`; it is meant for callers that
already know the digit. -/
theorem Spec.hexChar_cons {c : Char} (cs : List Char) (h : IsHexDig c) :
    Triple JsonLib.Json.Parser.hexChar (fun it => ⌜rest it = c :: cs⌝)
      (⇓ v it' => ⌜rest it' = cs ∧ v.toNat = hexVal c⌝) := by
  intro it hit
  have h2 := Spec.hexChar_rest (c :: cs) it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases JsonLib.Json.Parser.hexChar it with
  | success it' v =>
    intro h2
    obtain ⟨c', hc', -, hv'⟩ := h2
    obtain ⟨rfl, hrest⟩ := List.cons.inj hc'
    exact ⟨hrest.symm, hv'⟩
  | error it' e =>
    intro h2
    exact absurd h (h2 c cs rfl)

/-- The value of the four digits read by the `\uXXXX` branch of `escapedChar`. -/
private theorem uEscape_val {a b c d : Char} (ha : IsHexDig a) (hb : IsHexDig b)
    (hc : IsHexDig c) (hd : IsHexDig d) {u1 u2 u3 u4 : UInt16}
    (h1 : u1.toNat = hexVal a) (h2 : u2.toNat = hexVal b) (h3 : u3.toNat = hexVal c)
    (h4 : u4.toNat = hexVal d) :
    (u1 <<< 12 ||| u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat = hex4 a b c d := by
  have b1 : u1.toNat < 16 := by rw [h1]; exact hexVal_lt ha
  have b2 : u2.toNat < 16 := by rw [h2]; exact hexVal_lt hb
  have b3 : u3.toNat < 16 := by rw [h3]; exact hexVal_lt hc
  have b4 : u4.toNat < 16 := by rw [h4]; exact hexVal_lt hd
  rw [toNat_or4 _ _ _ _ b1 b2 b3 b4, h1, h2, h3, h4]
  rfl

/-- The character built by `escapedChar` from a `UInt16` of known value. -/
private theorem char_val_eq_ofNat {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h : v.toUInt32.isValidChar) : (⟨v.toUInt32, h⟩ : Char) = Char.ofNat n := by
  refine char_eq_ofNat ?_
  show v.toUInt32.toNat = n
  rw [UInt16.toNat_toUInt32, hv]

/-- Reading off the first digit from the verification condition of the first `hexChar`. -/
private theorem hexFirst {s1 : Sigma String.Pos} {u : UInt16} {x : Char} {l : List Char}
    (h : ∃ y, (x = y ∧ l = rest s1) ∧ IsHexDig y ∧ u.toNat = hexVal y) :
    rest s1 = l ∧ u.toNat = hexVal x := by
  obtain ⟨y, ⟨rfl, hl⟩, -, hv⟩ := h
  exact ⟨hl.symm, hv⟩

/-- Reading off one more digit from the verification condition of a later `hexChar`. -/
private theorem hexOne {s1 s2 : Sigma String.Pos} {u : UInt16} {x : Char} {l : List Char}
    (h : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u.toNat = hexVal y)
    (hs : rest s1 = x :: l) : rest s2 = l ∧ u.toNat = hexVal x := by
  obtain ⟨y, hy, -, hv⟩ := h
  rw [hs] at hy
  obtain ⟨rfl, hrest⟩ := List.cons.inj hy
  exact ⟨hrest.symm, hv⟩

/-- The scalar value of a surrogate pair is a valid one outside the Basic Multilingual Plane. -/
private theorem surrogateVal_bounds {hi lo : Nat} (hhi : IsHighSurrogate hi)
    (hlo : IsLowSurrogate lo) : 65536 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 1114111 := by
  obtain ⟨h1, h2⟩ := hhi
  obtain ⟨h3, h4⟩ := hlo
  unfold surrogateVal
  omega

set_option maxRecDepth 100000 in
/-- The scalar value that `finishSurrogatePair` computes is `JsonGrammar.surrogateVal`. -/
private theorem charVal_eq (hi : UInt16) (hhi : IsHighSurrogate hi.toNat) {a b c d : Char}
    (hva : hexVal a = 13) (hb : IsHexDig b) (hc : IsHexDig c) (hd : IsHexDig d)
    {u2 u3 u4 : UInt16} (h2 : u2.toNat = hexVal b) (h3 : u3.toNat = hexVal c)
    (h4 : u4.toNat = hexVal d) (hge : 3072 ≤ (hexVal b * 16 + hexVal c) * 16 + hexVal d) :
    (((hi.toUInt32 &&& 1023) <<< 10 ||| (u2 <<< 8 ||| u3 <<< 4 ||| u4).toUInt32 &&& 1023)
        + 65536).toNat = surrogateVal hi.toNat (hex4 a b c d) := by
  have hb2 : u2.toNat < 16 := by rw [h2]; exact hexVal_lt hb
  have hb3 : u3.toNat < 16 := by rw [h3]; exact hexVal_lt hc
  have hb4 : u4.toNat < 16 := by rw [h4]; exact hexVal_lt hd
  have hor := toNat_or3 u2 u3 u4 hb2 hb3 hb4
  have hx1 : 55296 ≤ hi.toUInt32.toNat := by rw [UInt16.toNat_toUInt32]; exact hhi.1
  have hx2 : hi.toUInt32.toNat ≤ 56319 := by rw [UInt16.toNat_toUInt32]; exact hhi.2
  have hy1 : 3072 ≤ (u2 <<< 8 ||| u3 <<< 4 ||| u4).toUInt32.toNat := by
    rw [UInt16.toNat_toUInt32, hor, h2, h3, h4]; exact hge
  have hy2 : (u2 <<< 8 ||| u3 <<< 4 ||| u4).toUInt32.toNat ≤ 4095 := by
    rw [UInt16.toNat_toUInt32, hor]; omega
  rw [toNat_surrogate _ _ hx1 hx2 hy1 hy2, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32, hor,
    h2, h3, h4]
  unfold surrogateVal
  rw [hex4_eq, hva]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- On a low surrogate escape, `finishSurrogatePair hi` succeeds, consumes the six characters of
the escape and returns the scalar value of the pair. -/
theorem Spec.finishSurrogatePair_escape (hi : UInt16) (hhi : IsHighSurrogate hi.toNat)
    {u : List Char} {lo : Nat} (hu : UEscape u lo) (hlo : IsLowSurrogate lo) (tl : List Char) :
    Triple (JsonLib.Json.Parser.finishSurrogatePair hi) (fun it => ⌜rest it = u ++ tl⌝)
      (⇓ c it' => ⌜rest it' = tl ∧ c = Char.ofNat (surrogateVal hi.toNat lo)⌝) := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := hu
  obtain ⟨had, hge⟩ := (isLowSurrogate_hex4_iff ha hb hc hd).1 hlo
  have hva : hexVal a = 13 := by
    rcases had with rfl | rfl
    · exact hexVal_d
    · exact hexVal_D
  rw [JsonLib.Json.Parser.finishSurrogatePair.eq_1]
  mvcgen
  all_goals (mleave; simp_all)
  -- the last three digits are at least `0xC00`, so the test `val < 3072` fails
  · rename_i e1 e2 hlt e3
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    have hor := toNat_or3 _ _ _ (by rw [hv1]; exact hexVal_lt hb) (by rw [hv2]; exact hexVal_lt hc)
      (by rw [hv3]; exact hexVal_lt hd)
    have key : (hexVal b * 16 + hexVal c) * 16 + hexVal d < 3072 := by
      rw [← hv1, ← hv2, ← hv3, ← hor]
      exact UInt16.lt_iff_toNat_lt.1 hlt
    omega
  -- the pair is read and its scalar value is `surrogateVal`
  · rename_i e1 e2 _ e3
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    exact ⟨hs3, char_eq_ofNat (charVal_eq hi hhi hva hb hc hd hv1 hv2 hv3 hge)⟩
  -- the scalar value of a pair is always a valid one
  · rename_i e1 e2 _ hinv e3
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    have hcv := charVal_eq hi hhi hva hb hc hd hv1 hv2 hv3 hge
    obtain ⟨hlow, hhigh⟩ := surrogateVal_bounds hhi hlo
    exfalso
    simp_all +zetaDelta
    omega
  -- the remaining digits are hexadecimal, so `hexChar` cannot fail
  · rename_i e1 e2
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    exact fun _ => ⟨d, ⟨tl, hs2⟩, hd⟩
  · rename_i e1
    obtain ⟨hs1, -⟩ := hexFirst e1
    exact fun _ => ⟨c, ⟨d :: tl, hs1⟩, hc⟩

/-- The alternation of the `\uXXXX` branch of `escapedChar` for a high surrogate: either the
low surrogate escape of a pair follows and is consumed, or nothing is consumed and U+FFFD is
returned, and then no low surrogate escape follows. -/
theorem Spec.attempt_finishSurrogatePair (v : UInt16) (hv : IsHighSurrogate v.toNat)
    (cs : List Char) :
    Triple (Std.Internal.Parsec.attempt (JsonLib.Json.Parser.finishSurrogatePair v) <|>
        pure '�')
      (fun it => ⌜rest it = cs⌝)
      (⇓ c it' => ⌜(∃ u₂ lo, cs = u₂ ++ rest it' ∧ UEscape u₂ lo ∧ IsLowSurrogate lo ∧
          c = Char.ofNat (surrogateVal v.toNat lo)) ∨
          (rest it' = cs ∧ ¬ StartsWithLowSurrogateEscape cs)⌝) := by
  by_cases hs : StartsWithLowSurrogateEscape cs
  · obtain ⟨a, b, c, d, tl, heq, ha, hb, hc, hd, hlo⟩ := startsWithLowSurrogateEscape_iff.1 hs
    have hu : UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) := ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
    have hsp := Spec.finishSurrogatePair_escape v hv hu hlo tl
    mvcgen [hsp]
    all_goals (mleave; simp_all)
    intro _ _
    exact ⟨['\\', 'u', a, b, c, d], rfl, hex4 a b c d, hu, hlo, rfl⟩
  · have hsp := Spec.finishSurrogatePair_not v cs hs
    mvcgen [hsp]
    all_goals (mleave; simp_all)

/-- The two-sided specification of `finishSurrogatePair`, obtained from
`Spec.finishSurrogatePair_escape` and `Spec.finishSurrogatePair_not` by classical case analysis on
whether a low surrogate escape follows. -/
theorem Spec.finishSurrogatePair_strong (v : UInt16) (hv : IsHighSurrogate v.toNat)
    (cs : List Char) :
    Triple (JsonLib.Json.Parser.finishSurrogatePair v) (fun it => ⌜rest it = cs⌝)
      post⟨fun c it' => ⌜∃ u₂ lo, cs = u₂ ++ rest it' ∧ UEscape u₂ lo ∧ IsLowSurrogate lo ∧
            c = Char.ofNat (surrogateVal v.toNat lo)⌝,
        fun _ _ => ⌜¬ StartsWithLowSurrogateEscape cs⌝⟩ := by
  intro it hit
  by_cases hs : StartsWithLowSurrogateEscape cs
  · obtain ⟨a, b, c, d, tl, heq, ha, hb, hc, hd, hlo⟩ := startsWithLowSurrogateEscape_iff.1 hs
    have hu : UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) :=
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
    have hpre : rest it = ['\\', 'u', a, b, c, d] ++ tl := by
      show rest it = '\\' :: 'u' :: a :: b :: c :: d :: tl
      rw [show rest it = cs from hit, heq]
    have hsp := Spec.finishSurrogatePair_escape v hv hu hlo tl it hpre
    rw [wp_apply] at hsp ⊢
    revert hsp
    cases JsonLib.Json.Parser.finishSurrogatePair v it with
    | success it' c' =>
      intro h
      exact ⟨['\\', 'u', a, b, c, d], hex4 a b c d, by rw [heq, h.1]; simp, hu, hlo, h.2⟩
    | error it' e => intro h; exact h.elim
  · have hsp := Spec.finishSurrogatePair_not v cs hs it hit
    rw [wp_apply] at hsp ⊢
    revert hsp
    cases JsonLib.Json.Parser.finishSurrogatePair v it with
    | success it' c' => intro h; exact h.elim
    | error it' e => intro _; exact hs

/-! ## One escape

`escapedChar` reads the text of one `char` production after the reverse solidus that `strCore`
has already consumed. Its soundness is stated through `EscapeDenotes`, which packages the
extension of a derivation by one `char`: the awkward part is the constructor `CharsText.loneHigh`,
whose side condition `¬ StartsWithLowSurrogateEscape` mentions the text that *follows* the
escape, and which therefore cannot be expressed by looking at the consumed text alone. -/

/-- `EscapeDenotes u c follow` states that the text `'\\' :: u`, in a context where `follow` comes
after it, is one `char` production of the liberal grammar denoting `c`: it extends every
derivation of a prefix of `follow` by the character `c`. -/
def EscapeDenotes (u : List Char) (c : Char) (follow : List Char) : Prop :=
  ∀ tl t, tl <+: follow → CharsText .liberal tl t →
    CharsText .liberal ('\\' :: (u ++ tl)) (c :: t)

/-- The four digits read by the `\uXXXX` branch, extracted from the verification conditions of
the four calls to `hexChar`. -/
private theorem hexFour {s0 s1 s2 s3 s4 : Sigma String.Pos} {u1 u2 u3 u4 : UInt16}
    (e1 : ∃ y, rest s0 = y :: rest s1 ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y)
    (e3 : ∃ y, rest s2 = y :: rest s3 ∧ IsHexDig y ∧ u3.toNat = hexVal y)
    (e4 : ∃ y, rest s3 = y :: rest s4 ∧ IsHexDig y ∧ u4.toNat = hexVal y) :
    ∃ a b c d, rest s0 = a :: b :: c :: d :: rest s4 ∧
      UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) ∧
      (u1 <<< 12 ||| u2 <<< 8 ||| u3 <<< 4 ||| u4).toNat = hex4 a b c d := by
  obtain ⟨a, h1, ha, hv1⟩ := e1
  obtain ⟨b, h2, hb, hv2⟩ := e2
  obtain ⟨c, h3, hc, hv3⟩ := e3
  obtain ⟨d, h4, hd, hv4⟩ := e4
  refine ⟨a, b, c, d, ?_, ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩,
    uEscape_val ha hb hc hd hv1 hv2 hv3 hv4⟩
  rw [h1, h2, h3, h4]

private theorem not_isSurrogate_of_lt {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h : v < 55296) : ¬ IsSurrogate n := by
  rw [← hv]
  have a := UInt16.lt_iff_toNat_lt.1 h
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a
  rintro ⟨h1, h2⟩
  omega

private theorem not_isSurrogate_of_not_lt {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h : ¬ v < 57344) : ¬ IsSurrogate n := by
  rw [← hv]
  have a : ¬ v.toNat < (57344 : UInt16).toNat := fun hx => h (UInt16.lt_iff_toNat_lt.2 hx)
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a
  rintro ⟨h1, h2⟩
  omega

private theorem isHighSurrogate_of_not_lt {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h1 : ¬ v < 55296) (h2 : v < 56320) : IsHighSurrogate n := by
  rw [← hv]
  have a1 : ¬ v.toNat < (55296 : UInt16).toNat := fun h => h1 (UInt16.lt_iff_toNat_lt.2 h)
  have a2 := UInt16.lt_iff_toNat_lt.1 h2
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a1 a2
  exact ⟨by omega, by omega⟩

private theorem isHighSurrogate_of_bounds {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h1 : 55296 ≤ v) (h2 : v < 56320) : IsHighSurrogate n := by
  rw [← hv]
  have a1 := UInt16.le_iff_toNat_le.1 h1
  have a2 := UInt16.lt_iff_toNat_lt.1 h2
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a1 a2
  exact ⟨by omega, by omega⟩

private theorem isLowSurrogate_of_bounds {v : UInt16} {n : Nat} (hv : v.toNat = n)
    (h1 : 56320 ≤ v) (h2 : v < 57344) : IsLowSurrogate n := by
  rw [← hv]
  have a1 := UInt16.le_iff_toNat_le.1 h1
  have a2 := UInt16.lt_iff_toNat_lt.1 h2
  simp only [UInt16.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a1 a2
  exact ⟨by omega, by omega⟩

/-- Beginning with a low surrogate escape only depends on the first six characters, so it is
preserved by extending the text. -/
theorem startsWithLowSurrogateEscape_mono {l₁ l₂ : List Char} (h : l₁ <+: l₂)
    (hs : StartsWithLowSurrogateEscape l₁) : StartsWithLowSurrogateEscape l₂ := by
  obtain ⟨a, b, c, d, tl, rfl, ha, hb, hc, hd, hlo⟩ := startsWithLowSurrogateEscape_iff.1 hs
  obtain ⟨w, rfl⟩ := h
  exact startsWithLowSurrogateEscape_iff.2 ⟨a, b, c, d, tl ++ w, by simp, ha, hb, hc, hd, hlo⟩

/-! ### The five ways of extending a derivation by one `char` -/

private theorem escapeDenotes_simple {e c : Char} (h : SimpleEscape e c) (follow : List Char) :
    EscapeDenotes [e] c follow := fun _ _ _ ht => CharsText.escape h ht

private theorem escapeDenotes_unicode {a b c d : Char} {n : Nat} {ch : Char}
    (hu : UEscape ['\\', 'u', a, b, c, d] n) (hns : ¬ IsSurrogate n)
    (hch : ch = Char.ofNat n) (follow : List Char) :
    EscapeDenotes ['u', a, b, c, d] ch follow := by
  intro tl t _ ht
  rw [hch]
  exact CharsText.unicode hu hns ht

private theorem escapeDenotes_pair {a b c d : Char} {u₂ : List Char} {hi lo : Nat} {ch : Char}
    (h₁ : UEscape ['\\', 'u', a, b, c, d] hi) (h₂ : UEscape u₂ lo)
    (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo)
    (hch : ch = Char.ofNat (surrogateVal hi lo)) (follow : List Char) :
    EscapeDenotes (['u', a, b, c, d] ++ u₂) ch follow := by
  intro tl t _ ht
  rw [hch]
  have h := CharsText.pair h₁ h₂ hhi hlo ht
  simpa using h

private theorem escapeDenotes_loneHigh {a b c d : Char} {hi : Nat} (ch : Char)
    (h : UEscape ['\\', 'u', a, b, c, d] hi) (hhi : IsHighSurrogate hi)
    {follow : List Char} (hnot : ¬ StartsWithLowSurrogateEscape follow) :
    EscapeDenotes ['u', a, b, c, d] ch follow := fun _ _ hpre ht =>
  CharsText.loneHigh rfl h hhi (fun hs => hnot (startsWithLowSurrogateEscape_mono hpre hs)) ht

private theorem escapeDenotes_loneLow {a b c d : Char} {lo : Nat} (ch : Char)
    (h : UEscape ['\\', 'u', a, b, c, d] lo) (hlo : IsLowSurrogate lo) (follow : List Char) :
    EscapeDenotes ['u', a, b, c, d] ch follow := fun _ _ _ ht => CharsText.loneLow rfl h hlo ht

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `escapedChar` consumes the text of one `char` production (after the reverse solidus) and
returns a character it denotes in the liberal grammar. -/
theorem escapedChar_sound (cs : List Char) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = cs⌝)
      (⇓? c it' => ⌜∃ u, cs = u ++ rest it' ∧ EscapeDenotes u c (rest it')⌝) := by
  have hstrong := @Spec.finishSurrogatePair_strong
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  mvcgen [hstrong]
  all_goals (mleave; simp_all)
  -- the eight two-character escapes
  · rename_i hcs _ _
    exact ⟨['\\'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['"'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['/'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['b'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['f'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['n'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['r'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  · rename_i hcs _ _
    exact ⟨['t'], hcs.symm, escapeDenotes_simple (by decide) _⟩
  -- `\uXXXX` below `0xD800`
  · rename_i hlt _ hcs _ _ e1 e2 e3 e4
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ := hexFour e1 e2 e3 e4
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_unicode hu
      (not_isSurrogate_of_lt hval hlt) (char_val_eq_ofNat hval _) _⟩
    simp [← hcs, hchain]
  -- the side condition of `Spec.finishSurrogatePair_strong`
  · rename_i _ _ _ e1 e2 e3 hge _ hlt e4
    exact isHighSurrogate_of_bounds rfl hge hlt
  -- a surrogate pair
  · rename_i hcs _ _ e1 e2 e3 hge _ hlt e4
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ := hexFour e1 e2 e3 e4
    intro u₂ hu₂ lo h2 hlo _
    refine ⟨['u', a, b, c, d] ++ u₂, ?_, ?_⟩
    · simp [← hcs, hchain, hu₂]
    · exact escapeDenotes_pair hu h2 (isHighSurrogate_of_bounds hval hge hlt) hlo
        (congrArg (fun n => Char.ofNat (surrogateVal n lo)) hval) _
  -- a high surrogate not followed by a low one
  · rename_i hnlt _ _ hcs _ _ e1 e2 e3 hlt e4
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ := hexFour e1 e2 e3 e4
    intro _ hnot
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_loneHigh _ hu
      (isHighSurrogate_of_not_lt hval hnlt hlt) hnot⟩
    simp [← hcs, hchain]
  -- a low surrogate
  · rename_i hcs _ _ e1 e2 e3 _ hlt57 hge56 e4
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ := hexFour e1 e2 e3 e4
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_loneLow _ hu
      (isLowSurrogate_of_bounds hval hge56 hlt57) _⟩
    simp [← hcs, hchain]
  -- `\uXXXX` at least `0xE000`
  · rename_i hnlt57 _ hcs _ _ e1 e2 e3 _ e4
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ := hexFour e1 e2 e3 e4
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_unicode hu
      (not_isSurrogate_of_not_lt hval hnlt57) (char_val_eq_ofNat hval _) _⟩
    simp [← hcs, hchain]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Completeness of `escapedChar` on a two-character escape. -/
theorem escapedChar_complete_simple {e c : Char} (h : SimpleEscape e c) (tl : List Char) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = e :: tl⌝)
      (⇓ r it' => ⌜rest it' = tl ∧ r = c⌝) := by
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (mvcgen; all_goals (mleave; simp_all))

/-- Completeness of `escapedChar` on a `\uXXXX` escape that is not a surrogate. -/
theorem escapedChar_complete_unicode {u : List Char} {n : Nat} (h : UEscape ('\\' :: u) n)
    (hn : ¬ IsSurrogate n) (tl : List Char) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = u ++ tl⌝)
      (⇓ r it' => ⌜rest it' = tl ∧ r = Char.ofNat n⌝) := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  mvcgen
  all_goals (mleave; simp_all)
  -- the value is below `0xD800`
  · rename_i e1 e2 e3 e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact ⟨hs4, char_val_eq_ofNat (uEscape_val ha hb hc hd hv1 hv2 hv3 hv4) _⟩
  -- a high surrogate: excluded by hypothesis
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    exfalso
    refine hn ?_
    simp_all +zetaDelta [IsSurrogate, UInt16.lt_iff_toNat_lt]
    omega
  -- a low surrogate: excluded by hypothesis
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    exfalso
    refine hn ?_
    simp_all +zetaDelta [IsSurrogate, UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le]
    omega
  -- the value is at least `0xE000`
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact ⟨hs4, char_val_eq_ofNat (uEscape_val ha hb hc hd hv1 hv2 hv3 hv4) _⟩
  -- the fourth, third and second digits are hexadecimal, so `hexChar` cannot fail
  · rename_i e1 e2 e3
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    exact fun _ => ⟨d, ⟨tl, hs3⟩, hd⟩
  · rename_i e1 e2
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    exact fun _ => ⟨c, ⟨d :: tl, hs2⟩, hc⟩
  · rename_i e1
    obtain ⟨hs1, -⟩ := hexFirst e1
    exact fun _ => ⟨b, ⟨c :: d :: tl, hs1⟩, hb⟩

/-- Completeness of `escapedChar` on a surrogate pair. -/
theorem escapedChar_complete_pair {u₁ u₂ : List Char} {hi lo : Nat}
    (h₁ : UEscape ('\\' :: u₁) hi) (h₂ : UEscape u₂ lo)
    (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo) (tl : List Char) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = u₁ ++ u₂ ++ tl⌝)
      (⇓ r it' => ⌜rest it' = tl ∧ r = Char.ofNat (surrogateVal hi lo)⌝) := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h₁
  have hu : u₁ = ['u', a, b, c, d] := by simpa using heq
  subst hu
  have hfsp : ∀ v : UInt16, v.toNat = hex4 a b c d →
      Triple (JsonLib.Json.Parser.finishSurrogatePair v) (fun it => ⌜rest it = u₂ ++ tl⌝)
        (⇓ r it' => ⌜rest it' = tl ∧ r = Char.ofNat (surrogateVal (hex4 a b c d) lo)⌝) := by
    intro v hv
    have hhv : IsHighSurrogate v.toNat := by rw [hv]; exact hhi
    have hsp := Spec.finishSurrogatePair_escape v hhv h₂ hlo tl
    rw [hv] at hsp
    exact hsp
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  mvcgen [hfsp]
  all_goals (mleave; simp_all)
  -- below `0xD800`: excluded, the value is a high surrogate
  · rename_i e1 e2 e3 e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    obtain ⟨hh1, hh2⟩ := hhi
    exfalso
    simp_all +zetaDelta [UInt16.lt_iff_toNat_lt]
    omega
  -- the side condition of `hfsp`: the value read is the high surrogate of the derivation
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
  -- the precondition of `hfsp`: the low surrogate escape follows
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact hs4
  -- a low surrogate: excluded, the value is a high surrogate
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    obtain ⟨hh1, hh2⟩ := hhi
    exfalso
    simp_all +zetaDelta [UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le]
    omega
  -- at least `0xE000`: excluded, the value is a high surrogate
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    obtain ⟨hh1, hh2⟩ := hhi
    exfalso
    simp_all +zetaDelta [UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le]
    omega
  -- the remaining digits are hexadecimal, so `hexChar` cannot fail
  · rename_i e1 e2 e3
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    exact fun _ => ⟨d, ⟨u₂ ++ tl, hs3⟩, hd⟩
  · rename_i e1 e2
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    exact fun _ => ⟨c, ⟨d :: (u₂ ++ tl), hs2⟩, hc⟩
  · rename_i e1
    obtain ⟨hs1, -⟩ := hexFirst e1
    exact fun _ => ⟨b, ⟨c :: d :: (u₂ ++ tl), hs1⟩, hb⟩

/-- Completeness of `escapedChar` on a high surrogate escape that is not followed by a low
surrogate escape: the parser succeeds, consumes only the escape and returns U+FFFD, which in
liberal mode is one of the admitted denotations. -/
theorem escapedChar_complete_loneHigh {u : List Char} {hi : Nat} (h : UEscape ('\\' :: u) hi)
    (hhi : IsHighSurrogate hi) {tl : List Char} (hnot : ¬ StartsWithLowSurrogateEscape tl) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = u ++ tl⌝)
      (⇓ _ it' => ⌜rest it' = tl⌝) := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  have hfsp : ∀ v : UInt16, Triple (JsonLib.Json.Parser.finishSurrogatePair v)
      (fun it => ⌜rest it = tl⌝) post⟨fun _ _ => ⌜False⌝, fun _ _ => ⌜True⌝⟩ :=
    fun v => Spec.finishSurrogatePair_not v tl hnot
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  mvcgen [hfsp]
  all_goals (mleave; simp_all)
  -- the value is below `0xD800`
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    obtain ⟨hs4, -⟩ := hexOne e4 hs3
    exact hs4
  -- a high surrogate: `finishSurrogatePair` is entered and consumes nothing
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    obtain ⟨hs4, -⟩ := hexOne e4 hs3
    exact hs4
  -- `finishSurrogatePair` failed, so U+FFFD is returned at the same position
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    obtain ⟨hs4, -⟩ := hexOne e4 hs3
    exact fun _ => hs4
  -- a low surrogate
  · rename_i e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    obtain ⟨hs4, -⟩ := hexOne e4 hs3
    exact hs4
  -- the value is at least `0xE000`
  · rename_i e1 e2 e3 _ _ e4
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    obtain ⟨hs4, -⟩ := hexOne e4 hs3
    exact hs4
  -- the last three digits are hexadecimal, so `hexChar` cannot fail
  · rename_i e1 e2 e3
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    exact fun _ => ⟨d, ⟨tl, hs3⟩, hd⟩
  · rename_i e1 e2
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    exact fun _ => ⟨c, ⟨d :: tl, hs2⟩, hc⟩
  · rename_i e1
    obtain ⟨hs1, -⟩ := hexFirst e1
    exact fun _ => ⟨b, ⟨c :: d :: tl, hs1⟩, hb⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Completeness of `escapedChar` on a low surrogate escape: the parser succeeds, consumes only
the escape and returns U+FFFD. -/
theorem escapedChar_complete_loneLow {u : List Char} {lo : Nat} (h : UEscape ('\\' :: u) lo)
    (hlo : IsLowSurrogate lo) (tl : List Char) :
    Triple JsonLib.Json.Parser.escapedChar (fun it => ⌜rest it = u ++ tl⌝)
      (⇓ _ it' => ⌜rest it' = tl⌝) := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  mvcgen
  all_goals (mleave; simp_all)
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact hs4
  · rename_i e1 e2 e3 _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
    exfalso
    simp_all +zetaDelta [IsLowSurrogate, UInt16.lt_iff_toNat_lt]
    omega
  · rename_i _ e1 e2 e3 _ _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact hs4
  · rename_i e1 e2 e3 _ _ e4
    obtain ⟨hs1, hv1⟩ := hexFirst e1
    obtain ⟨hs2, hv2⟩ := hexOne e2 hs1
    obtain ⟨hs3, hv3⟩ := hexOne e3 hs2
    obtain ⟨hs4, hv4⟩ := hexOne e4 hs3
    exact hs4
  · rename_i e1 e2 e3
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    obtain ⟨hs3, -⟩ := hexOne e3 hs2
    exact fun _ => ⟨d, ⟨tl, hs3⟩, hd⟩
  · rename_i e1 e2
    obtain ⟨hs1, -⟩ := hexFirst e1
    obtain ⟨hs2, -⟩ := hexOne e2 hs1
    exact fun _ => ⟨c, ⟨d :: tl, hs2⟩, hc⟩
  · rename_i e1
    obtain ⟨hs1, -⟩ := hexFirst e1
    exact fun _ => ⟨b, ⟨c :: d :: tl, hs1⟩, hb⟩

/-! ## The body of a string -/

/-- Every scalar value is at most `0x10FFFF`, so the upper bound tested by `strCore` is
redundant. -/
theorem char_toNat_le (c : Char) : c.toNat ≤ 0x10ffff := by
  have h := c.valid
  simp [UInt32.isValidChar, Nat.isValidChar] at h
  omega

/-- The quotation mark is not a hexadecimal digit. -/
@[simp] theorem not_isHexDig_quote : ¬ IsHexDig '"' := by decide

/-- The closing quotation mark cannot complete a low surrogate escape, so a body that is not
followed by one inside the string is not followed by one in the whole text either. -/
theorem not_startsWithLowSurrogateEscape_append {cs : List Char} (rest₀ : List Char)
    (h : ¬ StartsWithLowSurrogateEscape cs) :
    ¬ StartsWithLowSurrogateEscape (cs ++ '"' :: rest₀) := by
  rw [startsWithLowSurrogateEscape_iff] at h ⊢
  rintro ⟨a, b, c, d, tl, heq, ha, hb, hc, hd, hlo⟩
  have hshape : ∃ tl', cs = '\\' :: 'u' :: a :: b :: c :: d :: tl' := by
    rcases cs with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, tl'⟩⟩⟩⟩⟩⟩
    · simp at heq
    · simp at heq
    · simp at heq
      obtain ⟨-, -, rfl, -⟩ := heq
      exact absurd ha not_isHexDig_quote
    · simp at heq
      obtain ⟨-, -, -, rfl, -⟩ := heq
      exact absurd hb not_isHexDig_quote
    · simp at heq
      obtain ⟨-, -, -, -, rfl, -⟩ := heq
      exact absurd hc not_isHexDig_quote
    · simp at heq
      obtain ⟨-, -, -, -, -, rfl, -⟩ := heq
      exact absurd hd not_isHexDig_quote
    · simp at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := heq
      exact ⟨tl', rfl⟩
  obtain ⟨tl', htl⟩ := hshape
  exact h ⟨a, b, c, d, tl', htl, ha, hb, hc, hd, hlo⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- The inductive step of `strCore_sound`: `strCore` is unfolded once per character, inside a
strong induction on the length of the remaining input. -/
private theorem strCore_sound_aux : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    ∀ acc : String, Triple (strCore acc) (fun it => ⌜rest it = cs⌝)
      (⇓? r it' => ⌜∃ body t, cs = body ++ '"' :: rest it' ∧ CharsText .liberal body t ∧
        r = acc ++ String.ofList t⌝) := by
  intro n
  induction n with
  | zero =>
    intro cs hcs acc
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hcs)
    subst hnil
    rw [strCore.eq_1]
    mvcgen
    all_goals (mleave; simp_all)
  | succ n ih =>
    intro cs hcs acc
    rw [strCore.eq_1]
    mvcgen [escapedChar_sound, ih]
    all_goals mleave
    -- the closing quotation mark: the empty sequence of `char` productions
    · rename_i _ hcseq cq hq _ hp _ pos htail
      obtain ⟨hp1, cs', hp2⟩ := hp
      obtain ⟨ht1, -⟩ := htail
      have hq' : cq = '"' := eq_of_beq hq
      refine ⟨[], [], ?_, CharsText.nil, by simp⟩
      simp [ht1, hp1, hp2, ← hcseq, hq']
    -- an escape: the derivation of the remainder is extended by `EscapeDenotes`
    · rename_i _ hcseq _ _ _ hp _ hbs _ hr ec _ hesc _ _
      obtain ⟨hp1, cs', hp2⟩ := hp
      obtain ⟨u, hu1, hu2⟩ := hesc
      intro hind
      obtain ⟨body, t, hb1, hb2, hb3⟩ := hind
      refine ⟨'\\' :: (u ++ body), ec :: t, ?_, hu2 body t ⟨_, hb1.symm⟩ hb2, ?_⟩
      · rw [← hcseq, ← hp1, hr, eq_of_beq hbs, hu1, hb1]
        simp
      · rw [hb3, ← String.toList_inj]
        simp
    -- the measure decreases across the escape
    · rename_i _ hcseq _ _ _ hp _ _ pos hr _
      obtain ⟨hp1, cs', hp2⟩ := hp
      intro s hex
      obtain ⟨u, hu1, -⟩ := hex
      have hshape : cs.length = (rest pos).length + 1 := by
        rw [← hcseq, ← hp1, hr]
        simp
      have hmono : (rest s).length ≤ (rest pos).length := by
        rw [hu1]
        simp
      omega
    -- an `unescaped` character
    · rename_i _ hcseq cq hq _ hp ec hbs hrange _ hr _ _
      obtain ⟨hp1, cs', hp2⟩ := hp
      intro hind
      obtain ⟨body, t, hb1, hb2, hb3⟩ := hind
      have hchain := hp2.symm.trans (hp1.symm.trans hr)
      have hqe : cq = ec := (List.cons.inj hchain).1
      have hun : IsUnescaped ec := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
        refine ⟨?_, ?_, fun h => absurd (by simp [h]) hbs⟩
        · simpa using UInt32.le_iff_toNat_le.1 hrange.1
        · rw [← hqe]
          exact fun h => absurd (by simp [h]) hq
      refine ⟨ec :: body, ec :: t, ?_, CharsText.unescaped hun hb2, ?_⟩
      · rw [← hcseq, ← hp1, hr, hb1]
        simp
      · rw [hb3, ← String.toList_inj]
        simp
    -- the measure decreases across an `unescaped` character
    · rename_i _ hcseq _ _ pos hp _ _ _
      obtain ⟨hp1, cs', hp2⟩ := hp
      intro s hsh
      have hshape : cs.length = (rest s).length + 1 := by
        rw [← hcseq, ← hp1, hsh]
        simp
      omega

/-- Soundness of `strCore`: whatever it accepts is a sequence of `char` productions of the
liberal grammar followed by the closing quotation mark, denoting the text it appends to the
accumulator. -/
theorem strCore_sound (cs : List Char) (acc : String) :
    Triple (strCore acc) (fun it => ⌜rest it = cs⌝)
      (⇓? r it' => ⌜∃ body t, cs = body ++ '"' :: rest it' ∧ CharsText .liberal body t ∧
        r = acc ++ String.ofList t⌝) :=
  strCore_sound_aux cs.length cs (Nat.le_refl _) acc

/-- Completeness of `strCore`: every sequence of `char` productions followed by a quotation mark
is accepted; in strict mode the text returned is the one the derivation denotes. -/
theorem strCore_complete {m : Mode} {body t : List Char} (h : CharsText m body t)
    (rest₀ : List Char) (acc : String) :
    Triple (strCore acc) (fun it => ⌜rest it = body ++ '"' :: rest₀⌝)
      (⇓ r it' => ⌜rest it' = rest₀ ∧ (m = .strict → r = acc ++ String.ofList t)⌝) := by
  induction h generalizing acc with
  | nil =>
    rw [strCore.eq_1]
    mvcgen
    all_goals (mleave; simp_all [← String.toList_inj])
    rename_i _ _ _ _ _ hne hcon _ _
    exact absurd hcon.2.symm hne
  | @unescaped c cs t hc _ ih =>
    rw [strCore.eq_1]
    mvcgen [ih]
    all_goals (mleave; simp_all [IsUnescaped, UInt32.le_iff_toNat_le,
      char_toNat_le, ← String.toList_inj, String.toList_append, String.toList_ofList,
      String.toList_push])
    all_goals omega
  | @escape e c cs t he _ ih =>
    have hesc := escapedChar_complete_simple he (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    mvcgen [hesc, ih]
    all_goals (mleave; simp_all [← String.toList_inj, String.toList_append, String.toList_ofList,
      String.toList_push])
  | @unicode u cs t n hu hn _ ih =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_unicode (u := ['u', a, b, c, d])
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ hn (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    mvcgen [hesc, ih]
    all_goals (mleave; simp_all [← String.toList_inj, String.toList_append, String.toList_ofList,
      String.toList_push])
  | @pair u₁ u₂ cs t hi lo h₁ h₂ hhi hlo _ ih =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := h₁
    have hesc := escapedChar_complete_pair (u₁ := ['u', a, b, c, d])
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ h₂ hhi hlo (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    mvcgen [hesc, ih]
    all_goals (mleave; simp_all [← String.toList_inj, String.toList_append, String.toList_ofList,
      String.toList_push])
  | @loneHigh u cs t hi c hm hu hhi hnot _ ih =>
    obtain ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_loneHigh (u := ['u', a, b, c', d])
      ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ hhi
      (not_startsWithLowSurrogateEscape_append rest₀ hnot)
    rw [strCore.eq_1]
    mvcgen [hesc, ih]
    all_goals (mleave; simp_all)
  | @loneLow u cs t lo c hm hu hlo _ ih =>
    obtain ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_loneLow (u := ['u', a, b, c', d])
      ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ hlo (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    mvcgen [hesc, ih]
    all_goals (mleave; simp_all)

/-- Weakening of the success part of a total-correctness triple. -/
private theorem triple_mono {α : Type} {p : Parser α} {P : Sigma String.Pos → Prop}
    {Q Q' : α → Sigma String.Pos → Prop}
    (h : Triple p (fun it => ⌜P it⌝) (⇓ a it' => ⌜Q a it'⌝))
    (hQ : ∀ a it', Q a it' → Q' a it') :
    Triple p (fun it => ⌜P it⌝) (⇓ a it' => ⌜Q' a it'⌝) := by
  intro it hit
  have h2 := h it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases p it with
  | success it' a => exact fun h2 => hQ a it' h2
  | error it' e => exact fun h2 => h2

/-- Weakening of the success part of a partial-correctness triple. -/
private theorem triple_mono' {α : Type} {p : Parser α} {P : Sigma String.Pos → Prop}
    {Q Q' : α → Sigma String.Pos → Prop}
    (h : Triple p (fun it => ⌜P it⌝) (⇓? a it' => ⌜Q a it'⌝))
    (hQ : ∀ a it', Q a it' → Q' a it') :
    Triple p (fun it => ⌜P it⌝) (⇓? a it' => ⌜Q' a it'⌝) := by
  intro it hit
  have h2 := h it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases p it with
  | success it' a => exact fun h2 => hQ a it' h2
  | error it' e => exact fun _ => trivial

/-- Soundness of `str` (`strCore ""`), the parser of a string body. -/
theorem str_sound (cs : List Char) :
    Triple str (fun it => ⌜rest it = cs⌝)
      (⇓? r it' => ⌜∃ body, cs = body ++ '"' :: rest it' ∧ CharsText .liberal body r.toList⌝) := by
  refine triple_mono' (strCore_sound cs "") (fun r it' hr => ?_)
  obtain ⟨body, t, h1, h2, h3⟩ := hr
  refine ⟨body, h1, ?_⟩
  have ht : r.toList = t := by rw [h3]; simp
  rw [ht]
  exact h2

/-- Completeness of `str`. -/
theorem str_complete {m : Mode} {body t : List Char} (h : CharsText m body t)
    (rest₀ : List Char) :
    Triple str (fun it => ⌜rest it = body ++ '"' :: rest₀⌝)
      (⇓ r it' => ⌜rest it' = rest₀ ∧ (m = .strict → r.toList = t)⌝) :=
  triple_mono (strCore_complete h rest₀ "")
    (fun _ _ hr => ⟨hr.1, fun hm => by simpa using congrArg String.toList (hr.2 hm)⟩)

end JsonVerif
