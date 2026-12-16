/-
# The string parser against the `string` production

`JsonLib.Json.Parser.str` is `strCore ""`, and `strCore acc` is called with the opening
quotation mark already consumed: it reads characters until the closing quotation mark, which it
consumes, and returns the accumulated text. A character is copied verbatim when it is at least
U+0020, and a reverse solidus starts an escape, read by the parser's `escapedChar` (which in
turn uses `hexChar` and `finishSurrogatePair`). Raw control characters below U+0020 are rejected.

This file verifies `strCore` against `JsonSpec.CharsText` (RFC 8259 §7, see `JsonSpec.Relations.Chars`), in the
two directions:

* soundness (`strCore_sound`, `str_sound`): whatever `str` accepts is the inside of a `string`
  production, and the returned text is what the policy `LoneSurrogates.replace` makes of its code
  units: each lone surrogate is replaced by U+FFFD;
* completeness (`strCore_complete`, `str_complete`): the inside of every `string` production is
  accepted.

The grammar reads a string one `char` at a time, each escape `\uXXXX` being one code unit. The parser
reads the two escapes of a surrogate pair together, since it returns characters. The relation
`CharsRead` follows the parser: it has one rule for a pair, and one for each kind of lone surrogate.
That it says the same as the grammar followed by the policy is `CharsRead.charsText` and
`exists_charsRead`. The parser never fails on a lone surrogate: `escapedChar` runs
`finishSurrogatePair` inside `attempt`, which consumes nothing when it fails, so after a lone high
surrogate the following escape is re-read from the start (a lone high surrogate escape followed by a
complete pair yields U+FFFD followed by the character of the pair).

The specifications are Hoare triples for `Std.Internal.Parsec` (see `JsonLibVerif.Proofs.Parsec.WP`)
whose pre- and postconditions speak about the remaining input `rest it : List Char`
(`JsonLibVerif.Proofs.Parsec.Rest`).

Structure:

* `Spec.hexChar_rest` (and its total form `Spec.hexChar_cons`): one hexadecimal digit, with its
  value (`JsonSpec.hexVal`);
* `Spec.finishSurrogatePair_not`, `Spec.finishSurrogatePair_escape` and the two-sided
  `Spec.finishSurrogatePair_strong`: the continuation of a surrogate pair, which succeeds exactly
  on a low surrogate escape (`StartsWithLowSurrogateEscape`);
* `CharsRead`: what the parser returns for the inside of a string;
* `EscapeDenotes`, `escapedChar_sound` and the five `escapedChar_complete_*` lemmas: one `char`
  production after the reverse solidus;
* `strCore_sound`, `strCore_complete` and the corollaries `str_sound`, `str_complete`.

The recursion of `strCore` is a `partial_fixpoint`, so the proofs unfold it one step at a time
with `strCore.eq_1`, inside a strong induction on the length of the remaining input
(soundness) or an induction on the derivation (completeness).
-/
module

public import JsonLibVerif.Proofs.Parsec.Rest
public import JsonLib.Parser
public import JsonSpec.Proofs.Chars
public import JsonSpec.Spec.Policy
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib.Json.Parser Std.WP Std.Internal.Parsec Std.Internal.Parsec.String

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
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.hexChar
      ⦃fun v it' => ∃ c, cs = c :: rest it' ∧ IsHexDig c ∧ v.toNat = hexVal c;
        fun _ _ => ∀ c cs', cs = c :: cs' → ¬ IsHexDig c⦄ := by
  rw [JsonLib.Json.Parser.hexChar.eq_1]
  vcgen
  all_goals (simp_all [isHexDig_iff, IsDigit, Char.le_def, UInt32.le_iff_toNat_le])
  · obtain rfl := ‹c :: rest _ = cs›
    have hd := ‹48 ≤ c.toNat ∧ c.toNat ≤ 57›
    exact ⟨c, rfl, Or.inl hd, by rw [hexVal_digit hd.1 hd.2]; exact toNat_sub_digit hd.1 hd.2⟩
  · obtain rfl := ‹c :: rest _ = cs›
    have hd := ‹97 ≤ c.toNat ∧ c.toNat ≤ 102›
    exact ⟨c, rfl, Or.inr (Or.inl hd), by
      rw [hexVal_lower hd.1 hd.2]; exact toNat_sub_lower hd.1 hd.2⟩
  · obtain rfl := ‹c :: rest _ = cs›
    have hd := ‹65 ≤ c.toNat ∧ c.toNat ≤ 70›
    exact ⟨c, rfl, Or.inr (Or.inr hd), by
      rw [hexVal_upper hd.1 hd.2]; exact toNat_sub_upper hd.1 hd.2⟩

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
low bits `y` of a low surrogate is `JsonSpec.surrogateVal`. -/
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

/-- The text begins with a low surrogate escape. -/
def StartsWithLowSurrogateEscape (cs : List Char) : Prop :=
  ∃ n, IsLowSurrogate n ∧ UEscape (cs.take 6) n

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

theorem isHexDig_of_eq_d {c : Char} (h : c = 'd' ∨ c = 'D') : IsHexDig c := by
  rcases h with rfl | rfl
  · exact isHexDig_d
  · exact isHexDig_D

/-- What a successful run of `finishSurrogatePair` establishes about its input `cs`, stated with
the facts in the order of the program: the characters `\`, `u` and `d`/`D`, three hexadecimal
digits, and the test of their value. Each fact mentions the position the previous one reached, so
the arguments can be supplied by `‹_›`. -/
private theorem finishSurrogatePair_shape {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Sigma String.Pos}
    {cs : List Char} {c₁ c₂ c₃ : Char} {u₂ u₃ u₄ : UInt16}
    (heq : rest s₀ = cs) (hr₁ : rest s₀ = c₁ :: rest s₁) (hbs : ¬ (c₁ != '\\') = true)
    (hr₂ : rest s₁ = c₂ :: rest s₂) (hu : ¬ (c₂ != 'u') = true)
    (hr₃ : rest s₂ = c₃ :: rest s₃) (hdD : ¬ ((c₃ != 'd') = true ∧ (c₃ != 'D') = true))
    (he₁ : ∃ c, rest s₃ = c :: rest s₄ ∧ IsHexDig c ∧ u₂.toNat = hexVal c)
    (he₂ : ∃ c, rest s₄ = c :: rest s₅ ∧ IsHexDig c ∧ u₃.toNat = hexVal c)
    (he₃ : ∃ c, rest s₅ = c :: rest s₆ ∧ IsHexDig c ∧ u₄.toNat = hexVal c)
    (hge : ¬ (u₂ <<< 8 ||| u₃ <<< 4 ||| u₄) < 3072) : StartsWithLowSurrogateEscape cs := by
  obtain ⟨d₁, hc₁, hh₁, hv₁⟩ := he₁
  obtain ⟨d₂, hc₂, hh₂, hv₂⟩ := he₂
  obtain ⟨d₃, hc₃, hh₃, hv₃⟩ := he₃
  have hb₁ : u₂.toNat < 16 := by rw [hv₁]; exact hexVal_lt hh₁
  have hb₂ : u₃.toNat < 16 := by rw [hv₂]; exact hexVal_lt hh₂
  have hb₃ : u₄.toNat < 16 := by rw [hv₃]; exact hexVal_lt hh₃
  have hor := toNat_or3 u₂ u₃ u₄ hb₁ hb₂ hb₃
  have key : 3072 ≤ (hexVal d₁ * 16 + hexVal d₂) * 16 + hexVal d₃ := by
    rw [← hv₁, ← hv₂, ← hv₃, ← hor]
    exact Nat.le_of_not_lt (fun hlt => hge (UInt16.lt_iff_toNat_lt.2 hlt))
  have hdD' : c₃ = 'd' ∨ c₃ = 'D' := by
    by_cases h : c₃ = 'd'
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hdD)
  have hha := isHexDig_of_eq_d hdD'
  rw [← heq, hr₁, eq_of_not_bne hbs, hr₂, eq_of_not_bne hu, hr₃, hc₁, hc₂, hc₃,
    startsWithLowSurrogateEscape_iff]
  exact ⟨_, d₁, d₂, d₃, _, rfl, hha, hh₁, hh₂, hh₃,
    (isLowSurrogate_hex4_iff hha hh₁ hh₂ hh₃).2 ⟨hdD', key⟩⟩

/-- `finishSurrogatePair hi` fails on every input that does not begin with a low surrogate
escape. It is called inside `Parsec.attempt`, so the position of the failure does not matter. -/
theorem Spec.finishSurrogatePair_not (hi : UInt16) (cs : List Char)
    (hcs : ¬ StartsWithLowSurrogateEscape cs) :
    ⦃fun it => rest it = cs⦄ (JsonLib.Json.Parser.finishSurrogatePair hi)
      ⦃fun _ _ => False; fun _ _ => True⦄ := by
  rw [JsonLib.Json.Parser.finishSurrogatePair.eq_1]
  vcgen
  -- every failure of `finishSurrogatePair` satisfies the trivial failure postcondition, and
  -- `vcgen` discharges those; the one remaining goal: a success would exhibit a low surrogate
  -- escape
  exact hcs (finishSurrogatePair_shape ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)

/-- Total-correctness form of `Spec.hexChar_rest` for an input that starts with a known
hexadecimal digit: `hexChar` then cannot fail. It is not registered as a specification, because
`vcgen` prefers the registered strongest form `Spec.hexChar_rest`; it is meant for callers that
already know the digit. -/
theorem Spec.hexChar_cons {c : Char} (cs : List Char) (h : IsHexDig c) :
    ⦃fun it => rest it = c :: cs⦄ JsonLib.Json.Parser.hexChar
      ⦃fun v it' => rest it' = cs ∧ v.toNat = hexVal c⦄ := by
  refine triple_iff.2 fun it hit => ?_
  have h2 := triple_iff.1 (Spec.hexChar_rest (c :: cs)) it hit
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

/-! The facts established by consecutive calls to `hexChar` on a known input, in the form the
verification conditions state them. The first fact has a shape of its own, and each later one
mentions the position the previous one reached, so the arguments can be supplied by `‹_›`. -/

private theorem hexChain2 {s1 s2 : Sigma String.Pos} {u1 u2 : UInt16} {a b : Char}
    {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y) :
    rest s2 = l ∧ u1.toNat = hexVal a ∧ u2.toNat = hexVal b := by
  obtain ⟨h1, v1⟩ := hexFirst e1
  obtain ⟨h2, v2⟩ := hexOne e2 h1
  exact ⟨h2, v1, v2⟩

private theorem hexChain3 {s1 s2 s3 : Sigma String.Pos} {u1 u2 u3 : UInt16} {a b c : Char}
    {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: c :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y)
    (e3 : ∃ y, rest s2 = y :: rest s3 ∧ IsHexDig y ∧ u3.toNat = hexVal y) :
    rest s3 = l ∧ u1.toNat = hexVal a ∧ u2.toNat = hexVal b ∧ u3.toNat = hexVal c := by
  obtain ⟨h2, v1, v2⟩ := hexChain2 e1 e2
  obtain ⟨h3, v3⟩ := hexOne e3 h2
  exact ⟨h3, v1, v2, v3⟩

private theorem hexChain4 {s1 s2 s3 s4 : Sigma String.Pos} {u1 u2 u3 u4 : UInt16}
    {a b c d : Char} {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: c :: d :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y)
    (e3 : ∃ y, rest s2 = y :: rest s3 ∧ IsHexDig y ∧ u3.toNat = hexVal y)
    (e4 : ∃ y, rest s3 = y :: rest s4 ∧ IsHexDig y ∧ u4.toNat = hexVal y) :
    rest s4 = l ∧ u1.toNat = hexVal a ∧ u2.toNat = hexVal b ∧ u3.toNat = hexVal c ∧
      u4.toNat = hexVal d := by
  obtain ⟨h3, v1, v2, v3⟩ := hexChain3 e1 e2 e3
  obtain ⟨h4, v4⟩ := hexOne e4 h3
  exact ⟨h4, v1, v2, v3, v4⟩

/-! A call to `hexChar` on a known hexadecimal digit does not fail. -/

private theorem hexFail1 {s1 : Sigma String.Pos} {u1 : UInt16} {a b : Char} {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (hf : ∀ c cs', rest s1 = c :: cs' → ¬ IsHexDig c) (hb : IsHexDig b) : False :=
  hf b l (hexFirst e1).1 hb

private theorem hexFail2 {s1 s2 : Sigma String.Pos} {u1 u2 : UInt16} {a b c : Char}
    {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: c :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y)
    (hf : ∀ c cs', rest s2 = c :: cs' → ¬ IsHexDig c) (hc : IsHexDig c) : False :=
  hf c l (hexChain2 e1 e2).1 hc

private theorem hexFail3 {s1 s2 s3 : Sigma String.Pos} {u1 u2 u3 : UInt16} {a b c d : Char}
    {l : List Char}
    (e1 : ∃ y, (a = y ∧ b :: c :: d :: l = rest s1) ∧ IsHexDig y ∧ u1.toNat = hexVal y)
    (e2 : ∃ y, rest s1 = y :: rest s2 ∧ IsHexDig y ∧ u2.toNat = hexVal y)
    (e3 : ∃ y, rest s2 = y :: rest s3 ∧ IsHexDig y ∧ u3.toNat = hexVal y)
    (hf : ∀ c cs', rest s3 = c :: cs' → ¬ IsHexDig c) (hd : IsHexDig d) : False :=
  hf d l (hexChain3 e1 e2 e3).1 hd

/-- The scalar value of a surrogate pair is a valid one outside the Basic Multilingual Plane. -/
private theorem surrogateVal_bounds {hi lo : Nat} (hhi : IsHighSurrogate hi)
    (hlo : IsLowSurrogate lo) : 65536 ≤ surrogateVal hi lo ∧ surrogateVal hi lo ≤ 1114111 := by
  obtain ⟨h1, h2⟩ := hhi
  obtain ⟨h3, h4⟩ := hlo
  unfold surrogateVal
  omega

/-- The scalar value that `finishSurrogatePair` computes is `JsonSpec.surrogateVal`. -/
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

/-- On a low surrogate escape, `finishSurrogatePair hi` succeeds, consumes the six characters of
the escape and returns the scalar value of the pair. -/
theorem Spec.finishSurrogatePair_escape (hi : UInt16) (hhi : IsHighSurrogate hi.toNat)
    {u : List Char} {lo : Nat} (hu : UEscape u lo) (hlo : IsLowSurrogate lo) (tl : List Char) :
    ⦃fun it => rest it = u ++ tl⦄ (JsonLib.Json.Parser.finishSurrogatePair hi)
      ⦃fun c it' => rest it' = tl ∧ c = Char.ofNat (surrogateVal hi.toNat lo)⦄ := by
  obtain ⟨a, b, x, d, rfl, ha, hb, hx, hd, rfl⟩ := hu
  obtain ⟨had, hge⟩ := (isLowSurrogate_hex4_iff ha hb hx hd).1 hlo
  have hva : hexVal a = 13 := by
    rcases had with rfl | rfl
    · exact hexVal_d
    · exact hexVal_D
  rw [JsonLib.Json.Parser.finishSurrogatePair.eq_1]
  vcgen
  all_goals (simp_all)
  -- the remaining digits are hexadecimal, so `hexChar` cannot fail
  · exact hexFail1 ‹_› ‹_› hx
  · exact hexFail2 ‹_› ‹_› ‹_› hd
  -- the last three digits are at least `0xC00`, so the test `val < 3072` fails
  · obtain ⟨-, hv1, hv2, hv3⟩ := hexChain3 ‹_› ‹_› ‹_›
    have hor := toNat_or3 _ _ _ (by rw [hv1]; exact hexVal_lt hb) (by rw [hv2]; exact hexVal_lt hx)
      (by rw [hv3]; exact hexVal_lt hd)
    have key : (hexVal b * 16 + hexVal x) * 16 + hexVal d < 3072 := by
      rw [← hv1, ← hv2, ← hv3, ← hor]
      exact ‹(_ : Nat) < 3072›
    omega
  -- the pair is read, the input that remains is `tl` …
  · exact (hexChain3 ‹_› ‹_› ‹_›).1
  -- … and its scalar value is `surrogateVal`
  · obtain ⟨-, hv1, hv2, hv3⟩ := hexChain3 ‹_› ‹_› ‹_›
    exact char_eq_ofNat (charVal_eq hi hhi hva hb hx hd hv1 hv2 hv3 hge)
  -- the scalar value of a pair is always a valid one
  · obtain ⟨-, hv1, hv2, hv3⟩ := hexChain3 ‹_› ‹_› ‹_›
    have hcv := charVal_eq hi hhi hva hb hx hd hv1 hv2 hv3 hge
    obtain ⟨hlow, hhigh⟩ := surrogateVal_bounds hhi hlo
    simp_all +zetaDelta
    omega
/-- The alternation of the `\uXXXX` branch of `escapedChar` for a high surrogate: either the
low surrogate escape of a pair follows and is consumed, or nothing is consumed and U+FFFD is
returned, and then no low surrogate escape follows. -/
theorem Spec.attempt_finishSurrogatePair (v : UInt16) (hv : IsHighSurrogate v.toNat)
    (cs : List Char) :
    ⦃fun it => rest it = cs⦄
      (Std.Internal.Parsec.attempt (JsonLib.Json.Parser.finishSurrogatePair v) <|>
        pure '\uFFFD')
      ⦃fun c it' => (∃ u₂ lo, cs = u₂ ++ rest it' ∧ UEscape u₂ lo ∧ IsLowSurrogate lo ∧
          c = Char.ofNat (surrogateVal v.toNat lo)) ∨
          (rest it' = cs ∧ ¬ StartsWithLowSurrogateEscape cs)⦄ := by
  by_cases hs : StartsWithLowSurrogateEscape cs
  · obtain ⟨a, b, c, d, tl, heq, ha, hb, hc, hd, hlo⟩ := startsWithLowSurrogateEscape_iff.1 hs
    have hu : UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) := ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
    have hsp := Spec.finishSurrogatePair_escape v hv hu hlo tl
    vcgen [hsp]
    all_goals (simp_all)
    exact ⟨['\\', 'u', a, b, c, d], rfl, hex4 a b c d, hu, hlo, rfl⟩
  · have hsp := Spec.finishSurrogatePair_not v cs hs
    vcgen [hsp]
    all_goals (simp_all)

/-- The two-sided specification of `finishSurrogatePair`, obtained from
`Spec.finishSurrogatePair_escape` and `Spec.finishSurrogatePair_not` by classical case analysis on
whether a low surrogate escape follows. -/
theorem Spec.finishSurrogatePair_strong (v : UInt16) (hv : IsHighSurrogate v.toNat)
    (cs : List Char) :
    ⦃fun it => rest it = cs⦄ (JsonLib.Json.Parser.finishSurrogatePair v)
      ⦃fun c it' => ∃ u₂ lo, cs = u₂ ++ rest it' ∧ UEscape u₂ lo ∧ IsLowSurrogate lo ∧
            c = Char.ofNat (surrogateVal v.toNat lo);
              fun _ _ => ¬ StartsWithLowSurrogateEscape cs⦄ := by
  refine triple_iff.2 fun it hit => ?_
  by_cases hs : StartsWithLowSurrogateEscape cs
  · obtain ⟨a, b, c, d, tl, heq, ha, hb, hc, hd, hlo⟩ := startsWithLowSurrogateEscape_iff.1 hs
    have hu : UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) :=
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
    have hpre : rest it = ['\\', 'u', a, b, c, d] ++ tl := by
      show rest it = '\\' :: 'u' :: a :: b :: c :: d :: tl
      rw [show rest it = cs from hit, heq]
    have hsp := triple_iff.1 (Spec.finishSurrogatePair_escape v hv hu hlo tl) it hpre
    rw [wp_apply] at hsp ⊢
    revert hsp
    cases JsonLib.Json.Parser.finishSurrogatePair v it with
    | success it' c' =>
      intro h
      exact ⟨['\\', 'u', a, b, c, d], hex4 a b c d, by rw [heq, h.1]; simp, hu, hlo, h.2⟩
    | error it' e => intro h; simp at h
  · have hsp := triple_iff.1 (Spec.finishSurrogatePair_not v cs hs) it hit
    rw [wp_apply] at hsp ⊢
    revert hsp
    cases JsonLib.Json.Parser.finishSurrogatePair v it with
    | success it' c' => intro h; exact h.elim
    | error it' e => intro _; exact hs


/-! ## What the parser returns for the inside of a string -/

/-- `CharsRead cs t`: the parser reads the inside `cs` of a string as the characters `t`. The rules are
those of `JsonSpec.CharText`, except that a surrogate pair is read at once, and that a surrogate escape
which is not part of a pair gives U+FFFD. -/
inductive CharsRead : List Char → List Char → Prop
  | nil : CharsRead [] []
  | unescaped {c : Char} {cs t : List Char} (h : IsUnescaped c) (ih : CharsRead cs t) :
      CharsRead (c :: cs) (c :: t)
  | escape {e c : Char} {cs t : List Char} (h : SimpleEscape e c) (ih : CharsRead cs t) :
      CharsRead ('\\' :: e :: cs) (c :: t)
  | unicode {u cs t : List Char} {n : Nat} (h : UEscape u n) (hn : ¬ IsSurrogate n)
      (ih : CharsRead cs t) : CharsRead (u ++ cs) (Char.ofNat n :: t)
  | pair {u₁ u₂ cs t : List Char} {hi lo : Nat} (h₁ : UEscape u₁ hi) (h₂ : UEscape u₂ lo)
      (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo) (ih : CharsRead cs t) :
      CharsRead (u₁ ++ u₂ ++ cs) (Char.ofNat (surrogateVal hi lo) :: t)
  | loneHigh {u cs t : List Char} {hi : Nat} (h : UEscape u hi) (hhi : IsHighSurrogate hi)
      (hnot : ¬ StartsWithLowSurrogateEscape cs) (ih : CharsRead cs t) :
      CharsRead (u ++ cs) ('\uFFFD' :: t)
  | loneLow {u cs t : List Char} {lo : Nat} (h : UEscape u lo) (hlo : IsLowSurrogate lo)
      (ih : CharsRead cs t) : CharsRead (u ++ cs) ('\uFFFD' :: t)

/-- If the first code unit of the inside of a string is a low surrogate, then the text begins with its
escape: the encoding of a character does not begin with a low surrogate. -/
theorem head_not_low {cs : List Char} {us : List UInt16} (h : CharsText cs us)
    (hnot : ¬ StartsWithLowSurrogateEscape cs) :
    ∀ v, us.head? = some v → ¬ IsLowSurrogate v.toNat := by
  have enc (c : Char) (us : List UInt16) :
      ∀ v, (utf16 c ++ us).head? = some v → ¬ IsLowSurrogate v.toNat := by
    intro v hv
    rcases utf16_cases c with ⟨u, hu, -, e⟩ | ⟨u, w, hu, -, -, e⟩ <;> rw [e] at hv <;> cases hv
    · exact (not_high_of_not_isSurrogate hu).2
    · exact hu.not_low
  cases h with
  | nil => exact fun _ hv => nomatch hv
  | cons h _ =>
    cases h with
    | unescaped _ => exact enc _ _
    | escape _ => exact enc _ _
    | unicode h =>
      intro v hv hlo
      cases hv
      rw [h.toNat_ofNat] at hlo
      refine hnot ⟨_, hlo, ?_⟩
      rwa [← h.length_eq, List.take_left]

/-- What the parser returns is what the policy `replace` makes of the code units that the grammar
assigns. -/
theorem CharsRead.charsText {cs t : List Char} (h : CharsRead cs t) :
    ∃ us, CharsText cs us ∧ LoneSurrogates.replace.apply us = some t := by
  have step {us us' : List UInt16} {c : Char} {t : List Char}
      (h : LoneSurrogates.replace.apply us = some t) (e : characters us' = some c :: characters us) :
      LoneSurrogates.replace.apply us' = some (c :: t) := by
    simp only [LoneSurrogates.apply, Option.some.injEq] at h ⊢
    rw [e, List.map_cons, h, Option.getD_some]
  have lone {us us' : List UInt16} {t : List Char}
      (h : LoneSurrogates.replace.apply us = some t) (e : characters us' = none :: characters us) :
      LoneSurrogates.replace.apply us' = some ('\uFFFD' :: t) := by
    simp only [LoneSurrogates.apply, Option.some.injEq] at h ⊢
    rw [e, List.map_cons, h, Option.getD_none]
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | unescaped h _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    exact ⟨_, .unescaped h hus, step ht (characters_utf16_append _ us)⟩
  | escape h _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    exact ⟨_, .escape h hus, step ht (characters_utf16_append _ us)⟩
  | unicode h hn _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    have e := h.toNat_ofNat
    have := step ht (characters_scalar (e.symm ▸ hn) us)
    rw [e] at this
    exact ⟨_, .unicode h hus, this⟩
  | @pair _ _ _ _ hi lo h₁ h₂ hhi hlo _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    have e₁ := h₁.toNat_ofNat
    have e₂ := h₂.toNat_ofNat
    have hp := characters_pair (u := .ofNat hi) (v := .ofNat lo) (by rwa [e₁]) (by rwa [e₂]) us
    rw [e₁, e₂] at hp
    have := step ht hp
    refine ⟨_, ?_, this⟩
    rw [List.append_assoc]
    exact .unicode h₁ (.unicode h₂ hus)
  | loneHigh h hhi hnot _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    exact ⟨_, .unicode h hus,
      lone ht (characters_loneHigh (h.toNat_ofNat.symm ▸ hhi) (head_not_low hus hnot))⟩
  | loneLow h hlo _ ih =>
    obtain ⟨us, hus, ht⟩ := ih
    exact ⟨_, .unicode h hus, lone ht (characters_loneLow (h.toNat_ofNat.symm ▸ hlo) us)⟩

/-- Every sequence of `char` productions is read by the rules of `CharsRead`. The induction is on the
length, since a pair is read at once. -/
theorem exists_charsRead {cs : List Char} {us : List UInt16} (h : CharsText cs us) :
    ∃ t, CharsRead cs t := by
  suffices H : ∀ n cs us, cs.length ≤ n → CharsText cs us → ∃ t, CharsRead cs t from
    H _ _ _ (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro cs us hn _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    exact ⟨[], .nil⟩
  | succ n ih =>
    intro cs us hn h
    cases h with
    | nil => exact ⟨[], .nil⟩
    | @cons x y _ _ hx hy =>
      rw [List.length_append] at hn
      cases hx with
      | unescaped hc =>
        obtain ⟨t, ht⟩ := ih y _ (by simp only [List.length_singleton] at hn; omega) hy
        exact ⟨_, .unescaped hc ht⟩
      | escape he =>
        obtain ⟨t, ht⟩ := ih y _ (by simp only [List.length_cons] at hn; omega) hy
        exact ⟨_, .escape he ht⟩
      | @unicode _ m hu =>
        have hx6 := hu.length_eq
        obtain ⟨t, ht⟩ := ih y _ (by omega) hy
        by_cases hhi : IsHighSurrogate m
        · by_cases hlow : StartsWithLowSurrogateEscape y
          · obtain ⟨lo, hlo, hu'⟩ := hlow
            rw [← List.take_append_drop 6 y] at hy
            obtain ⟨_, -, hy'⟩ := (charsText_unicode_iff hu').mp hy
            obtain ⟨t', ht'⟩ := ih (y.drop 6) _ (by rw [List.length_drop]; omega) hy'
            have := CharsRead.pair hu hu' hhi hlo ht'
            rw [List.append_assoc, List.take_append_drop] at this
            exact ⟨_, this⟩
          · exact ⟨_, .loneHigh hu hhi hlow ht⟩
        · by_cases hlo : IsLowSurrogate m
          · exact ⟨_, .loneLow hu hlo ht⟩
          · exact ⟨_, .unicode hu (not_isSurrogate hhi hlo) ht⟩

/-! ## One escape

`escapedChar` reads the text of one `char` production, or of the two of a surrogate pair, after the
reverse solidus that `strCore` has already consumed. Its soundness is stated through `EscapeDenotes`,
which packages the extension of a derivation by one character: the awkward part is the rule
`CharsRead.loneHigh`, whose side condition `¬ StartsWithLowSurrogateEscape` mentions the text that
*follows* the escape, and which therefore cannot be expressed by looking at the consumed text alone. -/

/-- `EscapeDenotes u c follow` states that the text `'\\' :: u`, in a context where `follow` comes
after it, is read as the character `c`: it extends every derivation of a prefix of `follow` by
`c`. -/
def EscapeDenotes (u : List Char) (c : Char) (follow : List Char) : Prop :=
  ∀ tl t, tl <+: follow → CharsRead tl t → CharsRead ('\\' :: (u ++ tl)) (c :: t)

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
    EscapeDenotes [e] c follow := fun _ _ _ ht => CharsRead.escape h ht

private theorem escapeDenotes_unicode {a b c d : Char} {n : Nat} {ch : Char}
    (hu : UEscape ['\\', 'u', a, b, c, d] n) (hns : ¬ IsSurrogate n)
    (hch : ch = Char.ofNat n) (follow : List Char) :
    EscapeDenotes ['u', a, b, c, d] ch follow := by
  intro tl t _ ht
  rw [hch]
  exact CharsRead.unicode hu hns ht

private theorem escapeDenotes_pair {a b c d : Char} {u₂ : List Char} {hi lo : Nat} {ch : Char}
    (h₁ : UEscape ['\\', 'u', a, b, c, d] hi) (h₂ : UEscape u₂ lo)
    (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo)
    (hch : ch = Char.ofNat (surrogateVal hi lo)) (follow : List Char) :
    EscapeDenotes (['u', a, b, c, d] ++ u₂) ch follow := by
  intro tl t _ ht
  rw [hch]
  have h := CharsRead.pair h₁ h₂ hhi hlo ht
  simpa using h

private theorem escapeDenotes_loneHigh {a b c d : Char} {hi : Nat}
    (h : UEscape ['\\', 'u', a, b, c, d] hi) (hhi : IsHighSurrogate hi)
    {follow : List Char} (hnot : ¬ StartsWithLowSurrogateEscape follow) :
    EscapeDenotes ['u', a, b, c, d] '\uFFFD' follow := fun _ _ hpre ht =>
  CharsRead.loneHigh h hhi (fun hs => hnot (startsWithLowSurrogateEscape_mono hpre hs)) ht

private theorem escapeDenotes_loneLow {a b c d : Char} {lo : Nat}
    (h : UEscape ['\\', 'u', a, b, c, d] lo) (hlo : IsLowSurrogate lo) (follow : List Char) :
    EscapeDenotes ['u', a, b, c, d] '\uFFFD' follow := fun _ _ _ ht => CharsRead.loneLow h hlo ht

/-- `escapedChar` consumes the text of one escape, or of the two of a surrogate pair (after the first
reverse solidus), and returns the character as which it is read. -/
theorem escapedChar_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun c it' => ∃ u, cs = u ++ rest it' ∧ EscapeDenotes u c (rest it'); fun _ _ => True⦄ := by
  have hstrong := @Spec.finishSurrogatePair_strong
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  vcgen [hstrong]
  all_goals (simp_all)
  -- the eight two-character escapes
  · exact ⟨['\\'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['"'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['/'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['b'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['f'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['n'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['r'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  · exact ⟨['t'], ‹_ :: rest _ = cs›.symm, escapeDenotes_simple (by decide) _⟩
  -- `\uXXXX` below `0xD800`
  · have hcs := ‹_ :: rest _ = cs›
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ :=
      hexFour (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) ‹_› ‹_› ‹_› ‹_›
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_unicode hu
      (not_isSurrogate_of_lt hval ‹val < 55296›) (char_val_eq_ofNat hval _) _⟩
    simp [← hcs, hchain]
  -- a high surrogate not followed by a low one
  · have hcs := ‹_ :: rest _ = cs›
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ :=
      hexFour (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) ‹_› ‹_› ‹_› ‹_›
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_loneHigh hu
      (isHighSurrogate_of_bounds hval ‹55296 ≤ val› ‹val < 56320›)
      ‹¬StartsWithLowSurrogateEscape _›⟩
    simp [← hcs, hchain]
  -- a surrogate pair
  · have hcs := ‹_ :: rest _ = cs›
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ :=
      hexFour (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) ‹_› ‹_› ‹_› ‹_›
    obtain ⟨u₂, hu₂, lo, h2, hlo, hch⟩ := ‹∃ u₂, _ = u₂ ++ _ ∧ _›
    refine ⟨['u', a, b, c, d] ++ u₂, ?_, ?_⟩
    · simp [← hcs, hchain, hu₂]
    · exact escapeDenotes_pair hu h2
        (isHighSurrogate_of_bounds hval ‹55296 ≤ val› ‹val < 56320›) hlo
        (hch.trans (congrArg (fun n => Char.ofNat (surrogateVal n lo)) hval)) _
  -- the side condition of `Spec.finishSurrogatePair_strong`
  · exact isHighSurrogate_of_bounds rfl ‹55296 ≤ val› ‹val < 56320›
  -- a low surrogate
  · have hcs := ‹_ :: rest _ = cs›
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ :=
      hexFour (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) ‹_› ‹_› ‹_› ‹_›
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_loneLow hu
      (isLowSurrogate_of_bounds hval ‹56320 ≤ val› ‹val < 57344›) _⟩
    simp [← hcs, hchain]
  -- `\uXXXX` at least `0xE000`
  · have hcs := ‹_ :: rest _ = cs›
    obtain ⟨a, b, c, d, hchain, hu, hval⟩ :=
      hexFour (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) ‹_› ‹_› ‹_› ‹_›
    refine ⟨['u', a, b, c, d], ?_, escapeDenotes_unicode hu
      (not_isSurrogate_of_not_lt hval ‹¬val < 57344›) (char_val_eq_ofNat hval _) _⟩
    simp [← hcs, hchain]


/-- Completeness of `escapedChar` on a two-character escape. -/
theorem escapedChar_complete_simple {e c : Char} (h : SimpleEscape e c) (tl : List Char) :
    ⦃fun it => rest it = e :: tl⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun r it' => rest it' = tl ∧ r = c⦄ := by
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (vcgen (errorOnMissingSpec := false); all_goals (simp_all))

/-- Completeness of `escapedChar` on a `\uXXXX` escape that is not a surrogate. -/
theorem escapedChar_complete_unicode {u : List Char} {n : Nat} (h : UEscape ('\\' :: u) n)
    (hn : ¬ IsSurrogate n) (tl : List Char) :
    ⦃fun it => rest it = u ++ tl⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun r it' => rest it' = tl ∧ r = Char.ofNat n⦄ := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  vcgen (errorOnMissingSpec := false)
  all_goals (simp_all)
  all_goals first
    -- the second, third and fourth digits are hexadecimal, so `hexChar` cannot fail
    | exact hexFail1 ‹_› ‹_› hb
    | exact hexFail2 ‹_› ‹_› ‹_› hc
    | exact hexFail3 ‹_› ‹_› ‹_› ‹_› hd
    | obtain ⟨hs4, hv1, hv2, hv3, hv4⟩ := hexChain4 ‹_› ‹_› ‹_› ‹_›
      have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
      first
        -- the escape is consumed and its value returned
        | exact hs4
        | exact char_val_eq_ofNat hval _
        -- a high or a low surrogate: excluded by hypothesis
        | exfalso
          refine hn ?_
          simp_all +zetaDelta [IsSurrogate, UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le]
          omega

/-- Completeness of `escapedChar` on a surrogate pair. -/
theorem escapedChar_complete_pair {u₁ u₂ : List Char} {hi lo : Nat}
    (h₁ : UEscape ('\\' :: u₁) hi) (h₂ : UEscape u₂ lo)
    (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo) (tl : List Char) :
    ⦃fun it => rest it = u₁ ++ u₂ ++ tl⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun r it' => rest it' = tl ∧ r = Char.ofNat (surrogateVal hi lo)⦄ := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h₁
  have hu : u₁ = ['u', a, b, c, d] := by simpa using heq
  subst hu
  have hfsp : ∀ v : UInt16, v.toNat = hex4 a b c d →
      ⦃fun it => rest it = u₂ ++ tl⦄ (JsonLib.Json.Parser.finishSurrogatePair v)
      ⦃fun r it' => rest it' = tl ∧ r = Char.ofNat (surrogateVal (hex4 a b c d) lo)⦄ := by
    intro v hv
    have hhv : IsHighSurrogate v.toNat := by rw [hv]; exact hhi
    have hsp := Spec.finishSurrogatePair_escape v hhv h₂ hlo tl
    rw [hv] at hsp
    exact hsp
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  vcgen [hfsp]
  all_goals (simp_all)
  all_goals first
    -- the second, third and fourth digits are hexadecimal, so `hexChar` cannot fail
    | exact hexFail1 ‹_› ‹_› hb
    | exact hexFail2 ‹_› ‹_› ‹_› hc
    | exact hexFail3 ‹_› ‹_› ‹_› ‹_› hd
    | obtain ⟨hs4, hv1, hv2, hv3, hv4⟩ := hexChain4 ‹_› ‹_› ‹_› ‹_›
      have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
      first
        -- the precondition and the side condition of `hfsp`: the low surrogate escape follows,
        -- and the value read is the high surrogate of the derivation
        | exact hs4
        | exact hval
        -- every other branch is excluded: the value is a high surrogate
        | obtain ⟨hh1, hh2⟩ := hhi
          exfalso
          simp_all +zetaDelta [UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le]
          omega

/-- Completeness of `escapedChar` on a high surrogate escape that is not followed by a low
surrogate escape: the parser succeeds and consumes only the escape. -/
theorem escapedChar_complete_loneHigh {u : List Char} {hi : Nat} (h : UEscape ('\\' :: u) hi)
    (hhi : IsHighSurrogate hi) {tl : List Char} (hnot : ¬ StartsWithLowSurrogateEscape tl) :
    ⦃fun it => rest it = u ++ tl⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun _ it' => rest it' = tl⦄ := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  have hfsp : ∀ v : UInt16, ⦃fun it => rest it = tl⦄ (JsonLib.Json.Parser.finishSurrogatePair v)
      ⦃fun _ _ => False; fun _ _ => True⦄ :=
    fun v => Spec.finishSurrogatePair_not v tl hnot
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  vcgen [hfsp]
  all_goals (simp_all)
  -- whatever the value, the escape is consumed, and `finishSurrogatePair` consumes nothing
  all_goals first
    -- the second, third and fourth digits are hexadecimal, so `hexChar` cannot fail
    | exact hexFail1 ‹_› ‹_› hb
    | exact hexFail2 ‹_› ‹_› ‹_› hc
    | exact hexFail3 ‹_› ‹_› ‹_› ‹_› hd
    | exact (hexChain4 ‹_› ‹_› ‹_› ‹_›).1

/-- Completeness of `escapedChar` on a low surrogate escape: the parser succeeds and consumes
only the escape. -/
theorem escapedChar_complete_loneLow {u : List Char} {lo : Nat} (h : UEscape ('\\' :: u) lo)
    (hlo : IsLowSurrogate lo) (tl : List Char) :
    ⦃fun it => rest it = u ++ tl⦄ JsonLib.Json.Parser.escapedChar
      ⦃fun _ it' => rest it' = tl⦄ := by
  obtain ⟨a, b, c, d, heq, ha, hb, hc, hd, rfl⟩ := h
  have hu : u = ['u', a, b, c, d] := by simpa using heq
  subst hu
  rw [JsonLib.Json.Parser.escapedChar.eq_1]
  vcgen (errorOnMissingSpec := false)
  all_goals (simp_all)
  all_goals first
    -- the second, third and fourth digits are hexadecimal, so `hexChar` cannot fail
    | exact hexFail1 ‹_› ‹_› hb
    | exact hexFail2 ‹_› ‹_› ‹_› hc
    | exact hexFail3 ‹_› ‹_› ‹_› ‹_› hd
    | obtain ⟨hs4, hv1, hv2, hv3, hv4⟩ := hexChain4 ‹_› ‹_› ‹_› ‹_›
      first
        -- the escape is consumed
        | exact hs4
        -- every branch but the one of a low surrogate is excluded
        | have hval := uEscape_val ha hb hc hd hv1 hv2 hv3 hv4
          exfalso
          simp_all +zetaDelta [IsLowSurrogate, UInt16.lt_iff_toNat_lt]
          omega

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

/-- The inductive step of `strCore_sound`: `strCore` is unfolded once per character, inside a
strong induction on the length of the remaining input. -/
private theorem strCore_sound_aux : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    ∀ acc : String, ⦃fun it => rest it = cs⦄ (strCore acc)
      ⦃fun r it' => ∃ body t, cs = body ++ '"' :: rest it' ∧ CharsRead body t ∧
        r = acc ++ String.ofList t; fun _ _ => True⦄ := by
  intro n
  induction n with
  | zero =>
    intro cs hcs acc
    have hnil : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hcs)
    subst hnil
    rw [strCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    all_goals (simp_all)
  | succ n ih =>
    intro cs hcs acc
    rw [strCore.eq_1]
    vcgen [escapedChar_sound, ih]
    all_goals (simp_all)
    -- the closing quotation mark: the empty sequence of `char` productions
    · refine ⟨[], ?_, [], CharsRead.nil, by simp⟩
      have hh := ‹_ ∧ cs.head? = some '"'›.2
      cases cs <;> simp_all
    -- an escape: the derivation of the remainder is extended by `EscapeDenotes`
    · have hcs2 := ‹'\\' :: rest _ = cs ∧ _›
      obtain ⟨u, hu1, hu2⟩ := ‹∃ u, _ = u ++ _ ∧ EscapeDenotes u _ _›
      obtain ⟨body, hb1, t, hb2, hb3⟩ := ‹∃ body, _ = body ++ '"' :: _ ∧ _›
      refine ⟨'\\' :: (u ++ body), ?_, _ :: t, hu2 body t ⟨_, hb1.symm⟩ hb2, ?_⟩
      · rw [← hcs2.1, hu1, hb1]
        simp
      · rw [hb3, ← String.toList_inj]
        simp
    -- the measure decreases across the escape
    · have hcs2 := ‹'\\' :: rest _ = cs ∧ _›
      obtain ⟨u, hu1, -⟩ := ‹∃ u, _ = u ++ _ ∧ EscapeDenotes u _ _›
      have l1 := congrArg List.length hcs2.1
      have l2 := congrArg List.length hu1
      simp only [List.length_cons, List.length_append] at l1 l2
      omega
    -- an `unescaped` character
    · have hcs2 := ‹c :: rest _ = cs ∧ _›
      have hq := ‹¬_ = '"'›
      have hrange := ‹32 ≤ c.val ∧ _›
      obtain ⟨body, hb1, t, hb2, hb3⟩ := ‹∃ body, _ = body ++ '"' :: _ ∧ _›
      have hhead := hcs2.2
      rw [← hcs2.1] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hun : IsUnescaped c :=
        ⟨by simpa using UInt32.le_iff_toNat_le.1 hrange.1, fun h => hq (by rw [← hhead]; exact h),
          ‹¬c = '\\'›⟩
      refine ⟨c :: body, ?_, c :: t, CharsRead.unescaped hun hb2, ?_⟩
      · rw [← hcs2.1, hb1]
        simp
      · rw [hb3, ← String.toList_inj]
        simp
    -- the measure decreases across an `unescaped` character
    · have l1 := congrArg List.length ‹c :: rest _ = cs ∧ _›.1
      simp only [List.length_cons] at l1
      omega

/-- Soundness of `strCore`: whatever it accepts is a sequence of `char` productions followed by the
closing quotation mark, and the text it appends to the accumulator is the one as which it is
read. -/
theorem strCore_sound (cs : List Char) (acc : String) :
    ⦃fun it => rest it = cs⦄ (strCore acc)
      ⦃fun r it' => ∃ body t, cs = body ++ '"' :: rest it' ∧ CharsRead body t ∧
        r = acc ++ String.ofList t; fun _ _ => True⦄ :=
  strCore_sound_aux cs.length cs (Nat.le_refl _) acc

/-- Completeness of `strCore`: every sequence of `char` productions followed by a quotation mark
is accepted. -/
theorem strCore_complete {body t : List Char} (h : CharsRead body t)
    (rest₀ : List Char) (acc : String) :
    ⦃fun it => rest it = body ++ '"' :: rest₀⦄ (strCore acc)
      ⦃fun _ it' => rest it' = rest₀⦄ := by
  induction h generalizing acc with
  | nil =>
    rw [strCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    all_goals (simp_all)
    -- the quotation mark is read, so the branch of another character is impossible
    all_goals exact absurd ‹_ ∧ '"' = _›.2.symm ‹¬_ = '"'›
  | @unescaped c cs t hc _ ih =>
    rw [strCore.eq_1]
    vcgen (errorOnMissingSpec := false) [ih]
    all_goals (simp_all [IsUnescaped, UInt32.le_iff_toNat_le, char_toNat_le])
    -- the character read is the `unescaped` one: the branch of the reverse solidus and the
    -- branch of a control character are impossible
    all_goals
      first
        | omega
        | obtain ⟨⟨h1, -⟩, h2⟩ := ‹((_ : Char) = _ ∧ _) ∧ (_ : Char) = _›
          exact absurd (h1.trans h2).symm ‹_ ∧ ¬_ = '\\'›.2
  | @escape e c cs t he _ ih =>
    have hesc := escapedChar_complete_simple he (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    vcgen [hesc, ih]
    all_goals (simp_all)
  | @unicode u cs t n hu hn _ ih =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_unicode (u := ['u', a, b, c, d])
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ hn (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    vcgen [hesc, ih]
    all_goals (simp_all)
  | @pair u₁ u₂ cs t hi lo h₁ h₂ hhi hlo _ ih =>
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := h₁
    have hesc := escapedChar_complete_pair (u₁ := ['u', a, b, c, d])
      ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ h₂ hhi hlo (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    vcgen [hesc, ih]
    all_goals (simp_all)
  | @loneHigh u cs t hi hu hhi hnot _ ih =>
    obtain ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_loneHigh (u := ['u', a, b, c', d])
      ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ hhi
      (not_startsWithLowSurrogateEscape_append rest₀ hnot)
    rw [strCore.eq_1]
    vcgen [hesc, ih]
    all_goals (simp_all)
  | @loneLow u cs t lo hu hlo _ ih =>
    obtain ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ := hu
    have hesc := escapedChar_complete_loneLow (u := ['u', a, b, c', d])
      ⟨a, b, c', d, rfl, ha, hb, hc, hd, rfl⟩ hlo (cs ++ '"' :: rest₀)
    rw [strCore.eq_1]
    vcgen [hesc, ih]
    all_goals (simp_all)

/-- Weakening of the success part of a partial-correctness triple. -/
private theorem triple_mono' {α : Type} {p : Parser α} {P : Sigma String.Pos → Prop}
    {Q Q' : α → Sigma String.Pos → Prop}
    (h : ⦃fun it => P it⦄ p
      ⦃fun a it' => Q a it'; fun _ _ => True⦄)
    (hQ : ∀ a it', Q a it' → Q' a it') :
    ⦃fun it => P it⦄ p
      ⦃fun a it' => Q' a it'; fun _ _ => True⦄ := by
  refine triple_iff.2 fun it hit => ?_
  have h2 := triple_iff.1 h it hit
  rw [wp_apply] at h2 ⊢
  revert h2
  cases p it with
  | success it' a => exact fun h2 => hQ a it' h2
  | error it' e => exact fun _ => trivial

/-- Soundness of `str` (`strCore ""`), the parser of a string body: the characters returned are those
that the policy `replace` gives to the code units of the string. -/
theorem str_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ str
      ⦃fun r it' => ∃ body us, cs = body ++ '"' :: rest it' ∧ CharsText body us ∧
        LoneSurrogates.replace.apply us = some r.toList; fun _ _ => True⦄ := by
  refine triple_mono' (strCore_sound cs "") (fun r it' hr => ?_)
  obtain ⟨body, t, h1, h2, h3⟩ := hr
  obtain ⟨us, hus, ht⟩ := h2.charsText
  exact ⟨body, us, h1, hus, by rw [ht, h3]; simp⟩

/-- Completeness of `str`. -/
theorem str_complete {body : List Char} {us : List UInt16} (h : CharsText body us)
    (rest₀ : List Char) :
    ⦃fun it => rest it = body ++ '"' :: rest₀⦄ str ⦃fun _ it' => rest it' = rest₀⦄ :=
  let ⟨_, ht⟩ := exists_charsRead h
  strCore_complete ht rest₀ ""

end Verif
