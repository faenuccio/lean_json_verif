/-
# Strings: one meaning, escaping, comparison

Proofs about the definitions of `JsonSpec.Relations.Chars` and `JsonSpec.Related.Strings`.

* A text stands for one sequence of code units only (`CharsText.unique`, `StringText.unique`).
* Which characters may be escaped and which must be, in the words of §7 (`charsText_single_iff`,
  `unicodeEscape_exists`, `UnicodeEscape.charsText_iff`).
* The comparison of strings code unit by code unit (§8.3) is equality (`sameUnits_iff`).
-/
module

public import JsonSpec.Checker.Instances
public import JsonSpec.Proofs.Utf16
public import JsonSpec.Related.Strings

@[expose] public section

namespace JsonSpec

/-! ## A text stands for one sequence of code units

The sequence is determined by the text from the left: a character other than the reverse solidus
stands for itself, and the reverse solidus begins one escape. -/

theorem CharsText.unescaped {c : Char} {cs : List Char} {us : List UInt16} (h : IsUnescaped c)
    (ih : CharsText cs us) : CharsText (c :: cs) (utf16 c ++ us) := .cons (.unescaped h) ih

theorem CharsText.escape {e c : Char} {cs : List Char} {us : List UInt16} (h : SimpleEscape e c)
    (ih : CharsText cs us) : CharsText ('\\' :: e :: cs) (utf16 c ++ us) := .cons (.escape h) ih

theorem CharsText.unicode {u cs : List Char} {n : Nat} {us : List UInt16} (h : UEscape u n)
    (ih : CharsText cs us) : CharsText (u ++ cs) (.ofNat n :: us) := .cons (.unicode h) ih

theorem UEscape.length_eq {u : List Char} {n : Nat} (h : UEscape u n) : u.length = 6 := by
  obtain ⟨_, _, _, _, rfl, -⟩ := h
  rfl

theorem hexVal_lt {c : Char} (h : IsHexDig c) : hexVal c < 16 := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsHexDig, IsDigit, le, Char.reduceToNat] at h
  simp only [hexVal, le, Char.reduceToNat]
  split
  · omega
  · split <;> omega

/-- The value of an escape `\uXXXX` is less than 2^16, so that `UInt16.ofNat` in `CharText.unicode`
does not change it (`UEscape.toNat_ofNat`). -/
theorem UEscape.lt {u : List Char} {n : Nat} (h : UEscape u n) : n < 0x10000 := by
  obtain ⟨a, b, c, d, -, ha, hb, hc, hd, rfl⟩ := h
  have := hexVal_lt ha
  have := hexVal_lt hb
  have := hexVal_lt hc
  have := hexVal_lt hd
  unfold hex4
  omega

/-- The code unit of an escape `\uXXXX` is the number that its digits state. -/
theorem UEscape.toNat_ofNat {u : List Char} {n : Nat} (h : UEscape u n) :
    (UInt16.ofNat n).toNat = n := UInt16.toNat_ofNat_of_lt' h.lt

theorem SimpleEscape.ne_u {e c : Char} (h : SimpleEscape e c) : e ≠ 'u' := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ <;> decide

theorem SimpleEscape.unique {e c c' : Char} (h : SimpleEscape e c) (h' : SimpleEscape e c') :
    c = c' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [SimpleEscape, eq_comm] using h'

theorem charsText_nil_iff {us : List UInt16} : CharsText [] us ↔ us = [] := by
  refine ⟨fun h => ?_, fun h => h ▸ .nil⟩
  generalize e : ([] : List Char) = body at h
  cases h with
  | nil => rfl
  | cons h ih =>
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e.symm
    cases h with
    | unicode h => cases h.length_eq

/-- A character other than the reverse solidus, which begins an escape, can stand at the head of
the inside of a string exactly when it is `unescaped`, and it then stands for itself. -/
theorem charsText_cons_iff_isUnescaped {c : Char} (hc : c ≠ '\\') {cs : List Char}
    {us : List UInt16} :
    CharsText (c :: cs) us ↔ IsUnescaped c ∧ ∃ us', us = utf16 c ++ us' ∧ CharsText cs us' := by
  refine ⟨fun h => ?_, fun ⟨h, _, e, ih⟩ => e ▸ .unescaped h ih⟩
  generalize e : c :: cs = body at h
  cases h with
  | nil => cases e
  | cons h ih =>
    cases h with
    | unescaped h => cases e; exact ⟨h, _, rfl, ih⟩
    | escape h => exact absurd (List.cons.inj e).1 hc
    | unicode h =>
      obtain ⟨_, _, _, _, rfl, -⟩ := h
      exact absurd (List.cons.inj e).1 hc

theorem charsText_escape_iff {e : Char} (he : e ≠ 'u') {cs : List Char} {us : List UInt16} :
    CharsText ('\\' :: e :: cs) us ↔
      ∃ c us', SimpleEscape e c ∧ us = utf16 c ++ us' ∧ CharsText cs us' := by
  refine ⟨fun h => ?_, fun ⟨_, _, h, e, ih⟩ => e ▸ .escape h ih⟩
  generalize hb : '\\' :: e :: cs = body at h
  cases h with
  | nil => cases hb
  | cons h ih =>
    cases h with
    | unescaped h => exact absurd (List.cons.inj hb).1.symm h.2.2
    | escape h => cases hb; exact ⟨_, _, h, rfl, ih⟩
    | unicode h =>
      obtain ⟨_, _, _, _, rfl, -⟩ := h
      exact absurd (List.cons.inj (List.cons.inj hb).2).1 he

theorem charsText_unicode_iff {u cs : List Char} {n : Nat} (hu : UEscape u n) {us : List UInt16} :
    CharsText (u ++ cs) us ↔ ∃ us', us = .ofNat n :: us' ∧ CharsText cs us' := by
  refine ⟨fun h => ?_, fun ⟨_, e, ih⟩ => e ▸ .unicode hu ih⟩
  obtain ⟨_, _, _, _, rfl, _, _, _, _, rfl⟩ := hu
  generalize hb : _ ++ cs = body at h
  cases h with
  | nil => cases hb
  | cons h ih =>
    cases h with
    | unescaped h => exact absurd (List.cons.inj hb).1.symm h.2.2
    | escape h => exact absurd (List.cons.inj (List.cons.inj hb).2).1.symm h.ne_u
    | unicode h =>
      obtain ⟨_, _, _, _, rfl, _, _, _, _, rfl⟩ := h
      cases hb
      exact ⟨_, rfl, ih⟩

/-- **The inside of a string stands for one sequence of code units.** -/
theorem CharsText.unique {cs : List Char} {us us' : List UInt16} (h : CharsText cs us)
    (h' : CharsText cs us') : us = us' := by
  induction h generalizing us' with
  | nil => exact (charsText_nil_iff.mp h').symm
  | cons h _ ih =>
    cases h with
    | unescaped h =>
      obtain ⟨-, _, rfl, h''⟩ := (charsText_cons_iff_isUnescaped h.2.2).mp h'
      rw [ih h'']
    | escape h =>
      obtain ⟨_, _, hc, rfl, h''⟩ := (charsText_escape_iff h.ne_u).mp h'
      rw [h.unique hc, ih h'']
    | unicode h =>
      obtain ⟨_, rfl, h''⟩ := (charsText_unicode_iff h).mp h'
      rw [ih h'']
      rfl

/-- **A string text denotes one sequence of code units.** -/
theorem StringText.unique {cs : List Char} {us us' : List UInt16} (h : StringText cs us)
    (h' : StringText cs us') : us = us' := by
  obtain ⟨body, rfl, hb⟩ := h
  obtain ⟨body', e, hb'⟩ := h'
  obtain rfl : body = body' := List.append_cancel_right (List.cons.inj e).2
  exact hb.unique hb'

/-! ## Which characters may, and which must, be escaped (§7)

The two sentences of the RFC, quoted at the head of `JsonSpec.Related.Strings`, are theorems. The first
is `charsText_single_iff`: a character may stand for itself in a string exactly when it is not one of those that
must be escaped (`MustBeEscaped`). The set is the complement of the rule `unescaped` of the grammar, which
is `isUnescaped_iff`. The second is `unicodeEscape_exists` with `UnicodeEscape.charsText_iff`: every
character whatever has an escape by its code (`UnicodeEscape`), and that escape stands for the character and
for nothing else. -/

instance : DecidablePred MustBeEscaped := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The rule `unescaped` of the grammar and the prose of §7 agree: `unescaped` consists of the
characters that need not be escaped. -/
theorem isUnescaped_iff (c : Char) : IsUnescaped c ↔ ¬ MustBeEscaped c := by
  simp only [IsUnescaped, MustBeEscaped, not_or, Nat.not_le]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₃, h₁⟩, fun ⟨h₂, h₃, h₁⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- A character other than the reverse solidus, which begins an escape, can stand at the head of
the inside of a string exactly when it need not be escaped, and it then stands for itself. -/
theorem charsText_cons_iff {c : Char} (hc : c ≠ '\\') {cs : List Char} {us : List UInt16} :
    CharsText (c :: cs) us ↔ ¬ MustBeEscaped c ∧ ∃ us', us = utf16 c ++ us' ∧ CharsText cs us' := by
  rw [← isUnescaped_iff]
  exact charsText_cons_iff_isUnescaped hc

/-- A reverse solidus alone is not the inside of a string. -/
theorem not_charsText_reverseSolidus {us : List UInt16} : ¬ CharsText ['\\'] us := by
  intro h
  generalize e : ['\\'] = body at h
  cases h with
  | nil => cases e
  | cons h ih =>
    cases h with
    | unescaped h => exact absurd (List.cons.inj e).1.symm h.2.2
    | escape h => cases e
    | unicode h => obtain ⟨_, _, _, _, rfl, -⟩ := h; cases e

/-- **Some characters must be escaped.** A single character `c`, written as it is between the
quotation marks, is the inside of a string exactly when it need not be escaped; the string then
consists of `c`. -/
theorem charsText_single_iff (c : Char) (us : List UInt16) :
    CharsText [c] us ↔ ¬ MustBeEscaped c ∧ us = utf16 c := by
  by_cases hc : c = '\\'
  · subst hc
    exact ⟨fun h => absurd h not_charsText_reverseSolidus, fun h => absurd (.inr (.inl rfl)) h.1⟩
  · rw [charsText_cons_iff hc]
    simp only [charsText_nil_iff]
    exact and_congr_right fun _ =>
      ⟨fun ⟨_, e, e'⟩ => by rw [e, e', List.append_nil], fun e => ⟨[], by rw [e, List.append_nil], rfl⟩⟩

/-- A control character occurs nowhere inside a string, not even within an escape. -/
theorem CharsText.not_control {cs : List Char} {us : List UInt16} (h : CharsText cs us) :
    ∀ c ∈ cs, 0x1F < c.toNat := by
  have hex {a : Char} (h : IsHexDig a) : 0x1F < a.toNat := by
    have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
    simp only [IsHexDig, IsDigit, le, Char.reduceToNat] at h
    omega
  induction h with
  | nil => exact fun _ hc => nomatch hc
  | cons h _ ih =>
    refine List.forall_mem_append.mpr ⟨?_, ih⟩
    cases h with
    | unescaped h => exact List.forall_mem_singleton.mpr h.1
    | @escape e _ h =>
      have he : 0x1F < e.toNat := by
        rcases h with h | h | h | h | h | h | h | h <;> rw [h.1] <;> decide
      exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr he⟩
    | unicode h =>
      obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, -⟩ := h
      simp only [List.forall_mem_cons]
      exact ⟨by decide, by decide, hex ha, hex hb, hex hc, hex hd, fun _ h => nomatch h⟩

theorem exists_hexDig (k : Nat) (h : k < 16) : ∃ c, IsHexDig c ∧ hexVal c = k := by
  have all : ∀ k : Fin 16, ∃ c ∈ "0123456789ABCDEF".toList, IsHexDig c ∧ hexVal c = k.val := by
    decide
  obtain ⟨c, -, hc⟩ := all ⟨k, h⟩
  exact ⟨c, hc⟩

/-- Every number of at most sixteen bits has an escape `\uXXXX`. -/
theorem exists_uEscape (n : Nat) (h : n ≤ 0xFFFF) : ∃ cs, UEscape cs n := by
  obtain ⟨a, ha, va⟩ := exists_hexDig (n / 4096) (by omega)
  obtain ⟨b, hb, vb⟩ := exists_hexDig (n / 256 % 16) (by omega)
  obtain ⟨c, hc, vc⟩ := exists_hexDig (n / 16 % 16) (by omega)
  obtain ⟨d, hd, vd⟩ := exists_hexDig (n % 16) (by omega)
  refine ⟨_, a, b, c, d, rfl, ha, hb, hc, hd, ?_⟩
  rw [hex4, va, vb, vc, vd]
  omega

/-- **Any character may be escaped**: every character has an escape by its code, which stands
for it by `UnicodeEscape.charsText_iff`. -/
theorem unicodeEscape_exists (c : Char) : ∃ cs, UnicodeEscape cs c := by
  have hr := (toNat_range c).2
  by_cases h : c.toNat ≤ 0xFFFF
  · obtain ⟨cs, hcs⟩ := exists_uEscape _ h
    exact ⟨cs, .inl ⟨h, hcs⟩⟩
  · obtain ⟨u₁, h₁⟩ := exists_uEscape (0xD800 + (c.toNat - 0x10000) / 0x400) (by omega)
    obtain ⟨u₂, h₂⟩ := exists_uEscape (0xDC00 + (c.toNat - 0x10000) % 0x400) (by omega)
    refine ⟨u₁ ++ u₂, .inr ⟨by omega, u₁, u₂, _, _, rfl, h₁, h₂, ?_, ?_, ?_⟩⟩
    · unfold IsHighSurrogate; omega
    · unfold IsLowSurrogate; omega
    · unfold surrogateVal; omega

/-- The escape of a character by its code may stand before the rest of any string, and stands for the
character there. -/
theorem UnicodeEscape.cons {u : List Char} {c : Char} (h : UnicodeEscape u c) {cs : List Char}
    {us : List UInt16} (ih : CharsText cs us) : CharsText (u ++ cs) (utf16 c ++ us) := by
  rcases h with ⟨hc, h⟩ | ⟨-, u₁, u₂, hi, lo, rfl, h₁, h₂, hhi, hlo, hv⟩
  · rw [utf16_of_lt (by omega)]
    exact .unicode h ih
  · have e := utf16_ofNat_surrogateVal hhi hlo
    rw [hv, Char.ofNat_toNat] at e
    rw [e, List.append_assoc]
    exact .unicode h₁ (.unicode h₂ ih)

/-- **Any character may be escaped**: the escape of a character by its code stands for the
character, and for nothing else. -/
theorem UnicodeEscape.charsText_iff {cs : List Char} {c : Char} (h : UnicodeEscape cs c)
    {us : List UInt16} : CharsText cs us ↔ us = utf16 c := by
  have hc : CharsText cs (utf16 c) := by simpa using h.cons .nil
  exact ⟨fun h' => h'.unique hc, fun e => e ▸ hc⟩

/-- The solidus may be written as it is or escaped: `"/"` and `"\/"` denote the same string. See the
remark on erratum 5318 at the head of `JsonSpec.Related.Strings`. -/
theorem charsText_solidus : CharsText ['/'] (utf16 '/') ∧ CharsText ['\\', '/'] (utf16 '/') :=
  ⟨by simpa using CharsText.unescaped (c := '/') (by decide) .nil,
    by simpa using CharsText.escape (e := '/') (c := '/') (by decide) .nil⟩

/-! ## The comparison of strings (§8.3) -/

theorem sameUnits_iff : ∀ {us vs : List UInt16}, sameUnits us vs = true ↔ us = vs
  | [], [] => by simp [sameUnits]
  | [], _ :: _ => by simp [sameUnits]
  | _ :: _, [] => by simp [sameUnits]
  | u :: us, v :: vs => by
    rw [sameUnits, Bool.and_eq_true, beq_iff_eq, sameUnits_iff, List.cons.injEq, UInt16.toNat_inj]

/-- For strings without lone surrogates the comparison of code units agrees with the comparison of
characters. -/
theorem sameUnits_utf16String {s t : List Char} :
    sameUnits (utf16String s) (utf16String t) = true ↔ s = t :=
  sameUnits_iff.trans utf16String_inj

end JsonSpec
