/-
# Characters, escapes and strings (RFC 8259 §7)

```
string = quotation-mark *char quotation-mark
char = unescaped /
    escape (
        %x22 /          ; "    quotation mark  U+0022
        %x5C /          ; \    reverse solidus U+005C
        %x2F /          ; /    solidus         U+002F
        %x62 /          ; b    backspace       U+0008
        %x66 /          ; f    form feed       U+000C
        %x6E /          ; n    line feed       U+000A
        %x72 /          ; r    carriage return U+000D
        %x74 /          ; t    tab             U+0009
        %x75 4HEXDIG )  ; uXXXX                U+XXXX
escape = %x5C              ; \
quotation-mark = %x22      ; "
unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
```

The rules are written in Augmented Backus–Naur Form (ABNF). There is one relation for each of `char`,
`*char` and `string`. `CharText` has one constructor for `unescaped`, one for the eight two-character
escapes together, which `SimpleEscape` lists, and one for `\uXXXX`. The rule `unescaped`, three ranges in
the RFC, is given by what it leaves out (`IsUnescaped`); that the two are the same is
`Abnf.matches_unescaped`.

**The meaning.** A `char` stands for UTF-16 code units (`JsonSpec.Spec.Utf16`): an unescaped character and
a two-character escape for those of the character, and `\uXXXX` for the code unit `XXXX`. No other
rule is needed for an escaped surrogate pair. "To escape an extended character that is not in the
Basic Multilingual Plane, the character is represented as a 12-character sequence, encoding the
UTF-16 surrogate pair" (§7): such a sequence is two `char`s in the grammar, each stands for one code
unit, and the two code units are those of the character (`UnicodeEscape.charsText_iff`). Nor is an
exception needed for a lone surrogate: "the ABNF in this specification allows member names and string
values to contain bit sequences that cannot encode Unicode characters; for example, "\uDEAD" (a
single unpaired UTF-16 surrogate)" (§8.2), and the string is then the one code unit `DEAD`.

**What has to be read.** The definitions up to and including `StringText`, with `utf16` of
`JsonSpec.Spec.Utf16`. The sections after them contain theorems by which the definitions can be tested:
that a text stands for one sequence of code units only (`CharsText.unique`), and which characters may
be escaped and which must be, in the words of §7. The status of the unescaped solidus `/` (erratum
5318) is explained there.
-/
module

public import JsonSpec.Spec.Utf16

@[expose] public section

namespace JsonSpec

/-- `DIGIT = %x30-39`. -/
def IsDigit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- `digit1-9 = %x31-39`. -/
def IsDigit19 (c : Char) : Prop := '1' ≤ c ∧ c ≤ '9'

/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`, case-insensitively (RFC 5234). -/
def IsHexDig (c : Char) : Prop := IsDigit c ∨ ('a' ≤ c ∧ c ≤ 'f') ∨ ('A' ≤ c ∧ c ≤ 'F')

instance : DecidablePred IsDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsDigit19 := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsHexDig := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The value of a decimal digit. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- The value of four hexadecimal digits. -/
def hex4 (a b c d : Char) : Nat := ((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d

/-- `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` (every `Char` is at most `0x10FFFF`). These are
the characters that need not be escaped (`isUnescaped_iff`); the solidus `/` is one of them. -/
def IsUnescaped (c : Char) : Prop := 0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\'

/-- The eight two-character escapes: `SimpleEscape e c` holds when `\e` denotes `c`. -/
def SimpleEscape (e c : Char) : Prop :=
  (e = '"' ∧ c = '"') ∨ (e = '\\' ∧ c = '\\') ∨ (e = '/' ∧ c = '/') ∨
  (e = 'b' ∧ c = '\x08') ∨ (e = 'f' ∧ c = '\x0c') ∨ (e = 'n' ∧ c = '\n') ∨
  (e = 'r' ∧ c = '\x0d') ∨ (e = 't' ∧ c = '\t')

/-- `UEscape cs n` holds when `cs` is a six-character escape `\uXXXX` whose hexadecimal
digits have value `n`. -/
def UEscape (cs : List Char) (n : Nat) : Prop :=
  ∃ a b c d, cs = ['\\', 'u', a, b, c, d] ∧ IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d ∧
    n = hex4 a b c d

instance : DecidablePred IsUnescaped := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (e c : Char) : Decidable (SimpleEscape e c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- `char = unescaped / escape ( … )`; `CharText cs us` states that `cs` is a `char` production which
stands for the code units `us`. -/
inductive CharText : List Char → List UInt16 → Prop
  /-- `unescaped`: the character itself. -/
  | unescaped {c : Char} (h : IsUnescaped c) : CharText [c] (utf16 c)
  /-- `escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 )`: the character named in the
  comment of the RFC (`SimpleEscape`). -/
  | escape {e c : Char} (h : SimpleEscape e c) : CharText ['\\', e] (utf16 c)
  /-- `escape %x75 4HEXDIG`: the code unit with the value of the four digits, be it a surrogate or
  not. -/
  | unicode {cs : List Char} {n : Nat} (h : UEscape cs n) : CharText cs [.ofNat n]

/-- `*char`; `CharsText cs us` states that `cs` is a sequence of `char` productions, and that `us`
consists of what they stand for, in order. -/
inductive CharsText : List Char → List UInt16 → Prop
  | nil : CharsText [] []
  | cons {cs cs' : List Char} {us us' : List UInt16} (h : CharText cs us) (ih : CharsText cs' us') :
      CharsText (cs ++ cs') (us ++ us')

/-- `string = quotation-mark *char quotation-mark`; `StringText cs us` states that `cs` is a `string`
production that denotes the code units `us`. -/
def StringText (cs : List Char) (us : List UInt16) : Prop :=
  ∃ body, cs = '"' :: body ++ ['"'] ∧ CharsText body us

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

The RFC states the matter in two sentences.

* "All Unicode characters may be placed within the quotation marks, except for the characters that
  MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through
  U+001F)."
* "Any character may be escaped."

The first is `unescaped_iff`: a character may stand for itself in a string exactly when it is not
one of those that must be escaped (`MustBeEscaped`). The set is the complement of the rule
`unescaped` of the grammar, which is `isUnescaped_iff`. The second is `unicodeEscape_exists` with
`UnicodeEscape.charsText_iff`: every character whatever has an escape by its code (`UnicodeEscape`),
and that escape stands for the character and for nothing else.

**The solidus.** The character `/` need not be escaped, although it may be: `"/"` and `"\/"` are
two spellings of one string (`solidus`). Erratum 5318 to RFC 8259, reported in 2018 and marked
Verified (as editorial) on 28 May 2026, would remove `/` from the rule `unescaped`, writing
`%x20-21 / %x23-2E / %x30-5B / %x5D-10FFFF`, on the ground that it is listed among the two-character
escapes. This specification does not follow the erratum:

* the first sentence above names the characters that must be escaped, and `/` is not among them; a
  two-character escape is something that a character may have, as the second sentence says;
* the RFC's own example in §13 contains an unescaped URL,
  `"Url":    "http://www.example.com/image/481989943"`, which the erratum would make invalid;
* the erratum changes which texts are valid, although it is classed as editorial;
* the file `y_string_comments.json` of the JSONTestSuite, which every parser must accept, contains
  unescaped solidi (`JsonSpec.Tests.y_string_comments`). -/

/-- The characters that must be escaped in a string: "quotation mark, reverse solidus, and the
control characters (U+0000 through U+001F)" (§7). -/
def MustBeEscaped (c : Char) : Prop := c = '"' ∨ c = '\\' ∨ c.toNat ≤ 0x1F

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
theorem unescaped_iff (c : Char) (us : List UInt16) :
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

/-- The escape of a character by its code. "If the character is in the Basic Multilingual Plane
(U+0000 through U+FFFF), then it may be represented as a six-character sequence: a reverse solidus,
followed by the lowercase letter u, followed by four hexadecimal digits that encode the character's
code point. […] To escape an extended character that is not in the Basic Multilingual Plane, the
character is represented as a 12-character sequence, encoding the UTF-16 surrogate pair." (§7) -/
def UnicodeEscape (cs : List Char) (c : Char) : Prop :=
  (c.toNat ≤ 0xFFFF ∧ UEscape cs c.toNat) ∨
  (0xFFFF < c.toNat ∧ ∃ u₁ u₂ hi lo, cs = u₁ ++ u₂ ∧ UEscape u₁ hi ∧ UEscape u₂ lo ∧
    IsHighSurrogate hi ∧ IsLowSurrogate lo ∧ surrogateVal hi lo = c.toNat)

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
remark on erratum 5318 at the head of this section. -/
theorem solidus : CharsText ['/'] (utf16 '/') ∧ CharsText ['\\', '/'] (utf16 '/') :=
  ⟨by simpa using CharsText.unescaped (c := '/') (by decide) .nil,
    by simpa using CharsText.escape (e := '/') (c := '/') (by decide) .nil⟩

/-! ## The comparison of strings (§8.3)

"Software implementations are typically required to test names of object members for equality.
Implementations that transform the textual representation into sequences of Unicode code units and then
perform the comparison numerically, code unit by code unit, are interoperable in the sense that
implementations will agree in all cases on equality or inequality of two strings." The sequences of
code units are those that `StringText` assigns, after the escapes have been resolved, and the
comparison is `sameUnits`. It is equality of the sequences (`sameUnits_iff`), and for strings that
encode characters it is equality of the characters (`sameUnits_utf16String`). -/

/-- The comparison of two sequences of code units, numerically, code unit by code unit. -/
def sameUnits : List UInt16 → List UInt16 → Bool
  | [], [] => true
  | u :: us, v :: vs => u.toNat == v.toNat && sameUnits us vs
  | _, _ => false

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
