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

"To escape an extended character that is not in the Basic Multilingual Plane, the character is
represented as a 12-character sequence, encoding the UTF-16 surrogate pair." (§7)

In the words of the RFC, whose grammar is written in Augmented Backus–Naur Form (ABNF), "the ABNF
in this specification allows member names and string values to contain bit sequences that cannot
encode Unicode characters; for example, "\uDEAD" (a single unpaired UTF-16 surrogate). […] The
behavior of software that receives JSON texts containing such values is unpredictable". (§8.2)

The relation `CharsText m body t` states that `body` is a sequence of `char` productions
denoting the sequence `t` of scalar values. A surrogate pair, though two `char`s in the ABNF,
denotes one scalar value and is handled by one constructor. In `liberal` mode an unpaired
surrogate escape denotes an arbitrary scalar value; in `strict` mode it is excluded.

Which characters may be escaped and which must be, in the words of §7, is the subject of the last
section of this file, where the status of the unescaped solidus `/` (erratum 5318) is explained.
-/
module

public import JsonSpec.Basic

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

def IsHighSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDBFF
def IsLowSurrogate (n : Nat) : Prop := 0xDC00 ≤ n ∧ n ≤ 0xDFFF
def IsSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDFFF

instance : DecidablePred IsHighSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsLowSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The scalar value encoded by a UTF-16 surrogate pair. -/
def surrogateVal (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- The text begins with a low surrogate escape. -/
def StartsWithLowSurrogateEscape (cs : List Char) : Prop :=
  ∃ n, IsLowSurrogate n ∧ UEscape (cs.take 6) n

/-- `CharsText m body t`: `body` is a sequence of `char` productions denoting the scalar values
`t`. See the file header for the treatment of surrogates. -/
inductive CharsText (m : Mode) : List Char → List Char → Prop
  /-- The empty sequence. -/
  | nil : CharsText m [] []
  /-- `unescaped`. -/
  | unescaped {c : Char} {cs t : List Char} (h : IsUnescaped c) (ih : CharsText m cs t) :
      CharsText m (c :: cs) (c :: t)
  /-- `escape ( %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 )`. -/
  | escape {e c : Char} {cs t : List Char} (h : SimpleEscape e c) (ih : CharsText m cs t) :
      CharsText m ('\\' :: e :: cs) (c :: t)
  /-- `escape %x75 4HEXDIG` with a value that is not a surrogate, denoting that scalar value. -/
  | unicode {u cs t : List Char} {n : Nat} (h : UEscape u n) (hn : ¬ IsSurrogate n)
      (ih : CharsText m cs t) : CharsText m (u ++ cs) (Char.ofNat n :: t)
  /-- A high surrogate escape immediately followed by a low surrogate escape, denoting the
  scalar value of the pair (§7). -/
  | pair {u₁ u₂ cs t : List Char} {hi lo : Nat} (h₁ : UEscape u₁ hi) (h₂ : UEscape u₂ lo)
      (hhi : IsHighSurrogate hi) (hlo : IsLowSurrogate lo) (ih : CharsText m cs t) :
      CharsText m (u₁ ++ u₂ ++ cs) (Char.ofNat (surrogateVal hi lo) :: t)
  /-- Liberal mode only: a high surrogate escape not followed by a low surrogate escape,
  denoting an arbitrary scalar value (§8.2). -/
  | loneHigh {u cs t : List Char} {hi : Nat} {c : Char} (hm : m = .liberal) (h : UEscape u hi)
      (hhi : IsHighSurrogate hi) (hnot : ¬ StartsWithLowSurrogateEscape cs)
      (ih : CharsText m cs t) : CharsText m (u ++ cs) (c :: t)
  /-- Liberal mode only: a low surrogate escape, denoting an arbitrary scalar value (§8.2). -/
  | loneLow {u cs t : List Char} {lo : Nat} {c : Char} (hm : m = .liberal) (h : UEscape u lo)
      (hlo : IsLowSurrogate lo) (ih : CharsText m cs t) : CharsText m (u ++ cs) (c :: t)

/-- `string = quotation-mark *char quotation-mark`; `StringText m cs t` states that `cs` is a
`string` production denoting the scalar values `t`. -/
def StringText (m : Mode) (cs t : List Char) : Prop :=
  ∃ body, cs = '"' :: body ++ ['"'] ∧ CharsText m body t

/-- A string text in one mode is a string text, with the same value, in every weaker mode. -/
theorem CharsText.weaken {m m' : Mode} (hm : Mode.Le m m') {cs t : List Char}
    (h : CharsText m cs t) : CharsText m' cs t := by
  induction h with
  | nil => exact .nil
  | unescaped h _ ih => exact .unescaped h ih
  | escape h _ ih => exact .escape h ih
  | unicode h hn _ ih => exact .unicode h hn ih
  | pair h₁ h₂ hhi hlo _ ih => exact .pair h₁ h₂ hhi hlo ih
  | loneHigh hm' h hhi hnot _ ih => exact .loneHigh (Mode.eq_liberal_of_le hm hm') h hhi hnot ih
  | loneLow hm' h hlo _ ih => exact .loneLow (Mode.eq_liberal_of_le hm hm') h hlo ih

theorem StringText.weaken {m m' : Mode} (hm : Mode.Le m m') {cs t : List Char}
    (h : StringText m cs t) : StringText m' cs t := by
  obtain ⟨body, hcs, hb⟩ := h
  exact ⟨body, hcs, hb.weaken hm⟩

/-! ## Which characters may, and which must, be escaped (§7)

The RFC states the matter in two sentences.

* "All Unicode characters may be placed within the quotation marks, except for the characters that
  MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through
  U+001F)."
* "Any character may be escaped."

The first is `unescaped_iff`: a character may stand for itself in a string exactly when it is not
one of those that must be escaped (`MustBeEscaped`). The set is the complement of the rule
`unescaped` of the grammar, which is `isUnescaped_iff`. The second is `unicodeEscape_exists` with
`unicodeEscape_denotes`: every character whatever has an escape by its code (`UnicodeEscape`), and
that escape denotes the character.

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

theorem UEscape.length_eq {u : List Char} {n : Nat} (h : UEscape u n) : u.length = 6 := by
  obtain ⟨_, _, _, _, rfl, -⟩ := h
  rfl

/-- A text that begins with a `\uXXXX` escape begins with a reverse solidus. -/
theorem UEscape.head_eq {u cs ds : List Char} {n : Nat} {c : Char} (h : UEscape u n)
    (e : c :: cs = u ++ ds) : c = '\\' := by
  obtain ⟨_, _, _, _, rfl, -⟩ := h
  exact (List.cons.inj e).1

/-- A character other than the reverse solidus, which begins an escape, can stand at the head of
the inside of a string exactly when it need not be escaped, and it then denotes itself. -/
theorem charsText_cons_iff {m : Mode} {c : Char} (hc : c ≠ '\\') {cs t : List Char} :
    CharsText m (c :: cs) t ↔ ¬ MustBeEscaped c ∧ ∃ t', t = c :: t' ∧ CharsText m cs t' := by
  rw [← isUnescaped_iff]
  constructor
  · intro h
    generalize e : c :: cs = body at h
    cases h with
    | nil => cases e
    | unescaped h ih => cases e; exact ⟨h, _, rfl, ih⟩
    | escape h ih => exact absurd (List.cons.inj e).1 hc
    | unicode h hn ih => exact absurd (h.head_eq e) hc
    | pair h₁ h₂ hhi hlo ih => exact absurd (h₁.head_eq (e.trans (List.append_assoc ..))) hc
    | loneHigh hm h hhi hnot ih => exact absurd (h.head_eq e) hc
    | loneLow hm h hlo ih => exact absurd (h.head_eq e) hc
  · rintro ⟨h, t', rfl, ih⟩
    exact .unescaped h ih

theorem charsText_nil_iff {m : Mode} {t : List Char} : CharsText m [] t ↔ t = [] := by
  constructor
  · intro h
    generalize e : ([] : List Char) = body at h
    have no {u ds : List Char} {n : Nat} (h : UEscape u n) (e : [] = u ++ ds) : False := by
      have := h.length_eq
      rw [(List.append_eq_nil_iff.mp e.symm).1] at this
      cases this
    cases h with
    | nil => rfl
    | unescaped h ih => cases e
    | escape h ih => cases e
    | unicode h hn ih => exact (no h e).elim
    | pair h₁ h₂ hhi hlo ih => exact (no h₁ (e.trans (List.append_assoc ..))).elim
    | loneHigh hm h hhi hnot ih => exact (no h e).elim
    | loneLow hm h hlo ih => exact (no h e).elim
  · rintro rfl
    exact .nil

/-- A reverse solidus alone is not the inside of a string. -/
theorem not_charsText_reverseSolidus {m : Mode} {t : List Char} : ¬ CharsText m ['\\'] t := by
  intro h
  generalize e : ['\\'] = body at h
  have no {u ds : List Char} {n : Nat} (h : UEscape u n) (e : ['\\'] = u ++ ds) : False := by
    have h₁ := h.length_eq
    have h₂ := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at h₂
    omega
  cases h with
  | nil => cases e
  | unescaped h ih => cases e; exact h.2.2 rfl
  | escape h ih => cases e
  | unicode h hn ih => exact no h e
  | pair h₁ h₂ hhi hlo ih => exact no h₁ (e.trans (List.append_assoc ..))
  | loneHigh hm h hhi hnot ih => exact no h e
  | loneLow hm h hlo ih => exact no h e

/-- **Some characters must be escaped.** A single character `c`, written as it is between the
quotation marks, is the inside of a string exactly when it need not be escaped; the string then
consists of `c`. -/
theorem unescaped_iff (m : Mode) (c : Char) (t : List Char) :
    CharsText m [c] t ↔ ¬ MustBeEscaped c ∧ t = [c] := by
  by_cases hc : c = '\\'
  · subst hc
    exact ⟨fun h => absurd h not_charsText_reverseSolidus, fun h => absurd (.inr (.inl rfl)) h.1⟩
  · rw [charsText_cons_iff hc]
    simp only [charsText_nil_iff]
    exact and_congr_right fun _ => ⟨fun ⟨_, e, e'⟩ => e' ▸ e, fun e => ⟨[], e, rfl⟩⟩

/-- A control character occurs nowhere inside a string, not even within an escape. -/
theorem CharsText.not_control {m : Mode} {cs t : List Char} (h : CharsText m cs t) :
    ∀ c ∈ cs, 0x1F < c.toNat := by
  have hex {a : Char} (h : IsHexDig a) : 0x1F < a.toNat := by
    have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
    simp only [IsHexDig, IsDigit, le, Char.reduceToNat] at h
    omega
  have esc {u cs : List Char} {n : Nat} (h : UEscape u n) (ih : ∀ c ∈ cs, 0x1F < c.toNat) :
      ∀ c ∈ u ++ cs, 0x1F < c.toNat := by
    obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, -⟩ := h
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨by decide, by decide, hex ha, hex hb, hex hc, hex hd, ih⟩
  induction h with
  | nil => exact fun _ hc => nomatch hc
  | unescaped h _ ih => exact List.forall_mem_cons.mpr ⟨h.1, ih⟩
  | @escape e _ _ _ h _ ih =>
    have he : 0x1F < e.toNat := by
      rcases h with h | h | h | h | h | h | h | h <;> rw [h.1] <;> decide
    exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr ⟨he, ih⟩⟩
  | unicode h _ _ ih => exact esc h ih
  | pair h₁ h₂ _ _ _ ih => exact List.append_assoc .. ▸ esc h₁ (esc h₂ ih)
  | loneHigh _ h _ _ _ ih => exact esc h ih
  | loneLow _ h _ _ ih => exact esc h ih

/-- The escape of a character by its code. "If the character is in the Basic Multilingual Plane
(U+0000 through U+FFFF), then it may be represented as a six-character sequence: a reverse solidus,
followed by the lowercase letter u, followed by four hexadecimal digits that encode the character's
code point. […] To escape an extended character that is not in the Basic Multilingual Plane, the
character is represented as a 12-character sequence, encoding the UTF-16 surrogate pair." (§7) -/
def UnicodeEscape (cs : List Char) (c : Char) : Prop :=
  (c.toNat ≤ 0xFFFF ∧ UEscape cs c.toNat) ∨
  (0xFFFF < c.toNat ∧ ∃ u₁ u₂ hi lo, cs = u₁ ++ u₂ ∧ UEscape u₁ hi ∧ UEscape u₂ lo ∧
    IsHighSurrogate hi ∧ IsLowSurrogate lo ∧ surrogateVal hi lo = c.toNat)

/-- The code of a character is not a surrogate and is at most `10FFFF`. -/
theorem toNat_range (c : Char) : ¬ IsSurrogate c.toNat ∧ c.toNat ≤ 0x10FFFF := by
  have h : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  unfold IsSurrogate
  omega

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

/-- **Any character may be escaped**: every character has an escape by its code, which denotes it
by `unicodeEscape_denotes`. -/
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

/-- The escape of a character by its code may stand before the rest of any string, in both modes,
and denotes the character there. -/
theorem UnicodeEscape.cons {m : Mode} {u : List Char} {c : Char} (h : UnicodeEscape u c)
    {cs t : List Char} (ih : CharsText m cs t) : CharsText m (u ++ cs) (c :: t) := by
  rcases h with ⟨-, h⟩ | ⟨-, u₁, u₂, hi, lo, rfl, h₁, h₂, hhi, hlo, hv⟩
  · have := CharsText.unicode h (toNat_range c).1 ih
    rwa [Char.ofNat_toNat] at this
  · have := CharsText.pair h₁ h₂ hhi hlo ih
    rwa [hv, Char.ofNat_toNat] at this

/-- **Any character may be escaped**: the escape of a character by its code denotes the character,
in both modes. -/
theorem unicodeEscape_denotes {m : Mode} {cs : List Char} {c : Char} (h : UnicodeEscape cs c) :
    CharsText m cs [c] :=
  List.append_nil cs ▸ h.cons .nil

/-- The solidus may be written as it is or escaped: `"/"` and `"\/"` denote the same string. See the
remark on erratum 5318 at the head of this section. -/
theorem solidus {m : Mode} : CharsText m ['/'] ['/'] ∧ CharsText m ['\\', '/'] ['/'] :=
  ⟨.unescaped (by decide) .nil, .escape (by decide) .nil⟩

end JsonSpec
