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

In the words of the RFC, whose grammar is written in Augmented Backus–Naur Form (ABNF):

"The ABNF in this specification allows member names and string values to contain bit sequences
that cannot encode Unicode characters; for example, "\uDEAD" (a single unpaired UTF-16
surrogate). […] the behavior of software that receives such texts is unpredictable." (§8.2)

The relation `CharsText m body t` states that `body` is a sequence of `char` productions
denoting the sequence `t` of scalar values. A surrogate pair, though two `char`s in the ABNF,
denotes one scalar value and is handled by one constructor. In `liberal` mode an unpaired
surrogate escape denotes an arbitrary scalar value; in `strict` mode it is excluded.
-/
module

public import JsonGrammar.Basic

@[expose] public section

namespace JsonGrammar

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

/-- `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` (every `Char` is at most `0x10FFFF`). -/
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

/-- Weakening of the mode (S0 at the level of strings). -/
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

end JsonGrammar
