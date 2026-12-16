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
`Abnf.matches_unescaped` (`JsonSpec.Proofs.AbnfEquiv`).

**The meaning.** A `char` stands for UTF-16 code units (`JsonSpec.Spec.Utf16`): an unescaped character and
a two-character escape for those of the character, and `\uXXXX` for the code unit `XXXX`. No other
rule is needed for an escaped surrogate pair. "To escape an extended character that is not in the
Basic Multilingual Plane, the character is represented as a 12-character sequence, encoding the
UTF-16 surrogate pair" (§7): such a sequence is two `char`s in the grammar, each stands for one code
unit, and the two code units are those of the character (`UnicodeEscape.charsText_iff`, in
`JsonSpec.Proofs.Chars`). Nor is an exception needed for a lone surrogate: "the ABNF in this
specification allows member names and string values to contain bit sequences that cannot encode Unicode
characters; for example, "\uDEAD" (a single unpaired UTF-16 surrogate)" (§8.2), and the string is then
the one code unit `DEAD`.

**Which characters may, and which must, be escaped.** The RFC states the matter in two sentences.

* "All Unicode characters may be placed within the quotation marks, except for the characters that
  MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through
  U+001F)."
* "Any character may be escaped."

Neither is an assumption here: both are theorems about the definitions below (`unescaped_iff`, and
`unicodeEscape_exists` with `UnicodeEscape.charsText_iff`, in `JsonSpec.Proofs.Chars`).

**The solidus.** The character `/` need not be escaped, although it may be: `"/"` and `"\/"` are
two spellings of one string (`solidus`, in `JsonSpec.Proofs.Chars`). Erratum 5318 to RFC 8259, reported
in 2018 and marked Verified (as editorial) on 28 May 2026, would remove `/` from the rule `unescaped`, writing
`%x20-21 / %x23-2E / %x30-5B / %x5D-10FFFF`, on the ground that it is listed among the two-character
escapes. This specification does not follow the erratum:

* the first sentence above names the characters that must be escaped, and `/` is not among them; a
  two-character escape is something that a character may have, as the second sentence says;
* the RFC's own example in §13 contains an unescaped URL,
  `"Url":    "http://www.example.com/image/481989943"`, which the erratum would make invalid;
* the erratum changes which texts are valid, although it is classed as editorial;
* the file `y_string_comments.json` of the JSONTestSuite, which every parser must accept, contains
  unescaped solidi (`JsonSpec.Tests.y_string_comments`).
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
the characters that need not be escaped (`isUnescaped_iff`, in `JsonSpec.Proofs.Chars`); the solidus `/`
is one of them. -/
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

end JsonSpec
