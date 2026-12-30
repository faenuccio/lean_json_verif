/-
# What RFC 8259 says about strings besides the grammar (§7, §8.3)

**No definition of the specification uses this file.** It renders two passages of prose, so that theorems
can be stated about them.

* Escaping (§7): the characters that must be escaped (`MustBeEscaped`), and the escape that every
  character has (`UnicodeEscape`, with `CodeEscape` for the form `\uXXXX`).
* The comparison of strings (§8.3): `sameUnits`.

**Which characters may, and which must, be escaped.** The RFC states the matter in two sentences.

* "All Unicode characters may be placed within the quotation marks, except for the characters that
  MUST be escaped: quotation mark, reverse solidus, and the control characters (U+0000 through
  U+001F)."
* "Any character may be escaped."

Both are theorems about the grammar of `JsonSpec.Spec.Rfc8259` (`unescaped_iff`, and `unicodeEscape_exists`
with `UnicodeEscape.matches_string_iff`, in `JsonSpec.Proofs.Texts`).

**The solidus.** The character `/` need not be escaped, although it may be: `"/"` and `"\/"` are
two spellings of one string (`solidus`, in `JsonSpec.Proofs.Texts`). Erratum 5318 to RFC 8259, reported
in 2018 and marked Verified (as editorial) on 28 May 2026, would remove `/` from the rule `unescaped`, writing
`%x20-21 / %x23-2E / %x30-5B / %x5D-10FFFF`, on the ground that it is listed among the two-character
escapes. This specification does not follow the erratum:

* the first sentence of the RFC quoted above names the characters that must be escaped, and `/` is not among them; a
  two-character escape is something that a character may have, as the second sentence says;
* the RFC's own example in §13 contains an unescaped URL,
  `"Url":    "http://www.example.com/image/481989943"`, which the erratum would make invalid;
* the erratum changes which texts are valid, although it is classed as editorial;
* the file `y_string_comments.json` of the JSONTestSuite, which every parser must accept, contains
  unescaped solidi (`JsonSpec.Tests.y_string_comments`).
-/
module

public import JsonSpec.Spec.Rfc8259

@[expose] public section

namespace JsonSpec

/-! ## Escaping (§7) -/

/-- The characters that must be escaped in a string: "quotation mark, reverse solidus, and the
control characters (U+0000 through U+001F)" (§7). -/
def MustBeEscaped (c : Char) : Prop := c = '"' ∨ c = '\\' ∨ c.toNat ≤ 0x1F

open Rfc8259 in
/-- The text `cs` is an escape `\uXXXX` whose four hexadecimal digits, the rule `HEXDIG` of the grammar, state the
number `n`. -/
def CodeEscape (cs : List Char) (n : Nat) : Prop :=
  ∃ digits ds, cs = '\\' :: 'u' :: digits ∧ Matches (Rfc5234.Element.four Element.HEXDIG) digits ds ∧ n = ofDigits 16 ds

/-- The escape of a character by its code. "If the character is in the Basic Multilingual Plane
(U+0000 through U+FFFF), then it may be represented as a six-character sequence: a reverse solidus,
followed by the lowercase letter u, followed by four hexadecimal digits that encode the character's
code point. […] To escape an extended character that is not in the Basic Multilingual Plane, the
character is represented as a 12-character sequence, encoding the UTF-16 surrogate pair." (§7) -/
def UnicodeEscape (cs : List Char) (c : Char) : Prop :=
  (c.toNat ≤ 0xFFFF ∧ CodeEscape cs c.toNat) ∨
  (0xFFFF < c.toNat ∧ ∃ u₁ u₂ hi lo, cs = u₁ ++ u₂ ∧ CodeEscape u₁ hi ∧ CodeEscape u₂ lo ∧
    IsHighSurrogate hi ∧ IsLowSurrogate lo ∧ surrogateVal hi lo = c.toNat)

/-! ## The comparison of strings (§8.3)

"Software implementations are typically required to test names of object members for equality.
Implementations that transform the textual representation into sequences of Unicode code units and then
perform the comparison numerically, code unit by code unit, are interoperable in the sense that
implementations will agree in all cases on equality or inequality of two strings." The sequences of
code units are those that the rule `string` means, after the escapes have been resolved, and the
comparison is `sameUnits`. It is equality of the sequences (`sameUnits_iff`), and for strings that
encode characters it is equality of the characters (`sameUnits_utf16String`). -/

/-- The comparison of two sequences of code units, numerically, code unit by code unit. -/
def sameUnits : List UInt16 → List UInt16 → Bool
  | [], [] => true
  | u :: us, v :: vs => u.toNat == v.toNat && sameUnits us vs
  | _, _ => false

end JsonSpec
