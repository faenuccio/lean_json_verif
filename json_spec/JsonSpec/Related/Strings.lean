/-
# What RFC 8259 says about strings besides the grammar (§7, §8.3)

**No definition of the specification uses this file.** It renders two passages of prose, so that theorems
can be stated about them.

* Escaping (§7): the characters that must be escaped (`MustBeEscaped`), and the escape that every
  character has (`UnicodeEscape`). That the grammar agrees with the prose is proved in
  `JsonSpec.Proofs.Chars` (`unescaped_iff`, `unicodeEscape_exists`, `UnicodeEscape.charsText_iff`).
* The comparison of strings (§8.3): `sameUnits`.
-/
module

public import JsonSpec.Spec.Chars

@[expose] public section

namespace JsonSpec

/-! ## Escaping (§7) -/

/-- The characters that must be escaped in a string: "quotation mark, reverse solidus, and the
control characters (U+0000 through U+001F)" (§7). -/
def MustBeEscaped (c : Char) : Prop := c = '"' ∨ c = '\\' ∨ c.toNat ≤ 0x1F

/-- The escape of a character by its code. "If the character is in the Basic Multilingual Plane
(U+0000 through U+FFFF), then it may be represented as a six-character sequence: a reverse solidus,
followed by the lowercase letter u, followed by four hexadecimal digits that encode the character's
code point. […] To escape an extended character that is not in the Basic Multilingual Plane, the
character is represented as a 12-character sequence, encoding the UTF-16 surrogate pair." (§7) -/
def UnicodeEscape (cs : List Char) (c : Char) : Prop :=
  (c.toNat ≤ 0xFFFF ∧ UEscape cs c.toNat) ∨
  (0xFFFF < c.toNat ∧ ∃ u₁ u₂ hi lo, cs = u₁ ++ u₂ ∧ UEscape u₁ hi ∧ UEscape u₂ lo ∧
    IsHighSurrogate hi ∧ IsLowSurrogate lo ∧ surrogateVal hi lo = c.toNat)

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

end JsonSpec
