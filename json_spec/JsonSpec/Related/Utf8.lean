/-
# The grammar of UTF-8 in RFC 3629 §4

`JsonSpec.Spec.Bytes` defines UTF-8 (the 8-bit Unicode Transformation Format) by the table of RFC 3629 §3
(Request for Comments 3629). The same RFC gives in §4, "For the convenience of implementors using ABNF"
(Augmented Backus–Naur Form), a grammar of the valid sequences of bytes. It is transcribed here, and
`Rfc3629.utf8Octets_iff` (`JsonSpec.Proofs.Utf8`) says that it generates exactly the encodings of sequences
of characters.

The grammar says which bytes are valid, not which characters they stand for. A reader who doubts the
definition of `utf8` may, for that question, compare this file with the RFC instead.
-/
module

@[expose] public section

namespace JsonSpec

namespace Rfc3629

/-- `%xLO-HI`: a byte in the given range. -/
def InRange (lo hi : Nat) (b : UInt8) : Prop := lo ≤ b.toNat ∧ b.toNat ≤ hi

/-- `UTF8-tail = %x80-BF`. -/
abbrev Tail : UInt8 → Prop := InRange 0x80 0xBF

/-- `UTF8-char = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4`, with one constructor for each alternative of the
four rules. -/
inductive Utf8Char : List UInt8 → Prop
  /-- `UTF8-1 = %x00-7F`. -/
  | one {a : UInt8} : InRange 0x00 0x7F a → Utf8Char [a]
  /-- `UTF8-2 = %xC2-DF UTF8-tail`. -/
  | two {a b : UInt8} : InRange 0xC2 0xDF a → Tail b → Utf8Char [a, b]
  /-- `UTF8-3 = %xE0 %xA0-BF UTF8-tail / …`. -/
  | threeE0 {b c : UInt8} : InRange 0xA0 0xBF b → Tail c → Utf8Char [0xE0, b, c]
  /-- `… / %xE1-EC 2( UTF8-tail ) / …`. -/
  | threeE1 {a b c : UInt8} : InRange 0xE1 0xEC a → Tail b → Tail c → Utf8Char [a, b, c]
  /-- `… / %xED %x80-9F UTF8-tail / …`. -/
  | threeED {b c : UInt8} : InRange 0x80 0x9F b → Tail c → Utf8Char [0xED, b, c]
  /-- `… / %xEE-EF 2( UTF8-tail )`. -/
  | threeEE {a b c : UInt8} : InRange 0xEE 0xEF a → Tail b → Tail c → Utf8Char [a, b, c]
  /-- `UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / …`. -/
  | fourF0 {b c d : UInt8} : InRange 0x90 0xBF b → Tail c → Tail d → Utf8Char [0xF0, b, c, d]
  /-- `… / %xF1-F3 3( UTF8-tail ) / …`. -/
  | fourF1 {a b c d : UInt8} : InRange 0xF1 0xF3 a → Tail b → Tail c → Tail d → Utf8Char [a, b, c, d]
  /-- `… / %xF4 %x80-8F 2( UTF8-tail )`. -/
  | fourF4 {b c d : UInt8} : InRange 0x80 0x8F b → Tail c → Tail d → Utf8Char [0xF4, b, c, d]

/-- `UTF8-octets = *( UTF8-char )`. -/
inductive Utf8Octets : List UInt8 → Prop
  | nil : Utf8Octets []
  | cons {u bs : List UInt8} : Utf8Char u → Utf8Octets bs → Utf8Octets (u ++ bs)

end Rfc3629

end JsonSpec
