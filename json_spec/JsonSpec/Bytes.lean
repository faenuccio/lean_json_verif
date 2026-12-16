/-
# JSON texts as sequences of bytes (RFC 8259 §8.1)

The grammar is about sequences of characters. What is stored in a file or sent over a network is a
sequence of bytes, and RFC 8259 (Request for Comments 8259) says which bytes stand for which
characters:

"JSON text exchanged between systems that are not part of a closed ecosystem MUST be encoded using
UTF-8 [RFC3629]." (§8.1)

UTF-8 is the 8-bit Unicode Transformation Format. This file defines it as RFC 3629 does, and then what
a sequence of bytes says: `JsonBytes L bs c`. Inside a closed ecosystem a text may be represented in
any way that is agreed there; the definitions of `JsonSpec.Spec.Grammar` and `JsonSpec.Spec.Policy`, which speak
of characters, then apply to it, and those of this file do not.

**The encoding.** RFC 3629 §3 gives this table, in which the "letter x indicates bits available for
encoding bits of the character number"; they are filled in from the lowest-order bit, from the last octet to the
first:

```
Char. number range  |        UTF-8 octet sequence
   (hexadecimal)    |              (binary)
--------------------+---------------------------------------------
0000 0000-0000 007F | 0xxxxxxx
0000 0080-0000 07FF | 110xxxxx 10xxxxxx
0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx
0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
```

The function `utf8` has one line for each row. The definition goes from characters to bytes only:
bytes are valid when they are the encoding of some characters. A byte sequence that a careless decoder
would accept, such as an overlong form, an encoded surrogate, or the encoding of a number above
`10FFFF`, is the encoding of nothing, and so is not a JSON text.

**The byte order mark.** "Implementations MUST NOT add a byte order mark (U+FEFF) to the beginning of a
networked-transmitted JSON text. In the interests of interoperability, implementations that parse JSON
texts MAY ignore the presence of a byte order mark rather than treating it as an error." (§8.1)

These are two statements, about two kinds of software, and there are two notions here. `JsonBytes` is
what may be written: no JSON text begins with the mark (`not_isJsonBytes_byteOrderMark_append`, in
`JsonSpec.BytesProperties`). `JsonBytesIgnoringMark` is what a parser reads that makes use of the
permission. That such a parser should declare it is a rule of this project, not of the RFC. One mark is
ignored, and only at the beginning.

**What has to be read.** This file to its end. Lean's own definition of UTF-8, on which its type
`String` rests, is proved equal to the one given here (`utf8_eq_utf8EncodeChar`, in
`JsonSpec.Utf8Properties`) and need not be read.
-/
module

public import JsonSpec.Spec.Policy

@[expose] public section

namespace JsonSpec

/-! ## UTF-8 -/

/-- The UTF-8 encoding of a character, by the table of RFC 3629 §3: the number `n` of the character
decides the row, and its bits are distributed over the bytes, six to each byte `10xxxxxx`. -/
def utf8 (c : Char) : List UInt8 :=
  let n := c.toNat
  if n ≤ 0x7F then
    [.ofNat n]
  else if n ≤ 0x7FF then
    [.ofNat (0b11000000 + n / 2 ^ 6), .ofNat (0b10000000 + n % 2 ^ 6)]
  else if n ≤ 0xFFFF then
    [.ofNat (0b11100000 + n / 2 ^ 12), .ofNat (0b10000000 + n / 2 ^ 6 % 2 ^ 6),
      .ofNat (0b10000000 + n % 2 ^ 6)]
  else
    [.ofNat (0b11110000 + n / 2 ^ 18), .ofNat (0b10000000 + n / 2 ^ 12 % 2 ^ 6),
      .ofNat (0b10000000 + n / 2 ^ 6 % 2 ^ 6), .ofNat (0b10000000 + n % 2 ^ 6)]

/-- The UTF-8 encoding of a sequence of characters: the encodings of the characters, in order. -/
def utf8String (cs : List Char) : List UInt8 := cs.flatMap utf8

/-! ## JSON texts in bytes -/

/-- `JsonBytes L bs c`: the bytes `bs` are the UTF-8 encoding of a JSON text, within the limits `L`,
which says `c`. Every sequence of bytes says at most one thing (`JsonBytes.unique`, in
`JsonSpec.BytesProperties`). -/
def JsonBytes (L : Limits) (bs : List UInt8) (c : Content) : Prop :=
  ∃ cs, utf8String cs = bs ∧ JsonText L cs c

/-- The bytes `bs` are a JSON text within the limits `L`, encoded in UTF-8. -/
def IsJsonBytes (L : Limits) (bs : List UInt8) : Prop := ∃ c, JsonBytes L bs c

/-- `HasValueBytes p L bs v`: the bytes `bs` are a JSON text within the limits `L`, encoded in UTF-8, and
the policy `p` gives the value `v` to what it says. -/
def HasValueBytes (p : Policy) (L : Limits) (bs : List UInt8) (v : Value) : Prop :=
  ∃ c, JsonBytes L bs c ∧ c.value? p = some v

/-- The strict reading of bytes: they are the encoding of a JSON text in which no surrogate stands
alone and no name is repeated within an object, and its value is `v`. -/
abbrev StrictBytes : Limits → List UInt8 → Value → Prop := HasValueBytes .strict

/-! ## The byte order mark -/

/-- The byte order mark, U+FEFF, in UTF-8: the bytes `EF BB BF` (`byteOrderMark_eq`, in
`JsonSpec.BytesProperties`). -/
def byteOrderMark : List UInt8 := utf8 '\uFEFF'

/-- `MarkedJsonBytes L bs c`: the bytes `bs` are one byte order mark followed by a JSON text that says
`c`. Such bytes are not themselves a JSON text, and software "MUST NOT" put the mark at the beginning of a
"networked-transmitted JSON text"; a parser "MAY ignore the presence of a byte order mark", and then
reads `c`. -/
def MarkedJsonBytes (L : Limits) (bs : List UInt8) (c : Content) : Prop :=
  ∃ bs', bs = byteOrderMark ++ bs' ∧ JsonBytes L bs' c

/-- What a parser reads that ignores a byte order mark, "rather than treating it as an error": a JSON
text as it is, or one after a single mark. The two cases exclude each other
(`MarkedJsonBytes.not_isJsonBytes`, in `JsonSpec.BytesProperties`). -/
def JsonBytesIgnoringMark (L : Limits) (bs : List UInt8) (c : Content) : Prop :=
  JsonBytes L bs c ∨ MarkedJsonBytes L bs c

end JsonSpec
