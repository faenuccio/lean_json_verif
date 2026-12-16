/-
# UTF-16 code units

A string of a JSON text is a sequence of UTF-16 code units. RFC 8259 (Request for Comments 8259)
speaks of them in three places: an escape `\uXXXX` states one; a character outside the Basic
Multilingual Plane "is represented as a 12-character sequence, encoding the UTF-16 surrogate pair"
(§7), that is, as two escapes; and two strings are to be compared "code unit by code unit" (§8.3).
UTF-16, the 16-bit Unicode Transformation Format, is defined in RFC 2781: a character below U+10000
is one code unit, its own code, and any other is two, a *high* surrogate (`D800` to `DBFF`) followed
by a *low* surrogate (`DC00` to `DFFF`).

Every sequence of characters is thus a sequence of code units (`utf16String`). The converse fails,
since a surrogate may stand alone: "a single unpaired UTF-16 surrogate" (§8.2). The function
`characters` reads a sequence of code units as characters and marks each lone surrogate as such.

That `characters` undoes `utf16String`, and that a sequence without lone surrogates is the encoding of its
characters, is `characters_eq_map_some_iff` (`JsonSpec.Proofs.Utf16`). The function `Char.ofNat` returns
U+0000 for a number that is not the code of a character; here it is applied to codes of characters only
(`toNat_ofNat_codeUnit`, `toNat_ofNat_surrogateVal`, in the same file).
-/
module

@[expose] public section

namespace JsonSpec

/-- A high surrogate, the first code unit of a pair. -/
def IsHighSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDBFF
/-- A low surrogate, the second code unit of a pair. -/
def IsLowSurrogate (n : Nat) : Prop := 0xDC00 ≤ n ∧ n ≤ 0xDFFF
/-- A surrogate, high or low. These numbers are not codes of characters. -/
def IsSurrogate (n : Nat) : Prop := 0xD800 ≤ n ∧ n ≤ 0xDFFF

instance : DecidablePred IsHighSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsLowSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsSurrogate := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The code of the character that a surrogate pair encodes (RFC 2781 §2.2). -/
def surrogateVal (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- The code units of a character (RFC 2781 §2.1): its code, if that is below `10000`, and otherwise
the surrogate pair whose value (`surrogateVal`) is its code. -/
def utf16 (c : Char) : List UInt16 :=
  if c.toNat < 0x10000 then [.ofNat c.toNat]
  else [.ofNat (0xD800 + (c.toNat - 0x10000) / 0x400), .ofNat (0xDC00 + (c.toNat - 0x10000) % 0x400)]

/-- The code units of a sequence of characters. -/
def utf16String (s : List Char) : List UInt16 := s.flatMap utf16

/-- The character that a code unit encodes by itself; `none` for a surrogate. -/
def character (u : UInt16) : Option Char :=
  if IsSurrogate u.toNat then none else some (Char.ofNat u.toNat)

/-- The characters that a sequence of code units encodes, with `none` in the place of each lone
surrogate. A high surrogate followed immediately by a low one is a pair and encodes one character;
every other surrogate is alone. -/
def characters : List UInt16 → List (Option Char)
  | [] => []
  | [u] => [character u]
  | u :: v :: us =>
    if IsHighSurrogate u.toNat ∧ IsLowSurrogate v.toNat then
      some (Char.ofNat (surrogateVal u.toNat v.toNat)) :: characters us
    else character u :: characters (v :: us)

end JsonSpec
