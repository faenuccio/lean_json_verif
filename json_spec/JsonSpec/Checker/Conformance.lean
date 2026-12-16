/-
# A reference parser

`referenceParse` and, for bytes, `referenceParseBytes` are parsers in the sense of
`JsonSpec.Spec.Conformance`, for any limits and any treatment, made from the checker. They show that the
definition of a conforming parser can be satisfied (`referenceParse_conforms`, `referenceParseBytes_conforms`,
in `JsonSpec.Proofs.Conformance`), and compute what a conforming parser returns. They need not be read in order
to trust the specification.
-/
module

public import JsonSpec.Checker.Decide
public import JsonSpec.Checker.Bytes
public import JsonSpec.Spec.Conformance

@[expose] public section

namespace JsonSpec

/-- Limits that can be decided. -/
class DeclaredLimits.Decides (L : DeclaredLimits) where
  number : ∀ n d, Decidable (L.number n d)
  string : ∀ us, Decidable (L.string us)

instance (s d : Option Nat) : DeclaredLimits.Decides { size := s, depth := d } :=
  ⟨fun _ _ => isTrue trivial, fun _ => isTrue trivial⟩

/-- Whether a number, given as it is written, is within the limits. -/
def DeclaredLimits.admitsNumber (L : DeclaredLimits) [h : L.Decides] (n : List Char) : Bool :=
  match checkNumber Limits.none n with
  | some (d, []) => @decide (L.number n d) (h.number n d)
  | _ => true

/-- Whether a text that says `c` is within the limits. -/
def DeclaredLimits.admits (L : DeclaredLimits) [h : L.Decides] (cs : List Char) (c : Content) : Bool :=
  have := h.string
  decide (Limits.within L.size (utf8String cs).length) && decide (Limits.within L.depth c.depth) &&
    (numerals cs).all L.admitsNumber && c.strings.all (fun us => decide (L.string us))

/-- The reference parser for texts given by their characters. -/
def referenceParse (L : DeclaredLimits) [L.Decides] (t : Treatment) (cs : List Char) : Outcome Content :=
  match check Limits.none cs with
  | none => .notJson
  | some c =>
    if L.admits cs c then
      match c.treat? t with
      | some c' => .accepted c'
      | none => .refused
    else .refused

/-- The reference parser for bytes in UTF-8; `mark` says whether a byte order mark is ignored. -/
def referenceParseBytes (L : DeclaredLimits) [L.Decides] (t : Treatment) (mark : Bool) (bs : List UInt8) :
    Outcome Content :=
  match decodeUtf8 (if mark then dropMark bs else bs) with
  | none => .notJson
  | some cs => referenceParse L t cs

end JsonSpec
