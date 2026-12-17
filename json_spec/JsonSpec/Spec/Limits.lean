/-
# The limits that an implementation may set (RFC 8259 §9)

"An implementation may set limits on the size of texts that it accepts. An implementation may set
limits on the maximum depth of nesting. An implementation may set limits on the range and precision of
numbers. An implementation may set limits on the length and character contents of strings." (RFC 8259, Request
for Comments 8259, §9)

`Limits` has one field for each of these four sentences. The RFC names no least limit that
every implementation has to reach, and none is given here: what is not declared is not limited.

**A limit is a promise to accept.** Whoever declares the depth 64 promises to accept texts up to that depth. It is
not a promise to refuse deeper ones: a parser without any limit satisfies it too. Whoever relies on refusal, for
instance to protect what comes after the parser, needs `Parser.Enforces` (`JsonSpec.Spec.Conformance`).

**What can be said, and what cannot.** A limit on numbers speaks of one number, and a limit on strings of one
string. Neither can depend on where in the text the number or the string stands, or on anything else in it.
So a limit cannot single out a particular text, except by its size, its depth, or a number or string in it. A
declaration such as "no string at all" is possible, and whoever reads the declaration sees it. A declaration
must not mention the parser that it is about: "the numbers that this parser accepts" says nothing.

Some limits that software has cannot be stated with these four fields: on the number of members or elements, on names
apart from other strings, on the size in characters or in code units of UTF-16. The RFC permits the last two kinds,
since it names no unit for the size, and names are strings. A parser with such a limit declares narrower ones, and what it
promises is then true; but it cannot be said that it refuses all the rest (`Warnings.elements_counted`, in
`JsonSpec.Tests.Warnings`).

**As written, or as meant.** Software often limits the digits of a number as they are written, so that `1` is
accepted and `1.000…0` is not, although both are the same number. A limit on numbers therefore sees
the number as it is written, and also the decimal that it denotes. Examples:

* `fun n _ => n.length ≤ 1000`: at most a thousand characters;
* `fun _ d => d.InBinary64Range` (`JsonSpec.Related.Interoperability`): not too large for the format binary64
  of IEEE 754, the standard for floating-point numbers;
* `fun n _ => ∃ neg int frac exp, NumberParts n neg int frac exp ∧ exp ≤ 4300`: an exponent of at most 4300.
  `NumberParts` takes a number text apart: the sign, the digits before and after the point, the exponent.

A limit on strings sees the code units for which the string stands, not the escapes with which it is written. The
names of members are strings too, and a limit does not tell them from other strings.
-/
module

public import JsonSpec.Spec.Bytes

@[expose] public section

namespace JsonSpec

/-! ## The numbers of a text, as they are written -/

mutual

/-- The text without the contents of its strings: each string is reduced to one quotation mark. -/
def outsideStrings : List Char → List Char
  | [] => []
  | c :: cs => if c = '"' then '"' :: afterQuote cs else c :: outsideStrings cs

/-- The same for what follows the quotation mark at the beginning of a string. The string ends at the next
quotation mark that is not preceded by the reverse solidus of an escape. -/
def afterQuote : List Char → List Char
  | [] => []
  | '\\' :: _ :: cs => afterQuote cs
  | c :: cs => if c = '"' then outsideStrings cs else afterQuote cs

end

/-- The characters that occur in numbers: digits, the two signs, the decimal point, and `e` or `E`. -/
def IsNumberChar (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ '9') ∨ c = '-' ∨ c = '+' ∨ c = '.' ∨ c = 'e' ∨ c = 'E'

instance : DecidablePred IsNumberChar := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- A text cut at every character that does not occur in numbers; pieces may be empty. -/
def numberPieces : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if IsNumberChar c then
      match numberPieces cs with
      | piece :: pieces => (c :: piece) :: pieces
      | [] => [[c]]
    else [] :: numberPieces cs

/-- The numbers of a JSON text, as they are written and in their order: outside strings, the longest pieces
that consist of such characters and contain a digit. (The `e` of `true` and of `false` is a piece without a
digit.)

This function and the four definitions before it do not follow the grammar. That they find what they should is proved:
for a JSON text these are exactly the numbers that it contains, as they are written and in their order
(`numerals_denote`, in `JsonSpec.Proofs.Numerals`). A reader who knows that theorem need not read them. -/
def numerals (cs : List Char) : List (List Char) :=
  (numberPieces (outsideStrings cs)).filter (·.any (fun c => '0' ≤ c ∧ c ≤ '9'))

/-! ## The depth and the strings of a content -/

mutual

/-- The depth of nesting: 0 for a content that is not an array or object, 1 for an array or object that
contains no other, and so on. -/
def Content.depth : Content → Nat
  | .array es => Content.depthElements es + 1
  | .object ms => Content.depthMembers ms + 1
  | _ => 0

/-- The greatest depth of an element; 0 if there is none. -/
def Content.depthElements : List Content → Nat
  | [] => 0
  | c :: es => max c.depth (Content.depthElements es)

/-- The greatest depth of what a member says; 0 if there is none. -/
def Content.depthMembers : List (List UInt16 × Content) → Nat
  | [] => 0
  | (_, c) :: ms => max c.depth (Content.depthMembers ms)

end

mutual

/-- All strings of a content, the names of members included. -/
def Content.strings : Content → List (List UInt16)
  | .string us => [us]
  | .array es => Content.stringsElements es
  | .object ms => Content.stringsMembers ms
  | _ => []

/-- All strings of the elements of an array. -/
def Content.stringsElements : List Content → List (List UInt16)
  | [] => []
  | c :: es => c.strings ++ Content.stringsElements es

/-- All strings of the members of an object. -/
def Content.stringsMembers : List (List UInt16 × Content) → List (List UInt16)
  | [] => []
  | (k, c) :: ms => k :: c.strings ++ Content.stringsMembers ms

end

/-! ## The parts of a number -/

/-- The text `n` is a number, written `[-] int [. frac] [e exp]`: `neg` says whether there is a minus sign, `int`
are the digits of the integer part, `frac` those of the fraction (`[]` if there is none), and `exp` is the
exponent with its sign (0 if there is none). No other definition of the specification uses this; it is for
declarations that limit the way in which numbers are written. -/
def NumberParts (n : List Char) (neg : Bool) (int frac : List Char) (exp : Int) : Prop :=
  ∃ fracPart expPart, n = (if neg then ['-'] else []) ++ int ++ fracPart ++ expPart ∧
    (∃ i, Rfc8259.Matches .int int i) ∧
    ((fracPart = [] ∧ frac = []) ∨ (fracPart = '.' :: frac ∧ ∃ q, Rfc8259.Matches .frac fracPart q)) ∧
    ((expPart = [] ∧ exp = 0) ∨ Rfc8259.Matches .exp expPart exp)

/-! ## The limits -/

/-- `Limits.within b n`: the number `n` respects the bound `b`; `none` is no bound. -/
def Limits.within (b : Option Nat) (n : Nat) : Prop := ∀ m, b = some m → n ≤ m

/-- The limits that an implementation declares. A field that is left out sets no limit. -/
structure Limits where
  /-- "limits on the size of texts": the greatest number of bytes that the text has in UTF-8, also when the
  input is given by characters or by code units of UTF-16. A byte order mark before the text is not counted. -/
  size : Option Nat := none
  /-- "limits on the maximum depth of nesting": the greatest depth (`Content.depth`). -/
  depth : Option Nat := none
  /-- "limits on the range and precision of numbers": which numbers are within the limits, given each as it is
  written and as the decimal that it denotes. -/
  number : List Char → Decimal → Prop := fun _ _ => True
  /-- "limits on the length and character contents of strings": which strings are within the limits, given
  each by its code units. -/
  string : List UInt16 → Prop := fun _ => True

/-- `L.Admits cs c`: the JSON text `cs`, which says `c`, is within the limits `L`. -/
structure Limits.Admits (L : Limits) (cs : List Char) (c : Content) : Prop where
  size : Limits.within L.size (utf8String cs).length
  depth : Limits.within L.depth c.depth
  number : ∀ n ∈ numerals cs, ∀ d, Rfc8259.Matches .number n d → L.number n d
  string : ∀ us ∈ c.strings, L.string us

end JsonSpec
