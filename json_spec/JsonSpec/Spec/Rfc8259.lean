/-
# The grammar of RFC 8259, and what it means

RFC 8259 (Request for Comments 8259) gives the grammar of JSON in Augmented Backus–Naur Form (ABNF): "The
grammatical rules in this document are to be interpreted as described in [RFC5234]." (§1.1) This file contains
that grammar, line by line, and beside each rule what a text that matches it means. It is the one
text to compare with the RFC: it says which texts are JSON texts, and what each of them says.

The rules of the RFC quoted here are Code Components of RFC 8259. Copyright (c) 2017 IETF Trust and the persons identified as
authors of the code. All rights reserved. Redistribution and use in source and binary forms, with or without modification, is
permitted pursuant to, and subject to the license terms contained in, the Revised BSD License set forth in Section 4.c of the
IETF Trust's Legal Provisions Relating to IETF Documents (https://trustee.ietf.org/license-info); the text is in
`LICENSES/IETF-Revised-BSD.txt` at the root of the repository.

**How to read it.** There are three parts.

* `Rule` lists the names of the rules, each with the type of what it means. The notation of ABNF, `Rfc5234.Element`,
  is in `JsonSpec.Spec.Rfc5234`, which RFC 6901 uses too; `Element` is that notation with these names. Two forms are
  added to ABNF, which attach a meaning (`⟹` and `⟹ᵈ`). They do not change which texts match. (For `⟹ᵈ`, which is
  used once, in the rule `number`, this needs that the number is a decimal; it always is, as the theorem
  `isJsonText_iff_abnf` shows.)
* `definition` is the grammar. The comment above each rule quotes the RFC, up to line breaks and spacing. The
  line below the comment is the same rule in the notation, and after the arrow stands its meaning, a function
  of what the parts of the rule mean.
* `Matches` is what the notation means (`Rfc5234.Matches`): which texts match an element, as RFC 5234 prescribes, and
  with what meaning.

Besides these a reader needs the type `Content` of what a text can say, the numbers `Decimal` (the type, and
`Decimal.toRat`), and the function `utf16`, which gives the code units of a character in UTF-16, the 16-bit
Unicode Transformation Format.

**What is proved about it** (`JsonSpec.Proofs.Rfc8259`). Without the meanings it is, rule for rule, the
plain transcription in `JsonSpec.Related.Abnf`, which was made independently of the meanings. Every text says at
most one thing (`JsonText.unique`, in `JsonSpec.Proofs.Texts`).

**Numbers.** The RFC says that a number "contains an integer component that may be prefixed with an optional minus
sign, which may be followed by a fraction part and/or an exponent part" (§6), in base 10. So `[-] I [. F] [e X]`
means ±(I + F / 10^|F|) · 10^X, where |F| is the number of digits of `F`. Below, `int` means I, `frac` means
F / 10^|F|, `exp` means X with its sign, and `number` puts them together. The sign of a zero has no effect: `-0`
means 0, as `0` does. This follows from reading the numbers as those of arithmetic; the RFC does not say it.

**Strings.** A `char` means code units of UTF-16: an unescaped character those of the character, and `\uXXXX` the one
code unit `XXXX`. An escaped pair of surrogates, by which the RFC represents a character beyond U+FFFF (§7),
is two `char`s, and these mean the two code units of that character. A surrogate that stands alone, as in
"\uDEAD" (§8.2), is kept as it is.

**Objects.** An object means the list of all its members, in the order of the text, also when a name is repeated.
What software makes of that is not part of the grammar.

**Two remarks on the comparison.** The range `%x5D-10FFFF` includes the numbers D800 to DFFF of the surrogates. A
text is here a sequence of `Char`, the Unicode scalar values, which excludes them, as does UTF-8, the encoding
that §8.1 prescribes for exchange outside a closed ecosystem. *This is a choice, and there are reasons against it.*
Erratum 7603, which is verified, changes the prose of §1: a string is a sequence of "Unicode code points", which include
the surrogates, and not of "Unicode characters". Its notes say that a surrogate outside of a pair "is allowed in JSON
strings both in escaped and unescaped forms according to the ABNF grammar in section 7 and the warning in section 8.2,
despite an UTF-8 incompatibility for the unescaped form". The escaped form is a JSON text here too. The unescaped form
is not, because it has no encoding in UTF-8: it can occur only inside a closed ecosystem, for instance in the strings of
a program. The prose of §7, which the erratum does not change, says that "All Unicode characters may be placed within
the quotation marks", and a surrogate is none. A parser that accepts the unescaped form has to declare this
(`Encoding.utf16`, in `JsonSpec.Spec.Conformance`).

Two errata that propose changes to rules are not applied: 5318, which is verified as editorial, would
forbid an unescaped `/`, against the prose of §7 and the example in §13 (the reasons are given in
`JsonSpec.Related.Strings`); 7650 would only rename `char`. Erratum 7383, which is verified, changes only the case of hexadecimal digits in the rules `false` and `null`
(`%x66.61.6C.73.65` for `%x66.61.6c.73.65`), and so nothing in what they say.
-/
module

public import JsonSpec.Spec.Content
public import JsonSpec.Spec.Utf16
public import JsonSpec.Spec.Rfc5234

@[expose] public section

namespace JsonSpec.Rfc8259

/-! ## The notation -/

/-- The names of the rules, in the order of RFC 8259, each with the type of what it means. A member is a pair of a
name and a content. -/
inductive Rule : Type → Type
  | «JSON-text» : Rule Content
  | «begin-array» : Rule Unit
  | «begin-object» : Rule Unit
  | «end-array» : Rule Unit
  | «end-object» : Rule Unit
  | «name-separator» : Rule Unit
  | «value-separator» : Rule Unit
  | ws : Rule Unit
  | value : Rule Content
  | false : Rule Content
  | null : Rule Content
  | true : Rule Content
  | object : Rule (List (List UInt16 × Content))
  | member : Rule (List UInt16 × Content)
  | array : Rule (List Content)
  | number : Rule Decimal
  | «decimal-point» : Rule Unit
  | «digit1-9» : Rule Nat
  | e : Rule Unit
  | exp : Rule Int
  | frac : Rule Rat
  | int : Rule Nat
  | minus : Rule Int
  | plus : Rule Int
  | zero : Rule Nat
  | string : Rule (List UInt16)
  | char : Rule (List UInt16)
  | escape : Rule Unit
  | «quotation-mark» : Rule Unit
  | unescaped : Rule Char
  /- The two core rules of RFC 5234 (appendix B.1) that are used. -/
  | DIGIT : Rule Nat
  | HEXDIG : Rule Nat

/-- An element of ABNF (`Rfc5234.Element`) in which the names of rules are those of RFC 8259. -/
abbrev Element : Type → Type 1 := Rfc5234.Element Rule

namespace Element

/-! The name of each rule, as an element, written as in the RFC. -/

@[match_pattern, reducible] def «JSON-text» : Element Content := .rule .«JSON-text»
@[match_pattern, reducible] def «begin-array» : Element Unit := .rule .«begin-array»
@[match_pattern, reducible] def «begin-object» : Element Unit := .rule .«begin-object»
@[match_pattern, reducible] def «end-array» : Element Unit := .rule .«end-array»
@[match_pattern, reducible] def «end-object» : Element Unit := .rule .«end-object»
@[match_pattern, reducible] def «name-separator» : Element Unit := .rule .«name-separator»
@[match_pattern, reducible] def «value-separator» : Element Unit := .rule .«value-separator»
@[match_pattern, reducible] def ws : Element Unit := .rule .ws
@[match_pattern, reducible] def value : Element Content := .rule .value
@[match_pattern, reducible] def false : Element Content := .rule .false
@[match_pattern, reducible] def null : Element Content := .rule .null
@[match_pattern, reducible] def true : Element Content := .rule .true
@[match_pattern, reducible] def object : Element (List (List UInt16 × Content)) := .rule .object
@[match_pattern, reducible] def member : Element (List UInt16 × Content) := .rule .member
@[match_pattern, reducible] def array : Element (List Content) := .rule .array
@[match_pattern, reducible] def number : Element Decimal := .rule .number
@[match_pattern, reducible] def «decimal-point» : Element Unit := .rule .«decimal-point»
@[match_pattern, reducible] def «digit1-9» : Element Nat := .rule .«digit1-9»
@[match_pattern, reducible] def e : Element Unit := .rule .e
@[match_pattern, reducible] def exp : Element Int := .rule .exp
@[match_pattern, reducible] def frac : Element Rat := .rule .frac
@[match_pattern, reducible] def int : Element Nat := .rule .int
@[match_pattern, reducible] def minus : Element Int := .rule .minus
@[match_pattern, reducible] def plus : Element Int := .rule .plus
@[match_pattern, reducible] def zero : Element Nat := .rule .zero
@[match_pattern, reducible] def string : Element (List UInt16) := .rule .string
@[match_pattern, reducible] def char : Element (List UInt16) := .rule .char
@[match_pattern, reducible] def escape : Element Unit := .rule .escape
@[match_pattern, reducible] def «quotation-mark» : Element Unit := .rule .«quotation-mark»
@[match_pattern, reducible] def unescaped : Element Char := .rule .unescaped
@[match_pattern, reducible] def DIGIT : Element Nat := .rule .DIGIT
@[match_pattern, reducible] def HEXDIG : Element Nat := .rule .HEXDIG

end Element

/-! ## The grammar -/

/-- `a ⟹ always m`: every text of `a` means `m`. -/
def always {α β : Type} (m : β) : α → β := fun _ => m

/-- `a ⟹ nothing`: the texts of `a` mean nothing by themselves. -/
def nothing {α : Type} : α → Unit := fun _ => ()

/-- The number written by digits with these values in the given base, the most significant first. -/
def ofDigits (base : Nat) (digits : List Nat) : Nat := digits.foldl (fun n d => base * n + d) 0

/-- The string of one code unit with the number `n`, which is always less than 2^16 below. -/
def codeUnit (n : Nat) : List UInt16 := [.ofNat n]

/-- `[ a *( s a ) ]` between two brackets means the list of what every `a` means. -/
def items {α : Type} : Unit × Option (α × List (Unit × α)) × Unit → List α
  | (_, none, _) => []
  | (_, some (first, rest), _) => first :: rest.map fun (_, next) => next

open Rfc5234.Element in
open Element in
/-- The grammar of RFC 8259: the right-hand side of every rule, and what it means. As in ABNF, concatenation binds
more tightly than alternatives; `⟹` stands between the two, so that in `a // b ⬝ c ⟹ f` the meaning `f` is
that of `b ⬝ c`. The rules `false` and `true` are written `Element.false` and `Element.true`, because the short names
are also those of the two Booleans of Lean. -/
def definition : (α : Type) → Rule α → Element α
  /- §2, JSON Grammar -/
  -- JSON-text = ws value ws
  | _, .«JSON-text» => ws ⬝ value ⬝ ws ⟹ fun (_, c, _) => c
  -- begin-array     = ws %x5B ws  ; [ left square bracket
  | _, .«begin-array» => ws ⬝ chars [0x5B] ⬝ ws ⟹ nothing
  -- begin-object    = ws %x7B ws  ; { left curly bracket
  | _, .«begin-object» => ws ⬝ chars [0x7B] ⬝ ws ⟹ nothing
  -- end-array       = ws %x5D ws  ; ] right square bracket
  | _, .«end-array» => ws ⬝ chars [0x5D] ⬝ ws ⟹ nothing
  -- end-object      = ws %x7D ws  ; } right curly bracket
  | _, .«end-object» => ws ⬝ chars [0x7D] ⬝ ws ⟹ nothing
  -- name-separator  = ws %x3A ws  ; : colon
  | _, .«name-separator» => ws ⬝ chars [0x3A] ⬝ ws ⟹ nothing
  -- value-separator = ws %x2C ws  ; , comma
  | _, .«value-separator» => ws ⬝ chars [0x2C] ⬝ ws ⟹ nothing
  -- ws = *(
  --         %x20 /              ; Space
  --         %x09 /              ; Horizontal tab
  --         %x0A /              ; Line feed or New line
  --         %x0D )              ; Carriage return
  | _, .ws => many (
      chars [0x20] //
      chars [0x09] //
      chars [0x0A] //
      chars [0x0D]) ⟹ nothing
  /- §3, Values -/
  -- value = false / null / true / object / array / number / string
  | _, .value => Element.false // null // Element.true // object ⟹ Content.object // array ⟹ Content.array //
      number ⟹ Content.number // string ⟹ Content.string
  -- false = %x66.61.6c.73.65   ; false
  | _, .false => chars [0x66, 0x61, 0x6c, 0x73, 0x65] ⟹ always (Content.bool Bool.false)
  -- null  = %x6e.75.6c.6c      ; null
  | _, .null => chars [0x6e, 0x75, 0x6c, 0x6c] ⟹ always Content.null
  -- true  = %x74.72.75.65      ; true
  | _, .true => chars [0x74, 0x72, 0x75, 0x65] ⟹ always (Content.bool Bool.true)
  /- §4, Objects -/
  -- object = begin-object [ member *( value-separator member ) ] end-object
  | _, .object => «begin-object» ⬝ opt (member ⬝ many («value-separator» ⬝ member)) ⬝ «end-object» ⟹ items
  -- member = string name-separator value
  | _, .member => string ⬝ «name-separator» ⬝ value ⟹ fun (name, _, c) => (name, c)
  /- §5, Arrays -/
  -- array = begin-array [ value *( value-separator value ) ] end-array
  | _, .array => «begin-array» ⬝ opt (value ⬝ many («value-separator» ⬝ value)) ⬝ «end-array» ⟹ items
  /- §6, Numbers -/
  -- number = [ minus ] int [ frac ] [ exp ]
  | _, .number => opt minus ⬝ int ⬝ opt frac ⬝ opt exp ⟹ᵈ
      fun (sign, i, f, x) => sign.getD 1 * (i + f.getD 0) * (10 : Rat) ^ x.getD 0
  -- decimal-point = %x2E       ; .
  | _, .«decimal-point» => chars [0x2E]
  -- digit1-9 = %x31-39         ; 1-9
  | _, .«digit1-9» => range 0x31 0x39 ⟹ fun c => c.toNat - 0x30
  -- e = %x65 / %x45            ; e E
  | _, .e => chars [0x65] // chars [0x45]
  -- exp = e [ minus / plus ] 1*DIGIT
  | _, .exp => e ⬝ opt (minus // plus) ⬝ many1 DIGIT ⟹ fun (_, sign, ds) => sign.getD 1 * ofDigits 10 ds
  -- frac = decimal-point 1*DIGIT
  | _, .frac => «decimal-point» ⬝ many1 DIGIT ⟹ fun (_, ds) => ofDigits 10 ds / (10 : Rat) ^ ds.length
  -- int = zero / ( digit1-9 *DIGIT )
  | _, .int => zero // («digit1-9» ⬝ many DIGIT) ⟹ fun (d, ds) => ofDigits 10 (d :: ds)
  -- minus = %x2D               ; -
  | _, .minus => chars [0x2D] ⟹ always (-1)
  -- plus = %x2B                ; +
  | _, .plus => chars [0x2B] ⟹ always 1
  -- zero = %x30                ; 0
  | _, .zero => chars [0x30] ⟹ always 0
  /- §7, Strings -/
  -- string = quotation-mark *char quotation-mark
  | _, .string => «quotation-mark» ⬝ many char ⬝ «quotation-mark» ⟹ fun (_, units, _) => units.flatten
  -- char = unescaped /
  --     escape (
  --         %x22 /          ; "    quotation mark  U+0022
  --         %x5C /          ; \    reverse solidus U+005C
  --         %x2F /          ; /    solidus         U+002F
  --         %x62 /          ; b    backspace       U+0008
  --         %x66 /          ; f    form feed       U+000C
  --         %x6E /          ; n    line feed       U+000A
  --         %x72 /          ; r    carriage return U+000D
  --         %x74 /          ; t    tab             U+0009
  --         %x75 4HEXDIG )  ; uXXXX                U+XXXX
  | _, .char => unescaped ⟹ utf16 //
      escape ⬝ (
        chars [0x22] ⟹ always (codeUnit 0x0022) //
        chars [0x5C] ⟹ always (codeUnit 0x005C) //
        chars [0x2F] ⟹ always (codeUnit 0x002F) //
        chars [0x62] ⟹ always (codeUnit 0x0008) //
        chars [0x66] ⟹ always (codeUnit 0x000C) //
        chars [0x6E] ⟹ always (codeUnit 0x000A) //
        chars [0x72] ⟹ always (codeUnit 0x000D) //
        chars [0x74] ⟹ always (codeUnit 0x0009) //
        chars [0x75] ⬝ four HEXDIG ⟹ fun (_, ds) => codeUnit (ofDigits 16 ds)) ⟹ fun (_, units) => units
  -- escape = %x5C              ; \
  | _, .escape => chars [0x5C]
  -- quotation-mark = %x22      ; "
  | _, .«quotation-mark» => chars [0x22]
  -- unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
  | _, .unescaped => range 0x20 0x21 // range 0x23 0x5B // range 0x5D 0x10FFFF
  /- RFC 5234, appendix B.1, Core Rules -/
  -- DIGIT = %x30-39            ; 0-9
  | _, .DIGIT => range 0x30 0x39 ⟹ fun c => c.toNat - 0x30
  -- HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
  | _, .HEXDIG => DIGIT // quoted 'A' ⟹ always 10 // quoted 'B' ⟹ always 11 // quoted 'C' ⟹ always 12 //
      quoted 'D' ⟹ always 13 // quoted 'E' ⟹ always 14 // quoted 'F' ⟹ always 15
/-! ## What the notation means -/

/-- `Matches a cs m`: the text `cs` matches the element `a`, and then means `m`, as `Rfc5234.Matches` says with the
rules above. -/
abbrev Matches {α : Type} (a : Element α) (cs : List Char) (m : α) : Prop := Rfc5234.Matches definition a cs m

/- The clauses of `Rfc5234.Matches`, under the name `Matches`. -/
namespace Matches
export Rfc5234.Matches (rule chars range quoted concat altLeft altRight manyNil manyCons optNone optSome means meansDecimal)
end Matches

end JsonSpec.Rfc8259

/-! ## JSON texts -/

namespace JsonSpec

/-- `JsonText cs c`: the text `cs` is a JSON text, and says `c`. -/
def JsonText (cs : List Char) (c : Content) : Prop := Rfc8259.Matches .«JSON-text» cs c

/-- The text `cs` is a JSON text: it says something. -/
def IsJsonText (cs : List Char) : Prop := ∃ c, JsonText cs c

end JsonSpec
