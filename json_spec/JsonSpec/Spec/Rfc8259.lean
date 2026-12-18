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

* `Element` is the notation: the names of the rules, each with the type of what it means, and the forms of
  ABNF that the RFC uses. Two forms are added to ABNF, which attach a meaning (`⟹` and `⟹ᵈ`). They do not change
  which texts match. (For `⟹ᵈ`, which is used once, in the rule `number`, this needs that the number is a
  decimal; it always is, as the theorem `isJsonText_iff_abnf` shows.)
* `definition` is the grammar. The comment above each rule quotes the RFC, up to line breaks and spacing. The
  line below the comment is the same rule in the notation, and after the arrow stands its meaning, a function
  of what the parts of the rule mean.
* `Matches` is what the notation means: which texts match an element, as RFC 5234 prescribes, and with what
  meaning. It has one or two clauses for each form.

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

@[expose] public section

namespace JsonSpec.Rfc8259

/-! ## The notation -/

/-- An element of ABNF (RFC 5234, §2.3, §3 and §4). `Element α` is an element whose texts mean something of type
`α`; the type `Unit` is for elements that mean nothing by themselves, such as a comma. -/
inductive Element : Type → Type 1
  /- The names of the rules, in the order of RFC 8259. A member is a pair of a name and a content. -/
  | «JSON-text» : Element Content
  | «begin-array» : Element Unit
  | «begin-object» : Element Unit
  | «end-array» : Element Unit
  | «end-object» : Element Unit
  | «name-separator» : Element Unit
  | «value-separator» : Element Unit
  | ws : Element Unit
  | value : Element Content
  | false : Element Content
  | null : Element Content
  | true : Element Content
  | object : Element (List (List UInt16 × Content))
  | member : Element (List UInt16 × Content)
  | array : Element (List Content)
  | number : Element Decimal
  | «decimal-point» : Element Unit
  | «digit1-9» : Element Nat
  | e : Element Unit
  | exp : Element Int
  | frac : Element Rat
  | int : Element Nat
  | minus : Element Int
  | plus : Element Int
  | zero : Element Nat
  | string : Element (List UInt16)
  | char : Element (List UInt16)
  | escape : Element Unit
  | «quotation-mark» : Element Unit
  | unescaped : Element Char
  /- The two core rules of RFC 5234 (appendix B.1) that are used. -/
  | DIGIT : Element Nat
  | HEXDIG : Element Nat
  /- The forms of ABNF. -/
  /-- `%x66.61.6c`: the characters with these codes, one after the other; `%x5B` is the case of a single one. -/
  | chars (codes : List Nat) : Element Unit
  /-- `%x30-39`: one character whose code lies in the range, bounds included. It means that character. -/
  | range (first last : Nat) : Element Char
  /-- `"A"`: a quoted letter, which stands for both its cases. -/
  | quoted (c : Char) : Element Unit
  /-- `a b`: concatenation, written `a ⬝ b` here. It means the pair of what the two mean. Three elements `a ⬝ b ⬝ c`
  are `a ⬝ (b ⬝ c)` and mean the pair `(x, (y, z))`, which Lean also writes `(x, y, z)`; likewise for more. -/
  | concat {α β : Type} (a : Element α) (b : Element β) : Element (α × β)
  /-- `a / b`: alternatives, written `a // b` here. -/
  | alt {α : Type} (a b : Element α) : Element α
  /-- `*a`: any number of repetitions, possibly none. It means the list of what they mean. -/
  | many {α : Type} (a : Element α) : Element (List α)
  /-- `[ a ]`: optional. It means `none` if it is absent. -/
  | opt {α : Type} (a : Element α) : Element (Option α)
  /- The two forms that attach a meaning. -/
  /-- `a ⟹ f`: the texts of `a`. Where `a` means `x`, this means `f x`. -/
  | means {α β : Type} (a : Element α) (f : α → β) : Element β
  /-- `a ⟹ᵈ f`: the texts of `a`. Where `a` means `x`, this means the decimal that is equal to the number `f x`. -/
  | meansDecimal {α : Type} (a : Element α) (f : α → Rat) : Element Decimal

namespace Element

@[inherit_doc] scoped infixr:65 " ⬝ " => concat
@[inherit_doc] scoped infixl:62 " ⟹ " => means
@[inherit_doc] scoped infixl:62 " ⟹ᵈ " => meansDecimal
@[inherit_doc] scoped infixr:60 " // " => alt

/-- `1*a`: at least one repetition. It means the list of what the repetitions mean. -/
def many1 {α : Type} (a : Element α) : Element (List α) := a ⬝ many a ⟹ fun (x, xs) => x :: xs

/-- `4a`: exactly four repetitions. It means the list of what they mean. -/
def four {α : Type} (a : Element α) : Element (List α) :=
  a ⬝ a ⬝ a ⬝ a ⟹ fun (x, y, z, w) => [x, y, z, w]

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

open Element in
/-- The grammar of RFC 8259: the right-hand side of every rule, and what it means. As in ABNF, concatenation binds
more tightly than alternatives; `⟹` stands between the two, so that in `a // b ⬝ c ⟹ f` the meaning `f` is
that of `b ⬝ c`. The rules `false` and `true` are written `Element.false` and `Element.true`, because the short names
are also those of the two Booleans of Lean. -/
def definition {α : Type} : Element α → Element α
  /- §2, JSON Grammar -/
  -- JSON-text = ws value ws
  | «JSON-text» => ws ⬝ value ⬝ ws ⟹ fun (_, c, _) => c
  -- begin-array     = ws %x5B ws  ; [ left square bracket
  | «begin-array» => ws ⬝ chars [0x5B] ⬝ ws ⟹ nothing
  -- begin-object    = ws %x7B ws  ; { left curly bracket
  | «begin-object» => ws ⬝ chars [0x7B] ⬝ ws ⟹ nothing
  -- end-array       = ws %x5D ws  ; ] right square bracket
  | «end-array» => ws ⬝ chars [0x5D] ⬝ ws ⟹ nothing
  -- end-object      = ws %x7D ws  ; } right curly bracket
  | «end-object» => ws ⬝ chars [0x7D] ⬝ ws ⟹ nothing
  -- name-separator  = ws %x3A ws  ; : colon
  | «name-separator» => ws ⬝ chars [0x3A] ⬝ ws ⟹ nothing
  -- value-separator = ws %x2C ws  ; , comma
  | «value-separator» => ws ⬝ chars [0x2C] ⬝ ws ⟹ nothing
  -- ws = *(
  --         %x20 /              ; Space
  --         %x09 /              ; Horizontal tab
  --         %x0A /              ; Line feed or New line
  --         %x0D )              ; Carriage return
  | ws => many (
      chars [0x20] //
      chars [0x09] //
      chars [0x0A] //
      chars [0x0D]) ⟹ nothing
  /- §3, Values -/
  -- value = false / null / true / object / array / number / string
  | value => Element.false // null // Element.true // object ⟹ Content.object // array ⟹ Content.array //
      number ⟹ Content.number // string ⟹ Content.string
  -- false = %x66.61.6c.73.65   ; false
  | Element.false => chars [0x66, 0x61, 0x6c, 0x73, 0x65] ⟹ always (Content.bool Bool.false)
  -- null  = %x6e.75.6c.6c      ; null
  | null => chars [0x6e, 0x75, 0x6c, 0x6c] ⟹ always Content.null
  -- true  = %x74.72.75.65      ; true
  | Element.true => chars [0x74, 0x72, 0x75, 0x65] ⟹ always (Content.bool Bool.true)
  /- §4, Objects -/
  -- object = begin-object [ member *( value-separator member ) ] end-object
  | object => «begin-object» ⬝ opt (member ⬝ many («value-separator» ⬝ member)) ⬝ «end-object» ⟹ items
  -- member = string name-separator value
  | member => string ⬝ «name-separator» ⬝ value ⟹ fun (name, _, c) => (name, c)
  /- §5, Arrays -/
  -- array = begin-array [ value *( value-separator value ) ] end-array
  | array => «begin-array» ⬝ opt (value ⬝ many («value-separator» ⬝ value)) ⬝ «end-array» ⟹ items
  /- §6, Numbers -/
  -- number = [ minus ] int [ frac ] [ exp ]
  | number => opt minus ⬝ int ⬝ opt frac ⬝ opt exp ⟹ᵈ
      fun (sign, i, f, x) => sign.getD 1 * (i + f.getD 0) * (10 : Rat) ^ x.getD 0
  -- decimal-point = %x2E       ; .
  | «decimal-point» => chars [0x2E]
  -- digit1-9 = %x31-39         ; 1-9
  | «digit1-9» => range 0x31 0x39 ⟹ fun c => c.toNat - 0x30
  -- e = %x65 / %x45            ; e E
  | e => chars [0x65] // chars [0x45]
  -- exp = e [ minus / plus ] 1*DIGIT
  | exp => e ⬝ opt (minus // plus) ⬝ many1 DIGIT ⟹ fun (_, sign, ds) => sign.getD 1 * ofDigits 10 ds
  -- frac = decimal-point 1*DIGIT
  | frac => «decimal-point» ⬝ many1 DIGIT ⟹ fun (_, ds) => ofDigits 10 ds / (10 : Rat) ^ ds.length
  -- int = zero / ( digit1-9 *DIGIT )
  | int => zero // («digit1-9» ⬝ many DIGIT) ⟹ fun (d, ds) => ofDigits 10 (d :: ds)
  -- minus = %x2D               ; -
  | minus => chars [0x2D] ⟹ always (-1)
  -- plus = %x2B                ; +
  | plus => chars [0x2B] ⟹ always 1
  -- zero = %x30                ; 0
  | zero => chars [0x30] ⟹ always 0
  /- §7, Strings -/
  -- string = quotation-mark *char quotation-mark
  | string => «quotation-mark» ⬝ many char ⬝ «quotation-mark» ⟹ fun (_, units, _) => units.flatten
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
  | char => unescaped ⟹ utf16 //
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
  | escape => chars [0x5C]
  -- quotation-mark = %x22      ; "
  | «quotation-mark» => chars [0x22]
  -- unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
  | unescaped => range 0x20 0x21 // range 0x23 0x5B // range 0x5D 0x10FFFF
  /- RFC 5234, appendix B.1, Core Rules -/
  -- DIGIT = %x30-39            ; 0-9
  | DIGIT => range 0x30 0x39 ⟹ fun c => c.toNat - 0x30
  -- HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
  | HEXDIG => DIGIT // quoted 'A' ⟹ always 10 // quoted 'B' ⟹ always 11 // quoted 'C' ⟹ always 12 //
      quoted 'D' ⟹ always 13 // quoted 'E' ⟹ always 14 // quoted 'F' ⟹ always 15
  /- Every other element is not the name of a rule, and stands for itself. A rule that had been forgotten above could
  not hide here: its name would stand for itself only, so that no text would match it, and the theorem `erase_rule`
  (`JsonSpec.Proofs.Rfc8259`), which compares every rule with `JsonSpec.Related.Abnf`, would fail. -/
  | a => a

/-! ## What the notation means -/

/-- `Matches a cs m`: the text `cs` matches the element `a`, and then means `m`. -/
inductive Matches : {α : Type} → Element α → List Char → α → Prop
  /-- The name of a rule matches what its definition matches, and means the same. (An element that is not the name
  of a rule is its own definition, so that for it this clause says nothing.) -/
  | rule {α : Type} {a : Element α} {cs : List Char} {m : α} (h : Matches (definition a) cs m) : Matches a cs m
  /-- Codes match the characters that have exactly these codes. -/
  | chars {codes : List Nat} {cs : List Char} (h : cs.map Char.toNat = codes) : Matches (.chars codes) cs ()
  /-- A range matches one character whose code it contains. -/
  | range {first last : Nat} {c : Char} (h₁ : first ≤ c.toNat) (h₂ : c.toNat ≤ last) :
      Matches (.range first last) [c] c
  /-- A quoted letter matches either of its cases: "ABNF strings are case insensitive" (RFC 5234 §2.3).
  `Char.toLower` changes only the letters `A` to `Z`. -/
  | quoted {c d : Char} (h : d.toLower = c.toLower) : Matches (.quoted c) [d] ()
  /-- Concatenation: a text of the first element followed by one of the second. -/
  | concat {α β : Type} {a : Element α} {b : Element β} {cs ds : List Char} {x : α} {y : β}
      (h₁ : Matches a cs x) (h₂ : Matches b ds y) : Matches (.concat a b) (cs ++ ds) (x, y)
  /-- The first alternative. -/
  | altLeft {α : Type} {a b : Element α} {cs : List Char} {x : α} (h : Matches a cs x) : Matches (.alt a b) cs x
  /-- The second alternative. -/
  | altRight {α : Type} {a b : Element α} {cs : List Char} {x : α} (h : Matches b cs x) : Matches (.alt a b) cs x
  /-- No repetition. -/
  | manyNil {α : Type} {a : Element α} : Matches (.many a) [] []
  /-- One repetition followed by any number of others. -/
  | manyCons {α : Type} {a : Element α} {cs ds : List Char} {x : α} {xs : List α}
      (h₁ : Matches a cs x) (h₂ : Matches (.many a) ds xs) : Matches (.many a) (cs ++ ds) (x :: xs)
  /-- The optional element is absent. -/
  | optNone {α : Type} {a : Element α} : Matches (.opt a) [] none
  /-- The optional element is present. -/
  | optSome {α : Type} {a : Element α} {cs : List Char} {x : α} (h : Matches a cs x) :
      Matches (.opt a) cs (some x)
  /-- A meaning attached by `⟹`. -/
  | means {α β : Type} {a : Element α} {f : α → β} {cs : List Char} {x : α} (h : Matches a cs x) :
      Matches (.means a f) cs (f x)
  /-- A meaning attached by `⟹ᵈ`: the decimal `d` is the number `f x`. There is at most one such decimal
  (`Decimal.toRat_inj`). -/
  | meansDecimal {α : Type} {a : Element α} {f : α → Rat} {cs : List Char} {x : α} {d : Decimal}
      (h : Matches a cs x) (hd : d.toRat = f x) : Matches (.meansDecimal a f) cs d

end JsonSpec.Rfc8259

/-! ## JSON texts -/

namespace JsonSpec

/-- `JsonText cs c`: the text `cs` is a JSON text, and says `c`. -/
def JsonText (cs : List Char) (c : Content) : Prop := Rfc8259.Matches .«JSON-text» cs c

/-- The text `cs` is a JSON text: it says something. -/
def IsJsonText (cs : List Char) : Prop := ∃ c, JsonText cs c

end JsonSpec
