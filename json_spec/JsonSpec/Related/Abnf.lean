/-
# The grammar of RFC 8259, transcribed

RFC 8259 (Request for Comments 8259) writes the grammar of JSON in Augmented Backus–Naur Form
(ABNF), the notation defined in RFC 5234: "The grammatical rules in this document are to be
interpreted as described in [RFC5234]." (§1.1) This file transcribes that grammar literally, as
data, so that it can be compared with the RFC line by line:

* `Rule` lists the names of the rules, spelt as in the RFC;
* `Element` is the part of the ABNF notation that the RFC uses;
* `definition` gives the right-hand side of each rule, in the order of the RFC, each with the line
  of the RFC beside it;
* `Matches` says which texts an element matches, as RFC 5234 prescribes.

Nothing here refers to the relations of `JsonSpec.Spec.Grammar`, which also say what texts mean. That
those relations admit exactly the texts of the grammar below is the theorem
`JsonSpec.isJsonText_iff_abnf` of `JsonSpec.Proofs.AbnfEquiv`. A reader who has compared this file with
the RFC therefore need not compare the constructors of `ValueText` with it in order to know which
texts they admit (what the texts say is another matter; see `JsonSpec.Spec.Grammar`).

Two remarks on the comparison.

* The range `%x5D-10FFFF` of the rule `unescaped` nominally includes the surrogate code points
  `D800` to `DFFF`. The terminal symbols here are of type `Char`, the Unicode scalar values, which
  exclude them. A surrogate code point has no encoding in UTF-8 (the 8-bit Unicode Transformation
  Format, RFC 3629), so no text in that encoding contains one.
* The errata that propose changes to the rules are not applied: 5318 (which would remove `/` from
  `unescaped`; see `JsonSpec.Spec.Chars` for the reasons) and 7650 (which would rename `char`, since
  RFC 5234 already has a rule `CHAR` and rule names are case-insensitive). Erratum 7383 changes only
  the case of hexadecimal digits in the notation.
-/
module

@[expose] public section

namespace JsonSpec.Abnf

/-- The names of the rules of RFC 8259, in its order, followed by the two core rules of RFC 5234
(appendix B.1) that it uses. -/
inductive Rule where
  -- §2, JSON Grammar
  | «JSON-text»
  | «begin-array» | «begin-object» | «end-array» | «end-object»
  | «name-separator» | «value-separator»
  | ws
  -- §3, Values
  | value | false | null | true
  -- §4, Objects
  | object | member
  -- §5, Arrays
  | array
  -- §6, Numbers
  | number | «decimal-point» | «digit1-9» | e | exp | frac | int | minus | plus | zero
  -- §7, Strings
  | string | char | escape | «quotation-mark» | unescaped
  -- RFC 5234, appendix B.1
  | DIGIT | HEXDIG

/-- The elements of ABNF (RFC 5234, §2.3 and §3) that occur in RFC 8259. -/
inductive Element where
  /-- The name of a rule. -/
  | rule (r : Rule)
  /-- `%x66.61.6c`: the characters with these codes, one after the other; `%x5B` is the case of a
  single character. -/
  | chars (codes : List Nat)
  /-- `%x30-39`: one character whose code lies in the range, bounds included. -/
  | range (first last : Nat)
  /-- `"A"`: a quoted character, which stands for both its cases. -/
  | quoted (c : Char)
  /-- `a b`: concatenation, written `a ⬝ b` below. -/
  | concat (a b : Element)
  /-- `a / b`: alternatives, written `a // b` below. -/
  | alt (a b : Element)
  /-- `*a`: any number of repetitions, possibly none. -/
  | many (a : Element)
  /-- `[ a ]`: optional. -/
  | opt (a : Element)

namespace Element

instance : Coe Rule Element := ⟨rule⟩

@[inherit_doc] scoped infixr:65 " ⬝ " => Element.concat
@[inherit_doc] scoped infixr:60 " // " => Element.alt

/-- `1*a`: at least one repetition. -/
def many1 (a : Element) : Element := a ⬝ many a

/-- `4a`: exactly four repetitions. -/
def four (a : Element) : Element := a ⬝ a ⬝ a ⬝ a

end Element

section
open Rule Element

/-- The grammar of RFC 8259: the right-hand side of every rule. The comment above each line quotes
the rule as the RFC prints it, up to line breaks and spacing. Concatenation binds more tightly than
alternatives, as in ABNF. -/
def definition : Rule → Element
  /- §2, JSON Grammar -/
  -- JSON-text = ws value ws
  | «JSON-text» => ws ⬝ value ⬝ ws
  -- begin-array     = ws %x5B ws  ; [ left square bracket
  | «begin-array» => ws ⬝ chars [0x5B] ⬝ ws
  -- begin-object    = ws %x7B ws  ; { left curly bracket
  | «begin-object» => ws ⬝ chars [0x7B] ⬝ ws
  -- end-array       = ws %x5D ws  ; ] right square bracket
  | «end-array» => ws ⬝ chars [0x5D] ⬝ ws
  -- end-object      = ws %x7D ws  ; } right curly bracket
  | «end-object» => ws ⬝ chars [0x7D] ⬝ ws
  -- name-separator  = ws %x3A ws  ; : colon
  | «name-separator» => ws ⬝ chars [0x3A] ⬝ ws
  -- value-separator = ws %x2C ws  ; , comma
  | «value-separator» => ws ⬝ chars [0x2C] ⬝ ws
  -- ws = *(
  --         %x20 /              ; Space
  --         %x09 /              ; Horizontal tab
  --         %x0A /              ; Line feed or New line
  --         %x0D )              ; Carriage return
  | ws => many (chars [0x20] // chars [0x09] // chars [0x0A] // chars [0x0D])
  /- §3, Values -/
  -- value = false / null / true / object / array / number / string
  | value => false // null // true // object // array // number // string
  -- false = %x66.61.6c.73.65   ; false
  | Rule.false => chars [0x66, 0x61, 0x6c, 0x73, 0x65]
  -- null  = %x6e.75.6c.6c      ; null
  | null => chars [0x6e, 0x75, 0x6c, 0x6c]
  -- true  = %x74.72.75.65      ; true
  | Rule.true => chars [0x74, 0x72, 0x75, 0x65]
  /- §4, Objects -/
  -- object = begin-object [ member *( value-separator member ) ] end-object
  | object => «begin-object» ⬝ opt (member ⬝ many («value-separator» ⬝ member)) ⬝ «end-object»
  -- member = string name-separator value
  | member => string ⬝ «name-separator» ⬝ value
  /- §5, Arrays -/
  -- array = begin-array [ value *( value-separator value ) ] end-array
  | array => «begin-array» ⬝ opt (value ⬝ many («value-separator» ⬝ value)) ⬝ «end-array»
  /- §6, Numbers -/
  -- number = [ minus ] int [ frac ] [ exp ]
  | number => opt minus ⬝ int ⬝ opt frac ⬝ opt exp
  -- decimal-point = %x2E       ; .
  | «decimal-point» => chars [0x2E]
  -- digit1-9 = %x31-39         ; 1-9
  | «digit1-9» => range 0x31 0x39
  -- e = %x65 / %x45            ; e E
  | e => chars [0x65] // chars [0x45]
  -- exp = e [ minus / plus ] 1*DIGIT
  | exp => e ⬝ opt (minus // plus) ⬝ many1 DIGIT
  -- frac = decimal-point 1*DIGIT
  | frac => «decimal-point» ⬝ many1 DIGIT
  -- int = zero / ( digit1-9 *DIGIT )
  | int => zero // («digit1-9» ⬝ many DIGIT)
  -- minus = %x2D               ; -
  | minus => chars [0x2D]
  -- plus = %x2B                ; +
  | plus => chars [0x2B]
  -- zero = %x30                ; 0
  | zero => chars [0x30]
  /- §7, Strings -/
  -- string = quotation-mark *char quotation-mark
  | string => «quotation-mark» ⬝ many char ⬝ «quotation-mark»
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
  | char => unescaped //
      escape ⬝ (
        chars [0x22] //
        chars [0x5C] //
        chars [0x2F] //
        chars [0x62] //
        chars [0x66] //
        chars [0x6E] //
        chars [0x72] //
        chars [0x74] //
        chars [0x75] ⬝ four HEXDIG)
  -- escape = %x5C              ; \
  | escape => chars [0x5C]
  -- quotation-mark = %x22      ; "
  | «quotation-mark» => chars [0x22]
  -- unescaped = %x20-21 / %x23-5B / %x5D-10FFFF
  | unescaped => range 0x20 0x21 // range 0x23 0x5B // range 0x5D 0x10FFFF
  /- RFC 5234, appendix B.1, Core Rules -/
  -- DIGIT = %x30-39            ; 0-9
  | DIGIT => range 0x30 0x39
  -- HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"
  | HEXDIG => DIGIT // quoted 'A' // quoted 'B' // quoted 'C' // quoted 'D' // quoted 'E' //
      quoted 'F'

end

/-- `Matches a cs`: the text `cs` is matched by the element `a`, the rules being those of
`definition`. This is the meaning that RFC 5234 gives to the notation; a proof of
`Matches (.rule r) cs` is a derivation of `cs` from the rule `r`. -/
inductive Matches : Element → List Char → Prop
  /-- A rule name matches what the right-hand side of the rule matches. -/
  | rule {r : Rule} {cs : List Char} (h : Matches (definition r) cs) : Matches (.rule r) cs
  /-- Terminal values match the characters with exactly those codes. -/
  | chars {codes : List Nat} {cs : List Char} (h : cs.map Char.toNat = codes) :
      Matches (.chars codes) cs
  /-- A range matches one character whose code it contains. -/
  | range {first last : Nat} {c : Char} (h₁ : first ≤ c.toNat) (h₂ : c.toNat ≤ last) :
      Matches (.range first last) [c]
  /-- A quoted character matches either of its cases: "ABNF strings are case insensitive"
  (RFC 5234 §2.3). -/
  | quoted {c d : Char} (h : d.toLower = c.toLower) : Matches (.quoted c) [d]
  /-- Concatenation. -/
  | concat {a b : Element} {cs ds : List Char} (h₁ : Matches a cs) (h₂ : Matches b ds) :
      Matches (.concat a b) (cs ++ ds)
  /-- The first alternative. -/
  | altLeft {a b : Element} {cs : List Char} (h : Matches a cs) : Matches (.alt a b) cs
  /-- The second alternative. -/
  | altRight {a b : Element} {cs : List Char} (h : Matches b cs) : Matches (.alt a b) cs
  /-- No repetition. -/
  | manyNil {a : Element} : Matches (.many a) []
  /-- One repetition followed by any number of others. -/
  | manyCons {a : Element} {cs ds : List Char} (h₁ : Matches a cs) (h₂ : Matches (.many a) ds) :
      Matches (.many a) (cs ++ ds)
  /-- The optional element is absent. -/
  | optNone {a : Element} : Matches (.opt a) []
  /-- The optional element is present. -/
  | optSome {a : Element} {cs : List Char} (h : Matches a cs) : Matches (.opt a) cs

end JsonSpec.Abnf
