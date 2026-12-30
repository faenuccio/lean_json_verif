/-
# The notation of ABNF (RFC 5234), with meanings

RFC 8259 (Request for Comments 8259) and RFC 6901 write their grammars in Augmented Backus–Naur Form (ABNF), defined
in RFC 5234: "The grammatical rules in this document are to be interpreted as described in [RFC5234]." (RFC 8259
§1.1); "This specification expresses normative syntax rules using Augmented Backus-Naur Form (ABNF) [RFC5234]
notation." (RFC 6901 §2). This file is the one reading of that notation on which both grammars rest
(`JsonSpec.Spec.Rfc8259`, `JsonSpec.Spec.Rfc6901`).

**How to read it.** There are two parts.

* `Element R` is the notation: the forms of ABNF that the two RFCs use, and the names of the rules of a grammar, which
  are given by the type family `R`. A name of a rule `r : R α`, and every element of type `Element R α`, means
  something of type `α`. Two forms are added to ABNF, which attach a meaning (`⟹` and `⟹ᵈ`). They do not change
  which texts match.
* `Matches definition a cs m` is what the notation means: which texts `cs` match an element `a`, as RFC 5234
  prescribes, and with what meaning `m`, where `definition` gives the right-hand side of each rule. It has one or two
  clauses for each form.

The quotations are from RFC 5234, up to line breaks and spacing. A text is a sequence of `Char`, the Unicode scalar
values: "In ABNF, a character is merely a non-negative integer. In certain contexts, a specific mapping (encoding) of
values into a character set (such as ASCII) will be specified." (§2.3). The two RFCs specify their texts in
characters, and the code of a character is its number.

**What is not here.** The forms that neither RFC uses: incremental alternatives `=/` (§3.3), bounded repetition
`<a>*<b>` other than `*`, `1*` and `4` (§3.6, §3.7), binary and decimal values `%b`, `%d` (§2.3), and prose values
`<...>` (§4). A grouping `( … )` (§3.5) is written with the parentheses of Lean, and a comment (§3.9) as a comment.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec.Rfc5234

/-- An element of ABNF (RFC 5234, §2.3, §3 and §4). `Element R α` is an element whose texts mean something of type
`α`; the type `Unit` is for elements that mean nothing by themselves, such as a comma. The names of the rules of a
grammar are those of `R`: a name `r : R α` means something of type `α`. -/
inductive Element (R : Type → Type) : Type → Type 1
  /-- The name of a rule. "A rule can define a simple, ordered string of values […] by listing a sequence of rule
  names." (§3.1) -/
  | rule {α : Type} (r : R α) : Element R α
  /-- `%x66.61.6c`: the characters with these codes, one after the other; `%x5B` is the case of a single one. "A
  concatenated string of such values is specified compactly, using a period (".") to indicate a separation of
  characters within that value." (§2.3) -/
  | chars (codes : List Nat) : Element R Unit
  /-- `%x30-39`: one character whose code lies in the range, bounds included. It means that character. "A range of
  alternative numeric values can be specified compactly, using a dash ("-") to indicate the range of alternative
  values." (§3.4) -/
  | range (first last : Nat) : Element R Char
  /-- `"A"`: a quoted character, which stands for both its cases. "ABNF strings are case insensitive and the character
  set for these strings is US-ASCII." (§2.3) Both RFCs quote single characters only. -/
  | quoted (c : Char) : Element R Unit
  /-- `a b`: concatenation, written `a ⬝ b` here. It means the pair of what the two mean. Three elements `a ⬝ b ⬝ c`
  are `a ⬝ (b ⬝ c)` and mean the pair `(x, (y, z))`, which Lean also writes `(x, y, z)`; likewise for more. (§3.1) -/
  | concat {α β : Type} (a : Element R α) (b : Element R β) : Element R (α × β)
  /-- `a / b`: alternatives, written `a // b` here. "Elements separated by a forward slash ("/") are alternatives."
  (§3.2) -/
  | alt {α : Type} (a b : Element R α) : Element R α
  /-- `*a`: any number of repetitions, possibly none. It means the list of what they mean. "*<element> allows any
  number, including zero" (§3.6) -/
  | many {α : Type} (a : Element R α) : Element R (List α)
  /-- `[ a ]`: optional. It means `none` if it is absent. "Square brackets enclose an optional element sequence"
  (§3.8) -/
  | opt {α : Type} (a : Element R α) : Element R (Option α)
  /- The two forms that attach a meaning. -/
  /-- `a ⟹ f`: the texts of `a`. Where `a` means `x`, this means `f x`. -/
  | means {α β : Type} (a : Element R α) (f : α → β) : Element R β
  /-- `a ⟹ᵈ f`: the texts of `a`. Where `a` means `x`, this means the decimal that is equal to the number `f x`. -/
  | meansDecimal {α : Type} (a : Element R α) (f : α → Rat) : Element R Decimal

namespace Element

@[inherit_doc] scoped infixr:65 " ⬝ " => concat
@[inherit_doc] scoped infixl:62 " ⟹ " => means
@[inherit_doc] scoped infixl:62 " ⟹ᵈ " => meansDecimal
@[inherit_doc] scoped infixr:60 " // " => alt

/-- `1*a`: at least one repetition. It means the list of what the repetitions mean. "1*<element> requires at least
one" (§3.6) -/
def many1 {R : Type → Type} {α : Type} (a : Element R α) : Element R (List α) := a ⬝ many a ⟹ fun (x, xs) => x :: xs

/-- `4a`: exactly four repetitions. It means the list of what they mean. "<n>element is equivalent to <n>*<n>element.
That is, exactly <n> occurrences of <element>." (§3.7) -/
def four {R : Type → Type} {α : Type} (a : Element R α) : Element R (List α) :=
  a ⬝ a ⬝ a ⬝ a ⟹ fun (x, y, z, w) => [x, y, z, w]

end Element

/-- `Matches definition a cs m`: the text `cs` matches the element `a`, and then means `m`; `definition α r` is the
right-hand side of the rule `r`. -/
inductive Matches {R : Type → Type} (definition : (α : Type) → R α → Element R α) :
    {α : Type} → Element R α → List Char → α → Prop
  /-- The name of a rule matches what its definition matches, and means the same. -/
  | rule {α : Type} {r : R α} {cs : List Char} {m : α} (h : Matches definition (definition α r) cs m) :
      Matches definition (.rule r) cs m
  /-- Codes match the characters that have exactly these codes. -/
  | chars {codes : List Nat} {cs : List Char} (h : cs.map Char.toNat = codes) : Matches definition (.chars codes) cs ()
  /-- A range matches one character whose code it contains. -/
  | range {first last : Nat} {c : Char} (h₁ : first ≤ c.toNat) (h₂ : c.toNat ≤ last) :
      Matches definition (.range first last) [c] c
  /-- A quoted letter matches either of its cases: "ABNF strings are case insensitive" (§2.3). `Char.toLower` changes
  only the letters `A` to `Z`. -/
  | quoted {c d : Char} (h : d.toLower = c.toLower) : Matches definition (.quoted c) [d] ()
  /-- Concatenation: a text of the first element followed by one of the second. -/
  | concat {α β : Type} {a : Element R α} {b : Element R β} {cs ds : List Char} {x : α} {y : β}
      (h₁ : Matches definition a cs x) (h₂ : Matches definition b ds y) :
      Matches definition (.concat a b) (cs ++ ds) (x, y)
  /-- The first alternative. -/
  | altLeft {α : Type} {a b : Element R α} {cs : List Char} {x : α} (h : Matches definition a cs x) :
      Matches definition (.alt a b) cs x
  /-- The second alternative. -/
  | altRight {α : Type} {a b : Element R α} {cs : List Char} {x : α} (h : Matches definition b cs x) :
      Matches definition (.alt a b) cs x
  /-- No repetition. -/
  | manyNil {α : Type} {a : Element R α} : Matches definition (.many a) [] []
  /-- One repetition followed by any number of others. -/
  | manyCons {α : Type} {a : Element R α} {cs ds : List Char} {x : α} {xs : List α}
      (h₁ : Matches definition a cs x) (h₂ : Matches definition (.many a) ds xs) :
      Matches definition (.many a) (cs ++ ds) (x :: xs)
  /-- The optional element is absent. -/
  | optNone {α : Type} {a : Element R α} : Matches definition (.opt a) [] none
  /-- The optional element is present. -/
  | optSome {α : Type} {a : Element R α} {cs : List Char} {x : α} (h : Matches definition a cs x) :
      Matches definition (.opt a) cs (some x)
  /-- A meaning attached by `⟹`. -/
  | means {α β : Type} {a : Element R α} {f : α → β} {cs : List Char} {x : α} (h : Matches definition a cs x) :
      Matches definition (.means a f) cs (f x)
  /-- A meaning attached by `⟹ᵈ`: the decimal `d` is the number `f x`. There is at most one such decimal
  (`Decimal.toRat_inj`). -/
  | meansDecimal {α : Type} {a : Element R α} {f : α → Rat} {cs : List Char} {x : α} {d : Decimal}
      (h : Matches definition a cs x) (hd : d.toRat = f x) : Matches definition (.meansDecimal a f) cs d

end JsonSpec.Rfc5234
