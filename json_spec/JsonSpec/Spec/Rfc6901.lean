/-
# JSON Pointer: the grammar of RFC 6901, and what a pointer refers to

RFC 6901 (Request for Comments 6901, "JavaScript Object Notation (JSON) Pointer") "defines a string syntax for
identifying a specific value within a JavaScript Object Notation (JSON) document" (Abstract). This file contains its
grammar (§3 and §4), line by line, with the meaning of each rule beside it, and its evaluation (§4) on what a JSON text
says, a `Content`. It is the text to compare with the RFC. The grammar is written in the notation of ABNF of
`JsonSpec.Spec.Rfc5234`, the same as that of RFC 8259 (`JsonSpec.Spec.Rfc8259`).

The rules of the RFC quoted here are Code Components of RFC 6901. Copyright (c) 2013 IETF Trust and the persons identified
as the document authors. All rights reserved. Redistribution and use in source and binary forms, with or without
modification, is permitted pursuant to, and subject to the license terms contained in, the Revised BSD License set forth in
Section 4.c of the IETF Trust's Legal Provisions Relating to IETF Documents (https://trustee.ietf.org/license-info), which
in their version of 2013 named it the Simplified BSD License; the text is in `LICENSES/IETF-Revised-BSD.txt` at the root of
the repository.

**How to read it.** There are four parts.

* `Rule` lists the names of the five rules, each with the type of what it means, and `definition` gives each rule, with
  the RFC quoted in the comment above it, up to line breaks and spacing. A pointer means the list of its reference
  tokens, decoded: `~0` means `~`, and `~1` means `/`. `JsonPointer cs ts` states that the text `cs` is a JSON Pointer
  with the decoded tokens `ts`.
* `encode` and `decode` are what the prose of §3 and §4 says about the escapes: "'~' needs to be encoded as '~0' and '/'
  needs to be encoded as '~1'" (§3); a token is decoded "by first transforming any occurrence of the sequence '~1' to
  '/', and then transforming any occurrence of the sequence '~0' to '~'" (§4). The meanings in the grammar do not use
  them. That the two say the same is proved (`Rfc6901.jsonPointer_iff`, `Rfc6901.decode_of_matches`).
* `Step` and `Evaluates` are the evaluation of §4: what a token, and a list of tokens, refers to in a content.
* `NonUniqueNames` is the one choice that is left open, by §4 itself: what is done when the name of a token is not
  unique in an object. The RFC says that "evaluation fails"; an implementation may declare that it takes the first or
  the last member of that name instead.

Besides these a reader needs the type `Content` of what a JSON text says (`JsonSpec.Spec.Content`), and the function
`characters` (`JsonSpec.Spec.Utf16`), which gives the code points of a string of UTF-16 code units, with each lone
surrogate marked.

**Texts.** "A JSON Pointer is a Unicode string" and "JSON Pointers are specified in characters, not as bytes" (§3). A
pointer is here a sequence of `Char`, the Unicode scalar values, as a JSON text is (`JsonSpec.Spec.Rfc8259`). The range
`%x7F-10FFFF` of the rule `unescaped` includes the numbers D800 to DFFF of the surrogates, which are not characters;
so a pointer with a lone surrogate cannot be stated here. The JSON string `"/\uD800"` is a JSON text, but no pointer.

**Names.** A JSON text says the names of an object as UTF-16 code units, a lone surrogate included (`Content`). "The
member name is equal to the token if it has the same number of Unicode characters as the token and their code points
are byte-by-byte equal. No Unicode character normalization is performed." (§4) So a name is equal to a token if its
`characters` are those of the token. A name with a lone surrogate is equal to no token.

**Arrays.** A token refers to an element of an array if it is an `array-index`: "0", or digits without a "0" in front.
"-" refers to "the (nonexistent) member after the last array element" (§4), and so to nothing, like a number beyond the
last element and every other token.

**What is not here.** §5 (a pointer written in a JSON string) is a matter of JSON strings: the JSON text of the string
says the pointer, by RFC 8259. §6 (a pointer in a URI fragment, encoded in UTF-8 and percent-encoded) is not
formalised. §7 leaves the handling of errors to applications; here an evaluation ends in a value or in one of two
errors, `Result.nonexistent` and `Result.nonUnique`, and a text that is not a pointer is the third (`IsJsonPointer`).
`RFC6901-COVERAGE.md` goes through the RFC statement by statement.

**What is proved about it** (`JsonSpec.Proofs.Rfc6901`): the texts of the grammar are exactly the encoded tokens, each
behind a `/` (`Rfc6901.jsonPointer_iff`), so that every list of tokens has exactly one text; the decoding of §4 gives
the meaning of a token (`Rfc6901.decode_of_matches`); an `array-index` is the decimal numeral of a number
(`Rfc6901.arrayIndex_iff`); and an evaluation has exactly one result (`Rfc6901.evaluate_iff`).

**No second transcription.** Unlike RFC 8259, whose grammar is transcribed a second time without meanings
(`JsonSpec.Related.Abnf`) as a check on the first, RFC 6901 has no such separate transcription. Its grammar is checked
instead against the prose of the RFC, `text`, `encode` and `decode` above (`Rfc6901.jsonPointer_iff`,
`Rfc6901.decode_of_matches`), and the rule `array-index` against `toString` (`Rfc6901.arrayIndex_iff`).
-/
module

public import JsonSpec.Spec.Rfc8259

@[expose] public section

namespace JsonSpec.Rfc6901

/-! ## The grammar -/

/-- The names of the rules of RFC 6901, each with the type of what it means: a pointer means its decoded reference
tokens, a token its characters, and an array index its number. -/
inductive Rule : Type → Type
  | «json-pointer» : Rule (List (List Char))
  | «reference-token» : Rule (List Char)
  | unescaped : Rule Char
  | escaped : Rule Char
  | «array-index» : Rule Nat

/-- An element of ABNF (`Rfc5234.Element`) in which the names of rules are those of RFC 6901. -/
abbrev Element : Type → Type 1 := Rfc5234.Element Rule

namespace Element

/-! The name of each rule, as an element, written as in the RFC. -/

@[match_pattern, reducible] def «json-pointer» : Element (List (List Char)) := .rule .«json-pointer»
@[match_pattern, reducible] def «reference-token» : Element (List Char) := .rule .«reference-token»
@[match_pattern, reducible] def unescaped : Element Char := .rule .unescaped
@[match_pattern, reducible] def escaped : Element Char := .rule .escaped
@[match_pattern, reducible] def «array-index» : Element Nat := .rule .«array-index»

end Element

open Rfc5234.Element in
open Element in
open Rfc8259 (always ofDigits) in
/-- The grammar of RFC 6901: the right-hand side of every rule, and what it means. As in ABNF, concatenation binds more
tightly than alternatives; `⟹` stands between the two. -/
def definition : (α : Type) → Rule α → Element α
  /- §3, Syntax -/
  -- json-pointer    = *( "/" reference-token )
  | _, .«json-pointer» => many (quoted '/' ⬝ «reference-token» ⟹ fun (_, t) => t)
  -- reference-token = *( unescaped / escaped )
  | _, .«reference-token» => many (unescaped // escaped)
  -- unescaped       = %x00-2E / %x30-7D / %x7F-10FFFF
  --    ; %x2F ('/') and %x7E ('~') are excluded from 'unescaped'
  | _, .unescaped => range 0x00 0x2E // range 0x30 0x7D // range 0x7F 0x10FFFF
  -- escaped         = "~" ( "0" / "1" )
  --   ; representing '~' and '/', respectively
  | _, .escaped => quoted '~' ⬝ (quoted '0' ⟹ always '~' // quoted '1' ⟹ always '/') ⟹ fun (_, c) => c
  /- §4, Evaluation -/
  -- array-index = %x30 / ( %x31-39 *(%x30-39) )
  --               ; "0", or digits without a leading "0"
  | _, .«array-index» => chars [0x30] ⟹ always 0 //
      range 0x31 0x39 ⬝ many (range 0x30 0x39) ⟹ fun (d, ds) => ofDigits 10 ((d :: ds).map fun c => c.toNat - 0x30)

/-- `Matches a cs m`: the text `cs` matches the element `a`, and then means `m`, as `Rfc5234.Matches` says with the
rules above. -/
abbrev Matches {α : Type} (a : Element α) (cs : List Char) (m : α) : Prop := Rfc5234.Matches definition a cs m

/- The clauses of `Rfc5234.Matches`, under the name `Matches`. -/
namespace Matches
export Rfc5234.Matches (rule chars range quoted concat altLeft altRight manyNil manyCons optNone optSome means meansDecimal)
end Matches

end JsonSpec.Rfc6901

namespace JsonSpec

/-- `JsonPointer cs ts`: the text `cs` is a JSON Pointer, and its reference tokens, decoded, are `ts`. -/
def JsonPointer (cs : List Char) (ts : List (List Char)) : Prop := Rfc6901.Matches .«json-pointer» cs ts

/-- The text `cs` is a JSON Pointer. "It is an error condition if a JSON Pointer value does not conform to this syntax"
(§3). -/
def IsJsonPointer (cs : List Char) : Prop := ∃ ts, JsonPointer cs ts

end JsonSpec

namespace JsonSpec.Rfc6901

/-! ## The escapes, as the prose says -/

/-- A token as it is written in a pointer: "'~' needs to be encoded as '~0' and '/' needs to be encoded as '~1' when
these characters appear in a reference token." (§3) -/
def encode (t : List Char) : List Char :=
  t.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]

/-- The text of a pointer with these tokens: "a sequence of zero or more reference tokens, each prefixed by a '/' (%x2F)
character" (§3). -/
def text (ts : List (List Char)) : List Char := ts.flatMap fun t => '/' :: encode t

/-- Every occurrence of the two characters `a b` replaced by `c`, from left to right. -/
def replace (a b c : Char) : List Char → List Char
  | x :: rest@(y :: rest') => if x = a ∧ y = b then c :: replace a b c rest' else x :: replace a b c rest
  | cs => cs

/-- The decoding of a token: "This is performed by first transforming any occurrence of the sequence '~1' to '/', and
then transforming any occurrence of the sequence '~0' to '~'." (§4) -/
def decode (cs : List Char) : List Char := replace '~' '0' '~' (replace '~' '1' '/' cs)

/-! ## Evaluation (§4) -/

/-- What the members of `ms` with the name of the token `t` say, in the order of the text. "The member name is equal to the
token if it has the same number of Unicode characters as the token and their code points are byte-by-byte equal. No
Unicode character normalization is performed." (§4) The code points of a name are its `characters`; a lone surrogate
(`none`) is equal to no character of a token. -/
def named (t : List Char) (ms : List (List UInt16 × Content)) : List Content :=
  (ms.filter fun m => characters m.1 = t.map some).map (·.2)

/-- What a token refers to, or why it refers to nothing. -/
inductive Result where
  /-- this value -/
  | value (c : Content)
  /-- "A pointer that references a nonexistent value" (§7): a name that the object does not have, a number beyond the last
  element of an array, "-", any other token in an array, or any token in a value that is neither an object nor an
  array -/
  | nonexistent
  /-- "If a referenced member name is not unique in an object, the member that is referenced is undefined, and evaluation
  fails" (§4) -/
  | nonUnique

/-- **The declared choice for names that are not unique.** RFC 6901 says: "If a referenced member name is not unique in
an object, the member that is referenced is undefined, and evaluation fails (see below)." (§4) That is `fail`. Software
that reads JSON texts often keeps the first or the last member of a name (RFC 8259 §4; `JsonSpec.RepeatedNames`), and
then evaluates pointers in what it has kept. An implementation that does so declares `first` or `last`. In an object
whose names are distinct the choice makes no difference. -/
inductive NonUniqueNames where
  /-- evaluation fails, as the RFC says -/
  | fail
  /-- the first member of the name is referred to; the RFC does not provide for it -/
  | first
  /-- the last member of the name is referred to; the RFC does not provide for it -/
  | last
  deriving DecidableEq, Repr

/-- What is referred to when the members of a name say `c`, `c'` and `rest`, at least two of them. -/
def NonUniqueNames.apply : NonUniqueNames → Content → Content → List Content → Result
  | .fail, _, _, _ => .nonUnique
  | .first, c, _, _ => .value c
  | .last, _, c', rest => .value ((c' :: rest).getLast (List.cons_ne_nil _ _))

/-- `Step n c t r`: the token `t`, decoded, applied to the value `c`, gives `r`, with the choice `n` for names that are not
unique. "The reference token then modifies which value is referenced according to the following scheme" (§4): -/
inductive Step (n : NonUniqueNames) : Content → List Char → Result → Prop
  /-- "If the currently referenced value is a JSON object, the new referenced value is the object member with the name
  identified by the reference token." -/
  | member {ms : List (List UInt16 × Content)} {t : List Char} {c : Content} (h : named t ms = [c]) :
      Step n (.object ms) t (.value c)
  /-- An object without a member of that name: nothing is referred to. -/
  | noMember {ms : List (List UInt16 × Content)} {t : List Char} (h : named t ms = []) :
      Step n (.object ms) t .nonexistent
  /-- "If a referenced member name is not unique in an object, the member that is referenced is undefined, and evaluation
  fails" (§4); unless another choice is declared. -/
  | nonUnique {ms : List (List UInt16 × Content)} {t : List Char} {c c' : Content} {rest : List Content}
      (h : named t ms = c :: c' :: rest) : Step n (.object ms) t (n.apply c c' rest)
  /-- "If the currently referenced value is a JSON array, the reference token MUST contain either: characters comprised of
  digits (see ABNF below; note that leading zeros are not allowed) that represent an unsigned base-10 integer value,
  making the new referenced value the array element with the zero-based index identified by the token" -/
  | element {es : List Content} {t : List Char} {i : Nat} {c : Content} (h : Matches .«array-index» t i)
      (hc : es[i]? = some c) : Step n (.array es) t (.value c)
  /-- An index beyond the last element: nothing is referred to. -/
  | pastEnd {es : List Content} {t : List Char} {i : Nat} (h : Matches .«array-index» t i) (hc : es.length ≤ i) :
      Step n (.array es) t .nonexistent
  /-- "or exactly the single character "-", making the new referenced value the (nonexistent) member after the last array
  element." "Note that the use of the "-" character to index an array will always result in such an error condition
  because by definition it refers to a nonexistent array element." So `-` refers to nothing in every array, the empty one
  included, and its result is the same `nonexistent` as that of an index past the end: what an application such as JSON
  Patch makes of `-` is outside this RFC ("applications of JSON Pointer need to specify how that character is to be
  handled"). -/
  | afterLast {es : List Content} : Step n (.array es) ['-'] .nonexistent
  /-- Any other token in an array: "For example, if an array is referenced with a non-numeric token, an error condition
  will be raised." -/
  | notIndex {es : List Content} {t : List Char} (h : ∀ i, ¬ Matches .«array-index» t i) (h' : t ≠ ['-']) :
      Step n (.array es) t .nonexistent
  /-- A value that is neither an object nor an array has no part that a token could refer to: "Implementations will
  evaluate each reference token against the document's contents and will raise an error condition if it fails to resolve
  a concrete value for any of the JSON pointer's reference tokens." -/
  | scalar {c : Content} {t : List Char} (h : ∀ es, c ≠ .array es) (h' : ∀ ms, c ≠ .object ms) :
      Step n c t .nonexistent

/-- `Evaluates n c ts r`: the decoded tokens `ts`, applied to the value `c` one after the other, give `r`. "Evaluation of a
JSON Pointer begins with a reference to the root value of a JSON document and completes with a reference to some value
within the document. Each reference token in the JSON Pointer is evaluated sequentially." (§4) "Any error condition for
which a specific action is not defined by the JSON Pointer application results in termination of evaluation." (§4) -/
inductive Evaluates (n : NonUniqueNames) : Content → List (List Char) → Result → Prop
  /-- No token: the root value itself. -/
  | nil {c : Content} : Evaluates n c [] (.value c)
  /-- A token that refers to a value, and the rest applied to that value. -/
  | cons {c c' : Content} {t : List Char} {ts : List (List Char)} {r : Result} (h : Step n c t (.value c'))
      (h' : Evaluates n c' ts r) : Evaluates n c (t :: ts) r
  /-- A token that refers to nothing: evaluation ends there. -/
  | stop {c : Content} {t : List Char} {ts : List (List Char)} {r : Result} (h : Step n c t r)
      (hr : ∀ c', r ≠ .value c') : Evaluates n c (t :: ts) r

end JsonSpec.Rfc6901

namespace JsonSpec

/-- `PointerRefers n cs c r`: the text `cs` is a JSON Pointer, and evaluated in a JSON document that says `c` it gives `r`,
with the choice `n` for names that are not unique. -/
def PointerRefers (n : Rfc6901.NonUniqueNames) (cs : List Char) (c : Content) (r : Rfc6901.Result) : Prop :=
  ∃ ts, JsonPointer cs ts ∧ Rfc6901.Evaluates n c ts r

/-- `PointerRefersRfc cs c r`: the same as the RFC says it, with no declared choice: where a name is not unique, evaluation
fails (`Rfc6901.NonUniqueNames.fail`). -/
abbrev PointerRefersRfc (cs : List Char) (c : Content) (r : Rfc6901.Result) : Prop :=
  PointerRefers .fail cs c r

end JsonSpec
