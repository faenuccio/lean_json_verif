/-
# A decision procedure for the grammar (RFC 8259)

`JsonLib.Grammar.Grammar` defines the JSON texts of RFC 8259 (Request for Comments 8259, whose
grammar is written in Augmented Backus–Naur Form, ABNF) as inductive relations. This file gives a
computable *checker*: a recursive-descent function over `List Char` that follows the grammar
production by production and returns the value denoted by the text, or `none`. Its soundness
(`JsonLibVerif.Grammar.Sound`) and its completeness (`JsonLibVerif.Grammar.Complete`), proved in
the package `JsonLibVerif`, make it a decision procedure for `IsJsonText`, so that a text can be
certified, or refuted, by `decide`.

Design.

* Every function is structurally recursive: on the input list, or on a fuel argument for
  `checkStringFuel` (fuel `cs.length`) and for `checkValue` (fuel `cs.length + 1`, following
  the nesting of arrays and objects), so that the kernel can evaluate the checker by reduction,
  as `decide` requires. Well-founded recursion is avoided.
* Whitespace (`ws`): `checkValue` skips the whitespace before *and after* the value, so that the
  remainder it returns never begins with whitespace; the whitespace of `begin-array = ws %x5B ws`
  and of the other bracketing productions is skipped after each bracket and separator.
* The points that the RFC leaves undetermined (see `JsonLib.Grammar.Basic`). In `strict` mode an
  unpaired UTF-16 (16-bit Unicode Transformation Format) surrogate escape and an object with
  repeated names are rejected. In `liberal` mode the checker chooses one canonical value among
  the admissible ones: an unpaired surrogate escape denotes U+FFFD, the Unicode replacement
  character `'�'`, and an object with repeated names denotes the members that are the *last*
  occurrence of their name, in textual order (`selectLast`).
* Numbers: digit runs are read greedily, so `01` is read as the `int` production `0` followed by
  the unread `1`, which the caller rejects; the denoted decimal is `Decimal.ofParts`, exactly as
  in `NumberText`.
* Literals and numbers are read without looking at what follows them, so `truex` is read as
  `true` followed by `x`, which the caller rejects. The proof of completeness therefore needs
  the side condition `Delimited` on what follows a value (nothing, whitespace, `,`, `]` or `}`).
-/
module

public import JsonLib.Grammar.Grammar
import all Init.Data.Nat.ToString

@[expose] public section

namespace Grammar

/-! ## Whitespace -/

/-- The longest whitespace prefix of a text (the production `ws`, read greedily). -/
def takeWs (cs : List Char) : List Char := cs.takeWhile (fun c => decide (IsWs c))

/-- The text without its longest whitespace prefix. -/
def skipWs (cs : List Char) : List Char := cs.dropWhile (fun c => decide (IsWs c))

/-- What may follow a value inside a JSON text: nothing, whitespace, a value separator or a
closing bracket. The checker reads literals and digit runs greedily (`1` followed by `2` is read
as `12`), so the proof of completeness assumes this side condition on the text after a value. -/
def Delimited (rest : List Char) : Prop :=
  ∀ c, rest.head? = some c → IsWs c ∨ c = ',' ∨ c = ']' ∨ c = '}'

instance : DecidablePred Delimited := fun rest =>
  match rest with
  | [] => isTrue (fun _ h => nomatch h)
  | c :: cs =>
    decidable_of_iff (IsWs c ∨ c = ',' ∨ c = ']' ∨ c = '}') <| by
      constructor
      · intro h c' hc'
        cases hc'
        exact h
      · intro h
        exact h c rfl

/-! ## Strings (RFC 8259 §7) -/

/-- Prepends the scalar value denoted by a `char` production to the result of checking the rest
of the string. -/
def consChar (c : Char) : Option (List Char × List Char) → Option (List Char × List Char)
  | some (t, rest) => some (c :: t, rest)
  | none => none

/-- The scalar value denoted by a two-character escape `\e`, if `e` is one of
`%x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74`. -/
def simpleEscape? : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\x0d'
  | 't' => some '\t'
  | _ => none

/-- An unpaired surrogate escape (§8.2): in `liberal` mode it denotes the replacement character
U+FFFD, in `strict` mode it is rejected. -/
def loneSurrogate (m : Mode) (r : Option (List Char × List Char)) :
    Option (List Char × List Char) :=
  match m with
  | .liberal => consChar '\uFFFD' r
  | .strict => none

/-- `*char quotation-mark`: checks the body of a string after its opening quotation mark and
returns the denoted scalar values together with the text after the closing quotation mark.

A `\uXXXX` escape whose value is not a surrogate denotes that scalar value; a high surrogate
escape immediately followed by a low surrogate escape denotes the scalar value of the pair (§7);
any other surrogate escape is unpaired (`loneSurrogate`).

The fuel `n` bounds the number of `char` productions read; `cs.length` suffices, since every
production and the closing quotation mark consume at least one character (`checkString`). The
recursion is on the fuel rather than on the text because, after a high surrogate escape, the
remainder is inspected for a low surrogate escape, and when none is found the recursion
continues on that same remainder, which is then no longer a structural subterm. -/
def checkStringFuel (m : Mode) : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match cs with
    | [] => none
    | '"' :: rest => some ([], rest)
    | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
      if IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d then
        if IsHighSurrogate (hex4 a b c d) then
          match rest with
          | '\\' :: 'u' :: a' :: b' :: c' :: d' :: rest' =>
            if IsHexDig a' ∧ IsHexDig b' ∧ IsHexDig c' ∧ IsHexDig d' ∧
                IsLowSurrogate (hex4 a' b' c' d') then
              consChar (Char.ofNat (surrogateVal (hex4 a b c d) (hex4 a' b' c' d')))
                (checkStringFuel m n rest')
            else loneSurrogate m (checkStringFuel m n rest)
          | _ => loneSurrogate m (checkStringFuel m n rest)
        else if IsLowSurrogate (hex4 a b c d) then loneSurrogate m (checkStringFuel m n rest)
        else consChar (Char.ofNat (hex4 a b c d)) (checkStringFuel m n rest)
      else none
    | '\\' :: e :: rest =>
      match simpleEscape? e with
      | some c => consChar c (checkStringFuel m n rest)
      | none => none
    | c :: rest => if IsUnescaped c then consChar c (checkStringFuel m n rest) else none

/-- `*char quotation-mark`: checks the body of a string after its opening quotation mark and
returns the denoted scalar values together with the text after the closing quotation mark
(`checkStringFuel` with sufficient fuel). -/
def checkString (m : Mode) (cs : List Char) : Option (List Char × List Char) :=
  checkStringFuel m cs.length cs

/-! ## Numbers (RFC 8259 §6) -/

/-- `[ minus ]`: whether the text begins with a minus sign, and the rest. -/
def checkMinus : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | cs => (false, cs)

/-- `*DIGIT`, read greedily: the digits at the head of the text, and the rest. -/
def digitRun (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (fun c => decide (IsDigit c)), cs.dropWhile (fun c => decide (IsDigit c)))

/-- `1*DIGIT`: a nonempty run of digits at the head of the text, and the rest. -/
def digits1 (cs : List Char) : Option (List Char × List Char) :=
  if (digitRun cs).1 = [] then none else some (digitRun cs)

/-- `int = zero / ( digit1-9 *DIGIT )`: the `int` production at the head of the text, and the
rest. A leading zero is an `int` by itself, so the text `01` leaves `1` unread. -/
def checkInt : List Char → Option (List Char × List Char)
  | '0' :: rest => some (['0'], rest)
  | c :: rest => if IsDigit19 c then some (c :: (digitRun rest).1, (digitRun rest).2) else none
  | [] => none

/-- `[ frac ]` with `frac = decimal-point 1*DIGIT`: the digits of the fraction part at the head
of the text (`[]` when there is none), and the rest. A decimal point must be followed by a
digit. -/
def checkFrac : List Char → Option (List Char × List Char)
  | '.' :: rest => digits1 rest
  | cs => some ([], cs)

/-- `[ exp ]` with `exp = e [ minus / plus ] 1*DIGIT`: the signed exponent at the head of the
text (`0` when there is none), and the rest. -/
def checkExp : List Char → Option (Int × List Char)
  | e :: rest =>
    if e = 'e' ∨ e = 'E' then
      match rest with
      | '+' :: rest' =>
        match digits1 rest' with
        | some (ds, r) => some ((digitsVal ds : Int), r)
        | none => none
      | '-' :: rest' =>
        match digits1 rest' with
        | some (ds, r) => some (-(digitsVal ds : Int), r)
        | none => none
      | _ =>
        match digits1 rest with
        | some (ds, r) => some ((digitsVal ds : Int), r)
        | none => none
    else some (0, e :: rest)
  | [] => some (0, [])

instance Limits.decidableWithin (b : Option Nat) (n : Nat) : Decidable (Limits.within b n) :=
  match b with
  | Option.none => isTrue (Limits.within_none n)
  | some m => decidable_of_iff (n ≤ m) Limits.within_some.symm

/-- `number = [ minus ] int [ frac ] [ exp ]` within the limits `L`: the denoted decimal
(`Decimal.ofParts`, as in `NumberText`), and the rest of the text. -/
def checkNumber (L : Limits) (cs : List Char) : Option (Decimal × List Char) :=
  match checkMinus cs with
  | (neg, cs₁) =>
    match checkInt cs₁ with
    | none => none
    | some (int, cs₂) =>
      match checkFrac cs₂ with
      | none => none
      | some (frac, cs₃) =>
        match checkExp cs₃ with
        | none => none
        | some (exp, cs₄) =>
          if Limits.within L.maxFrac frac.length ∧ (0 ≤ exp → Limits.within L.maxExp exp.toNat)
          then some (Decimal.ofParts neg int frac exp, cs₄)
          else none

/-! ## Values (RFC 8259 §3–§5) -/

/-- `value *( value-separator value )`, given a checker `val` for one value (which skips the
whitespace around it): the denoted values, and the rest of the text. The fuel bounds the number
of elements. -/
def checkElements (val : List Char → Option (Value × List Char)) :
    Nat → List Char → Option (List Value × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match val cs with
    | some (v, ',' :: rest) =>
      match checkElements val n rest with
      | some (vs, rest') => some (v :: vs, rest')
      | none => none
    | some (v, rest) => some ([v], rest)
    | none => none

/-- `member *( value-separator member )` with `member = string name-separator value`, given a
checker `val` for one value (which skips the whitespace around it): the members in textual
order, and the rest of the text. The fuel bounds the number of members. -/
def checkMembers (m : Mode) (val : List Char → Option (Value × List Char)) :
    Nat → List Char → Option (List (List Char × Value) × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: cs₁ =>
      match checkString m cs₁ with
      | some (k, cs₂) =>
        match skipWs cs₂ with
        | ':' :: cs₃ =>
          match val cs₃ with
          | some (v, ',' :: rest) =>
            match checkMembers m val n rest with
            | some (ms, rest') => some ((k, v) :: ms, rest')
            | none => none
          | some (v, rest) => some ([(k, v)], rest)
          | none => none
        | _ => none
      | none => none
    | _ => none

/-- The canonical selection of one member per name in `liberal` mode: the members that are the
last occurrence of their name, in textual order (so the last member of a repeated name wins). -/
def selectLast : List (List Char × Value) → List (List Char × Value)
  | [] => []
  | p :: ms => if p.1 ∈ names ms then selectLast ms else p :: selectLast ms

/-- The members denoted by an object whose members in textual order are `ms` (§4): in `strict`
mode `ms` itself, provided its names are pairwise distinct; in `liberal` mode `selectLast ms`. -/
def selectMembers (m : Mode) (ms : List (List Char × Value)) :
    Option (List (List Char × Value)) :=
  match m with
  | .strict => if (names ms).Nodup then some ms else none
  | .liberal => some (selectLast ms)

/-- `ws value ws`: checks a value surrounded by whitespace at the head of the text and returns
the denoted value together with the rest of the text, which does not begin with whitespace. The
fuel bounds the nesting depth and the number of elements or members of every array or object;
`cs.length + 1` always suffices.

`value = false / null / true / object / array / number / string`; the first character selects
the production, and a text beginning with any other character than `f`, `n`, `t`, `{`, `[`, `"`,
`-` or a digit is rejected by `checkNumber`. -/
def checkValue (m : Mode) (L : Limits) : Nat → List Char → Option (Value × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skipWs cs with
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, skipWs rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, skipWs rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, skipWs rest)
    | '"' :: rest =>
      match checkString m rest with
      | some (t, rest') => some (.string t, skipWs rest')
      | none => none
    | '[' :: rest =>
      match skipWs rest with
      | ']' :: rest' => some (.array [], skipWs rest')
      | cs' =>
        match checkElements (checkValue m L fuel) fuel cs' with
        | some (vs, ']' :: rest') => some (.array vs, skipWs rest')
        | _ => none
    | '{' :: rest =>
      match skipWs rest with
      | '}' :: rest' => some (.object [], skipWs rest')
      | cs' =>
        match checkMembers m (checkValue m L fuel) fuel cs' with
        | some (ms, '}' :: rest') =>
          match selectMembers m ms with
          | some ms' => some (.object ms', skipWs rest')
          | none => none
        | _ => none
    | cs' =>
      match checkNumber L cs' with
      | some (d, rest) => some (.number d, skipWs rest)
      | none => none

/-- `JSON-text = ws value ws`: the value denoted by the whole text, if it is a JSON text in mode
`m` within the limits `L`. -/
def check (m : Mode) (L : Limits) (cs : List Char) : Option Value :=
  match checkValue m L (cs.length + 1) cs with
  | some (v, []) => some v
  | _ => none

/-! ## Tests

A few texts checked at compile time by kernel reduction (`rfl`, `decide`), which also confirms
that the checker reduces without well-founded recursion. -/

section Tests

open Value

example : check .liberal Limits.none "[1, 2]".toList =
    some (.array [.number ⟨1, 0⟩, .number ⟨2, 0⟩]) := by rfl
example : check .strict Limits.none " true ".toList = some (.bool true) := by rfl
example : check .strict Limits.none "null".toList = some .null := by rfl
example : check .strict Limits.none "-1.50e-3".toList = some (.number ⟨-150, 5⟩) := by rfl
example : check .strict Limits.none "1.5e1".toList = some (.number ⟨15, 0⟩) := by rfl
example : check .strict Limits.none "1E+3".toList = some (.number ⟨1000, 0⟩) := by rfl
example : check .strict Limits.none "-0".toList = some (.number ⟨0, 0⟩) := by rfl
example : check .strict Limits.none "\"a\\\"b\\n\\u0041\"".toList =
    some (.string ['a', '"', 'b', '\n', 'A']) := by rfl
example : check .liberal Limits.none "\"\\uD834\\uDD1E\"".toList = some (.string ['𝄞']) := by rfl
example : check .strict Limits.none "\"\\uD834\\uDD1E\"".toList = some (.string ['𝄞']) := by rfl
example : check .liberal Limits.none "\"\\uD800A\"".toList = some (.string ['\uFFFD', 'A']) := by
  rfl
example : check .liberal Limits.none "\"\\uDEAD\"".toList = some (.string ['\uFFFD']) := by rfl
example : check .strict Limits.none "\"\\uD800A\"".toList = none := by rfl
example : check .strict Limits.none "\"\\uDEAD\"".toList = none := by rfl
example : check .strict Limits.none "{\"a\":1,\"a\":2}".toList = none := by rfl
example : check .liberal Limits.none "{\"a\":1,\"a\":2}".toList =
    some (.object [(['a'], .number ⟨2, 0⟩)]) := by rfl
example : check .strict Limits.none " { \"a\" : [ ] , \"b\" : { } } ".toList =
    some (.object [(['a'], .array []), (['b'], .object [])]) := by rfl
example : check .strict ⟨some 2, some 1⟩ "1.5e2".toList = some (.number ⟨150, 0⟩) := by rfl
example : check .strict ⟨some 2, some 1⟩ "1.5e3".toList = none := by rfl
example : check .strict ⟨some 2, some 1⟩ "1.55".toList = none := by rfl
example : check .strict ⟨some 2, some 1⟩ "1e-99".toList = some (.number ⟨1, 99⟩) := by rfl

-- Rejected texts.
example : check .liberal Limits.none "".toList = none := by rfl
example : check .liberal Limits.none "01".toList = none := by rfl
example : check .liberal Limits.none "-".toList = none := by rfl
example : check .liberal Limits.none "1.".toList = none := by rfl
example : check .liberal Limits.none "1e".toList = none := by rfl
example : check .liberal Limits.none ".5".toList = none := by rfl
example : check .liberal Limits.none "+1".toList = none := by rfl
example : check .liberal Limits.none "[1,]".toList = none := by rfl
example : check .liberal Limits.none "[,1]".toList = none := by rfl
example : check .liberal Limits.none "[1 2]".toList = none := by rfl
example : check .liberal Limits.none "{\"a\" 1}".toList = none := by rfl
example : check .liberal Limits.none "{\"a\":}".toList = none := by rfl
example : check .liberal Limits.none "{a:1}".toList = none := by rfl
example : check .liberal Limits.none "truex".toList = none := by rfl
example : check .liberal Limits.none "\"\\u12\"".toList = none := by rfl
example : check .liberal Limits.none "\"\\x\"".toList = none := by rfl
example : check .liberal Limits.none "\"a".toList = none := by rfl
example : check .liberal Limits.none "\"\t\"".toList = none := by rfl
example : check .liberal Limits.none "[".toList = none := by rfl
example : check .liberal Limits.none "1 1".toList = none := by rfl

example : (check .liberal Limits.none "[[[[[[[[[[1]]]]]]]]]]".toList).isSome = true := by decide
example : (check .liberal Limits.none "[[[[[[[[[[1]]]]]]]]]".toList).isSome = false := by decide

end Tests

end Grammar
