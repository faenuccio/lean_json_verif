/-
# A decision procedure for the grammar (RFC 8259)

`JsonSpec.Spec.Grammar` defines the JSON texts of RFC 8259 (Request for Comments 8259, whose
grammar is written in Augmented Backus–Naur Form, ABNF) as inductive relations. This file gives a
computable *checker*: a recursive-descent function over `List Char` that follows the grammar
production by production and returns what the text says, a `Content`, or `none`. Its soundness
(`JsonSpec.Proofs.Sound`) and its completeness (`JsonSpec.Proofs.Complete`), proved in
this package, make it a decision procedure for `IsJsonText`, so that a text can be
certified, or refuted, by `decide`. The function `evaluate` applies a policy (`JsonSpec.Policy`) to the
content, and so computes the value of a text.

Nothing here has to be read in order to trust the specification: `check_iff` and `evaluate_iff`
(`JsonSpec.Proofs.Complete`) say that `check` and `evaluate` compute the relations `JsonText` and `HasValue`.

Design.

* Every function is structurally recursive: on the input list, or on a fuel argument for
  `checkValue` (fuel `cs.length + 1`, following the nesting of arrays and objects), so that the
  kernel can evaluate the checker by reduction, as `decide` requires. Well-founded recursion is avoided.
* Whitespace (`ws`): `checkValue` skips the whitespace before *and after* the value, so that the
  remainder it returns never begins with whitespace; the whitespace of `begin-array = ws %x5B ws`
  and of the other bracketing productions is skipped after each bracket and separator.
* Strings: each escape `\uXXXX` gives one code unit, so that surrogates need no special treatment.
* Numbers: digit runs are read greedily, so `01` is read as the `int` production `0` followed by
  the unread `1`, which the caller rejects; the denoted decimal is computed by
  `Decimal.ofParts`, without any power of ten, so that `1e10000000000` costs no more than `1e1`.
* Literals and numbers are read without looking at what follows them, so `truex` is read as
  `true` followed by `x`, which the caller rejects. The proof of completeness therefore needs
  the side condition `Delimited` on what follows a value (nothing, whitespace, `,`, `]` or `}`).
-/
module

public import JsonSpec.Spec.Policy

@[expose] public section

namespace JsonSpec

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

/-- Prepends the code units of a `char` production to the result of checking the rest of the
string. -/
def consUnits (us : List UInt16) :
    Option (List UInt16 × List Char) → Option (List UInt16 × List Char)
  | some (us', rest) => some (us ++ us', rest)
  | none => none

/-- The character denoted by a two-character escape `\e`, if `e` is one of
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

/-- `*char quotation-mark`: checks the body of a string after its opening quotation mark and
returns its code units together with the text after the closing quotation mark. -/
def checkString : List Char → Option (List UInt16 × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    if IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d then
      consUnits [.ofNat (hex4 a b c d)] (checkString rest)
    else none
  | '\\' :: e :: rest =>
    match simpleEscape? e with
    | some c => consUnits (utf16 c) (checkString rest)
    | none => none
  | c :: rest => if IsUnescaped c then consUnits (utf16 c) (checkString rest) else none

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
(computed by `Decimal.ofParts`), and the rest of the text. -/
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
whitespace around it): the contents of the elements, and the rest of the text. The fuel bounds the number
of elements. -/
def checkElements (val : List Char → Option (Content × List Char)) :
    Nat → List Char → Option (List Content × List Char)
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
def checkMembers (val : List Char → Option (Content × List Char)) :
    Nat → List Char → Option (List (List UInt16 × Content) × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: cs₁ =>
      match checkString cs₁ with
      | some (k, cs₂) =>
        match skipWs cs₂ with
        | ':' :: cs₃ =>
          match val cs₃ with
          | some (v, ',' :: rest) =>
            match checkMembers val n rest with
            | some (ms, rest') => some ((k, v) :: ms, rest')
            | none => none
          | some (v, rest) => some ([(k, v)], rest)
          | none => none
        | _ => none
      | none => none
    | _ => none

/-- `ws value ws`: checks a value surrounded by whitespace at the head of the text and returns
what it says together with the rest of the text, which does not begin with whitespace. The
fuel bounds the nesting depth and the number of elements or members of every array or object;
`cs.length + 1` always suffices.

`value = false / null / true / object / array / number / string`; the first character selects
the production, and a text beginning with any other character than `f`, `n`, `t`, `{`, `[`, `"`,
`-` or a digit is rejected by `checkNumber`. -/
def checkValue (L : Limits) : Nat → List Char → Option (Content × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skipWs cs with
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, skipWs rest)
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, skipWs rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, skipWs rest)
    | '"' :: rest =>
      match checkString rest with
      | some (t, rest') => some (.string t, skipWs rest')
      | none => none
    | '[' :: rest =>
      match skipWs rest with
      | ']' :: rest' => some (.array [], skipWs rest')
      | cs' =>
        match checkElements (checkValue L fuel) fuel cs' with
        | some (vs, ']' :: rest') => some (.array vs, skipWs rest')
        | _ => none
    | '{' :: rest =>
      match skipWs rest with
      | '}' :: rest' => some (.object [], skipWs rest')
      | cs' =>
        match checkMembers (checkValue L fuel) fuel cs' with
        | some (ms, '}' :: rest') => some (.object ms, skipWs rest')
        | _ => none
    | cs' =>
      match checkNumber L cs' with
      | some (d, rest) => some (.number d, skipWs rest)
      | none => none

/-- `JSON-text = ws value ws`: what the whole text says, if it is a JSON text within the limits
`L`. -/
def check (L : Limits) (cs : List Char) : Option Content :=
  match checkValue L (cs.length + 1) cs with
  | some (c, []) => some c
  | _ => none

/-- The value that the policy `p` gives to the text, if it is a JSON text within the limits `L` which
`p` does not refuse. -/
def evaluate (p : Policy) (L : Limits) (cs : List Char) : Option Value :=
  (check L cs).bind (·.value? p)

/-! ## Tests

A few texts checked at compile time by kernel reduction (`rfl`, `decide`), which also confirms
that the checker reduces without well-founded recursion. -/

section Tests

example : check Limits.none "[1, 2]".toList =
    some (.array [.number (.mk 1 0), .number (.mk 2 0)]) := by rfl
example : check Limits.none " true ".toList = some (.bool true) := by rfl
example : check Limits.none "null".toList = some .null := by rfl
example : check Limits.none "-1.50e-3".toList = some (.number (.mk (-15) (-4))) := by rfl
example : check Limits.none "1.5e1".toList = some (.number (.mk 15 0)) := by rfl
example : check Limits.none "1E+3".toList = some (.number (.mk 1 3)) := by rfl
example : check Limits.none "-0".toList = some (.number (.mk 0 0)) := by rfl
example : check Limits.none "\"a\\\"b\\n\\u0041\"".toList =
    some (.string (utf16String ['a', '"', 'b', '\n', 'A'])) := by rfl
example : check Limits.none "\"\\uD834\\uDD1E\"".toList = some (.string (utf16 '𝄞')) := by rfl
example : check Limits.none "\"\\uD800A\"".toList = some (.string [0xD800, 0x41]) := by rfl
example : check Limits.none "\"\\uDEAD\"".toList = some (.string [0xDEAD]) := by rfl
example : check Limits.none "{\"a\":1,\"a\":2}".toList =
    some (.object [([0x61], .number (.mk 1 0)), ([0x61], .number (.mk 2 0))]) := by rfl
example : check Limits.none " { \"a\" : [ ] , \"b\" : { } } ".toList =
    some (.object [([0x61], .array []), ([0x62], .object [])]) := by rfl
example : evaluate ⟨.replace, .keepLast⟩ Limits.none "{\"a\":\"\\uDEAD\",\"a\":2}".toList =
    some (.object [(['a'], .number (.mk 2 0))]) := by rfl
example : evaluate .strict Limits.none "{\"a\":1,\"a\":2}".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1.5e2".toList = some (.number (.mk 15 1)) := by rfl
example : check ⟨some 2, some 1⟩ "1.5e3".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1.55".toList = none := by rfl
example : check ⟨some 2, some 1⟩ "1e-99".toList = some (.number (.mk 1 (-99))) := by rfl

-- Rejected texts.
example : check Limits.none "".toList = none := by rfl
example : check Limits.none "01".toList = none := by rfl
example : check Limits.none "-".toList = none := by rfl
example : check Limits.none "1.".toList = none := by rfl
example : check Limits.none "1e".toList = none := by rfl
example : check Limits.none ".5".toList = none := by rfl
example : check Limits.none "+1".toList = none := by rfl
example : check Limits.none "[1,]".toList = none := by rfl
example : check Limits.none "[,1]".toList = none := by rfl
example : check Limits.none "[1 2]".toList = none := by rfl
example : check Limits.none "{\"a\" 1}".toList = none := by rfl
example : check Limits.none "{\"a\":}".toList = none := by rfl
example : check Limits.none "{a:1}".toList = none := by rfl
example : check Limits.none "truex".toList = none := by rfl
example : check Limits.none "\"\\u12\"".toList = none := by rfl
example : check Limits.none "\"\\x\"".toList = none := by rfl
example : check Limits.none "\"a".toList = none := by rfl
example : check Limits.none "\"\t\"".toList = none := by rfl
example : check Limits.none "[".toList = none := by rfl
example : check Limits.none "1 1".toList = none := by rfl

example : (check Limits.none "[[[[[[[[[[1]]]]]]]]]]".toList).isSome = true := by decide
example : (check Limits.none "[[[[[[[[[[1]]]]]]]]]".toList).isSome = false := by decide

end Tests

end JsonSpec
