/-
# Evaluating a JSON Pointer

A function that computes what the evaluation of §4 of RFC 6901 (`JsonSpec.Spec.Rfc6901`) gives, so that it can be run, and
evaluated by the kernel. `Rfc6901.evaluate_iff` (`JsonSpec.Proofs.Rfc6901`) proves that it computes `Rfc6901.Evaluates`.
-/
module

public import JsonSpec.Spec.Rfc6901

@[expose] public section

namespace JsonSpec.Rfc6901

/-- Whether a character is a decimal digit. -/
def isDigitChar (c : Char) : Bool := 0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- The number of a token that is an `array-index`, and `none` for any other token: a token of digits, of which the
first is not `0` unless it is the only one. -/
def arrayIndex? : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if isDigitChar c && (cs.isEmpty || c.toNat != 0x30) && cs.all isDigitChar then
      some (Rfc8259.ofDigits 10 ((c :: cs).map fun c => c.toNat - 0x30))
    else none

/-- What one token refers to in a value. -/
def step (n : NonUniqueNames) : Content → List Char → Result
  | .object ms, t =>
    match named t ms with
    | [] => .nonexistent
    | [c] => .value c
    | c :: c' :: rest => n.apply c c' rest
  | .array es, t =>
    match arrayIndex? t with
    | some i =>
      match es[i]? with
      | some c => .value c
      | none => .nonexistent
    | none => .nonexistent
  | _, _ => .nonexistent

/-- What a list of tokens refers to in a value. -/
def evaluate (n : NonUniqueNames) : Content → List (List Char) → Result
  | c, [] => .value c
  | c, t :: ts =>
    match step n c t with
    | .value c' => evaluate n c' ts
    | r => r

end JsonSpec.Rfc6901
