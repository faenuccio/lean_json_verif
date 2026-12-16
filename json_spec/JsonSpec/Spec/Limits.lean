/-
# The setting, and the limits on numbers (RFC 8259 §6, §9)

This library formalises the grammar of RFC 8259 (Request for Comments 8259), what JSON texts say and the
values that software makes of them, independently of any implementation. A JSON text is modelled as a
`List Char`, that is, a finite sequence of Unicode scalar values (RFC 8259 §8.1 prescribes the UTF-8
encoding for interchange; the encoding is not part of the grammar, and is the subject of `JsonSpec.Spec.Bytes`).

This file introduces the one parameter of the grammar, the *limits*: the bounds that an
implementation may place on numbers. "This specification allows implementations to set limits on the
range and precision of numbers accepted." (§6; §9 repeats it: "An implementation may set limits on
the range and precision of numbers.")
-/
module

@[expose] public section

namespace JsonSpec

/-- Limits that an implementation places on the numbers it accepts (RFC 8259 §6): `maxExp`
bounds the value of an exponent part without minus sign, `maxFrac` bounds the number of digits
of a fraction part. `none` means that no limit is imposed. -/
structure Limits where
  maxExp : Option Nat
  maxFrac : Option Nat
  deriving DecidableEq, Repr

namespace Limits

/-- The absence of limits: the grammar of RFC 8259 itself. -/
def none : Limits := ⟨Option.none, Option.none⟩

/-- `within b n` holds when `n` respects the optional bound `b`. -/
def within (b : Option Nat) (n : Nat) : Prop := ∀ m, b = some m → n ≤ m

end Limits

end JsonSpec
