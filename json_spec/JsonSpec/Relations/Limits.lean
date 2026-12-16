/-
# Limits on numbers, as a parameter of the relations

The relations of `JsonSpec.Relations` carry limits on the numbers of a text, so that a proof about a parser with
such limits can speak of them at each number that it meets. They are a tool for proofs. In the specification
limits are stated apart from the grammar (`JsonSpec.Limits`), and `NumberLimits.toLimits` are the limits there that
correspond to these (`jsonTextWithin_iff`, in `JsonSpec.Proofs.Numerals`).
-/
module

public import JsonSpec.Spec.Limits

@[expose] public section

namespace JsonSpec

/-- Limits on the way in which numbers are written: `maxExp` bounds the value of an exponent part without
minus sign, `maxFrac` the number of digits of a fraction part. `none` means that there is no limit. -/
structure NumberLimits where
  maxExp : Option Nat
  maxFrac : Option Nat
  deriving DecidableEq, Repr

namespace NumberLimits

/-- The absence of limits. -/
def none : NumberLimits := ⟨Option.none, Option.none⟩

/-- The number text `n` is within the limits. -/
def Admits (L : NumberLimits) (n : List Char) : Prop :=
  ∃ neg int frac exp, NumberParts n neg int frac exp ∧ Limits.within L.maxFrac frac.length ∧
    (0 ≤ exp → Limits.within L.maxExp exp.toNat)

/-- The same limits, as limits of the specification. -/
def toLimits (L : NumberLimits) : Limits := { number := fun n _ => L.Admits n }

end NumberLimits

end JsonSpec
