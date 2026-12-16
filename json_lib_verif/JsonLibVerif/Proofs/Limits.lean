/-
# The limits of the parser, in the form in which the proofs use them

The relations of `JsonSpec.Relations` and the checker `JsonSpec.evaluate` carry limits on the way in which numbers are
written (`JsonSpec.NumberLimits`). Those of the parser are `implNumberLimits`, and they are the limits `implLimits`
in which the theorems are stated (`toLimits_implNumberLimits`).
-/
module

public import JsonLibVerif.Definitions
public import JsonSpec.Relations.Limits

@[expose] public section

namespace Verif

open JsonSpec

/-- The limits `implLimits`, as a parameter of the relations and of the checker. -/
def implNumberLimits : NumberLimits := ⟨some JsonLib.JsonNumber.maxExponent, some USize.size⟩

theorem toLimits_implNumberLimits : implNumberLimits.toLimits = implLimits := by
  have h : ∀ n, implNumberLimits.Admits n ↔ ∃ neg int frac exp, NumberParts n neg int frac exp ∧
      frac.length ≤ USize.size ∧ exp ≤ JsonLib.JsonNumber.maxExponent := fun n => by
    simp only [NumberLimits.Admits, implNumberLimits, Limits.within, Option.some.injEq, forall_eq']
    refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> intro h <;> omega
  simp only [NumberLimits.toLimits, implLimits, h]

end Verif
