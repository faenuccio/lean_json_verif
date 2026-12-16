/-
# The inherent notion of JSON (RFC 8259): preliminaries

This library formalises the grammar of RFC 8259 and the values denoted by JSON texts,
independently of any implementation. A JSON text is modelled as a `List Char`, that is, a finite
sequence of Unicode scalar values (RFC 8259 §8.1 prescribes the UTF-8 encoding for interchange;
the encoding is outside the scope of the grammar).

This file introduces the two parameters of the specification.

* The *mode* records how the two points that the RFC leaves undetermined are treated: the value
  of an unpaired surrogate escape (§8.2) and the value of an object whose member names are not
  unique (§4). In `strict` mode such texts are excluded; in `liberal` mode they are admitted and
  their value is undetermined (any admissible value may be chosen).
* The *limits* record the bounds that an implementation may place on numbers: "This specification
  allows implementations to set limits on the range and precision of numbers accepted." (§6; §9
  repeats it: "An implementation may set limits on the range and precision of numbers.")
-/
module

@[expose] public section

namespace JsonSpec

/-- The treatment of the points left undetermined by RFC 8259 (see the file header). -/
inductive Mode where
  | strict
  | liberal
  deriving DecidableEq, Repr

/-- `Mode.Le m m'` holds when every text admitted in mode `m` is admitted in mode `m'`. -/
def Mode.Le : Mode → Mode → Prop
  | .strict, _ => True
  | .liberal, .liberal => True
  | .liberal, .strict => False

theorem Mode.Le.refl (m : Mode) : Mode.Le m m := by cases m <;> trivial

theorem Mode.le_liberal (m : Mode) : Mode.Le m .liberal := by cases m <;> trivial

theorem Mode.eq_liberal_of_le {m m' : Mode} (h : Mode.Le m m') (hm : m = .liberal) :
    m' = .liberal := by
  subst hm; cases m' <;> simp_all [Mode.Le]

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

theorem within_none (n : Nat) : within Option.none n := fun _ h => nomatch h

theorem within_some {m n : Nat} : within (some m) n ↔ n ≤ m := by
  constructor
  · intro h; exact h m rfl
  · intro h _ hm; cases hm; exact h

/-- `Weaker L L'` holds when every number respecting `L` respects `L'`. -/
def Weaker (L L' : Limits) : Prop :=
  (∀ n, within L.maxExp n → within L'.maxExp n) ∧ (∀ n, within L.maxFrac n → within L'.maxFrac n)

theorem Weaker.refl (L : Limits) : Weaker L L := ⟨fun _ h => h, fun _ h => h⟩

theorem weaker_none (L : Limits) : Weaker L none :=
  ⟨fun n _ => within_none n, fun n _ => within_none n⟩

end Limits

end JsonSpec
