/-
Order-theoretic instances on `Std.Internal.Parsec`, so that parsers written in that monad
may be defined with `partial_fixpoint`.

A parser `Parsec ι α` is a function `ι → ParseResult α ι`. We equip `ParseResult α ι` with the
flat order whose bottom element is a fixed error value, `ParseResult.bot`, and `Parsec ι α` with
the pointwise order. The bind operation of `Parsec` is then monotone in both arguments:
in the first because `Parsec.bind` maps every error, in particular the bottom, to itself;
in the second because both sides are evaluated at the same input position.

The bottom element must be a constant (it may not depend on the input position, otherwise
monotonicity in the second argument fails) and computable (otherwise every parser defined
through the instance would be `noncomputable`); hence the hypothesis `[Inhabited ι]`.
-/
module

public import Std.Internal.Parsec
import all Init.Internal.Order.Basic
import all Std.Internal.Parsec.Basic

open Lean.Order

namespace Std.Internal.Parsec

variable {α ι : Type}

public section

/-- The bottom element of the flat order on parse results: a fixed error value. -/
def ParseResult.bot [Inhabited ι] : ParseResult α ι := .error default (.other "")

instance instPartialOrderParseResult [Inhabited ι] : PartialOrder (ParseResult α ι) :=
  FlatOrder.instOrder (b := ParseResult.bot)

instance instCCPOParseResult [Inhabited ι] : CCPO (ParseResult α ι) :=
  FlatOrder.instCCPO (b := ParseResult.bot)

instance instPartialOrderParsec [Inhabited ι] : PartialOrder (Parsec ι α) :=
  inferInstanceAs (PartialOrder (ι → ParseResult α ι))

instance instCCPOParsec [Inhabited ι] : CCPO (Parsec ι α) :=
  inferInstanceAs (CCPO (ι → ParseResult α ι))

#print Parsec.bind

instance instMonoBindParsec [Inhabited ι] : MonoBind (Parsec ι) where
  bind_mono_left {_ _ a₁ a₂ f} h := by
    intro it
    have h' := h it
    change FlatOrder.rel (Parsec.bind a₁ f it) (Parsec.bind a₂ f it)
    unfold Parsec.bind
    generalize a₁ it = r₁ at h'
    generalize a₂ it = r₂ at h'
    cases h' with
    | bot => exact .bot
    | refl => exact .refl
  bind_mono_right {_ _ a f₁ f₂} h := by
    intro it
    change FlatOrder.rel (Parsec.bind a f₁ it) (Parsec.bind a f₂ it)
    unfold Parsec.bind
    split
    · exact h _ _
    · exact .refl

/-- The bottom element is never a success. -/
theorem ParseResult.bot_ne_success [Inhabited ι] (p : ι) (a : α) :
    (ParseResult.bot : ParseResult α ι) ≠ .success p a := by
  simp [ParseResult.bot]

/-- Predicates of the form "if the result is a success then `P`" are admissible, so that they
may be established by fixpoint induction. -/
theorem ParseResult.admissible_eq_success [Inhabited ι] (P : Prop) (p : ι) (a : α) :
    admissible (fun (x : ParseResult α ι) => x = .success p a → P) := by
  change admissible fun x : FlatOrder (ParseResult.bot : ParseResult α ι) =>
    x = .success p a → P
  apply admissible_flatOrder
  intro h
  exact absurd h (ParseResult.bot_ne_success p a)

end

/-- The parser state of `Std.Internal.Parsec.String.Parser` is inhabited by the start of the
empty string. -/
instance : Inhabited (Sigma String.Pos) := ⟨⟨"", "".startPos⟩⟩
