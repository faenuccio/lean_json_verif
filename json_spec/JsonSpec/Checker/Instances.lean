/-
# Deciding the conditions of the grammar

The relations of `JsonSpec.Relations` state conditions on single characters, on whitespace and on limits as
propositions. The instances below decide them, for the checker and for proofs by `decide`. An instance
`Decidable P` does not affect what `P` means, so nothing here has to be read in order to trust the
specification.
-/
module

public import JsonSpec.Relations.Grammar

@[expose] public section

namespace JsonSpec

/-! ## Characters -/

instance : DecidablePred IsDigit := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsDigit19 := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsHexDig := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

instance : DecidablePred IsUnescaped := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance (e c : Char) : Decidable (SimpleEscape e c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

instance : DecidablePred IsWs := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance : DecidablePred Ws := fun cs => inferInstanceAs (Decidable (∀ c ∈ cs, IsWs c))

/-! ## Limits -/

namespace Limits

theorem within_none (n : Nat) : within Option.none n := fun _ h => nomatch h

theorem within_some {m n : Nat} : within (some m) n ↔ n ≤ m := by
  constructor
  · intro h; exact h m rfl
  · intro h _ hm; cases hm; exact h

end Limits

instance Limits.decidableWithin (b : Option Nat) (n : Nat) : Decidable (Limits.within b n) :=
  match b with
  | Option.none => isTrue (Limits.within_none n)
  | some m => decidable_of_iff (n ≤ m) Limits.within_some.symm

end JsonSpec
