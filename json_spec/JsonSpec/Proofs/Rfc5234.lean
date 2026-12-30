/-
# The notation of ABNF: one step of `Matches`

`Rfc5234.Matches` is an inductive relation whose indices are elements of different types, so that a case analysis on a
proof for a given element, such as a concatenation, is not always possible directly. `matches_iff_unfold` says what a
proof for each form of element amounts to, one step deep; the lemmas after it state this for each form.
-/
module

public import JsonSpec.Spec.Rfc5234

@[expose] public section

namespace JsonSpec.Rfc5234

variable {R : Type → Type} {d : (α : Type) → R α → Element R α}

/-- What `Matches d a cs m` says, one step deep. -/
def Unfold (d : (α : Type) → R α → Element R α) : {α : Type} → Element R α → List Char → α → Prop
  | _, .rule r, cs, m => Matches d (d _ r) cs m
  | _, .chars codes, cs, _ => cs.map Char.toNat = codes
  | _, .range first last, cs, c => cs = [c] ∧ first ≤ c.toNat ∧ c.toNat ≤ last
  | _, .quoted c, cs, _ => ∃ x, cs = [x] ∧ x.toLower = c.toLower
  | _, .concat a b, cs, m => ∃ y z, cs = y ++ z ∧ Matches d a y m.1 ∧ Matches d b z m.2
  | _, .alt a b, cs, m => Matches d a cs m ∨ Matches d b cs m
  | _, .many _, cs, [] => cs = []
  | _, .many a, cs, x :: xs => ∃ y z, cs = y ++ z ∧ Matches d a y x ∧ Matches d (.many a) z xs
  | _, .opt _, cs, none => cs = []
  | _, .opt a, cs, some x => Matches d a cs x
  | _, .means a f, cs, m => ∃ x, Matches d a cs x ∧ m = f x
  | _, .meansDecimal a f, cs, m => ∃ x, Matches d a cs x ∧ m.toRat = f x

theorem matches_iff_unfold {α : Type} {a : Element R α} {cs : List Char} {m : α} :
    Matches d a cs m ↔ Unfold d a cs m := by
  constructor
  · intro h
    cases h with
    | rule h => exact h
    | chars h => exact h
    | range h₁ h₂ => exact ⟨rfl, h₁, h₂⟩
    | quoted h => exact ⟨_, rfl, h⟩
    | concat h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
    | altLeft h => exact .inl h
    | altRight h => exact .inr h
    | manyNil => exact rfl
    | manyCons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
    | optNone => exact rfl
    | optSome h => exact h
    | means h => exact ⟨_, h, rfl⟩
    | meansDecimal h hd => exact ⟨_, h, hd⟩
  · cases a with
    | rule r => exact .rule
    | chars codes => intro h; exact .chars h
    | range first last => rintro ⟨rfl, h₁, h₂⟩; exact .range h₁ h₂
    | quoted c => rintro ⟨x, rfl, h⟩; exact .quoted h
    | concat a b => obtain ⟨x, y⟩ := m; rintro ⟨_, _, rfl, h₁, h₂⟩; exact .concat h₁ h₂
    | alt a b => exact fun h => h.elim .altLeft .altRight
    | many a =>
      cases m with
      | nil => rintro rfl; exact .manyNil
      | cons x xs => rintro ⟨_, _, rfl, h₁, h₂⟩; exact .manyCons h₁ h₂
    | opt a =>
      cases m with
      | none => rintro rfl; exact .optNone
      | some x => exact .optSome
    | means a f => rintro ⟨x, h, rfl⟩; exact .means h
    | meansDecimal a f => rintro ⟨x, h, hd⟩; exact .meansDecimal h hd

theorem matches_rule {α : Type} {r : R α} {cs : List Char} {m : α} :
    Matches d (.rule r) cs m ↔ Matches d (d α r) cs m := matches_iff_unfold

theorem matches_chars {codes : List Nat} {cs : List Char} {u : Unit} :
    Matches d (.chars codes) cs u ↔ cs.map Char.toNat = codes := matches_iff_unfold

theorem matches_range {first last : Nat} {cs : List Char} {c : Char} :
    Matches d (.range first last) cs c ↔ cs = [c] ∧ first ≤ c.toNat ∧ c.toNat ≤ last := matches_iff_unfold

theorem matches_quoted {c : Char} {cs : List Char} {u : Unit} :
    Matches d (.quoted c) cs u ↔ ∃ x, cs = [x] ∧ x.toLower = c.toLower := matches_iff_unfold

theorem matches_concat {α β : Type} {a : Element R α} {b : Element R β} {cs : List Char} {m : α × β} :
    Matches d (.concat a b) cs m ↔ ∃ y z, cs = y ++ z ∧ Matches d a y m.1 ∧ Matches d b z m.2 :=
  matches_iff_unfold

theorem matches_alt {α : Type} {a b : Element R α} {cs : List Char} {m : α} :
    Matches d (.alt a b) cs m ↔ Matches d a cs m ∨ Matches d b cs m := matches_iff_unfold

theorem matches_many_nil {α : Type} {a : Element R α} {cs : List Char} :
    Matches d (.many a) cs [] ↔ cs = [] := matches_iff_unfold

theorem matches_many_cons {α : Type} {a : Element R α} {cs : List Char} {x : α} {xs : List α} :
    Matches d (.many a) cs (x :: xs) ↔ ∃ y z, cs = y ++ z ∧ Matches d a y x ∧ Matches d (.many a) z xs :=
  matches_iff_unfold

theorem matches_means {α β : Type} {a : Element R α} {f : α → β} {cs : List Char} {m : β} :
    Matches d (.means a f) cs m ↔ ∃ x, Matches d a cs x ∧ m = f x := matches_iff_unfold

/-- A repetition of an element that matches the texts `g x` for `x` matches the concatenation of these texts. -/
theorem matches_many_iff {α : Type} {a : Element R α} {g : α → List Char}
    (h : ∀ {cs : List Char} {x : α}, Matches d a cs x ↔ cs = g x) {cs : List Char} {xs : List α} :
    Matches d (.many a) cs xs ↔ cs = xs.flatMap g := by
  induction xs generalizing cs with
  | nil => exact matches_many_nil
  | cons x xs ih =>
    rw [matches_many_cons, List.flatMap_cons]
    constructor
    · rintro ⟨y, z, rfl, hy, hz⟩
      rw [h.mp hy, ih.mp hz]
    · rintro rfl
      exact ⟨_, _, rfl, h.mpr rfl, ih.mpr rfl⟩

end JsonSpec.Rfc5234
