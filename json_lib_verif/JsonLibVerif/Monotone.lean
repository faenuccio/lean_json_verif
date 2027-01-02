/-
# What is right for recursive types

For a recursive type `T`, deriving defines what is right for `T` by what is right for its parts, which contain data of `T`
again, as the least relation with this property (`inductive_fixpoint`). This is possible because what is right for an
array, an option and so on grows with what is right for the type inside. The theorems here say so; Lean finds them by
their attribute.
-/
module

public import JsonLibVerif.Variants

public section

namespace JsonLib

open JsonSpec Lean.Order

universe u

/-- What `R f` states grows with `f`. -/
local notation "Grows " R:max => @monotone _ _ Prop ImplicationOrder.instOrder R

/-- What is right for `α` grows with `f`. -/
local macro "MeansGrows " i:term:max : term => `(∀ o c x, Grows (fun f => @Means _ ($i f) o c x))

variable {γ : Type u} [PartialOrder γ] {α β : Type} {o : ReadOptions} {c : Content}

@[partial_fixpoint_monotone] theorem grows_mk (R : γ → ReadOptions → Content → α → Prop) (x : α)
    (h : Grows (fun f => R f o c x)) : Grows (fun f => @Means α ⟨R f, none⟩ o c x) := h

@[partial_fixpoint_monotone] theorem grows_array (i : γ → JsonMeans α) (x : Array α) (h : MeansGrows i) :
    Grows (fun f => @Means (Array α) (@instJsonMeansArray α (i f)) o c x) :=
  fun a b hab ⟨cs, h1, h2, h3⟩ => ⟨cs, h1, h2, fun j hj hj' => h _ _ _ a b hab (h3 j hj hj')⟩

@[partial_fixpoint_monotone] theorem grows_list (i : γ → JsonMeans α) (x : List α) (h : MeansGrows i) :
    Grows (fun f => @Means (List α) (@instJsonMeansList α (i f)) o c x) := grows_array i x.toArray h

@[partial_fixpoint_monotone] theorem grows_option (i : γ → JsonMeans α) (x : Option α) (h : MeansGrows i) :
    Grows (fun f => @Means (Option α) (@instJsonMeansOption α (i f)) o c x) := by
  rintro a b hab (h1 | ⟨h1, y, h2, h3⟩)
  · exact .inl h1
  · exact .inr ⟨h1, y, h2, h _ _ _ a b hab h3⟩

@[partial_fixpoint_monotone] theorem grows_optionField (i : γ → JsonMeans α) (x : Internal.OptionField α) (h : MeansGrows i) :
    Grows (fun f => @Means (Internal.OptionField α) (@instJsonMeansOptionField α (i f)) o c x) :=
  fun a b hab ⟨y, h1, h2⟩ => ⟨y, h1, h _ _ _ a b hab h2⟩

@[partial_fixpoint_monotone] theorem grows_prod (i : γ → JsonMeans α) (j : γ → JsonMeans β) (x : α × β) (h : MeansGrows i)
    (h' : MeansGrows j) : Grows (fun f => @Means (α × β) (@instJsonMeansProd α β (i f) (j f)) o c x) :=
  fun a b hab ⟨c₁, c₂, h1, h2, h3⟩ => ⟨c₁, c₂, h1, h _ _ _ a b hab h2, h' _ _ _ a b hab h3⟩

@[partial_fixpoint_monotone] theorem grows_field (i : γ → JsonMeans α) (name : String) (default? : Option α) (x : α)
    (h : MeansGrows i) : Grows (fun f => @MeansField α (i f) o c name default? x) := by
  intro a b hab h'
  unfold MeansField at h' ⊢
  split at h' <;> first | exact h _ _ _ a b hab h' | exact h'

/-- What is right for an absent field of type `α` does not depend on `f`. The instances below find it for all types but a
parameter. -/
class SameAbsent (i : γ → JsonMeans α) : Prop where
  same : ∀ f g, (i f).absent = (i g).absent

instance (i : JsonMeans α) : SameAbsent fun _ : γ => i := ⟨fun _ _ => rfl⟩
instance (R : γ → ReadOptions → Content → α → Prop) (a : Option α) :
    SameAbsent fun f => (⟨R f, a⟩ : JsonMeans α) := ⟨fun _ _ => rfl⟩
instance (i : γ → JsonMeans α) : SameAbsent fun f => @instJsonMeansArray α (i f) := ⟨fun _ _ => rfl⟩
instance (i : γ → JsonMeans α) : SameAbsent fun f => @instJsonMeansList α (i f) := ⟨fun _ _ => rfl⟩
instance (i : γ → JsonMeans α) : SameAbsent fun f => @instJsonMeansOption α (i f) := ⟨fun _ _ => rfl⟩
instance (i : γ → JsonMeans α) : SameAbsent fun f => @instJsonMeansOptionField α (i f) := ⟨fun _ _ => rfl⟩
instance (i : γ → JsonMeans α) (j : γ → JsonMeans β) : SameAbsent fun f => @instJsonMeansProd α β (i f) (j f) :=
  ⟨fun _ _ => rfl⟩

@[partial_fixpoint_monotone] theorem grows_field_absent (i : γ → JsonMeans α) [s : SameAbsent i] (name : String) (x : α)
    (h : MeansGrows i) : Grows (fun f => @MeansField α (i f) o c name (@absent α (i f)) x) := by
  intro a b hab h'
  rw [s.same b a]
  exact grows_field i name _ x h a b hab h'

@[partial_fixpoint_monotone] theorem grows_item (i : γ → JsonMeans α) (k l : Nat) (x : α) (h : MeansGrows i) :
    Grows (fun f => @MeansItem α (i f) o c k l x) :=
  fun a b hab ⟨cs, h1, h2, c', h3, h4⟩ => ⟨cs, h1, h2, c', h3, h _ _ _ a b hab h4⟩

end JsonLib
