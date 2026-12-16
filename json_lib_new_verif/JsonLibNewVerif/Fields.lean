/-
# Readers for structures

`MeansField o z c name default? x`: `x` is right for the field `name` of the object `c`. What is right for a structure is
the conjunction of this over its fields, so that a reader gets its instance of `FromJsonSpec` from the theorems here, one
step for each field:

* a reader that asks for each field by itself, with `Doc.Node.field`: `field_ok`, `field_exists`, `field_holds`;
* a reader that goes through the members once and keeps in a structure of entries what `Doc.Node.choose` takes:
  `Slots` states what one step does, `Slots.get?` that in the end each entry is that of the member which `get?` gives, and
  `fieldAt_ok`, `fieldAt_exists`, `fieldAt_holds` are the steps for the fields.

So both kinds of readers accept the same. Members with other names play no role for what is right.
-/
module

public import JsonLibNewVerif.Kinds

public section

namespace JsonLib

open JsonSpec Internal

/-! ## What is right for a field -/

/-- What the members of `ms` with the name `name` say, in the order of the text. Names are compared as strings; with a lone
surrogate that is not to be replaced a name is equal to no string. -/
@[expose] def ReadOptions.named (o : ReadOptions) (name : String) (ms : List (List UInt16 × Content)) : List Content :=
  (ms.filter fun m => o.text m.1 = some name).map (·.2)

/-- What the member `name` of `c` says: of several the one that the option for repeated names keeps. `some none`: there is
no such member. `none`: `c` is no object, or there are several and the option is `keepAll`. -/
@[expose] def ReadOptions.member (o : ReadOptions) (c : Content) (name : String) : Option (Option Content) :=
  match c with
  | .object ms =>
    match o.repeatedNames with
    | .keepFirst => some (o.named name ms).head?
    | .keepAll => if (o.named name ms).length ≤ 1 then some (o.named name ms).head? else none
    | .keepLast | .reject => some (o.named name ms).getLast?
  | _ => none

theorem Doc.step_name {d : Doc} {c : Content} {name : String} : d.step c (.name name) = d.options.member c name := by
  cases c <;> rfl

/-- `x` is right for the field `name` of the object `c`: it is right for what the member with this name says, or there is no
such member and `x` is the default. With `default? = none` the field is required. -/
@[expose] def MeansField {α : Type} [FromJson α] [FromJsonSpec α] (o : ReadOptions) (z : Option Nat) (c : Content)
    (name : String) (default? : Option α) (x : α) : Prop :=
  match o.member c name with
  | some (some c') => Means o z c' x
  | some none => default? = some x
  | none => False

namespace Doc

variable {d : Doc}

/-! ## The steps of `do` -/

section
variable {α β : Type} {r : d.Decode α} {f : α → d.Decode β} {z : Option Nat}

theorem Decode.bind_ok {y : β} : (r >>= f) z = .ok y ↔ ∃ x, r z = .ok x ∧ f x z = .ok y := by
  show (match r z with | .ok a => f a z | .error e => .error e) = _ ↔ _
  cases r z <;> simp

theorem Decode.bind_error {e : d.Error} : (r >>= f) z = .error e ↔ r z = .error e ∨ ∃ x, r z = .ok x ∧ f x z = .error e := by
  show (match r z with | .ok a => f a z | .error e => .error e) = _ ↔ _
  cases r z <;> simp

theorem Decode.pure_ok {x y : α} : (pure x : d.Decode α) z = .ok y ↔ x = y := by
  show Except.ok x = .ok y ↔ _
  simp

theorem Decode.pure_error {x : α} {e : d.Error} : (pure x : d.Decode α) z = .error e ↔ False := by
  show Except.ok x = .error e ↔ _
  simp

end

namespace Node

variable {n : d.Node} {c : Content} {α : Type} [FromJson α] {name : String} {z : Option Nat} {p : Nat}
  {default? : Option α}

/-! ## A field whose entry is known -/

section
variable [FromJsonSpec α]

theorem Says.fieldAt_ok (h : n.Says c) (hp : n.get? name = .ok (ofEntry d p)) {x : α}
    (hx : n.fieldAt α name p default? z = .ok x) : MeansField d.options z c name default? x := by
  have ha := h.get? name
  rw [hp, step_name] at ha
  unfold Node.fieldAt at hx
  unfold MeansField
  split at hx
  · next h0 =>
    rw [ofEntry, ite_eq_left h0] at ha
    rw [Doc.Answers.none ha]
    split at hx
    · cases hx; rfl
    · cases hx
  · next h0 =>
    rw [ofEntry, ite_eq_right h0] at ha
    obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
    rw [h1]; exact FromJsonSpec.reads_ok h2 hx

theorem Says.fieldAt_exists (h : n.Says c) (hp : n.get? name = .ok (ofEntry d p)) {x : α}
    (hx : MeansField d.options z c name default? x) : ∃ x, n.fieldAt α name p default? z = .ok x := by
  have ha := h.get? name
  rw [hp, step_name] at ha
  unfold MeansField at hx
  unfold Node.fieldAt
  split
  · next h0 =>
    rw [ofEntry, ite_eq_left h0] at ha
    rw [Doc.Answers.none ha] at hx
    exact ⟨x, by rw [show default? = some x from hx]⟩
  · next h0 =>
    rw [ofEntry, ite_eq_right h0] at ha
    obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
    rw [h1] at hx; exact FromJsonSpec.reads_exists h2 ⟨x, hx⟩

/-- If something is right for a field, then `get?` gives its member, or says that there is none. -/
theorem Says.get?_of_means (h : n.Says c) {x : α} (hx : MeansField d.options z c name default? x) :
    ∃ m, n.get? name = .ok m := by
  have ha := h.get? name
  rw [step_name] at ha
  unfold MeansField at hx
  cases hm : n.get? name with
  | ok m => exact ⟨m, rfl⟩
  | error e =>
    rw [hm] at ha
    cases ho : d.options.member c name with
    | none => rw [ho] at hx; exact hx.elim
    | some y => rw [ho] at ha; exact ha.elim

end

theorem Says.fieldAt_holds [FromJsonErrors α] (h : n.Says c) (hn : ∃ k, d.Contains k n)
    (hp : n.get? name = .ok (ofEntry d p)) {e : d.Error} (he : n.fieldAt α name p default? z = .error e) : e.Holds := by
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.get?, Node.foldMembers, ite_eq_right hk] at hp; cases hp
  obtain ⟨cs, rfl⟩ := h.isObject hk
  obtain ⟨ms, hms, _, _⟩ := h.allMembers?
  have ha := h.get? name
  rw [hp] at ha
  unfold Node.fieldAt at he
  split at he
  · next h0 =>
    rw [ofEntry, ite_eq_left h0] at hp
    split at he
    · cases he
    · cases he; exact h.missing_holds hn hp
  · next h0 =>
    rw [ofEntry, ite_eq_right h0] at ha hp
    obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
    obtain ⟨v, hv, e1, _⟩ := get?_member hms hp
    obtain ⟨k, hn⟩ := hn
    exact FromJsonErrors.read_error h2 ⟨_, e1 ▸ hn.value hms hv⟩ he

/-! ## A field by its name -/

/-- As `field`, with a default for an absent field. The library has no such function yet; `field` is this one with the
default of the type. -/
def fieldOr (n : d.Node) (α : Type) [FromJson α] (name : String) (default? : Option α) : d.Decode α := fun z =>
  match n.get? name with
  | .ok m => n.fieldAt α name (m.elim 0 (·.entry)) default? z
  | .error e => .error e

theorem field_eq : n.field α name = n.fieldOr α name FromJson.onMissing := by
  funext z
  unfold Node.field fieldOr
  cases n.get? name <;> rfl

theorem fieldOr_get? {x : Except d.Error α} (hx : n.fieldOr α name default? z = x) :
    (∃ e, n.get? name = .error e ∧ x = .error e) ∨
    ∃ p, n.get? name = .ok (ofEntry d p) ∧ n.fieldAt α name p default? z = x := by
  unfold fieldOr at hx
  cases hm : n.get? name with
  | error e => rw [hm] at hx; exact .inl ⟨e, rfl, hx.symm⟩
  | ok m =>
    rw [hm] at hx
    refine .inr ⟨m.elim 0 (·.entry), ?_, hx⟩
    cases m with
    | none => rfl
    | some m => rw [ofEntry, Option.elim_some, ite_eq_right (get?_entry hm)]

section
variable [FromJsonSpec α]

theorem Says.fieldOr_ok (h : n.Says c) {x : α} (hx : n.fieldOr α name default? z = .ok x) :
    MeansField d.options z c name default? x := by
  rcases fieldOr_get? hx with ⟨_, _, e⟩ | ⟨p, hp, hx⟩
  · cases e
  · exact h.fieldAt_ok hp hx

theorem Says.fieldOr_exists (h : n.Says c) {x : α} (hx : MeansField d.options z c name default? x) :
    ∃ x, n.fieldOr α name default? z = .ok x := by
  obtain ⟨m, hm⟩ := h.get?_of_means hx
  rcases fieldOr_get? (rfl : n.fieldOr α name default? z = _) with ⟨_, e, _⟩ | ⟨p, hp, e⟩
  · rw [hm] at e; cases e
  · rw [← e]; exact h.fieldAt_exists hp hx

/-- What `field` returns is right for the field. -/
theorem Says.field_ok (h : n.Says c) {x : α} (hx : n.field α name z = .ok x) :
    MeansField d.options z c name FromJson.onMissing x := h.fieldOr_ok (by rw [← field_eq]; exact hx)

/-- `field` returns something if there is something right for the field. -/
theorem Says.field_exists (h : n.Says c) {x : α} (hx : MeansField d.options z c name FromJson.onMissing x) :
    ∃ x, n.field α name z = .ok x := by rw [field_eq]; exact h.fieldOr_exists hx

end

theorem Says.fieldOr_holds [FromJsonErrors α] (h : n.Says c) (hn : ∃ k, d.Contains k n) {e : d.Error}
    (he : n.fieldOr α name default? z = .error e) : e.Holds := by
  rcases fieldOr_get? he with ⟨_, h1, e⟩ | ⟨p, hp, hx⟩
  · cases e; exact h.get?_holds hn h1
  · exact h.fieldAt_holds hn hp hx

/-- The errors of `field` are true: a missing field, those of `get?`, and those of the reader of the value. -/
theorem Says.field_holds [FromJsonErrors α] (h : n.Says c) (hn : ∃ k, d.Contains k n) {e : d.Error}
    (he : n.field α name z = .error e) : e.Holds := h.fieldOr_holds hn (by rw [← field_eq (α := α)]; exact he)

/-! ## All fields in one pass -/

/-- `f` is the step of a reader that goes through the members once. Its state `σ` has for each field, given by its name, the
entry of the value that is to be read: a member with the name of a field is treated as `choose` says, and other
members change nothing. -/
structure Slots {σ : Type} (fields : List (String × (σ → Nat))) (f : σ → d.Node → d.Node → Except d.Error σ) :
    Prop where
  ok : ∀ {s s' : σ} {k v : d.Node}, (∀ a b, k.is a = true → k.is b = true → a = b) → f s k v = .ok s' →
    ∀ p ∈ fields, pick p.1 (p.2 s) (k, v) = .ok (p.2 s')
  error : ∀ {s : σ} {k v : d.Node} {e : d.Error}, f s k v = .error e → ∃ p ∈ fields, pick p.1 (p.2 s) (k, v) = .error e

namespace Slots

variable {σ : Type} {fields : List (String × (σ → Nat))} {f : σ → d.Node → d.Node → Except d.Error σ} {s₀ s : σ}

private theorem fold (hf : Slots fields f) : ∀ {l : List (d.Node × d.Node)} {s₀ : σ},
    (∀ m ∈ l, ∃ us, m.1.SaysString us) → (∀ {s}, l.foldlM (fun x m => f x m.1 m.2) s₀ = .ok s →
      ∀ p ∈ fields, l.foldlM (pick p.1) (p.2 s₀) = .ok (p.2 s)) ∧
    ∀ {e}, l.foldlM (fun x m => f x m.1 m.2) s₀ = .error e → ∃ p ∈ fields, l.foldlM (pick p.1) (p.2 s₀) = .error e := by
  intro l
  induction l with
  | nil => intro s₀ _; exact ⟨fun h p _ => by cases h; rfl, fun h => by cases h⟩
  | cons m l ih =>
    intro s₀ hs
    obtain ⟨us, hu⟩ := hs m (by simp)
    have one : ∀ a b, m.1.is a = true → m.1.is b = true → a = b := fun a b ha hb =>
      Option.some.inj ((hu.is.1 ha).symm.trans (hu.is.1 hb))
    simp only [List.foldlM_cons]
    cases h : f s₀ m.1 m.2 with
    | error e' =>
      refine ⟨fun h => (by cases h), fun he => ?_⟩
      cases he
      obtain ⟨p, hp, h1⟩ := hf.error h
      exact ⟨p, hp, by rw [h1]; rfl⟩
    | ok s₁ =>
      obtain ⟨h1, h2⟩ := ih (s₀ := s₁) fun m hm => hs m (by simp [hm])
      refine ⟨fun hs p hp => ?_, fun he => ?_⟩
      · rw [hf.ok one h p hp]; exact h1 hs p hp
      · obtain ⟨p, hp, h3⟩ := h2 he
        exact ⟨p, hp, by rw [hf.ok one h p hp]; exact h3⟩

private theorem get?_eq {ms : Array (d.Node × d.Node)} (h : n.allMembers? = .ok ms) :
    n.get? name = (ms.toList.foldlM (pick name) 0).map (ofEntry d) := by
  rw [Node.get?, foldMembers_all h]
  show (ms.toList.foldlM (pick name) 0).bind _ = _
  cases ms.toList.foldlM (pick name) 0 <;> rfl

/-- **After the pass** each field has the entry of the member that `get?` gives for its name, or 0 if there is none. -/
theorem get? (hf : Slots fields f) (h : n.Says c) (h0 : ∀ p ∈ fields, p.2 s₀ = 0) (hs : n.foldMembers f s₀ = .ok s) :
    ∀ p ∈ fields, n.get? p.1 = .ok (ofEntry d (p.2 s)) := by
  intro p hp
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.foldMembers, ite_eq_right hk] at hs; cases hs
  obtain ⟨cs, rfl⟩ := h.isObject hk
  obtain ⟨ms, hms, _, _⟩ := h.allMembers?
  rw [foldMembers_all hms] at hs
  have := (hf.fold fun m hm => h.names hms m (by simpa using hm)).1 hs p hp
  rw [h0 p hp] at this
  rw [get?_eq hms, this]; rfl

/-- An error of the pass is one of `get?` for one of the fields, or the node is no object. -/
theorem get?_error (hf : Slots fields f) (h : n.Says c) (h0 : ∀ p ∈ fields, p.2 s₀ = 0) {e : d.Error}
    (hs : n.foldMembers f s₀ = .error e) : (∀ ms, c ≠ .object ms) ∨ ∃ p ∈ fields, n.get? p.1 = .error e := by
  by_cases hk : n.code = kObject
  · obtain ⟨cs, rfl⟩ := h.isObject hk
    obtain ⟨ms, hms, _, _⟩ := h.allMembers?
    rw [foldMembers_all hms] at hs
    obtain ⟨p, hp, h1⟩ := (hf.fold fun m hm => h.names hms m (by simpa using hm)).2 hs
    rw [h0 p hp] at h1
    exact .inr ⟨p, hp, by rw [get?_eq hms, h1]; rfl⟩
  · exact .inl fun ms e => hk (by rw [h.code, e]; rfl)

/-- The pass succeeds if `get?` does for each field. -/
theorem exists_ok (hf : Slots fields f) {ms : List (List UInt16 × Content)} (h : n.Says (.object ms))
    (h0 : ∀ p ∈ fields, p.2 s₀ = 0) (hs : ∀ p ∈ fields, ∃ m, n.get? p.1 = .ok m) : ∃ s, n.foldMembers f s₀ = .ok s := by
  cases hr : n.foldMembers f s₀ with
  | ok s => exact ⟨s, rfl⟩
  | error e =>
    rcases hf.get?_error h h0 hr with h1 | ⟨p, hp, h1⟩
    · exact absurd rfl (h1 ms)
    · obtain ⟨m, hm⟩ := hs p hp
      rw [hm] at h1; cases h1

/-- The errors of the pass are true. -/
theorem holds (hf : Slots fields f) (h : n.Says c) (hn : ∃ k, d.Contains k n) (h0 : ∀ p ∈ fields, p.2 s₀ = 0)
    {e : d.Error} (hs : n.foldMembers f s₀ = .error e) : e.Holds := by
  rcases hf.get?_error h h0 hs with h1 | ⟨p, hp, h1⟩
  · exact h.foldMembers_wrongType hn (fun hk => by obtain ⟨ms, e⟩ := h.isObject hk; exact h1 ms e) hs
  · exact h.get?_holds hn h1

end Slots

end Node

end Doc

/-- What has something right for a field is an object. -/
theorem MeansField.isObject {α : Type} [FromJson α] [FromJsonSpec α] {o : ReadOptions} {z : Option Nat} {c : Content}
    {name : String} {default? : Option α} {x : α} (h : MeansField o z c name default? x) : ∃ ms, c = .object ms := by
  cases c with
  | object ms => exact ⟨ms, rfl⟩
  | _ => exact h.elim

end JsonLib
