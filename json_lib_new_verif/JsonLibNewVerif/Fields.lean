/-
# Readers for structures and inductive types

`MeansField o z c name default? x`: `x` is right for the field `name` of the object `c`. What is right for a structure is
the conjunction of this over its fields; for a constructor with arguments it is the same for the object of its arguments
(`ReadOptions.Tagged`), or `MeansItem` for an array of them. Members with other names play no role, unless the type is strict:
then `ReadOptions.Only` is one more condition.

A reader gets its instances from the theorems here, one step for each field:

* a reader that asks for each field by itself, with `Doc.Node.field`: `Says.field_ok`, `field_exists`, `field_holds`;
* a derived reader, which goes through the members once: `Says.entries_ok`, `entries_exists`, `entries_error` for the pass, and
  `Says.fieldAt_ok`, `fieldAt_exists`, `fieldAt_holds` for the fields; `Says.variant_ok` and so on for constructors.

So both kinds of readers accept the same.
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
@[expose] def MeansField {α : Type} [JsonMeans α] (o : ReadOptions) (z : Option Nat) (c : Content)
    (name : String) (default? : Option α) (x : α) : Prop :=
  match o.member c name with
  | some (some c') => Means o z c' x
  | some none => default? = some x
  | none => False

/-- `c` is an object. -/
@[expose] def IsObject (c : Content) : Prop := ∃ ms, c = .object ms

/-- All members of `c` have one of these `names`. A name with a lone surrogate that is not to be replaced is none of them. -/
@[expose] def ReadOptions.Only (o : ReadOptions) (c : Content) (names : Array String) : Prop :=
  ∀ ms, c = .object ms → ∀ m ∈ ms, ∃ name ∈ names, o.text m.1 = some name

/-- `c` is an object with the one name `name`, and the value of this member is `c'`; if the name is repeated, of the one that
the option keeps. -/
@[expose] def ReadOptions.Tagged (o : ReadOptions) (c : Content) (name : String) (c' : Content) : Prop :=
  o.Only c #[name] ∧ o.member c name = some (some c')

/-- `x` is right for the element `i` of `c`, an array of `k`. -/
@[expose] def MeansItem {α : Type} [JsonMeans α] (o : ReadOptions) (z : Option Nat) (c : Content) (k i : Nat) (x : α) : Prop :=
  ∃ cs, c = .array cs ∧ cs.length = k ∧ ∃ c', cs[i]? = some c' ∧ Means o z c' x

/-- What has something right for a field is an object. -/
theorem MeansField.isObject {α : Type} [JsonMeans α] {o : ReadOptions} {z : Option Nat} {c : Content}
    {name : String} {default? : Option α} {x : α} (h : MeansField o z c name default? x) : IsObject c := by
  cases c with
  | object ms => exact ⟨ms, rfl⟩
  | _ => exact h.elim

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

theorem Decode.andThen_ok {y : β} : r.andThen f z = .ok y ↔ ∃ x, r z = .ok x ∧ f x z = .ok y := by
  unfold andThen
  cases r z <;> simp

theorem Decode.andThen_exists (h : ∃ x, r z = .ok x) (h' : ∀ x, r z = .ok x → ∃ y, f x z = .ok y) :
    ∃ y, r.andThen f z = .ok y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h' x hx
  exact ⟨y, andThen_ok.2 ⟨x, hx, hy⟩⟩

theorem Decode.andThen_error {e : d.Error} (h : r.andThen f z = .error e) :
    r z = .error e ∨ ∃ x, r z = .ok x ∧ f x z = .error e := by
  unfold andThen at h
  cases hr : r z <;> simp_all

theorem Decode.after_ok {r : Except d.Error α} {y : β} : Decode.after r f z = .ok y ↔ ∃ x, r = .ok x ∧ f x z = .ok y := by
  unfold after
  cases r <;> simp

theorem Decode.after_exists {r : Except d.Error α} (h : ∃ x, r = .ok x) (h' : ∀ x, r = .ok x → ∃ y, f x z = .ok y) :
    ∃ y, Decode.after r f z = .ok y := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h' x hx
  exact ⟨y, after_ok.2 ⟨x, hx, hy⟩⟩

theorem Decode.after_error {r : Except d.Error α} {e : d.Error} (h : Decode.after r f z = .error e) :
    r = .error e ∨ ∃ x, r = .ok x ∧ f x z = .error e := by
  unfold after at h
  cases r <;> simp_all

theorem Decode.done_ok {x y : α} (h : (Decode.done x : d.Decode α) z = .ok y) : x = y := Except.ok.inj h

theorem Decode.done_error {x : α} {e : d.Error} (h : (Decode.done x : d.Decode α) z = .error e) : False := by cases h

theorem Decode.ite_eq {p : Prop} [Decidable p] {r r' : d.Decode α} {y : Except d.Error α} (h : (if p then r else r') z = y) :
    (p ∧ r z = y) ∨ (¬ p ∧ r' z = y) := by
  split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

theorem Decode.ite_take {p : Prop} [Decidable p] {r r' : d.Decode α} (hp : p) (h : ∃ y, r z = .ok y) :
    ∃ y, (if p then r else r') z = .ok y := by rwa [ite_eq_left hp]

theorem Decode.ite_skip {p : Prop} [Decidable p] {r r' : d.Decode α} (hp : ¬ p) (h : ∃ y, r' z = .ok y) :
    ∃ y, (if p then r else r') z = .ok y := by rwa [ite_eq_right hp]

end

namespace Node

variable {n : d.Node} {c : Content} {α : Type} [FromJson α] {name : String} {z : Option Nat} {p : Nat}
  {default? : Option α}

theorem Says.get?_inside (h : n.Says c) {m : d.Node} (hm : n.get? name = .ok (some m)) : m.rest < n.rest := by
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.get?, Node.foldMembers, ite_eq_right hk] at hm; cases hm
  obtain ⟨cs, rfl⟩ := h.isObject hk
  obtain ⟨ms, hms, _, _⟩ := h.allMembers?
  obtain ⟨v, hv, rfl, _⟩ := get?_member hms hm
  exact h.rest_lt (allMembers?_inside hms hv)

/-! ## A field whose entry is known

In these theorems the reader of `α` is not found as an instance: inside a derived reader it is another one than for `α` itself. -/

section
variable [JsonMeans α]

/-- What `fieldAt` returns is right for the field, if `p` is the entry of the member that `get?` gives. -/
theorem Says.fieldAt_ok {α : Type} {_ : FromJson α} [JsonMeans α] {default? : Option α} [FromJsonSpecBelow n.rest α]
    (h : n.Says c) (hp : n.get? name = .ok (ofEntry d p)) {x : α}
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
    rw [ofEntry, ite_eq_right h0] at ha hp
    obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
    rw [h1]; exact FromJsonSpecBelow.reads_ok h2 (h.get?_inside hp) hx

/-- As `fieldAt_ok`, for a field without a default. -/
theorem Says.fieldAt_ok_absent {α : Type} {_ : FromJson α} [JsonMeans α] [i : FromJsonSpecBelow n.rest α] (h : n.Says c)
    (hp : n.get? name = .ok (ofEntry d p)) {x : α} (hx : n.fieldAt α name p FromJson.onMissing z = .ok x) :
    MeansField d.options z c name absent x := i.onMissing_eq ▸ h.fieldAt_ok hp hx

/-- It returns something if something is right. The default may be another one, as it may depend on fields read before. -/
theorem Says.fieldAt_exists {α : Type} {_ : FromJson α} [JsonMeans α] {default? : Option α} [FromJsonSpecBelow n.rest α]
    (h : n.Says c) (hp : n.get? name = .ok (ofEntry d p)) {x : α}
    {default' : Option α} (hx : MeansField d.options z c name default' x) (hd : default?.isSome = default'.isSome) :
    ∃ x, n.fieldAt α name p default? z = .ok x := by
  have ha := h.get? name
  rw [hp, step_name] at ha
  unfold MeansField at hx
  unfold Node.fieldAt
  split
  · next h0 =>
    rw [ofEntry, ite_eq_left h0] at ha
    rw [Doc.Answers.none ha] at hx
    rw [show default' = some x from hx] at hd
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hd
    exact ⟨y, rfl⟩
  · next h0 =>
    rw [ofEntry, ite_eq_right h0] at ha hp
    obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
    rw [h1] at hx; exact FromJsonSpecBelow.reads_exists h2 (h.get?_inside hp) ⟨x, hx⟩

/-- As `fieldAt_exists`, for a field without a default. -/
theorem Says.fieldAt_exists_absent {α : Type} {_ : FromJson α} [JsonMeans α] [i : FromJsonSpecBelow n.rest α] (h : n.Says c)
    (hp : n.get? name = .ok (ofEntry d p)) {x : α} (hx : MeansField d.options z c name absent x) :
    ∃ x, n.fieldAt α name p FromJson.onMissing z = .ok x := h.fieldAt_exists hp hx (congrArg _ i.onMissing_eq)

omit [FromJson α] in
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

/-- The errors of `fieldAt` are true. -/
theorem Says.fieldAt_holds {α : Type} {_ : FromJson α} {default? : Option α} [FromJsonErrorsBelow n.rest α]
    (h : n.Says c) (hn : ∃ k, d.Contains k n)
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
    exact FromJsonErrorsBelow.read_error h2 (h.get?_inside hp) ⟨_, e1 ▸ hn.value hms hv⟩ he

/-! ## A field by its name -/

theorem field_get? {x : Except d.Error α} (hx : n.field α name default? z = x) :
    (∃ e, n.get? name = .error e ∧ x = .error e) ∨
    ∃ p, n.get? name = .ok (ofEntry d p) ∧ n.fieldAt α name p (default?.or FromJson.onMissing) z = x := by
  unfold Node.field at hx
  cases hm : n.get? name with
  | error e => rw [hm] at hx; exact .inl ⟨e, rfl, hx.symm⟩
  | ok m =>
    rw [hm] at hx
    refine .inr ⟨m.elim 0 (·.entry), ?_, hx⟩
    cases m with
    | none => rfl
    | some m => rw [ofEntry, Option.elim_some, ite_eq_right (get?_entry hm)]

section
variable [JsonMeans α] [i : FromJsonSpecBelow n.rest α]

/-- What `field` returns is right for the field. -/
theorem Says.field_ok (h : n.Says c) {x : α} (hx : n.field α name default? z = .ok x) :
    MeansField d.options z c name (default?.or absent) x := by
  rcases field_get? hx with ⟨_, _, e⟩ | ⟨p, hp, hx⟩
  · cases e
  · exact i.onMissing_eq ▸ h.fieldAt_ok hp hx

/-- `field` returns something if there is something right for the field. -/
theorem Says.field_exists (h : n.Says c) {x : α} (hx : MeansField d.options z c name (default?.or absent) x) :
    ∃ x, n.field α name default? z = .ok x := by
  obtain ⟨m, hm⟩ := h.get?_of_means hx
  rcases field_get? (rfl : n.field α name default? z = _) with ⟨_, e, _⟩ | ⟨p, hp, e⟩
  · rw [hm] at e; cases e
  · rw [← e]; exact h.fieldAt_exists hp hx (by rw [i.onMissing_eq])

end

/-- The errors of `field` are true: a missing field, those of `get?`, and those of the reader of the value. -/
theorem Says.field_holds [FromJsonErrorsBelow n.rest α] (h : n.Says c) (hn : ∃ k, d.Contains k n) {e : d.Error}
    (he : n.field α name default? z = .error e) : e.Holds := by
  rcases field_get? he with ⟨_, h1, e⟩ | ⟨p, hp, hx⟩
  · cases e; exact h.get?_holds hn h1
  · exact h.fieldAt_holds hn hp hx

/-! ## All fields in one pass -/

section
variable {names : Array String} {unknown : Option (String → DecodeError.Kind)}

theorem place_spec (k : d.Node) (names : Array String) : ∀ j i, names.size - i = j → i ≤ names.size →
    (∃ h : k.place names i < names.size, k.is names[k.place names i] = true) ∨
      (k.place names i = names.size ∧ ∀ l (h : l < names.size), i ≤ l → k.is names[l] = false) := by
  intro j
  induction j with
  | zero =>
    intro i hj hi
    rw [place, dite_eq_right (by omega)]
    exact .inr ⟨rfl, fun l h h' => by omega⟩
  | succ j ih =>
    intro i hj hi
    rw [place, dite_eq_left (show i < names.size by omega)]
    split
    · next h => exact .inl ⟨by omega, h⟩
    · next h =>
      rcases ih (i + 1) (by omega) (by omega) with h1 | ⟨h1, h2⟩
      · exact .inl h1
      · refine .inr ⟨h1, fun l hl hl' => ?_⟩
        rcases Nat.eq_or_lt_of_le hl' with rfl | hl'
        · simpa using h
        · exact h2 l hl hl'

/-- `place` finds the name of `k`, or it is none of the `names`. -/
theorem SaysString.place {k : d.Node} {us : List UInt16} (hk : k.SaysString us) (names : Array String) :
    (∃ h : k.place names < names.size, d.options.text us = some names[k.place names]) ∨
      (k.place names = names.size ∧ ∀ s ∈ names, d.options.text us ≠ some s) := by
  rcases place_spec k names _ 0 rfl (Nat.zero_le _) with ⟨h, h1⟩ | ⟨h, h1⟩
  · exact .inl ⟨h, hk.is.1 h1⟩
  · refine .inr ⟨h, fun s hs e => ?_⟩
    obtain ⟨l, hl, rfl⟩ := Array.mem_iff_getElem.1 hs
    exact Bool.noConfusion ((hk.is.2 e).symm.trans (h1 l hl (Nat.zero_le _)))

theorem SaysString.display {k : d.Node} {us : List UInt16} (hk : k.SaysString us) : k.display = shown us := name_shown hk

/-- The step of `entries`. -/
@[expose] def entriesStep (names : Array String) (unknown : Option (String → DecodeError.Kind)) (s : Array Nat)
    (m : d.Node × d.Node) : Except d.Error (Array Nat) :=
  if h : m.1.place names < s.size then
    match m.1.choose s[m.1.place names] m.2 with
    | .ok p => .ok (s.set (m.1.place names) p h)
    | .error e => .error e
  else match unknown with
    | some f => m.1.fail (f m.1.display)
    | none => .ok s

/-- One step changes the entry of the name of the member as `get?` would, and no other; or the name is unknown. -/
theorem entriesStep_spec (hd : names.toList.Nodup) {s : Array Nat} (hs : s.size = names.size) {m : d.Node × d.Node}
    {us : List UInt16} (hm : m.1.SaysString us) :
    (∀ {s'}, entriesStep names unknown s m = .ok s' → s'.size = names.size ∧
      (∀ i (h : i < names.size), pick names[i] (s.getD i 0) m = .ok (s'.getD i 0)) ∧
      (unknown.isSome → ∃ name ∈ names, d.options.text us = some name)) ∧
    ∀ {e}, entriesStep names unknown s m = .error e →
      (∃ i, ∃ h : i < names.size, pick names[i] (s.getD i 0) m = .error e) ∨
      ∃ f, unknown = some f ∧ e = ⟨m.1, f (shown us)⟩ ∧ ∀ name ∈ names, d.options.text us ≠ some name := by
  have get : ∀ {i} (s : Array Nat) (h : i < s.size), s.getD i 0 = s[i] := fun s h => by simp [h]
  unfold entriesStep
  rcases hm.place names with ⟨h, h1⟩ | ⟨h, h1⟩
  · generalize m.1.place names = j at h h1
    rw [dite_eq_left (show j < s.size by omega)]
    have hj : m.1.is names[j] = true := hm.is.2 h1
    cases hc : m.1.choose s[j] m.2 with
    | error e =>
      refine ⟨fun h => (by cases h), fun he => ?_⟩
      cases he
      exact .inl ⟨j, h, by rw [pick, ite_eq_left hj, get s (by omega), hc]⟩
    | ok p =>
      refine ⟨fun h' => ?_, fun he => (by cases he)⟩
      cases h'
      refine ⟨by simpa using hs, fun i hi => ?_, fun _ => ⟨_, Array.getElem_mem h, h1⟩⟩
      rw [get s (by omega), get _ (by simp; omega), Array.getElem_set]
      by_cases hij : j = i
      · subst hij
        rw [pick, ite_eq_left hj, hc, ite_eq_left rfl]
      · rw [ite_eq_right hij, pick, ite_eq_right]
        intro h2
        have h2 := (hm.is.1 h2).symm.trans h1
        have h2 := Option.some.inj h2
        exact hij ((List.Nodup.getElem_inj hd (hi := by simpa using h) (hj := by simpa using hi)).1 (by simpa using h2.symm))
  · rw [dite_eq_right (by omega)]
    have none : ∀ i (h : i < names.size), pick names[i] (s.getD i 0) m = .ok (s.getD i 0) := fun i hi => by
      rw [pick, ite_eq_right]
      intro h2
      exact h1 _ (Array.getElem_mem hi) (hm.is.1 h2)
    cases unknown with
    | none => exact ⟨fun h' => by cases h'; exact ⟨hs, none, fun h => by cases h⟩, fun h => by cases h⟩
    | some f =>
      refine ⟨fun h' => (by cases h'), fun he => .inr ⟨f, rfl, ?_, h1⟩⟩
      cases he; rw [hm.display]

private theorem entries_fold (hd : names.toList.Nodup) : ∀ {l : List (d.Node × d.Node)} {s : Array Nat}, s.size = names.size →
    (∀ m ∈ l, ∃ us, m.1.SaysString us) →
    (∀ {s'}, l.foldlM (entriesStep names unknown) s = .ok s' → s'.size = names.size ∧
      (∀ i (h : i < names.size), l.foldlM (pick names[i]) (s.getD i 0) = .ok (s'.getD i 0)) ∧
      (unknown.isSome → ∀ m ∈ l, ∀ us, m.1.SaysString us → ∃ name ∈ names, d.options.text us = some name)) ∧
    ∀ {e}, l.foldlM (entriesStep names unknown) s = .error e →
      (∃ i, ∃ h : i < names.size, l.foldlM (pick names[i]) (s.getD i 0) = .error e) ∨
      ∃ f, unknown = some f ∧ ∃ m ∈ l, ∃ us, m.1.SaysString us ∧ e = ⟨m.1, f (shown us)⟩ ∧
        ∀ name ∈ names, d.options.text us ≠ some name := by
  intro l
  induction l with
  | nil => intro s hs _; exact ⟨fun h => by cases h; exact ⟨hs, fun _ _ => rfl, by simp⟩, fun h => by cases h⟩
  | cons m l ih =>
    intro s hs hl
    obtain ⟨us, hu⟩ := hl m (by simp)
    obtain ⟨h1, h2⟩ := entriesStep_spec (unknown := unknown) hd hs hu
    simp only [List.foldlM_cons]
    cases h : entriesStep names unknown s m with
    | error e' =>
      refine ⟨fun h => (by cases h), fun he => ?_⟩
      cases he
      rcases h2 h with ⟨i, hi, h3⟩ | ⟨f, rfl, h3, h4⟩
      · exact .inl ⟨i, hi, by rw [h3]; rfl⟩
      · exact .inr ⟨f, rfl, m, by simp, us, hu, h3, h4⟩
    | ok s₁ =>
      obtain ⟨h3, h4, h5⟩ := h1 h
      obtain ⟨h6, h7⟩ := ih h3 fun m hm => hl m (by simp [hm])
      refine ⟨fun hs' => ?_, fun he => ?_⟩
      · obtain ⟨h8, h9, h10⟩ := h6 hs'
        refine ⟨h8, fun i hi => by rw [h4 i hi]; exact h9 i hi, fun hu' m' hm' us' hus' => ?_⟩
        rcases List.mem_cons.1 hm' with rfl | hm'
        · obtain ⟨name, hn, h11⟩ := h5 hu'
          refine ⟨name, hn, ?_⟩
          have := (hu.is (s := name)).2 h11
          exact hus'.is.1 this
        · exact h10 hu' m' hm' us' hus'
      · rcases h7 he with ⟨i, hi, h8⟩ | ⟨f, hf, m', hm', h8⟩
        · exact .inl ⟨i, hi, by rw [h4 i hi]; exact h8⟩
        · exact .inr ⟨f, hf, m', by simp [hm'], h8⟩

private theorem get?_eq {ms : Array (d.Node × d.Node)} (h : n.allMembers? = .ok ms) :
    n.get? name = (ms.toList.foldlM (pick name) 0).map (ofEntry d) := by
  rw [Node.get?, foldMembers_all h]
  show (ms.toList.foldlM (pick name) 0).bind _ = _
  cases ms.toList.foldlM (pick name) 0 <;> rfl

theorem entries_eq : n.entries names unknown = n.foldMembers (fun s k v => entriesStep names unknown s (k, v))
    (Array.replicate names.size 0) := by
  unfold entries
  rfl

private theorem replicate_getD {k i : Nat} : (Array.replicate k 0).getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl

/-- **After the pass** each name has the entry of the member that `get?` gives for it, or 0 if there is none; and if unknown
names are errors, there is none of them. -/
theorem Says.entries_ok (h : n.Says c) (hd : names.toList.Nodup) {s : Array Nat} (hs : n.entries names unknown = .ok s) :
    IsObject c ∧ s.size = names.size ∧ (∀ i (h : i < names.size), n.get? names[i] = .ok (ofEntry d (s.getD i 0))) ∧
      (unknown.isSome → d.options.Only c names) := by
  rw [entries_eq] at hs
  have hk : n.code = kObject := by
    apply Classical.byContradiction; intro hk
    rw [Node.foldMembers, ite_eq_right hk] at hs; cases hs
  obtain ⟨cs, rfl⟩ := h.isObject hk
  obtain ⟨ms, hms, hsz, hns⟩ := h.allMembers?
  rw [foldMembers_all hms] at hs
  obtain ⟨h1, h2, h3⟩ := (entries_fold hd (by simp) fun m hm => h.names hms m (by simpa using hm)).1 hs
  refine ⟨⟨cs, rfl⟩, h1, fun i hi => ?_, fun hu cs' e m hm => ?_⟩
  · have := h2 i hi
    rw [replicate_getD] at this
    rw [get?_eq hms, this]; rfl
  · cases e
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hm
    exact h3 hu ms[j] (by simp) _ (hns j (by omega) hj).1

/-- The pass succeeds on an object if `get?` does for each name, and unknown names are ignored or do not occur. -/
theorem Says.entries_exists (h : n.Says c) (hd : names.toList.Nodup) (hc : IsObject c)
    (hg : ∀ i (h : i < names.size), ∃ m, n.get? names[i] = .ok m) (hu : unknown.isSome → d.options.Only c names) :
    ∃ s, n.entries names unknown = .ok s := by
  obtain ⟨cs, rfl⟩ := hc
  obtain ⟨ms, hms, hsz, hns⟩ := h.allMembers?
  cases hs : n.entries names unknown with
  | ok s => exact ⟨s, rfl⟩
  | error e =>
    rw [entries_eq, foldMembers_all hms] at hs
    rcases (entries_fold hd (by simp) fun m hm => h.names hms m (by simpa using hm)).2 hs with
      ⟨i, hi, h1⟩ | ⟨f, rfl, m, hm, us, hus, _, h1⟩
    · rw [replicate_getD] at h1
      obtain ⟨m, hm⟩ := hg i hi
      rw [get?_eq hms, h1] at hm; cases hm
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hm)
      have h2 := hns j hj (by omega)
      obtain ⟨name, hn, h3⟩ := hu rfl _ rfl _ (List.getElem_mem (show j < cs.length by omega))
      exact absurd (hus.is.1 (h2.1.is.2 h3)) (h1 name hn)

/-- **An error of the pass** is one of `get?` for one of the names, or the node is no object, or the error is `unknown` at the
name of a member that is none of the `names`. -/
theorem Says.entries_error (h : n.Says c) (hd : names.toList.Nodup) (hn : ∃ k, d.Contains k n) {e : d.Error}
    (hs : n.entries names unknown = .error e) : e.Holds ∨
      ∃ f, unknown = some f ∧ ∃ (ms : Array (d.Node × d.Node)), n.allMembers? = .ok ms ∧ ∃ m ∈ ms, ∃ us, m.1.SaysString us ∧
        e = ⟨m.1, f (shown us)⟩ ∧ ∀ name ∈ names, d.options.text us ≠ some name := by
  rw [entries_eq] at hs
  by_cases hk : n.code = kObject
  · obtain ⟨cs, rfl⟩ := h.isObject hk
    obtain ⟨ms, hms, _, _⟩ := h.allMembers?
    rw [foldMembers_all hms] at hs
    rcases (entries_fold hd (by simp) fun m hm => h.names hms m (by simpa using hm)).2 hs with
      ⟨i, hi, h1⟩ | ⟨f, hf, m, hm, h1⟩
    · rw [replicate_getD] at h1
      exact .inl (h.get?_holds hn (by rw [get?_eq hms, h1]; rfl))
    · exact .inr ⟨f, hf, ms, hms, m, by simpa using hm, h1⟩
  · exact .inl (h.foldMembers_wrongType hn hk hs)

/-- The errors of the pass are true, if unknown names are ignored or are the error `unknownField`. -/
theorem Says.entries_holds (h : n.Says c) (hd : names.toList.Nodup) (hn : ∃ k, d.Contains k n) {e : d.Error}
    (hu : unknown = none ∨ unknown = some .unknownField) (hs : n.entries names unknown = .error e) : e.Holds := by
  rcases h.entries_error hd hn hs with h | ⟨f, hf, ms, hms, m, hm, us, hus, rfl, h1⟩
  · exact h
  · rcases hu with rfl | rfl
    · cases hf
    · cases hf
      obtain ⟨k, hn⟩ := hn
      exact ⟨⟨⟨us, hus, rfl⟩, n, ms, hms, m, hm, rfl⟩, _, hn.name hms hm⟩
end

end Node

end Doc

end JsonLib
