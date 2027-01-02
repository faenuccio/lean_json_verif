/-
# The parts of derived proofs that data come back

What `deriving LawfulJson` composes. `ReadOptions.Gives.fields` says for each member of `Internal.object`, the tree that derived
writers make, what the content says under its name; `Says.fieldAt_eq`, `fieldAt_option`, `fieldAt_optionNull`, `variant_plain_eq` and so on say what the
derived reader then returns.
-/
module

public import JsonLibVerif.TreeMap
public import JsonLibVerif.Monotone
public import JsonLib.Internal.Object

public section

namespace JsonLib

open JsonSpec Internal

/-! ## Contents that have the value of a tree -/

/-- The content `c` says `m` under the `name`: with `none` it has no such member. -/
@[expose] def GivesField (o : ReadOptions) (c : Content) (name : String) : Option Json → Prop
  | some j => ∃ c', o.member c name = some (some c') ∧ o.Gives c' j
  | none => o.member c name = some none

/-- `GivesField` for each name with its value. -/
@[expose] def GivesFields (o : ReadOptions) (c : Content) : List String → List (Option Json) → Prop
  | k :: ks, m :: ms => GivesField o c k m ∧ GivesFields o c ks ms
  | _, _ => True

/-- The element `i` of `c`, an array of `k`, gives `j`. -/
@[expose] def GivesItem (o : ReadOptions) (c : Content) (k i : Nat) (j : Json) : Prop :=
  ∃ cs, c = .array cs ∧ cs.length = k ∧ ∃ c', cs[i]? = some c' ∧ o.Gives c' j

/-- `GivesItem` for each element from `i` on. -/
@[expose] def GivesItems (o : ReadOptions) (c : Content) (k : Nat) : Nat → List Json → Prop
  | _, [] => True
  | i, j :: js => GivesItem o c k i j ∧ GivesItems o c k (i + 1) js

theorem lookup_present : ∀ {names : List String} {values : List (Option Json)} {k : String} {v : Value}, names.Nodup →
    Value.lookup ((present names values).map Internal.member) k.toList = some v → k ∈ names
  | [], _, _, _, _, h => by simp [present, Value.lookup] at h
  | _ :: _, [], _, _, _, h => by simp [present, Value.lookup] at h
  | n :: ns, none :: vs, k, v, hn, h => .tail _ (lookup_present (List.nodup_cons.1 hn).2 (values := vs) h)
  | n :: ns, some j :: vs, k, v, hn, h => by
    have e : present (n :: ns) (some j :: vs) = (n, j) :: present ns vs := rfl
    rw [e, List.map_cons, Value.lookup_cons] at h
    split at h
    · next e => cases toList_inj.1 e; exact .head _
    · exact .tail _ (lookup_present (List.nodup_cons.1 hn).2 h)

theorem value_object (names : List String) (hn : names.Nodup) (values : List (Option Json)) :
    (object names hn values).value = .object ((present names values).map Internal.member) := by
  rw [object, Json.value_obj]
  simp only
  generalize present names values = ms
  congr 1
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [Internal.member] using ih

variable {o : ReadOptions} {c : Content}

/-- **The members of an object**: what is written under each name is what the content says under it, and it has no other names. -/
theorem ReadOptions.Gives.fields {names : List String} {hn : names.Nodup} {values : List (Option Json)}
    (h : o.Gives c (Internal.object names hn values)) : IsObject c ∧ GivesFields o c names values ∧ o.Only c names.toArray := by
  obtain ⟨v, hv, he⟩ := h
  rw [value_object] at he
  obtain ⟨vs, rfl⟩ : ∃ vs, v = .object vs := by cases he with | object => exact ⟨_, rfl⟩
  obtain ⟨ms, rfl⟩ : ∃ ms, c = .object ms := by
    cases c with
    | object ms => exact ⟨ms, rfl⟩
    | _ => simp [Content.value?] at hv
  cases he with
  | object hd hi =>
  refine ⟨⟨ms, rfl⟩, ?_, fun ms' e m hm => ?_⟩
  · have key : ∀ (ks : List String) (vals : List (Option Json)), ks.Nodup →
        (∀ k ∈ ks, Value.lookup ((present names values).map Internal.member) k.toList =
          Value.lookup ((present ks vals).map Internal.member) k.toList) → GivesFields o (.object ms) ks vals := by
      intro ks
      induction ks with
      | nil => intro _ _ _; trivial
      | cons k ks ih =>
        intro vals hk hl
        obtain ⟨hk1, hk2⟩ := List.nodup_cons.1 hk
        cases vals with
        | nil => trivial
        | cons m vals =>
        have h1 := ReadOptions.member_value hv k
        have h2 := hl k (.head _)
        have hd := hd k.toList
        have hi := hi k.toList
        rw [h2] at hd hi
        cases m with
        | none =>
          have e : present (k :: ks) (none :: vals) = present ks vals := rfl
          rw [e] at hd hi
          have h0 : Value.lookup ((present ks vals).map Internal.member) k.toList = none := by
            cases hh : Value.lookup ((present ks vals).map Internal.member) k.toList with
            | none => rfl
            | some v => exact absurd (lookup_present hk2 hh) hk1
          refine ⟨?_, ih vals hk2 fun k' hk' => by rw [hl k' (.tail _ hk'), e]⟩
          rw [h0] at hd
          show o.member _ k = some none
          generalize o.member (.object ms) k = r at h1
          match r with
          | some (some c') => obtain ⟨_, _, h3⟩ := h1; rw [h3] at hd; simp at hd
          | some none => rfl
          | none => exact h1.elim
        | some j =>
          have e : present (k :: ks) (some j :: vals) = (k, j) :: present ks vals := rfl
          rw [e, List.map_cons, Value.lookup_cons] at hd hi
          simp only [Internal.member, ite_true] at hd hi
          refine ⟨?_, ih vals hk2 fun k' hk' => by
            rw [hl k' (.tail _ hk'), e, List.map_cons, Value.lookup_cons, ite_eq_right]
            rintro e; cases toList_inj.1 e; exact hk1 hk'⟩
          show ∃ c', o.member _ k = some (some c') ∧ o.Gives c' j
          generalize o.member (.object ms) k = r at h1
          match r with
          | some (some c') => obtain ⟨v, h3, h4⟩ := h1; exact ⟨c', rfl, v, h3, hi _ _ h4 rfl⟩
          | some none => rw [h1] at hd; simp at hd
          | none => exact h1.elim
    exact key names values hn fun _ _ => rfl
  · cases e
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (ReadOptions.text_isSome hv m hm)
    refine ⟨k, ?_, hk⟩
    have h1 := ReadOptions.member_value hv k
    have h2 : o.named k ms ≠ [] := by
      intro e
      have : m.2 ∈ o.named k ms := List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, by simp [hk]⟩, rfl⟩
      rw [e] at this; cases this
    have h3 : (Value.lookup vs k.toList).isSome := by
      generalize hr : o.member (.object ms) k = r at h1
      match r with
      | some (some c') => obtain ⟨v, _, h4⟩ := h1; rw [h4]; rfl
      | some none =>
        exfalso
        unfold ReadOptions.member at hr
        simp only at hr
        cases hr' : o.repeatedNames <;> rw [hr'] at hr <;> simp at hr <;> first | exact h2 hr | exact h2 hr.2
      | none => exact h1.elim
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hd _).1 h3)
    simpa using lookup_present hn hv

/-- Where the reader has the same names in another order. -/
theorem ReadOptions.Only.mono {names names' : List String} (h : o.Only c names.toArray) (hn : ∀ k ∈ names, k ∈ names') :
    o.Only c names'.toArray := fun ms e m hm => by
  obtain ⟨k, hk, ht⟩ := h ms e m hm
  exact ⟨k, by simpa using hn k (by simpa using hk), ht⟩

/-- A constructor with arguments. -/
theorem ReadOptions.Gives.tagged {name : String} {hn : [name].Nodup} {j : Json} (h : o.Gives c (Internal.object [name] hn [some j])) :
    ∃ c', o.Tagged c name c' ∧ o.Gives c' j := by
  obtain ⟨_, ⟨⟨c', h1, h2⟩, _⟩, h3⟩ := h.fields
  exact ⟨c', ⟨h3, h1⟩, h2⟩

/-- A constructor without arguments. -/
theorem ReadOptions.Gives.str {s : String} (h : o.Gives c (.str s)) : Means o c s := by
  obtain ⟨_, hv, he⟩ := h
  exact content_string hv he

/-- **The elements of an array** of a known length. -/
theorem ReadOptions.Gives.items {js : List Json} (h : o.Gives c (.arr js.toArray)) :
    (∃ cs, c = .array cs ∧ cs.length = js.length) ∧ GivesItems o c js.length 0 js := by
  obtain ⟨v, hv, he⟩ := h
  rw [Json.value_arr] at he
  obtain ⟨cs, rfl, hl, hi⟩ := content_array hv he
  simp only [List.length_map] at hl hi
  refine ⟨⟨cs, rfl, hl⟩, ?_⟩
  have key : ∀ (l : List Json) (i : Nat), (∀ k, l[k]? = js[i + k]?) → i + l.length = js.length →
      GivesItems o (.array cs) js.length i l := by
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons j l ih =>
      intro i h1 h2
      simp only [List.length_cons] at h2
      refine ⟨⟨cs, rfl, hl, cs[i]'(by omega), List.getElem?_eq_getElem (by omega), ?_⟩, ih (i + 1) (fun k => ?_) (by omega)⟩
      · obtain ⟨w, h3, h4⟩ := hi i (by omega) (by omega)
        have e := h1 0
        rw [List.getElem?_cons_zero, Nat.add_zero, List.getElem?_eq_getElem (by omega)] at e
        exact ⟨w, h3, by rw [Option.some.inj e]; simpa using h4⟩
      · rw [show i + 1 + k = i + (k + 1) by omega, ← h1 (k + 1), List.getElem?_cons_succ]
  exact key js 0 (fun k => by rw [Nat.zero_add]) (by omega)

theorem object_ne_null {names : List String} {hn : names.Nodup} {values : List (Option Json)} :
    object names hn values ≠ .null := nofun

/-! ## What the reader returns -/

namespace Doc

variable {d : Doc} {n : d.Node}

section
variable {α β : Type} {r : d.Decode α} {f : α → d.Decode β}

theorem Decode.andThen_eq {x : α} {y : β} (h : r = .ok x) (h' : f x = .ok y) : r.andThen f = .ok y :=
  andThen_ok.2 ⟨x, h, h'⟩

theorem Decode.take_eq {p : Prop} [Decidable p] {r r' : d.Decode α} {y : α} (hp : p) (h : r = .ok y) :
    (if p then r else r') = .ok y := by rwa [ite_eq_left hp]

theorem Decode.skip_eq {p : Prop} [Decidable p] {r r' : d.Decode α} {y : α} (hp : ¬ p) (h : r' = .ok y) :
    (if p then r else r') = .ok y := by rwa [ite_eq_right hp]
end

namespace Node

/-- The pass over the elements of an array of a known length succeeds. -/
theorem Says.items_of_gives (h : n.Says c) {js : List Json} {k : Nat} (hg : d.options.Gives c (.arr js.toArray))
    (hk : js.length = k) : ∃ ms, n.items k = .ok ms := by
  obtain ⟨⟨cs, rfl, hl⟩, _⟩ := hg.items
  exact h.items_exists (hl.trans hk)

theorem Says.get?_of_gives (h : n.Says c) {name : String} {m : Option Json} (hg : GivesField d.options c name m) :
    ∃ m', n.get? name = .ok m' := by
  have ha := h.get? name
  rw [step_name] at ha
  cases m with
  | some j => obtain ⟨c', h1, _⟩ := hg; rw [h1] at ha; obtain ⟨m, hm, _⟩ := Doc.Answers.of_some ha; exact ⟨_, hm⟩
  | none => have hg : d.options.member c name = some none := hg; rw [hg] at ha; exact ⟨_, Doc.Answers.of_none ha⟩

section
variable {α : Type} {_ : FromJson α} [ToJson α] [JsonOk α] {name : String} {p : Nat} {default? : Option α}

/-- The value of a field that is written comes back. -/
theorem Says.fieldAt_eq [LawfulJsonBelow (Internal.Doc.Node.rest n) α] (h : n.Says c) (hp : n.get? name = .ok (ofEntry d p))
    (hpi : d.PlainIntegers) {x : α}
    (hg : GivesField d.options c name (some (ToJson.toJson x))) (hx : Ok d.options.zerosAllowed x) :
    n.fieldAt α name p default? = .ok x := by
  obtain ⟨c', h1, h2⟩ := hg
  have ha := h.get? name
  rw [step_name, h1] at ha
  obtain ⟨m, hm, hs⟩ := Doc.Answers.of_some ha
  have hi := h.get?_inside hm
  rw [hp, ofEntry] at hm
  have h0 : p ≠ 0 := fun e => by rw [ite_eq_left e] at hm; cases hm
  rw [ite_eq_right h0] at hm
  cases hm
  unfold Node.fieldAt
  simp only [ite_eq_right h0]
  exact LawfulJsonBelow.read_toJson hs hi hpi h2 hx

/-- So does that of a field of a type `Option α` that is left out for `none` and read as `Internal.OptionField α`, if `none` is
also what an absent field gives. -/
theorem Says.fieldAt_option {default? : Option (Internal.OptionField α)} [LawfulJsonBelow (Internal.Doc.Node.rest n) α] (h : n.Says c)
    (hp : n.get? name = .ok (ofEntry d p)) (hpi : d.PlainIntegers) {x : Option α}
    (hg : GivesField d.options c name (optionMap x fun y _ => ToJson.toJson y)) (hx : Ok d.options.zerosAllowed x)
    (hd : default? = some none) :
    n.fieldAt (Internal.OptionField α) name p default? = .ok x := by
  cases x with
  | some a => exact h.fieldAt_eq (α := Internal.OptionField α) (x := some a) hp hpi hg ⟨a, rfl, hx a rfl⟩
  | none =>
    have hg : d.options.member c name = some none := hg
    have ha := h.get? name
    rw [step_name, hg, hp] at ha
    have hm := Except.ok.inj (Doc.Answers.of_none ha)
    have h0 : p = 0 := by
      apply Classical.byContradiction; intro h0
      rw [ofEntry, ite_eq_right h0] at hm; cases hm
    unfold Node.fieldAt
    simp only [ite_eq_left h0, hd]

/-- So does that of a field that is left out for `none`, if `none` is also what an absent field gives: in a type with
`json_null_as_none`, where the field is read as an `Option α`. -/
theorem Says.fieldAt_optionNull {default? : Option (Option α)} [LawfulJsonBelow (Internal.Doc.Node.rest n) α] [NeverNull α] (h : n.Says c)
    (hp : n.get? name = .ok (ofEntry d p)) (hpi : d.PlainIntegers) {x : Option α}
    (hg : GivesField d.options c name (optionMap x fun y _ => ToJson.toJson y)) (hx : Ok d.options.zerosAllowed x)
    (hd : default? = some none) :
    n.fieldAt (Option α) name p default? = .ok x := by
  cases x with
  | some a => exact h.fieldAt_eq (x := some a) hp hpi hg hx
  | none =>
    have hg : d.options.member c name = some none := hg
    have ha := h.get? name
    rw [step_name, hg, hp] at ha
    have hm := Except.ok.inj (Doc.Answers.of_none ha)
    have h0 : p = 0 := by
      apply Classical.byContradiction; intro h0
      rw [ofEntry, ite_eq_right h0] at hm; cases hm
    unfold Node.fieldAt
    simp only [ite_eq_left h0, hd]

theorem Says.read_eq {m : d.Node} {c' : Content} [LawfulJsonBelow (Internal.Doc.Node.rest n) α] (h : m.Says c') (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n))
    (hpi : d.PlainIntegers) {x : α}
    (hg : d.options.Gives c' (ToJson.toJson x)) (hx : Ok d.options.zerosAllowed x) : FromJson.read m = .ok x :=
  LawfulJsonBelow.read_toJson h hm hpi hg hx

theorem Items.read_eq [LawfulJsonBelow (Internal.Doc.Node.rest n) α] {k i : Nat} {ms : Array d.Node} {m₀ : d.Node} (h : Items n c k ms) (hi : i < k)
    (hpi : d.PlainIntegers) {x : α} (hg : GivesItem d.options c k i (ToJson.toJson x)) (hx : Ok d.options.zerosAllowed x) :
    FromJson.read (ms.getD i m₀) = .ok x := by
  obtain ⟨_, c', e, h2, h3⟩ := h.says i hi m₀
  obtain ⟨cs, rfl, _, c'', h4, h5⟩ := hg
  cases e
  cases h2.symm.trans h4
  exact LawfulJsonBelow.read_toJson h3 (h.inside i hi m₀) hpi h5 hx
end

end Node
end Doc

/-! ## Recursive types -/

/-- To prove an instance for a node, it may be used for the nodes inside. -/
theorem LawfulJsonBelow.intro {b : Nat} {α : Type} [ToJson α] [FromJson α] [JsonOk α] (h : ∀ {a : α} {d : Doc} {n : d.Node}
    {c : Content}, n.Says c → (Internal.Doc.Node.rest n) < b → LawfulJsonBelow (Internal.Doc.Node.rest n) α → d.PlainIntegers → d.options.Gives c (toJson a) →
      Ok d.options.zerosAllowed a → FromJson.read n = .ok a) : LawfulJsonBelow b α := by
  have key : ∀ k, k ≤ b → LawfulJsonBelow k α := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      exact ⟨fun h' hb => h h' (by omega) (ih _ hb (by omega))⟩
  exact key b (Nat.le_refl _)

/-- For the nodes inside `n`, the reader used for the parts is the reader itself. -/
theorem LawfulJsonBelow.inside {α : Type} [ToJson α] [FromJson α] [JsonOk α] {d : Doc} {n : d.Node}
    {go : {d' : Doc} → (m : d'.Node) → (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) → d'.Decode α} (h : LawfulJsonBelow (Internal.Doc.Node.rest n) α)
    (hgo : ∀ {d' : Doc} (m : d'.Node) (hm : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n)), go m hm = FromJson.read m) :
    @LawfulJsonBelow (Internal.Doc.Node.rest n) α _ (Doc.Decode.inside n go) _ :=
  @LawfulJsonBelow.mk _ _ _ (Doc.Decode.inside n go) _ (fun {a d' m c} h' hb hpi hg hx => by
    show (if h : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) then go m h else _) = _
    rw [dite_eq_left hb, hgo]
    exact h.read_toJson h' hb hpi hg hx)

/-! `Ok` for a recursive type is the least relation that holds for a datum if it holds for the parts, as with `Means` in
`Monotone.lean`. -/

open Lean.Order

universe u

local notation "Grows " R:max => @monotone _ _ Prop ImplicationOrder.instOrder R

variable {γ : Type u} [PartialOrder γ] {α β : Type} {z : Option Nat}

@[partial_fixpoint_monotone] theorem ok_grows_mk (R : γ → Option Nat → α → Prop) (x : α) (h : Grows (fun f => R f z x)) :
    Grows (fun f => @Ok α ⟨R f⟩ z x) := h

@[partial_fixpoint_monotone] theorem ok_grows_array (i : γ → JsonOk α) (x : Array α)
    (h : ∀ z x, Grows (fun f => @Ok _ (i f) z x)) : Grows (fun f => @Ok (Array α) (@instJsonOkArray α (i f)) z x) :=
  fun a b hab h1 y hy => h _ _ a b hab (h1 y hy)

@[partial_fixpoint_monotone] theorem ok_grows_list (i : γ → JsonOk α) (x : List α)
    (h : ∀ z x, Grows (fun f => @Ok _ (i f) z x)) : Grows (fun f => @Ok (List α) (@instJsonOkList α (i f)) z x) :=
  fun a b hab h1 y hy => h _ _ a b hab (h1 y hy)

@[partial_fixpoint_monotone] theorem ok_grows_option (i : γ → JsonOk α) (x : Option α)
    (h : ∀ z x, Grows (fun f => @Ok _ (i f) z x)) : Grows (fun f => @Ok (Option α) (@instJsonOkOption α (i f)) z x) :=
  fun a b hab h1 y hy => h _ _ a b hab (h1 y hy)

@[partial_fixpoint_monotone] theorem ok_grows_optionField (i : γ → JsonOk α) (x : Internal.OptionField α)
    (h : ∀ z x, Grows (fun f => @Ok _ (i f) z x)) :
    Grows (fun f => @Ok (Internal.OptionField α) (@instJsonOkOptionField α (i f)) z x) :=
  fun a b hab ⟨y, h1, h2⟩ => ⟨y, h1, h _ _ a b hab h2⟩

@[partial_fixpoint_monotone] theorem ok_grows_prod (i : γ → JsonOk α) (j : γ → JsonOk β) (x : α × β)
    (h : ∀ z x, Grows (fun f => @Ok _ (i f) z x)) (h' : ∀ z x, Grows (fun f => @Ok _ (j f) z x)) :
    Grows (fun f => @Ok (α × β) (@instJsonOkProd α β (i f) (j f)) z x) :=
  fun a b hab h1 => ⟨h _ _ a b hab h1.1, h' _ _ a b hab h1.2⟩

end JsonLib
