/-
# Typed data written and read back

`LawfulJson α`: what `toJson` gives is read back as the same datum, from whatever text, if the datum is one of those that
`JsonOk α` names (`Ok`). There is an instance for each type of the library. `fromString?_toJsonString`: the text that
`toJsonString` writes gives the same datum. As in `Read.lean` the statement is made for each bound on the size of a node, for
the induction over recursive types.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.OfFloat
public import JsonLibVerif.Fixed
public import JsonLibVerif.RoundTrip
public import JsonLib.ToJson
public import JsonLibVerif.WrittenPlain

public section

namespace JsonLib

open JsonSpec Internal

/-- The value of `c`, as the options treat lone surrogates and repeated names, is that of `j` up to the order of members. -/
@[expose] def ReadOptions.Gives (o : ReadOptions) (c : Content) (j : Json) : Prop :=
  ∃ v, c.value? o.policy = some v ∧ Value.Equiv v j.value

/-- Which data come back if they are written and read. -/
class JsonOk (α : Type) where
  /-- The condition under which `x` comes back if the reader has the limit `z` on zeros. With `none` it is true for all data of
  most types; for `Float` it is false for `-0.0`. -/
  Ok : Option Nat → α → Prop := fun _ _ => True

export JsonOk (Ok)

/-- What is read is what was written, for nodes with fewer than `b` entries from them on (`Internal.Doc.Node.rest`). -/
class LawfulJsonBelow (b : Nat) (α : Type) [ToJson α] [FromJson α] [JsonOk α] : Prop where
  read_toJson {a : α} {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hb : (Internal.Doc.Node.rest n) < b)
    (hp : d.PlainIntegers) : d.options.Gives c (toJson a) → Ok d.options.zerosAllowed a → FromJson.read n = .ok a

/-- What is read is what was written (`LawfulJson.read_toJson`). -/
abbrev LawfulJson (α : Type) [ToJson α] [FromJson α] [JsonOk α] : Prop := ∀ b, LawfulJsonBelow b α

theorem LawfulJsonBelow.mono {α : Type} [ToJson α] [FromJson α] [JsonOk α] {b b' : Nat} (h : LawfulJsonBelow b α) (hb : b' ≤ b) :
    LawfulJsonBelow b' α := ⟨fun h' hb' => h.read_toJson h' (by omega)⟩

/-- A node whose value is that of `toJson a`, up to the order of members, is read as `a`, in a document whose integers are
written as the option `integers` asks (`Doc.PlainIntegers`). -/
theorem LawfulJson.read_toJson {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] {a : α} {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) (hp : d.PlainIntegers) (hg : d.options.Gives c (toJson a)) (ha : Ok d.options.zerosAllowed a) :
    FromJson.read n = .ok a := LawfulJsonBelow.read_toJson h (Nat.lt_succ_self _) hp hg ha

/-- The same, in terms of the tree of the node. -/
theorem LawfulJson.read_of_toJson {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] {a : α} {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) (hp : d.PlainIntegers) {j : Json} (hj : n.toJson = .ok j) (he : (j == toJson a) = true)
    (ha : Ok d.options.zerosAllowed a) : FromJson.read n = .ok a := by
  obtain ⟨v, h1, h2⟩ := h.toJson_ok hj
  exact read_toJson h hp ⟨v, h1, h2.trans (Json.beq_iff.1 he)⟩ ha

/-! ## Values and contents -/

section
variable {p : Policy} {c : Content} {v : Value}

theorem object_value {ms : List (List UInt16 × Content)} (h : (Content.object ms).value? p = some v) :
    ∃ ms', v = .object ms' := by
  obtain ⟨_, ms', _, _, h⟩ := Content.value?_object_iff.1 h
  exact ⟨ms', h⟩

theorem content_null (h : c.value? p = some v) (he : Value.Equiv v .null) : c = .null := by
  cases he
  cases c with
  | object ms => obtain ⟨_, h⟩ := object_value h; cases h
  | _ => simp [Content.value?] at h ⊢ <;> exact h

theorem content_bool {b : Bool} (h : c.value? p = some v) (he : Value.Equiv v (.bool b)) : c = .bool b := by
  cases he
  cases c with
  | object ms => obtain ⟨_, h⟩ := object_value h; cases h
  | _ => simp [Content.value?] at h ⊢ <;> exact h

theorem content_number {x : Decimal} (h : c.value? p = some v) (he : Value.Equiv v (.number x)) : c = .number x := by
  cases he
  cases c with
  | object ms => obtain ⟨_, h⟩ := object_value h; cases h
  | _ => simp [Content.value?] at h ⊢ <;> exact h

theorem content_string {o : ReadOptions} {s : String} (h : c.value? o.policy = some v)
    (he : Value.Equiv v (.string s.toList)) : ∃ us, c = .string us ∧ o.text us = some s := by
  cases he
  cases c with
  | string us =>
    refine ⟨us, rfl, ?_⟩
    obtain ⟨t, h1, h2⟩ := Content.value?_string_iff.1 h
    cases h2
    unfold ReadOptions.text
    unfold ReadOptions.policy at h1
    cases hl : o.loneSurrogates <;> simp [hl, LoneSurrogates.apply] at h1 ⊢ <;> simp [h1]
  | object ms => obtain ⟨_, h⟩ := object_value h; cases h
  | _ => simp [Content.value?] at h

theorem contents_values : ∀ {cs : List Content} {vs : List Value}, Content.values? p cs = some vs →
    cs.length = vs.length ∧ ∀ i (h : i < cs.length) (h' : i < vs.length), cs[i].value? p = some vs[i]
  | [], vs, h => by rw [Content.values?_nil_iff.1 h]; exact ⟨rfl, fun i h => by simp at h⟩
  | c :: cs, vs, h => by
    obtain ⟨v, vs, h1, h2, rfl⟩ := Content.values?_cons_iff.1 h
    obtain ⟨h3, h4⟩ := contents_values h2
    refine ⟨by simp [h3], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact h1
    | succ i => exact h4 i (by simpa using hi) (by simpa using hi')

theorem content_array {ws : List Value} (h : c.value? p = some v) (he : Value.Equiv v (.array ws)) :
    ∃ cs, c = .array cs ∧ cs.length = ws.length ∧
      ∀ i (_ : i < cs.length) (_ : i < ws.length), ∃ v, cs[i].value? p = some v ∧ Value.Equiv v ws[i] := by
  cases he with
  | array hl hi =>
    cases c with
    | array cs =>
      obtain ⟨vs, h1, h2⟩ := Content.value?_array_iff.1 h
      cases h2
      obtain ⟨h3, h4⟩ := contents_values h1
      exact ⟨cs, rfl, h3.trans hl, fun i h5 h6 => ⟨_, h4 i h5 (by omega), hi i _ h6⟩⟩
    | object ms => obtain ⟨_, h⟩ := object_value h; cases h
    | _ => simp [Content.value?] at h
end

/-! ## Scalars -/

instance : JsonOk Bool := {}
instance {b : Nat} : LawfulJsonBelow b Bool where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => h.bool?.2 (content_bool hv he)

instance : JsonOk String := {}
instance {b : Nat} : LawfulJsonBelow b String where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => h.str?_ok.2 (content_string hv he)

instance : JsonOk JsonNumber := {}
instance {b : Nat} : LawfulJsonBelow b JsonNumber where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => h.num?_ok.2 (content_number hv he)

/-- An integer needs as many zeros as it has at its end, `1000` three, if the reader allows a number of zeros
(`ReadOptions.zerosAllowed`: with `integers := .whole`). (They count although they stand in the text: it is written `1000`.) -/
instance : JsonOk Int := ⟨fun z i => ∀ k, z = some k → (JsonNumber.ofInt i).exp.toNat ≤ k⟩

/-- With the options of a document, `Ok` of an integer is what the reader asks of a number written in plain digits. -/
theorem ok_allows {d : Doc} {i : Int} (h : ∀ k, d.options.zerosAllowed = some k → (JsonNumber.ofInt i).exp.toNat ≤ k) :
    d.options.integers = .whole → JsonNumber.Allows d.options.maxZeros (JsonNumber.ofInt i).exp.toNat :=
  fun hw => h _ (ReadOptions.zerosAllowed_whole hw)
instance {b : Nat} : LawfulJsonBelow b Int where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ hz => by
    have e := content_number hv he; subst e
    exact h.int?_ok.2 ⟨_, rfl, JsonNumber.ofInt_toRat _, h.integerOk hp ⟨_, JsonNumber.ofInt_toRat _⟩ (ok_allows hz)⟩

instance : JsonOk Nat := ⟨fun z n => ∀ k, z = some k → (JsonNumber.ofInt n).exp.toNat ≤ k⟩
instance {b : Nat} : LawfulJsonBelow b Nat where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ hz => by
    have e := content_number hv he; subst e
    exact h.nat?_ok.2 ⟨_, rfl, JsonNumber.ofInt_toRat _, h.integerOk hp ⟨_, JsonNumber.ofInt_toRat _⟩ (ok_allows hz)⟩

instance : JsonOk UInt64 := {}
instance {b : Nat} : LawfulJsonBelow b UInt64 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_uint64_ok h).2 ⟨.inl ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, fun _ e => hp.at h ⟨_, e, by cases (content_number hv he).symm.trans e; exact JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk Int64 := {}
instance {b : Nat} : LawfulJsonBelow b Int64 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_int64_ok h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk UInt8 := {}
instance {b : Nat} : LawfulJsonBelow b UInt8 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_uint8 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk UInt16 := {}
instance {b : Nat} : LawfulJsonBelow b UInt16 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_uint16 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk UInt32 := {}
instance {b : Nat} : LawfulJsonBelow b UInt32 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_uint32 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk USize := {}
instance {b : Nat} : LawfulJsonBelow b USize where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_usize h).2 ⟨.inl ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, fun _ e => hp.at h ⟨_, e, by cases (content_number hv he).symm.trans e; exact JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk Int8 := {}
instance {b : Nat} : LawfulJsonBelow b Int8 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_int8 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk Int16 := {}
instance {b : Nat} : LawfulJsonBelow b Int16 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_int16 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk Int32 := {}
instance {b : Nat} : LawfulJsonBelow b Int32 where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_int32 h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩
instance : JsonOk ISize := {}
instance {b : Nat} : LawfulJsonBelow b ISize where
  read_toJson h _ hp := fun ⟨_, hv, he⟩ _ => (read_isize h).2 ⟨⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩, hp.at h ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩⟩

/-- What `toJson` gives for a float: its shortest number, or the name of an infinity or of NaN. -/
theorem toJson_float (x : Float) : (∃ y, JsonNumber.ofFloat? x = some y ∧ toJson x = .num y) ∨
    ∃ s, toJson x = .str s ∧ IsFloatNamed s x := by
  cases h : JsonNumber.ofFloat? x with
  | some y => exact .inl ⟨y, rfl, by simp only [toJson, h]⟩
  | none =>
    right
    simp only [toJson, h]
    refine ⟨_, rfl, ?_⟩
    have hv := JsonNumber.ofFloat?_eq_none.1 h
    cases hu : unpackFloat x with
    | finite s m e _ => rw [value_finite hu] at hv; cases hv
    | zero s =>
      rcases unpackFloat_zero hu with rfl | rfl
      · rw [JsonNumber.ofFloat?_zeros.1] at h; cases h
      · rw [JsonNumber.ofFloat?_zeros.2] at h; cases h
    | infinity s =>
      rw [unpackFloat_infinity hu]
      cases s with
      | negative =>
        rw [ite_eq_left rfl, ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
        exact .inr (.inl ⟨rfl, rfl⟩)
      | positive =>
        rw [ite_eq_right (by decide), ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
        exact .inl ⟨rfl, rfl⟩
    | notANumber =>
      rw [unpackFloat_nan hu, ite_eq_left (by decide +kernel)]
      exact .inr (.inr ⟨rfl, rfl⟩)

/-- **No digit of a float is lost.** Only `-0.0` is read back as `0.0`. -/
instance : JsonOk Float := ⟨fun _ x => x ≠ -0.0⟩
instance {b : Nat} : LawfulJsonBelow b Float where
  read_toJson {x d n c} h _ hp hg hx := by
    obtain ⟨v, hv, he⟩ := hg
    simp only [FromJson.read]
    rcases toJson_float x with ⟨y, h1, h2⟩ | ⟨s, h1, h2⟩
    · rw [h2] at he
      rw [h.float?_ok.2 ⟨y, content_number hv he, (JsonNumber.ofFloat?_toFloat h1 hx).symm⟩]
    · rw [h1] at he
      obtain ⟨us, rfl, hs⟩ := content_string hv he
      rw [h.floatNamed?.2 ⟨us, s, rfl, hs, h2⟩]
      cases hf : n.float? with
      | ok x => obtain ⟨y, hy, _⟩ := h.float?_ok.1 hf; cases hy
      | error e => rfl

section
variable {p : Policy} {v : Value}

/-- The options for repeated names leave at least one member of a nonempty object. -/
theorem content_empty {ms : List (List UInt16 × Content)} (h : (Content.object ms).value? p = some v)
    (he : Value.Equiv v (.object [])) : ms = [] := by
  obtain ⟨ms₁, ms₂, h1, h2, rfl⟩ := Content.value?_object_iff.1 h
  have h3 : ms₂ = [] := by
    cases he with
    | object hd _ =>
      cases ms₂ with
      | nil => rfl
      | cons m ms₂ =>
        have := (hd m.1).1 (by simp [Value.lookup])
        simp [Value.lookup] at this
  have last : ∀ ms : List (List Char × Value), selectLast ms = [] → ms = [] := by
    intro ms
    induction ms with
    | nil => exact fun _ => rfl
    | cons m ms ih =>
      intro h
      rw [selectLast] at h
      split at h
      · next hm => rw [ih h] at hm; simp [names] at hm
      · cases h
  have h4 : ms₁ = [] := by
    rw [h3] at h2
    cases hr : p.repeatedNames with
    | reject => rw [hr, RepeatedNames.apply] at h2; split at h2 <;> cases h2; rfl
    | keepFirst =>
      rw [hr, RepeatedNames.apply] at h2
      cases ms₁ with
      | nil => rfl
      | cons m ms => simp [selectFirst] at h2
    | keepLast => rw [hr, RepeatedNames.apply] at h2; exact last _ (Option.some.inj h2)
  cases ms with
  | nil => rfl
  | cons m ms =>
    obtain ⟨k, c⟩ := m
    rw [h4, Content.members?] at h1
    split at h1 <;> cases h1

end

instance : JsonOk Unit := {}
instance {b : Nat} : LawfulJsonBelow b Unit where
  read_toJson {a d n c} h _ hp hg _ := by
    obtain ⟨v, hv, he⟩ := hg
    have he : Value.Equiv v (.object []) := he
    have hc : c = .object [] := by
      cases c with
      | object ms => rw [content_empty hv he]
      | _ => cases he; simp [Content.value?] at hv
    obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists h hp ⟨(), hc⟩
    exact hx

/-! ## Arrays, pairs, options -/

instance {α : Type} [JsonOk α] : JsonOk (Array α) := ⟨fun z xs => ∀ x ∈ xs, Ok z x⟩
instance {b : Nat} {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJsonBelow b α] : LawfulJsonBelow b (Array α) where
  read_toJson {xs d n c} h hb hp hg hx := by
    obtain ⟨v, hv, he⟩ := hg
    have he : Value.Equiv v (.array ((xs.map toJson).toList.map Json.value)) := by
      rw [← Json.value_arr]; exact he
    obtain ⟨cs, rfl, hl, hi⟩ := content_array hv he
    simp only [List.length_map, Array.length_toList, Array.size_map] at hl
    obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
    have key : ∀ i (h : i < ns.length) (h' : i < xs.size), FromJson.read ns[i] = .ok xs[i] := by
      intro i h4 h5
      obtain ⟨w, h6, h7⟩ := hi i (by omega) (by simpa using h5)
      exact LawfulJsonBelow.read_toJson (h2 i h4 (by omega)) (Nat.lt_trans (h.elems_inside h3 (List.getElem_mem h4)) hb) hp
        ⟨w, h6, by simpa using h7⟩ (hx _ (Array.getElem_mem h5))
    show n.readArray α = .ok xs
    rw [Doc.Node.readArray_eq, h3]
    obtain ⟨ys, hy⟩ := pushRead_exists (fun m : d.Node => FromJson.read (α := α) m) (l := ns) (a := #[]) fun m hm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      exact ⟨_, key i hi (by omega)⟩
    rw [hy]
    obtain ⟨zs, rfl, h4, h5⟩ := pushRead_ok _ hy
    congr 1
    apply Array.ext
    · simp; omega
    · intro i h6 h7
      have h6 : i < zs.length := by simpa using h6
      have := (h5 i (by omega) h6).symm.trans (key i (by omega) h7)
      simpa using Except.ok.inj this

instance {α : Type} [JsonOk α] : JsonOk (List α) := ⟨fun z xs => ∀ x ∈ xs, Ok z x⟩
instance {b : Nat} {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJsonBelow b α] : LawfulJsonBelow b (List α) where
  read_toJson {xs d n c} h hb hp hg hx := by
    have hr : FromJson.read n = .ok xs.toArray :=
      LawfulJsonBelow.read_toJson (α := Array α) h hb hp hg fun x hm => hx x (by simpa using hm)
    have hr : n.readArray α = .ok xs.toArray := hr
    simp only [FromJson.read, hr]

instance {α β : Type} [JsonOk α] [JsonOk β] : JsonOk (α × β) := ⟨fun z x => Ok z x.1 ∧ Ok z x.2⟩
instance {b : Nat} {α β : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJsonBelow b α] [ToJson β] [FromJson β] [JsonOk β]
    [LawfulJsonBelow b β] : LawfulJsonBelow b (α × β) where
  read_toJson {x d n c} h hb hp hg hx := by
    obtain ⟨v, hv, he⟩ := hg
    have he : Value.Equiv v (.array [(toJson x.1).value, (toJson x.2).value]) := by
      have := Json.value_arr #[toJson x.1, toJson x.2]
      simp only [List.map_cons, List.map_nil] at this
      rw [← this]; exact he
    obtain ⟨cs, rfl, hl, hi⟩ := content_array hv he
    match cs, hl with
    | [c₁, c₂], _ =>
      obtain ⟨h1, h2⟩ := h.pair
      obtain ⟨h4, h5⟩ := h2 _ _ rfl
      obtain ⟨v₁, a1, a2⟩ := hi 0 (by simp) (by simp)
      obtain ⟨v₂, b1, b2⟩ := hi 1 (by simp) (by simp)
      have h6 := h.rest_lt (m := Internal.node d (n.slot + 1)) (show n.slot < (Internal.node d (n.slot + 1)).slot by rw [node_slot]; omega)
      have h7 := h.rest_lt (m := Internal.node d (after d.packed (n.slot + 1)))
          (show n.slot < (Internal.node d (after d.packed (n.slot + 1))).slot by
        rw [node_slot, h4.next]; omega)
      have r1 := LawfulJsonBelow.read_toJson h4 (Nat.lt_trans h6 hb) hp ⟨v₁, a1, a2⟩ hx.1
      have r2 := LawfulJsonBelow.read_toJson h5 (Nat.lt_trans h7 hb) hp ⟨v₂, b1, b2⟩ hx.2
      simp only [FromJson.read]
      rw [ite_eq_left (show n.code = kArray from h.code), ite_eq_left (h1.2 rfl), r1]
      simp only
      rw [r2]

/-- No datum of the type is written as `null`, so that `null` can stand for `none`. -/
class NeverNull (α : Type) [ToJson α] : Prop where
  ne_null (a : α) : toJson a ≠ .null

instance : NeverNull Bool := ⟨nofun⟩
instance : NeverNull String := ⟨nofun⟩
instance : NeverNull JsonNumber := ⟨nofun⟩
instance : NeverNull Int := ⟨nofun⟩
instance : NeverNull Nat := ⟨nofun⟩
instance : NeverNull UInt64 := ⟨nofun⟩
instance : NeverNull Int64 := ⟨nofun⟩
instance : NeverNull UInt8 := ⟨nofun⟩
instance : NeverNull UInt16 := ⟨nofun⟩
instance : NeverNull UInt32 := ⟨nofun⟩
instance : NeverNull USize := ⟨nofun⟩
instance : NeverNull Int8 := ⟨nofun⟩
instance : NeverNull Int16 := ⟨nofun⟩
instance : NeverNull Int32 := ⟨nofun⟩
instance : NeverNull ISize := ⟨nofun⟩
instance : NeverNull Unit := ⟨nofun⟩
instance : NeverNull Float := ⟨fun x => by
  rcases toJson_float x with ⟨y, _, h⟩ | ⟨s, h, _⟩ <;> rw [h] <;> nofun⟩
instance {α : Type} [ToJson α] : NeverNull (Array α) := ⟨nofun⟩
instance {α : Type} [ToJson α] : NeverNull (List α) := ⟨nofun⟩
instance {α β : Type} [ToJson α] [ToJson β] : NeverNull (α × β) := ⟨nofun⟩

instance {α : Type} [JsonOk α] : JsonOk (Option α) := ⟨fun z x => ∀ a, x = some a → Ok z a⟩

/-- A field of a type `Option α` of a derived type, which is left out for `none`: what is written is `some` of a datum that comes
back. -/
instance {α : Type} [JsonOk α] : JsonOk (Internal.OptionField α) := ⟨fun z x => ∃ a, x = some a ∧ Ok z a⟩

/-- Also for `Option (Option α)`: `none` is not written. -/
instance {b : Nat} {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJsonBelow b α] : LawfulJsonBelow b (Internal.OptionField α) where
  read_toJson {x d n c} h hb hp hg hx := by
    obtain ⟨a, rfl, ha⟩ := hx
    show (match FromJson.read (α := α) n with | .ok x => .ok (some x) | .error e => .error e) = Except.ok (some a)
    rw [LawfulJsonBelow.read_toJson (a := a) h hb hp hg ha]

/-- Not for `Option (Option α)`, where `none` and `some none` are both `null`. -/
instance {b : Nat} {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJsonBelow b α] [NeverNull α] :
    LawfulJsonBelow b (Option α) where
  read_toJson {x d n c} h hb hp hg hx := by
    obtain ⟨v, hv, he⟩ := hg
    show (if n.isNull then .ok none else match FromJson.read (α := α) n with
      | .ok x => .ok (some x) | .error e => .error e) = Except.ok x
    cases x with
    | none => rw [ite_eq_left (h.isNull.2 (content_null hv he))]
    | some a =>
      have hn : c ≠ .null := by
        rintro rfl
        have hv : some Value.null = some v := hv
        cases hv
        have he : Value.Equiv .null (toJson a).value := he
        have h0 : (toJson a).value = .null := by generalize (toJson a).value = w at he; cases he; rfl
        have := NeverNull.ne_null a
        generalize toJson a = j at h0 this
        cases j with
        | null => exact this rfl
        | arr es => rw [Json.value_arr] at h0; cases h0
        | obj ns vs => rw [Json.value_obj] at h0; cases h0
        | _ => simp [Json.value] at h0
      rw [ite_eq_right (mt h.isNull.1 hn), LawfulJsonBelow.read_toJson (a := a) h hb hp ⟨v, hv, he⟩ (hx a rfl)]

/-! ## `Ok` spelled out -/

section
variable {z : Option Nat} {α β : Type} [JsonOk α] [JsonOk β]

@[simp] theorem ok_bool {x : Bool} : Ok z x ↔ True := .rfl
@[simp] theorem ok_string {x : String} : Ok z x ↔ True := .rfl
@[simp] theorem ok_number {x : JsonNumber} : Ok z x ↔ True := .rfl
@[simp] theorem ok_uint64 {x : UInt64} : Ok z x ↔ True := .rfl
@[simp] theorem ok_int64 {x : Int64} : Ok z x ↔ True := .rfl
@[simp] theorem ok_uint8 {x : UInt8} : Ok z x ↔ True := .rfl
@[simp] theorem ok_uint16 {x : UInt16} : Ok z x ↔ True := .rfl
@[simp] theorem ok_uint32 {x : UInt32} : Ok z x ↔ True := .rfl
@[simp] theorem ok_usize {x : USize} : Ok z x ↔ True := .rfl
@[simp] theorem ok_int8 {x : Int8} : Ok z x ↔ True := .rfl
@[simp] theorem ok_int16 {x : Int16} : Ok z x ↔ True := .rfl
@[simp] theorem ok_int32 {x : Int32} : Ok z x ↔ True := .rfl
@[simp] theorem ok_isize {x : ISize} : Ok z x ↔ True := .rfl
@[simp] theorem ok_unit {x : Unit} : Ok z x ↔ True := .rfl
@[simp] theorem ok_int {x : Int} : Ok none x ↔ True := by simp [Ok]
@[simp] theorem ok_nat {x : Nat} : Ok none x ↔ True := by simp [Ok]
@[simp] theorem ok_int_some {x : Int} {z : Nat} : Ok (some z) x ↔ (JsonNumber.ofInt x).exp.toNat ≤ z := by simp [Ok]
@[simp] theorem ok_nat_some {x : Nat} {z : Nat} : Ok (some z) x ↔ (JsonNumber.ofInt x).exp.toNat ≤ z := by simp [Ok]
@[simp] theorem ok_float {x : Float} : Ok z x ↔ x ≠ -0.0 := .rfl
@[simp] theorem ok_array {xs : Array α} : Ok z xs ↔ ∀ x ∈ xs, Ok z x := .rfl
@[simp] theorem ok_list {xs : List α} : Ok z xs ↔ ∀ x ∈ xs, Ok z x := .rfl
@[simp] theorem ok_prod {x : α × β} : Ok z x ↔ Ok z x.1 ∧ Ok z x.2 := .rfl
@[simp] theorem ok_option {x : Option α} : Ok z x ↔ ∀ a, x = some a → Ok z a := .rfl
end

/-! ## Texts -/

theorem toJsonString_eq {α : Type} [ToJson α] (a : α) (o : WriteOptions := {}) :
    toJsonString a o = (toJson a).write o := by
  unfold toJsonString
  split
  · rw [ToJson.append_eq, Json.appendTo_eq, String.empty_append]
  · rfl

/-- The text of a tree is accepted under all options without limits, and its document says the value of the tree. The only
condition is that the text fits into the memory that a machine can address. -/
theorem Json.parse_written (j : Json) {o : WriteOptions} (hs : (j.write o).utf8ByteSize < USize.size) {r : ReadOptions}
    (hr : r.limits = {}) :
    ∃ d, Doc.parseBytes (j.write o).toUTF8 r = .ok d ∧ d.options = r ∧ d.root.Says j.value.content := by
  have hT : (Doc.declaration r).Says (j.write o).toUTF8 (j.write o).toList j.value.content :=
    ⟨.inl (Doc.utf8Array_eq.2 (utf8String_toList _)), Json.write_jsonText _ _⟩
  have hl : (utf8String (j.write o).toList).length = (j.write o).utf8ByteSize := by rw [utf8String_toList]; simp
  obtain ⟨d, hd⟩ := (Doc.accepted_iff hT).2 ⟨by
    unfold ReadOptions.limit
    rw [hr]
    refine ⟨?_, fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    omega, by rw [(Json.value_namesDistinct j).treat?_content]; rfl⟩
  obtain ⟨ho, _, _, h⟩ := Doc.parse_says hd
  exact ⟨d, hd, ho, h hT⟩

/-- **Theorem 14.** What `toJsonString` writes is read back, under all options without limits, if `Ok` holds for the datum and
either the options read integers as `.whole` or each number of the tree has at most 5000 zeros at its end (`hw`), the rule of the
writer for plain digits (`WriteOptions.plainZeros`). The only other condition is that the text fits into the memory that a machine
can address. -/
theorem fromString?_toJsonString {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (a : α)
    {r : ReadOptions} (ha : Ok r.zerosAllowed a) (hs : (toJsonString a).utf8ByteSize < USize.size) (hr : r.limits = {})
    (hw : r.integers = .whole ∨ (toJson a).ZerosWithin (some 5000)) :
    fromString? α (toJsonString a) r = .ok a := by
  rw [toJsonString_eq] at hs ⊢
  obtain ⟨d, hd, ho, h⟩ := (toJson a).parse_written hs hr
  unfold fromString? fromBytes?
  rw [hd]
  simp only
  rw [LawfulJson.read_toJson h ((toJson a).written_plainIntegers hd hw) ⟨_, (Json.value_namesDistinct _).value?_content _, .refl _⟩ (by rw [ho]; exact ha)]

/-- The same with the default options, which read integers in plain digits: `Ok none` is what is asked, true of all integers, and
each number of the tree has at most 5000 zeros at its end. -/
theorem fromString?_toJsonString_default {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (a : α)
    (ha : Ok none a) (hs : (toJsonString a).utf8ByteSize < USize.size)
    (hw : (toJson a).ZerosWithin (some 5000)) :
    fromString? α (toJsonString a) = .ok a :=
  fromString?_toJsonString a (r := {}) ha hs rfl (.inr hw)

/-- The same with `integers := .whole` and the limit of 5000 zeros: for `Int` and `Nat` `Ok` says that the number has at most
5000 zeros at its end. -/
theorem fromString?_toJsonString_whole {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (a : α)
    (ha : Ok (some 5000) a) (hs : (toJsonString a).utf8ByteSize < USize.size) :
    fromString? α (toJsonString a) { integers := .whole } = .ok a :=
  fromString?_toJsonString a (r := { integers := .whole }) (by rw [show ({ integers := .whole } : ReadOptions).zerosAllowed = some 5000 by rfl]; exact ha) hs rfl
    (.inl rfl)

end JsonLib
