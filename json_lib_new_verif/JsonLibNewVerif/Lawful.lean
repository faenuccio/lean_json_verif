/-
# Typed data written and read back

`LawfulJson α`: what `toJson` gives is read back as the same datum, from whatever text. There is an instance for each
type of the library. `fromString?_toJsonString`: the text that `toJsonString` writes gives the same datum.
-/
module

public import JsonLibNewVerif.OfFloat
public import JsonLibNewVerif.Fixed
public import JsonLibNewVerif.RoundTrip
public import JsonLibNew.ToJson

public section

namespace JsonLib

open JsonSpec Internal

/-- What is read back is what was written. -/
class LawfulJson (α : Type) [ToJson α] [FromJson α] where
  /-- The data for which this holds; for `Float` all but `-0.0`. -/
  Ok : α → Prop := fun _ => True
  /-- The zeros that reading `a` back writes out; they matter only if the reader is given a limit. -/
  zeros : α → Nat := fun _ => 0
  /-- A node whose value is that of `toJson a`, up to the order of members, is read as `a`. -/
  read_toJson {a : α} {d : Doc} {n : d.Node} {c : Content} {v : Value} {z : Option Nat} :
    n.Says c → c.value? d.options.policy = some v → Value.Equiv v (toJson a).value → Ok a →
      JsonNumber.Allows z (zeros a) → FromJson.read n z = .ok a

/-- The same, in terms of the tree of the node. -/
theorem LawfulJson.read_of_toJson {α : Type} [ToJson α] [FromJson α] [LawfulJson α] {a : α} {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) {j : Json} (hj : n.toJson = .ok j) (he : (j == toJson a) = true)
    (ha : LawfulJson.Ok a) {z : Option Nat} (hz : JsonNumber.Allows z (LawfulJson.zeros a)) :
    FromJson.read n z = .ok a := by
  obtain ⟨v, h1, h2⟩ := h.toJson_ok hj
  exact read_toJson h h1 (h2.trans (Json.beq_iff.1 he)) ha hz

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

instance : LawfulJson Bool where
  read_toJson h hv he _ _ := h.bool?.2 (content_bool hv he)

instance : LawfulJson String where
  read_toJson h hv he _ _ := h.str?_ok.2 (content_string hv he)

instance : LawfulJson JsonNumber where
  read_toJson h hv he _ _ := h.num?_ok.2 (content_number hv he)

instance : LawfulJson Int where
  zeros i := (JsonNumber.ofInt i).exp.toNat
  read_toJson h hv he _ hz := h.int?_ok.2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _, hz⟩

instance : LawfulJson Nat where
  zeros n := (JsonNumber.ofInt n).exp.toNat
  read_toJson h hv he _ hz := h.nat?_ok.2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _, hz⟩

instance : LawfulJson UInt64 where
  read_toJson h hv he _ _ := (read_uint64_ok h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson Int64 where
  read_toJson h hv he _ _ := (read_int64_ok h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson UInt8 where
  read_toJson h hv he _ _ := (read_uint8 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson UInt16 where
  read_toJson h hv he _ _ := (read_uint16 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson UInt32 where
  read_toJson h hv he _ _ := (read_uint32 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson USize where
  read_toJson h hv he _ _ := (read_usize h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson Int8 where
  read_toJson h hv he _ _ := (read_int8 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson Int16 where
  read_toJson h hv he _ _ := (read_int16 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson Int32 where
  read_toJson h hv he _ _ := (read_int32 h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩
instance : LawfulJson ISize where
  read_toJson h hv he _ _ := (read_isize h).2 ⟨_, content_number hv he, JsonNumber.ofInt_toRat _⟩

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
instance : LawfulJson Float where
  Ok x := x ≠ -0.0
  read_toJson {x d n c v z} h hv he hx _ := by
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

instance : LawfulJson Unit where
  read_toJson {a d n c v z} h hv he _ _ := by
    have he : Value.Equiv v (.object []) := he
    have hc : c = .object [] := by
      cases c with
      | object ms => rw [content_empty hv he]
      | _ => cases he; simp [Content.value?] at hv
    obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists h (z := z) ⟨(), hc⟩
    exact hx

/-! ## Arrays, pairs, options -/

/-- The greatest number, 0 if there is none. -/
@[expose] def maximum (l : List Nat) : Nat := l.foldr max 0

theorem le_maximum {l : List Nat} {k : Nat} (h : k ∈ l) : k ≤ maximum l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [maximum, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

instance {α : Type} [ToJson α] [FromJson α] [LawfulJson α] : LawfulJson (Array α) where
  Ok xs := ∀ x ∈ xs, LawfulJson.Ok x
  zeros xs := maximum (xs.toList.map LawfulJson.zeros)
  read_toJson {xs d n c v z} h hv he hx hz := by
    have he : Value.Equiv v (.array ((xs.map toJson).toList.map Json.value)) := by
      rw [← Json.value_arr]; exact he
    obtain ⟨cs, rfl, hl, hi⟩ := content_array hv he
    simp only [List.length_map, Array.length_toList, Array.size_map] at hl
    obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
    have key : ∀ i (h : i < ns.length) (h' : i < xs.size), FromJson.read ns[i] z = .ok xs[i] := by
      intro i h4 h5
      obtain ⟨w, h6, h7⟩ := hi i (by omega) (by simpa using h5)
      refine LawfulJson.read_toJson (h2 i h4 (by omega)) h6 (by simpa using h7) (hx _ (Array.getElem_mem h5)) ?_
      exact fun m hm => Nat.le_trans
        (le_maximum (List.mem_map_of_mem (Array.getElem_mem_toList h5))) (hz m hm)
    show n.readArray α z = .ok xs
    rw [Doc.Node.readArray_eq, h3]
    obtain ⟨ys, hy⟩ := pushRead_exists (fun m : d.Node => FromJson.read (α := α) m z) (l := ns) (a := #[]) fun m hm => by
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

instance {α : Type} [ToJson α] [FromJson α] [LawfulJson α] : LawfulJson (List α) where
  Ok xs := ∀ x ∈ xs, LawfulJson.Ok x
  zeros xs := maximum (xs.map LawfulJson.zeros)
  read_toJson {xs d n c v z} h hv he hx hz := by
    have hr : FromJson.read n z = .ok xs.toArray :=
      LawfulJson.read_toJson (α := Array α) h hv he (fun x hm => hx x (by simpa using hm)) hz
    have hr : n.readArray α z = .ok xs.toArray := hr
    simp only [FromJson.read, hr]

instance {α β : Type} [ToJson α] [FromJson α] [LawfulJson α] [ToJson β] [FromJson β] [LawfulJson β] :
    LawfulJson (α × β) where
  Ok x := LawfulJson.Ok x.1 ∧ LawfulJson.Ok x.2
  zeros x := max (LawfulJson.zeros x.1) (LawfulJson.zeros x.2)
  read_toJson {x d n c v z} h hv he hx hz := by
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
      have r1 := LawfulJson.read_toJson h4 a1 a2 hx.1 fun m hm => Nat.le_trans (Nat.le_max_left _ _) (hz m hm)
      have r2 := LawfulJson.read_toJson h5 b1 b2 hx.2 fun m hm => Nat.le_trans (Nat.le_max_right _ _) (hz m hm)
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

/-- Not for `Option (Option α)`, where `none` and `some none` are both `null`. -/
instance {α : Type} [ToJson α] [FromJson α] [LawfulJson α] [NeverNull α] : LawfulJson (Option α) where
  Ok x := ∀ a, x = some a → LawfulJson.Ok a
  zeros x := x.elim 0 LawfulJson.zeros
  read_toJson {x d n c v z} h hv he hx hz := by
    show (if n.isNull then .ok none else match FromJson.read (α := α) n z with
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
      rw [ite_eq_right (mt h.isNull.1 hn), LawfulJson.read_toJson (a := a) h hv he (hx a rfl) hz]

/-! ## Texts -/

theorem toJsonString_eq {α : Type} [ToJson α] (a : α) : toJsonString a = (toJson a).write := by
  rw [toJsonString, ToJson.append_eq, Json.appendTo_eq, String.empty_append]

/-- The text of a tree is accepted under all options without limits, and its document says the value of the tree. The only
condition is that the text fits into the memory that a machine can address. -/
theorem Json.parse_written (j : Json) {o : WriteOptions} (hs : (j.write o).utf8ByteSize < USize.size) {r : ReadOptions}
    (hr : r.limits = {}) :
    ∃ d, Doc.parse (j.write o).toUTF8 r = .ok d ∧ d.options = r ∧ d.root.Says j.value.content := by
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

/-- **Theorem 14.** What `toJsonString` writes is read back, under all options without limits. The only other condition
is that the text fits into the memory that a machine can address. -/
theorem fromString?_toJsonString {α : Type} [ToJson α] [FromJson α] [LawfulJson α] (a : α) (ha : LawfulJson.Ok a)
    (hs : (toJsonString a).utf8ByteSize < USize.size) {r : ReadOptions} (hr : r.limits = {}) {z : Option Nat}
    (hz : JsonNumber.Allows z (LawfulJson.zeros a)) : fromString? α (toJsonString a) r z = .ok a := by
  rw [toJsonString_eq] at hs ⊢
  obtain ⟨d, hd, _, h⟩ := (toJson a).parse_written hs hr
  unfold fromString? fromBytes?
  rw [hd]
  simp only
  rw [LawfulJson.read_toJson h ((Json.value_namesDistinct _).value?_content _) (.refl _) ha hz]

/-- Without a limit on zeros and with the default options. -/
theorem fromString?_toJsonString_default {α : Type} [ToJson α] [FromJson α] [LawfulJson α] (a : α)
    (ha : LawfulJson.Ok a) (hs : (toJsonString a).utf8ByteSize < USize.size) :
    fromString? α (toJsonString a) = .ok a :=
  fromString?_toJsonString a ha hs rfl (JsonNumber.allows_none _)

end JsonLib
