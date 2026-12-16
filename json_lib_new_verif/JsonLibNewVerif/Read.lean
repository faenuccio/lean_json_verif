/-
# Typed reading

`FromJsonSpec α` states for a type `α` which data may be read from which content (`Means`), and contains the proof that
its reader does this (`reads`): what it returns is right, and it returns something wherever there is something right to
return. There is an instance for each type of the library; that of a compound type such as `Array (Nat × String)` is
composed from those of its parts. `fromBytes?_ok`, `fromBytes?_exists` and `fromString?_ok` bring this to texts.
-/
module

public import JsonLibNewVerif.Conforms
public import JsonLibNewVerif.Float
public import JsonLibNewVerif.Strings
public import JsonLibNewVerif.Numbers
public import JsonLibNew.FromJson

public section

namespace JsonLib

open JsonSpec Internal

/-- What the reader of `α` does, in terms of the content. -/
class FromJsonSpec (α : Type) [FromJson α] where
  /-- With the options `o` and the limit `z` on zeros, `x` is right for a node that says `c`. -/
  Means (o : ReadOptions) (z : Option Nat) (c : Content) (x : α) : Prop
  reads_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {z : Option Nat} {x : α} :
    FromJson.read n z = .ok x → Means d.options z c x
  reads_exists {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {z : Option Nat} :
    (∃ x, Means d.options z c x) → ∃ x : α, FromJson.read n z = .ok x

export FromJsonSpec (Means)

namespace FromJsonSpec

variable {d : Doc} {n : d.Node} {c : Content} {z : Option Nat}

/-- Where at most one datum is right, this is an equivalence. -/
theorem reads_iff {α : Type} [FromJson α] [FromJsonSpec α] (h : n.Says c)
    (hu : ∀ {x y : α}, Means d.options z c x → Means d.options z c y → x = y) {x : α} :
    FromJson.read n z = .ok x ↔ Means d.options z c x := by
  refine ⟨reads_ok h, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := reads_exists h ⟨x, hx⟩
  rw [hy, hu hx (reads_ok h hy)]

/-- An error is reported only where nothing is right. -/
theorem reads_error {α : Type} [FromJson α] [FromJsonSpec α] (h : n.Says c) {e : d.Error}
    (he : FromJson.read (α := α) n z = .error e) : ¬ ∃ x : α, Means d.options z c x := fun hx => by
  obtain ⟨y, hy⟩ := reads_exists h hx
  rw [he] at hy; cases hy

end FromJsonSpec

/-! ## Scalars -/

instance : FromJsonSpec Bool where
  Means _ _ c x := c = .bool x
  reads_ok h := h.bool?.1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, h.bool?.2 hx⟩

/-- The string for the code units `us`; lone surrogates are replaced if the option says so, otherwise there is none. -/
@[expose] def ReadOptions.text (o : ReadOptions) (us : List UInt16) : Option String :=
  if o.loneSurrogates = .replace then some (String.ofList ((characters us).map (·.getD '�')))
  else ((characters us).mapM id).map String.ofList

instance : FromJsonSpec String where
  Means o _ c x := ∃ us, c = .string us ∧ o.text us = some x
  reads_ok h := h.str?_ok.1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, h.str?_ok.2 hx⟩

instance : FromJsonSpec JsonNumber where
  Means _ _ c x := c = .number x.decimal
  reads_ok h := h.num?_ok.1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, h.num?_ok.2 hx⟩

/-- Every number that is an integer, of any size; with a limit only if it needs no more zeros. -/
instance : FromJsonSpec Int where
  Means _ z c i := ∃ x, c = .number x ∧ x.toRat = i ∧ JsonNumber.Allows z x.exponent.toNat
  reads_ok h := h.int?_ok.1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, h.int?_ok.2 hx⟩

instance : FromJsonSpec Nat where
  Means _ z c i := ∃ x, c = .number x ∧ x.toRat = i ∧ JsonNumber.Allows z x.exponent.toNat
  reads_ok h := h.nat?_ok.1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, h.nat?_ok.2 hx⟩

theorem read_uint64 {d : Doc} {n : d.Node} {z : Option Nat} : FromJson.read (α := UInt64) n z =
    match n.num? with
    | .ok y => match y.toUInt64? with | some x => .ok x | none => n.fail (.outOfRange "UInt64")
    | .error e => .error e := by
  simp only [FromJson.read, bind, Except.bind]
  cases n.num? with
  | error e => rfl
  | ok y => simp only; cases y.toUInt64? <;> rfl

theorem read_int64 {d : Doc} {n : d.Node} {z : Option Nat} : FromJson.read (α := Int64) n z =
    match n.num? with
    | .ok y => match y.toInt64? with | some x => .ok x | none => n.fail (.outOfRange "Int64")
    | .error e => .error e := by
  simp only [FromJson.read, bind, Except.bind]
  cases n.num? with
  | error e => rfl
  | ok y => simp only; cases y.toInt64? <;> rfl

theorem read_uint64_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {z : Option Nat} {u : UInt64} :
    FromJson.read n z = .ok u ↔ ∃ x, c = .number x ∧ x.toRat = u.toNat := by
  rw [read_uint64]
  constructor
  · intro h'
    split at h'
    · next y hy =>
      split at h'
      · next x hx => cases h'; exact ⟨_, h.num?_ok.1 hy, JsonNumber.toUInt64?_eq.1 hx⟩
      · cases h'
    · cases h'
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨y, hy, rfl⟩ := h.number
    rw [hy]; simp only; rw [JsonNumber.toUInt64?_eq.2 hx]

theorem read_int64_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {z : Option Nat} {u : Int64} :
    FromJson.read n z = .ok u ↔ ∃ x, c = .number x ∧ x.toRat = u.toInt := by
  rw [read_int64]
  constructor
  · intro h'
    split at h'
    · next y hy =>
      split at h'
      · next x hx => cases h'; exact ⟨_, h.num?_ok.1 hy, JsonNumber.toInt64?_eq.1 hx⟩
      · cases h'
    · cases h'
  · rintro ⟨x, rfl, hx⟩
    obtain ⟨y, hy, rfl⟩ := h.number
    rw [hy]; simp only; rw [JsonNumber.toInt64?_eq.2 hx]

instance : FromJsonSpec UInt64 where
  Means _ _ c u := ∃ x, c = .number x ∧ x.toRat = u.toNat
  reads_ok h := (read_uint64_ok h).1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, (read_uint64_ok h).2 hx⟩

instance : FromJsonSpec Int64 where
  Means _ _ c u := ∃ x, c = .number x ∧ x.toRat = u.toInt
  reads_ok h := (read_int64_ok h).1
  reads_exists h := fun ⟨x, hx⟩ => ⟨x, (read_int64_ok h).2 hx⟩

/-- `f` is the float for the number `x`: `x` rounded as the specification says, or an infinity beyond the range.

This does not say which of the two zeros `f` is, since `floatValue` is 0 for both. A number that is 0 gives `0.0`, also
if it is written `-0.0` (`JsonNumber.toFloat_zero`); a negative number that is rounded to zero gives `-0.0`. -/
@[expose] def IsFloatOf (x : Decimal) (f : Float) : Prop :=
  (x.InBinary64Range → ∃ x', RoundsToBinary64 x x' ∧ floatValue f = some x'.toRat) ∧
    (¬ x.InBinary64Range → f = if x.coefficient < 0 then -Float.inf else Float.inf)

theorem JsonNumber.isFloatOf (y : JsonNumber) : IsFloatOf y.decimal y.toFloat := by
  refine ⟨JsonNumber.toFloat_rounds, fun h => ?_⟩
  rw [JsonNumber.toFloat_overflow h]
  have e : y.decimal.coefficient < 0 ↔ y.neg = true := by
    show y.signed < 0 ↔ _
    have := y.reduced
    unfold JsonNumber.signed
    cases hn : y.neg with
    | false => simp only [Bool.false_eq_true, ite_false, iff_false]; omega
    | true => simp only [hn, Bool.true_eq_false, false_and, or_false] at this; simp only [ite_true, iff_true]; omega
  simp only [e]

/-- `JsonNumber` has one zero, and its float is the positive one. -/
theorem JsonNumber.toFloat_zero : JsonNumber.zero.toFloat = Float.ofBits 0 := by
  have h : ∀ a b : Float, a.toBits = b.toBits → a = b := fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by cases h; rfl
  exact h _ _ (by decide +kernel)

/-- `f` is the infinity, or NaN ("not a number"), for which the string `s` stands. -/
@[expose] def IsFloatNamed (s : String) (f : Float) : Prop :=
  s = "Infinity" ∧ f = Float.inf ∨ s = "-Infinity" ∧ f = -Float.inf ∨ s = "NaN" ∧ f = Float.nan

theorem Doc.Node.Says.floatNamed? {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {f : Float} :
    n.floatNamed? = some f ↔ ∃ us s, c = .string us ∧ d.options.text us = some s ∧ IsFloatNamed s f := by
  unfold Doc.Node.floatNamed?
  cases c with
  | string us =>
    have hs := h.saysString
    rw [ite_eq_left hs.code]
    have e : ∀ s, n.is s = true ↔ d.options.text us = some s := fun s => hs.is
    simp only [e, IsFloatNamed, Content.string.injEq]
    constructor
    · intro h'
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inl ⟨rfl, rfl⟩⟩
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inr (.inl ⟨rfl, rfl⟩)⟩
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inr (.inr ⟨rfl, rfl⟩)⟩
      · cases h'
    · rintro ⟨_, s, rfl, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [h1] <;> simp
  | bool b => cases b <;> simp [h.code, codeOf, kTrue, kFalse, kString]
  | _ => simp [h.code, codeOf, kNumber, kString, kArray, kObject, kNull]

theorem Doc.Node.Says.float?_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {f : Float} :
    n.float? = .ok f ↔ ∃ y : JsonNumber, c = .number y.decimal ∧ f = y.toFloat := by
  unfold Doc.Node.float?
  constructor
  · intro hf
    split at hf
    · next y hy => cases hf; exact ⟨y, h.num?_ok.1 hy, rfl⟩
    · cases hf
  · rintro ⟨y, hy, rfl⟩
    rw [h.num?_ok.2 hy]

/-- A number gives its float; three strings give the infinities and NaN. -/
instance : FromJsonSpec Float where
  Means o _ c f := (∃ x, c = .number x ∧ IsFloatOf x f) ∨
    ∃ us s, c = .string us ∧ o.text us = some s ∧ IsFloatNamed s f
  reads_ok {d n c} h {z f} hf := by
    simp only [FromJson.read] at hf
    split at hf
    · next y hy =>
      cases hf
      obtain ⟨y, hc, rfl⟩ := h.float?_ok.1 hy
      exact .inl ⟨_, hc, y.isFloatOf⟩
    · split at hf
      · next y hy => cases hf; exact .inr (h.floatNamed?.1 hy)
      · cases hf
  reads_exists {d n c} h {z} := by
    simp only [FromJson.read]
    rintro ⟨f, ⟨x, rfl, _⟩ | hf⟩
    · obtain ⟨y, hy, rfl⟩ := h.number
      exact ⟨y.toFloat, by rw [h.float?_ok.2 ⟨y, rfl, rfl⟩]⟩
    · have hf := h.floatNamed?.2 hf
      cases n.float? with
      | ok x => exact ⟨x, rfl⟩
      | error e => exact ⟨f, by rw [hf]⟩

/-- The tree is the value that the options give to the content, up to the order of members. -/
instance : FromJsonSpec Json where
  Means o _ c j := ∃ v, c.value? o.policy = some v ∧ Value.Equiv v j.value
  reads_ok h := h.toJson_ok
  reads_exists {d n c} h {z} := by
    rintro ⟨_, v, hv, _⟩
    rcases h.toJson with ⟨_, j, _, hj, _⟩ | ⟨hn, _⟩
    · exact ⟨j, hj⟩
    · rw [hn] at hv; cases hv

/-! ## Arrays -/

section
variable {ε α β : Type} (g : β → Except ε α)

/-- The loop of `readArray`. -/
@[expose] def pushRead (xs : Array α) (m : β) : Except ε (Array α) :=
  match g m with
  | .ok x => .ok (xs.push x)
  | .error e => .error e

theorem pushRead_ok : ∀ {l : List β} {a xs : Array α}, l.foldlM (pushRead g) a = .ok xs →
    ∃ ys : List α, xs = a ++ ys.toArray ∧ ys.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < ys.length), g l[i] = .ok ys[i]
  | [], a, xs, h => by cases h; exact ⟨[], by simp, rfl, fun i h => by simp at h⟩
  | m :: l, a, xs, h => by
    rw [List.foldlM_cons] at h
    cases hm : g m with
    | error e => rw [pushRead, hm] at h; cases h
    | ok x =>
      have h : l.foldlM (pushRead g) (a.push x) = .ok xs := by rw [pushRead, hm] at h; exact h
      obtain ⟨ys, h1, h2, h3⟩ := pushRead_ok h
      refine ⟨x :: ys, by rw [h1]; simp, by simp [h2], fun i hi hi' => ?_⟩
      cases i with
      | zero => exact hm
      | succ i => exact h3 i (by simpa using hi) (by simpa using hi')

theorem pushRead_exists : ∀ {l : List β} {a : Array α}, (∀ m ∈ l, ∃ x, g m = .ok x) →
    ∃ xs, l.foldlM (pushRead g) a = .ok xs
  | [], a, _ => ⟨a, rfl⟩
  | m :: l, a, h => by
    obtain ⟨x, hx⟩ := h m (by simp)
    obtain ⟨xs, hxs⟩ := pushRead_exists (l := l) (a := a.push x) fun m hm => h m (by simp [hm])
    exact ⟨xs, by rw [List.foldlM_cons, pushRead, hx]; exact hxs⟩

/-- The error is that of the first element that cannot be read. -/
theorem pushRead_error : ∀ {l : List β} {a : Array α} {e : ε}, l.foldlM (pushRead g) a = .error e →
    ∃ i, ∃ h : i < l.length, g l[i] = .error e ∧ ∀ j (hj : j < i), ∃ x, g l[j] = .ok x
  | [], a, e, h => by cases h
  | m :: l, a, e, h => by
    rw [List.foldlM_cons] at h
    cases hm : g m with
    | error e' =>
      rw [pushRead, hm] at h; cases h
      exact ⟨0, by simp, hm, fun j hj => by omega⟩
    | ok x =>
      have h : l.foldlM (pushRead g) (a.push x) = .error e := by rw [pushRead, hm] at h; exact h
      obtain ⟨i, h1, h2, h3⟩ := pushRead_error h
      refine ⟨i + 1, by simpa using h1, h2, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨x, hm⟩
      | succ j => exact h3 j (by omega)
end

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content} {α : Type} [FromJson α]

theorem readArray_eq {z : Option Nat} :
    n.readArray α z = n.foldElems (pushRead fun m => FromJson.read (α := α) m z) #[] := by
  unfold readArray
  congr 1
  funext xs m
  unfold pushRead
  simp only
  cases FromJson.read (α := α) m z <;> rfl

theorem readArray_wrongType (h : n.Says c) (hc : ∀ cs, c ≠ .array cs) (z : Option Nat) :
    n.readArray α z = n.wrongType "array" := by
  unfold readArray foldElems
  rw [ite_eq_right]
  rw [h.code]
  cases c with
  | array cs => exact absurd rfl (hc cs)
  | bool b => cases b <;> decide
  | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull]

end Doc.Node

instance {α : Type} [FromJson α] [FromJsonSpec α] : FromJsonSpec (Array α) where
  Means o z c xs := ∃ cs, c = .array cs ∧ xs.size = cs.length ∧
    ∀ i (h : i < cs.length) (h' : i < xs.size), Means o z cs[i] xs[i]
  reads_ok {d n c} h {z xs} hx := by
    have hx : n.readArray α z = .ok xs := hx
    by_cases hc : ∃ cs, c = .array cs
    · obtain ⟨cs, rfl⟩ := hc
      obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
      rw [Doc.Node.readArray_eq, h3] at hx
      obtain ⟨ys, rfl, h4, h5⟩ := pushRead_ok _ hx
      refine ⟨cs, rfl, by simp [h4, h1], fun i hi hi' => ?_⟩
      have := FromJsonSpec.reads_ok (h2 i (by omega) hi) (h5 i (by omega) (by omega))
      simpa using this
    · rw [Doc.Node.readArray_wrongType h (fun cs e => hc ⟨cs, e⟩)] at hx; cases hx
  reads_exists {d n c} h {z} := by
    rintro ⟨xs, cs, rfl, hl, hm⟩
    obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
    show ∃ xs, n.readArray α z = .ok xs
    rw [Doc.Node.readArray_eq, h3]
    refine pushRead_exists _ fun m hm' => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm'
    exact FromJsonSpec.reads_exists (h2 i hi (by omega)) ⟨_, hm i (by omega) (by omega)⟩

/-- **The error of an array** is that of its first element that cannot be read: those before it have something right. -/
theorem Doc.Node.Says.readArray_error {d : Doc} {n : d.Node} {α : Type} [FromJson α] [FromJsonSpec α] {cs : List Content}
    (h : n.Says (.array cs)) {z : Option Nat} {e : d.Error} (he : n.readArray α z = .error e) :
    ∃ i, ∃ hi : i < cs.length, (∃ m : d.Node, m.Says cs[i] ∧ FromJson.read (α := α) m z = .error e) ∧
      (¬ ∃ x : α, Means d.options z cs[i] x) ∧ ∀ j (hj : j < i), ∃ x : α, Means d.options z cs[j] x := by
  obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
  rw [Doc.Node.readArray_eq, h3] at he
  obtain ⟨i, hi, h4, h5⟩ := pushRead_error _ he
  have hs := h2 i hi (by omega)
  refine ⟨i, by omega, ⟨_, hs, h4⟩, FromJsonSpec.reads_error hs h4, fun j hj => ?_⟩
  obtain ⟨x, hx⟩ := h5 j hj
  exact ⟨x, FromJsonSpec.reads_ok (h2 j (by omega) (by omega)) hx⟩

instance {α : Type} [FromJson α] [FromJsonSpec α] : FromJsonSpec (List α) where
  Means o z c xs := Means o z c xs.toArray
  reads_ok {d n c} h {z xs} hx := by
    simp only [FromJson.read] at hx
    split at hx
    · next ys hy => cases hx; exact FromJsonSpec.reads_ok h hy
    · cases hx
  reads_exists {d n c} h {z} := by
    rintro ⟨xs, hx⟩
    obtain ⟨ys, hy⟩ := FromJsonSpec.reads_exists h ⟨_, hx⟩
    refine ⟨ys.toList, ?_⟩
    have hy : n.readArray α z = .ok ys := hy
    simp only [FromJson.read, hy]

/-- `null` is `none`, and everything else has to be right for the type inside. -/
instance {α : Type} [FromJson α] [FromJsonSpec α] : FromJsonSpec (Option α) where
  Means o z c x := (c = .null ∧ x = none) ∨ (c ≠ .null ∧ ∃ y, x = some y ∧ Means o z c y)
  reads_ok {d n c} h {z x} hx := by
    have hx : (if n.isNull then .ok none else match FromJson.read (α := α) n z with
      | .ok x => .ok (some x) | .error e => .error e) = Except.ok x := hx
    split at hx
    · next hn => cases hx; exact .inl ⟨h.isNull.1 hn, rfl⟩
    · next hn =>
      split at hx
      · next y hy => cases hx; exact .inr ⟨mt h.isNull.2 hn, y, rfl, FromJsonSpec.reads_ok h hy⟩
      · cases hx
  reads_exists {d n c} h {z} := by
    intro hx
    show ∃ x, (if n.isNull then .ok none else match FromJson.read (α := α) n z with
      | .ok x => .ok (some x) | .error e => .error e) = Except.ok x
    rcases hx with ⟨_, ⟨hc, _⟩ | ⟨hc, y, _, hy⟩⟩
    · exact ⟨none, by rw [ite_eq_left (h.isNull.2 hc)]⟩
    · obtain ⟨y', hy'⟩ := FromJsonSpec.reads_exists h ⟨y, hy⟩
      exact ⟨some y', by rw [ite_eq_right (mt h.isNull.1 hc), hy']⟩

/-- The condition by which the reader of pairs recognizes an array of two, and the nodes of the two elements. -/
theorem Doc.Node.Says.pair {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) :
    (n.entry + 2 < n.second ∧ after d.index (n.entry + 2) < n.second ∧
      after d.index (after d.index (n.entry + 2)) = n.second ↔ cs.length = 2) ∧
    ∀ c₁ c₂, cs = [c₁, c₂] → Node.Says (d := d) ⟨n.entry + 2⟩ c₁ ∧
      Node.Says (d := d) ⟨after d.index (n.entry + 2)⟩ c₂ := by
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k, r, rfl, hr⟩ := h.array_inv
  have h1 := (numAt_prefix hl (i := 1) (by simp)).2
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
  have hl := prefix_tail (l := [k, _]) hl
  have h1 : n.second = n.entry + 2 + r.length := h1
  rw [h1]
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hl
  rcases hr.uncons with ⟨rfl, rfl⟩ | ⟨e₁, r₁, c₁, cs₁, rfl, rfl, he₁, hr₁⟩
  · exact ⟨by simp, by simp⟩
  have hl₁ := (List.prefix_append e₁ r₁).trans hl
  have hl' := prefix_tail hl
  have := he₁.two_le
  rw [after_eq he₁ hl₁, List.length_append]
  rcases hr₁.uncons with ⟨rfl, rfl⟩ | ⟨e₂, r₂, c₂, cs₂, rfl, rfl, he₂, hr₂⟩
  · exact ⟨by simp, by simp⟩
  have hl₂ := (List.prefix_append e₂ r₂).trans hl'
  have := he₂.two_le
  rw [after_eq he₂ hl₂, List.length_append]
  refine ⟨?_, ?_⟩
  · rcases hr₂.uncons with ⟨rfl, rfl⟩ | ⟨e₃, r₃, c₃, cs₃, rfl, rfl, he₃, _⟩
    · simp; omega
    · have := he₃.two_le
      simp only [List.length_append, List.length_cons]; omega
  · rintro _ _ ⟨⟩
    exact ⟨⟨T, hT, e₁, hl₁, he₁⟩, ⟨T, hT, e₂, hl₂, he₂⟩⟩

/-- An array of two. -/
instance {α β : Type} [FromJson α] [FromJson β] [FromJsonSpec α] [FromJsonSpec β] : FromJsonSpec (α × β) where
  Means o z c x := ∃ c₁ c₂, c = .array [c₁, c₂] ∧ Means o z c₁ x.1 ∧ Means o z c₂ x.2
  reads_ok {d n c} h {z x} hx := by
    simp only [FromJson.read] at hx
    split at hx
    · next hc =>
      have hc : ∃ cs, c = .array cs := by
        rw [h.code] at hc
        cases c with
        | array cs => exact ⟨cs, rfl⟩
        | bool b => cases b <;> cases hc
        | _ => cases hc
      obtain ⟨cs, rfl⟩ := hc
      obtain ⟨h1, h2⟩ := h.pair
      split at hx
      · next h3 =>
        match cs, h1.1 h3 with
        | [c₁, c₂], _ =>
          obtain ⟨h4, h5⟩ := h2 _ _ rfl
          split at hx
          · next x₁ e₁ =>
            split at hx
            · next x₂ e₂ =>
              cases hx
              exact ⟨c₁, c₂, rfl, FromJsonSpec.reads_ok h4 e₁, FromJsonSpec.reads_ok h5 e₂⟩
            · cases hx
          · cases hx
      · split at hx <;> cases hx
    · cases hx
  reads_exists {d n c} h {z} := by
    rintro ⟨x, c₁, c₂, rfl, hx, hy⟩
    obtain ⟨h1, h2⟩ := h.pair
    obtain ⟨h4, h5⟩ := h2 _ _ rfl
    obtain ⟨x', hx⟩ := FromJsonSpec.reads_exists h4 ⟨_, hx⟩
    obtain ⟨y', hy⟩ := FromJsonSpec.reads_exists h5 ⟨_, hy⟩
    refine ⟨(x', y'), ?_⟩
    simp only [FromJson.read]
    rw [ite_eq_left (show n.code = kArray from h.code), ite_eq_left (h1.2 rfl), hx]
    simp only
    rw [hy]

/-! ## Fields -/

/-- What is right for the field `name`: what is right for its value, which the option for repeated names chooses
(`Doc.step`), or if the name is absent what the type has for this case. -/
@[expose] def MeansField {α : Type} [FromJson α] [FromJsonSpec α] (d : Doc) (z : Option Nat) (c : Content) (name : String)
    (x : α) : Prop :=
  (∃ c', d.step c (.name name) = some (some c') ∧ Means d.options z c' x) ∨
    (d.step c (.name name) = some none ∧ FromJson.onMissing = some x)

namespace Doc.Answers

variable {d : Doc} {x : Except d.Error (Option d.Node)} {y : Option (Option Content)}

theorem none (h : Answers (d := d) (.ok none) y) : y = some none := by
  unfold Answers at h; split at h <;> simp_all

theorem some {m : d.Node} (h : Answers (.ok (some m)) y) : ∃ c, y = some (some c) ∧ m.Says c := by
  unfold Answers at h; split at h <;> simp_all

theorem of_none (h : Answers x (.some .none)) : x = .ok .none := by
  unfold Answers at h; split at h <;> simp_all

theorem of_some {c : Content} (h : Answers x (.some (.some c))) : ∃ m, x = .ok (.some m) ∧ m.Says c := by
  unfold Answers at h; split at h <;> simp_all

end Doc.Answers

theorem Doc.Node.get?_entry {d : Doc} {n m : d.Node} {name : String} (h : n.get? name = .ok (some m)) : m.entry ≠ 0 := by
  unfold Doc.Node.get? at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · next h0 => cases h; exact h0

section
variable {d : Doc} {n m : d.Node} {α : Type} [FromJson α] {name : String} {z : Option Nat}

theorem Doc.Node.field_some (h : n.get? name = .ok (some m)) : n.field α name z = FromJson.read m z := by
  unfold Doc.Node.field
  rw [h]
  show n.fieldAt α name m.entry FromJson.onMissing z = _
  unfold Doc.Node.fieldAt
  exact ite_eq_right (Doc.Node.get?_entry h)

theorem Doc.Node.field_none (h : n.get? name = .ok none) : n.field α name z =
    match (FromJson.onMissing : Option α) with | some x => .ok x | none => n.fail (.missingField name) := by
  unfold Doc.Node.field
  rw [h]
  show n.fieldAt α name 0 FromJson.onMissing z = _
  unfold Doc.Node.fieldAt
  rw [ite_eq_left rfl]
  cases (FromJson.onMissing : Option α) <;> rfl

variable [FromJsonSpec α] {c : Content}

theorem Doc.Node.Says.field_ok (h : n.Says c) {x : α} (hx : n.field α name z = .ok x) : MeansField d z c name x := by
  have ha : Doc.Answers _ _ := h.get? name
  cases hm : n.get? name with
  | error e => unfold Doc.Node.field at hx; rw [hm] at hx; cases hx
  | ok m =>
    rw [hm] at ha
    cases m with
    | none =>
      refine .inr ⟨Doc.Answers.none ha, ?_⟩
      rw [Doc.Node.field_none hm] at hx
      split at hx
      · next e => cases hx; exact e
      · cases hx
    | some m =>
      obtain ⟨c', h1, h2⟩ := Doc.Answers.some ha
      exact .inl ⟨c', h1, FromJsonSpec.reads_ok h2 (by rw [← Doc.Node.field_some (α := α) hm]; exact hx)⟩

theorem Doc.Node.Says.field_exists (h : n.Says c) (hx : ∃ x : α, MeansField d z c name x) :
    ∃ x, n.field α name z = .ok x := by
  have ha : Doc.Answers _ _ := h.get? name
  obtain ⟨x, ⟨c', h1, h2⟩ | ⟨h1, h2⟩⟩ := hx
  · rw [h1] at ha
    obtain ⟨m, hm, h3⟩ := Doc.Answers.of_some ha
    obtain ⟨x', hx'⟩ := FromJsonSpec.reads_exists h3 ⟨x, h2⟩
    exact ⟨x', by rw [Doc.Node.field_some hm, hx']⟩
  · rw [h1] at ha
    exact ⟨x, by rw [Doc.Node.field_none (Doc.Answers.of_none ha), h2]⟩
end

/-! ## From a text -/

section
variable {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {z : Option Nat}

theorem fromBytes?_parse {e : ParseError} : fromBytes? α a o z = .error (.parse e) ↔ Doc.parse a o = .error e := by
  unfold fromBytes?
  split
  · next h => simp [h]
  · next h => split <;> simp [h]

variable [FromJsonSpec α]

/-- **What `fromBytes?` returns** is right for the content of the text, which is JSON and within the limits. -/
theorem fromBytes?_ok {x : α} (h : fromBytes? α a o z = .ok x) : ∃ T c, (Doc.declaration o).Says a T c ∧
    o.limit.Admits T c ∧ (c.treat? o.treatment).isSome ∧ Means o z c x := by
  unfold fromBytes? at h
  split at h
  · cases h
  · next d hd =>
    split at h
    · next y hy =>
      cases h
      obtain ⟨ho, _, _, hs⟩ := Doc.parse_says hd
      obtain ⟨T, c, hT⟩ := Doc.parse_isJson hd
      obtain ⟨h1, h2⟩ := (Doc.accepted_iff hT).1 ⟨d, hd⟩
      exact ⟨T, c, hT, h1, h2, ho ▸ FromJsonSpec.reads_ok (hs hT) hy⟩
    · cases h

/-- **It returns something** for every JSON text that the options do not refuse and for whose content there is
something right to return. -/
theorem fromBytes?_exists {T : List Char} {c : Content} (hT : (Doc.declaration o).Says a T c)
    (hl : o.limit.Admits T c) (ht : (c.treat? o.treatment).isSome) (hx : ∃ x : α, Means o z c x) :
    ∃ x, fromBytes? α a o z = .ok x := by
  obtain ⟨d, hd⟩ := (Doc.accepted_iff hT).2 ⟨hl, ht⟩
  obtain ⟨ho, _, _, hs⟩ := Doc.parse_says hd
  obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists (hs hT) (z := z) (ho ▸ hx)
  exact ⟨x, by unfold fromBytes?; rw [hd]; simp only [hx]⟩

/-- For a string and the default options. -/
theorem fromString?_ok {s : String} {x : α} (h : fromString? α s {} z = .ok x) :
    ∃ c, JsonText s.toList c ∧ Means {} z c x := by
  obtain ⟨T, c, hT, _, _, hx⟩ := fromBytes?_ok h
  exact ⟨c, jsonBytes_toByteArray.1 ⟨T, Doc.declaration_says.1 hT⟩, hx⟩

theorem fromString?_exists {s : String} {c : Content} (hs : s.utf8ByteSize < USize.size) (h : JsonText s.toList c)
    (hx : ∃ x : α, Means {} z c x) : ∃ x, fromString? α s {} z = .ok x := by
  obtain ⟨T, h1, h2⟩ := jsonBytes_toByteArray.2 h
  refine fromBytes?_exists (T := T) (c := c) (Doc.declaration_says.2 ⟨h1, h2⟩) ?_ ?_ hx
  · have hl : (utf8String T).length = s.utf8ByteSize := by rw [h1]; simp
    refine ⟨?_, fun _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    omega
  · show (c.treat? .keepAll).isSome
    rw [Content.treat?_keepAll]; rfl
end

end JsonLib
