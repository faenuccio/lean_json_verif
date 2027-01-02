/-
# Numbers of a document

What `num?`, `int?` and `nat?` return for a node, in terms of what the node says (`Doc.Node.Says`).
-/
module

public import JsonLibVerif.Doc
public import JsonLibVerif.Plain

public section

namespace JsonLib
open JsonLib.Internal.JsonNumber

open JsonSpec Internal

/-- Equal numbers are equal terms. -/
theorem JsonNumber.decimal_inj {x y : JsonNumber} : x.decimal = y.decimal ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨n, c, e, hr⟩ := x
  obtain ⟨n', c', e', hr'⟩ := y
  simp only [decimal, signed, Decimal.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  simp only [JsonNumber.mk.injEq, and_true]
  cases n <;> cases n' <;> simp at h hr hr' ⊢ <;> omega

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content}

theorem Says.number {x : Decimal} (h : n.Says (.number x)) :
    ∃ y : JsonNumber, n.num? = .ok y ∧ y.decimal = x := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨A, t, B, rfl, hx, rfl⟩ := h.number_inv
  have h0 := (entryAt_prefix hl (i := 0) (by simp)).2
  have h1 := (entryAt_prefix hl (i := 1) (by simp)).2
  simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
  refine ⟨_, (ite_eq_left (show n.code = kNumber from hc) : n.num? = _), ?_⟩
  have e : n.start = pos A := by rw [n.start_eq, h0]; omega
  have e' : n.endOf = pos (A ++ t) := (Node.endOf_eq (n.code_eq.symm.trans hc)).trans h1
  rw [e, e']
  exact number_eq d.small hT hx

theorem Says.num?_wrongType (h : n.Says c) (hc : ∀ x, c ≠ .number x) : n.num? = n.wrongType "number" := by
  rw [Node.num?, ite_eq_right]
  rw [h.code]
  cases c with
  | number x => exact absurd rfl (hc x)
  | bool b => cases b <;> decide
  | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull]

/-- **`num?` returns exactly the number of the text**, however long it is. -/
theorem Says.num?_ok (h : n.Says c) {y : JsonNumber} : n.num? = .ok y ↔ c = .number y.decimal := by
  cases c with
  | number x =>
    obtain ⟨y', e, rfl⟩ := h.number
    rw [e, Except.ok.injEq, Content.number.injEq, JsonNumber.decimal_inj]
  | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]

/-- The number of a node for a reader of integers: with `integers := .plain` it must be written in plain digits. -/
theorem Says.intNum?_ok (h : n.Says c) {t : String} {y : JsonNumber} :
    n.intNum? t = .ok y ↔ c = .number y.decimal ∧ (d.options.integers = .whole ∨ n.WrittenPlain) := by
  cases c with
  | number x =>
    have k := h.plainAt.1
    have e := h.num?_ok (y := y)
    unfold Node.num? at e
    unfold Node.intNum?
    rw [ite_eq_left (show n.code = kNumber from h.code)] at e ⊢
    by_cases hp : d.options.integers = .whole ∨ Internal.plainAt d.bytes n.start.toUSize n.endOf.toUSize = true
    · rw [ite_eq_left hp, e]
      simp only [iff_self_and]
      intro _; rcases hp with hp | hp; exact .inl hp; exact .inr (k.1 hp)
    · rw [ite_eq_right hp]
      simp only [fail, reduceCtorEq, false_iff, not_and]
      intro _ h'; rcases h' with h' | h'; exact hp (.inl h'); exact hp (.inr (k.2 h'))
  | _ =>
    have := h.num?_wrongType (c := _) (by simp)
    unfold Node.num? at this
    unfold Node.intNum?
    split at this
    · exact absurd this (by simp [wrongType, fail])
    · next hk => rw [ite_eq_right hk]; simp [wrongType, fail]

/-- Not a number in plain digits, where the option asks for them. -/
theorem Says.intNum?_notPlain (h : n.Says c) {t : String} {e : d.Error} (he : n.intNum? t = .error e) :
    e.node = n ∧ ((e.kind = .notPlainInteger t ∧ d.options.integers ≠ .whole ∧ ∃ x, c = .number x ∧ ¬ n.WrittenPlain) ∨
      ((∀ x, c ≠ .number x) ∧ n.num? = .error e)) := by
  cases c with
  | number x =>
    have k := h.plainAt.1
    unfold Node.intNum? at he
    rw [ite_eq_left (show n.code = kNumber from h.code)] at he
    split at he
    · cases he
    · next hp =>
      simp only [fail, Except.error.injEq] at he
      subst he
      refine ⟨rfl, .inl ⟨rfl, fun h' => hp (.inl h'), x, rfl, fun h' => hp (.inr (k.2 h'))⟩⟩
  | _ =>
    have := h.num?_wrongType (c := _) (by simp)
    have e2 : n.intNum? t = n.num? := by
      unfold Node.num? at this ⊢; unfold Node.intNum?
      split at this
      · exact absurd this (by simp [wrongType, fail])
      · next hk => rw [ite_eq_right hk, ite_eq_right hk]
    rw [e2, this] at he
    simp only [wrongType, fail, Except.error.injEq] at he
    subst he
    exact ⟨rfl, .inr ⟨by simp, by rw [this]; rfl⟩⟩

/-- What the options ask of an integer at the node `n`, which says the number `x`: with `integers := .whole` that its zeros are
allowed (`maxZeros`, and in any case `zeroCap`); with `integers := .plain`, the default, that it is written in plain digits. -/
@[expose] def IntegerOk (n : d.Node) (x : Decimal) : Prop :=
  if d.options.integers = .whole then JsonNumber.Allows d.options.maxZeros x.exponent.toNat else n.WrittenPlain

/-- `IntegerOk` spelt out. -/
theorem integerOk_iff {x : Decimal} : n.IntegerOk x ↔
    (d.options.integers = .whole → (∀ z, d.options.maxZeros = some z → x.exponent.toNat ≤ z) ∧ x.exponent.toNat < 2 ^ 32) ∧
      (d.options.integers ≠ .whole → n.WrittenPlain) := by
  unfold IntegerOk
  by_cases hw : d.options.integers = .whole
  · rw [ite_eq_left hw, JsonNumber.allows_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun _ => ⟨h1, by unfold zeroCap at h2; omega⟩, fun h => absurd hw h⟩
    · rintro ⟨h1, -⟩; obtain ⟨a, b⟩ := h1 hw; exact ⟨a, by unfold zeroCap; omega⟩
  · simp [hw]

/-- **Every integer of the document is written in plain digits**, or the options read integers as `.whole`: then each reader of
integers reads every integer of its type (`FromJsonSpecBelow.reads_exists`). It covers every number of the document whose value
is whole, not only those that are read as integers: `1.0` where a `Float` is read breaks it too. -/
@[expose] def _root_.JsonLib.Doc.PlainIntegers (d : Doc) : Prop :=
  d.options.integers = .whole ∨ ∀ (n : d.Node) (x : Decimal), n.Says (.number x) → (∃ i : Int, x.toRat = i) → n.WrittenPlain

theorem _root_.JsonLib.Doc.PlainIntegers.of_whole {d : Doc} (h : d.options.integers = .whole) : d.PlainIntegers := .inl h

/-- The zeros after the coefficient that the readers of `Int` and `Nat` allow: with `integers := .whole` the bound of `maxZeros`
(`zeroBound`), and with `.plain` none, since an integer in plain digits is read whatever its size. -/
@[expose] def _root_.JsonLib.ReadOptions.zerosAllowed (o : ReadOptions) : Option Nat :=
  if o.integers = .whole then some (zeroBound o.maxZeros) else none

theorem _root_.JsonLib.ReadOptions.zerosAllowed_whole {o : ReadOptions} (h : o.integers = .whole) :
    o.zerosAllowed = some (zeroBound o.maxZeros) := ite_eq_left h

/-- In such a document, a node with an integer is written as the options ask. -/
theorem _root_.JsonLib.Doc.PlainIntegers.at {d : Doc} {n : d.Node} {c : Content} (hp : d.PlainIntegers) (h : n.Says c) {i : Int}
    (hx : ∃ y, c = .number y ∧ y.toRat = i) : d.options.integers = .whole ∨ n.WrittenPlain := by
  rcases hp with hp | hp
  · exact .inl hp
  · obtain ⟨y, rfl, hy⟩ := hx
    exact .inr (hp n y h ⟨i, hy⟩)

/-- In such a document, an integer at a node is as the options ask. -/
theorem Says.integerOk {d : Doc} {n : d.Node} {x : Decimal} (h : n.Says (.number x)) (hp : d.PlainIntegers)
    (hi : ∃ i : Int, x.toRat = i) (hz : d.options.integers = .whole → JsonNumber.Allows d.options.maxZeros x.exponent.toNat) :
    n.IntegerOk x := by
  unfold IntegerOk
  split
  · next hw => exact hz hw
  · next hw => rcases hp with hp | hp; exact absurd hp hw; exact hp n x h hi

/-- In such a document, the number of a node with an integer is given to a reader of integers. -/
theorem Says.intNum?_plain {d : Doc} {n : d.Node} {x : Decimal} (h : n.Says (.number x)) (hp : d.PlainIntegers)
    (hi : ∃ i : Int, x.toRat = i) {t : String} : ∃ y : JsonNumber, n.intNum? t = .ok y ∧ y.decimal = x := by
  obtain ⟨y, _, rfl⟩ := h.number
  refine ⟨y, h.intNum?_ok.2 ⟨rfl, ?_⟩, rfl⟩
  rcases hp with hp | hp
  · exact .inl hp
  · exact .inr (hp n _ h hi)

theorem Says.intPlain?_plain {x : Decimal} (h : n.Says (.number x)) (hp : n.WrittenPlain) :
    ∃ v : Int, n.intPlain? = .ok v ∧ x.toRat = v := by
  obtain ⟨k1, k2⟩ := h.plainAt
  have hp' := k1.2 hp
  obtain ⟨v1, v2⟩ := k2 hp'
  unfold Node.intPlain?
  rw [ite_eq_left (show n.code = kNumber from h.code), ite_eq_left hp']
  by_cases hb : byteAt d.bytes n.start.toUSize = 0x2D
  · exact ⟨-(digits d.bytes (n.start.toUSize + 1) n.endOf.toUSize : Int), by rw [ite_eq_left hb], by rw [(v1 hb).1, Rat.intCast_neg]⟩
  · exact ⟨(digits d.bytes n.start.toUSize n.endOf.toUSize : Int), by rw [ite_eq_right hb], v2 hb⟩

theorem Says.intPlain?_not {x : Decimal} (h : n.Says (.number x)) (hp : ¬ n.WrittenPlain) :
    n.intPlain? = n.fail (.notPlainInteger "Int") := by
  unfold Node.intPlain?
  rw [ite_eq_left (show n.code = kNumber from h.code), ite_eq_right fun e => hp (h.plainAt.1.1 e)]

theorem Says.natPlain?_plain {x : Decimal} (h : n.Says (.number x)) (hp : n.WrittenPlain) :
    (∃ v : Nat, n.natPlain? = .ok v ∧ x.toRat = v) ∨
      (n.natPlain? = n.fail (.outOfRange "Nat") ∧ ¬ ∃ v : Nat, x.toRat = v) := by
  obtain ⟨k1, k2⟩ := h.plainAt
  have hp' := k1.2 hp
  obtain ⟨v1, v2⟩ := k2 hp'
  unfold Node.natPlain?
  rw [ite_eq_left (show n.code = kNumber from h.code), ite_eq_left hp']
  by_cases hb : byteAt d.bytes n.start.toUSize = 0x2D
  · refine .inr ⟨by rw [ite_eq_left hb], ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨e1, e2⟩ := v1 hb
    rw [hv, ← Rat.intCast_natCast, ← Rat.intCast_neg, Rat.intCast_inj] at e1
    omega
  · exact .inl ⟨_, by rw [ite_eq_right hb], by rw [v2 hb, Rat.intCast_natCast]⟩

theorem Says.natPlain?_not {x : Decimal} (h : n.Says (.number x)) (hp : ¬ n.WrittenPlain) :
    n.natPlain? = n.fail (.notPlainInteger "Nat") := by
  unfold Node.natPlain?
  rw [ite_eq_left (show n.code = kNumber from h.code), ite_eq_right fun e => hp (h.plainAt.1.1 e)]

theorem int?_whole (hw : d.options.integers = .whole) : n.int? =
    match n.num? with
    | .ok x => match x.toIntUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Int" e
    | .error e => .error e := by
  rw [Node.int?, ite_eq_left hw]; rfl

theorem nat?_whole (hw : d.options.integers = .whole) : n.nat? =
    match n.num? with
    | .ok x => match x.toNatUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Nat" e
    | .error e => .error e := by
  rw [Node.nat?, ite_eq_left hw]; rfl

theorem int?_plain (hw : d.options.integers ≠ .whole) : n.int? = n.intPlain? := by rw [Node.int?, ite_eq_right hw]
theorem nat?_plain (hw : d.options.integers ≠ .whole) : n.nat? = n.natPlain? := by rw [Node.nat?, ite_eq_right hw]

theorem Says.intPlain?_wrongType (h : n.Says c) (hc : ∀ x, c ≠ .number x) : n.intPlain? = n.wrongType "number" := by
  have := h.num?_wrongType hc
  unfold Node.num? at this
  unfold Node.intPlain?
  split at this
  · next hk => rw [ite_eq_left hk]; exact absurd this (by simp [wrongType, fail])
  · next hk => rw [ite_eq_right hk]

theorem Says.natPlain?_wrongType (h : n.Says c) (hc : ∀ x, c ≠ .number x) : n.natPlain? = n.wrongType "number" := by
  have := h.num?_wrongType hc
  unfold Node.num? at this
  unfold Node.natPlain?
  split at this
  · next hk => rw [ite_eq_left hk]; exact absurd this (by simp [wrongType, fail])
  · next hk => rw [ite_eq_right hk]

/-- **`int?` returns exactly the integer of the text**, if it is written as the option `integers` asks (`IntegerOk`). -/
theorem Says.int?_ok (h : n.Says c) {i : Int} :
    n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ n.IntegerOk x := by
  by_cases hw : d.options.integers = .whole
  · simp only [IntegerOk, hw, ite_true]
    rw [int?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have k := JsonNumber.toIntUpTo?_ok (n := y) (b := d.options.maxZeros) (i := i)
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      rw [show y.decimal.exponent = y.exp from rfl, ← k]
      cases y.toIntUpTo? d.options.maxZeros with
      | ok i' => simp
      | error e => cases e <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [IntegerOk, hw, ite_false]
    rw [int?_plain hw]
    cases c with
    | number x =>
      simp only [Content.number.injEq, exists_eq_left']
      by_cases hp : n.WrittenPlain
      · obtain ⟨v, e, hv⟩ := h.intPlain?_plain hp
        rw [e, hv]
        simp only [Except.ok.injEq, Rat.intCast_inj, hp, and_true]
        try exact eq_comm
      · rw [h.intPlain?_not hp]; simp [fail, hp]
    | _ => rw [h.intPlain?_wrongType (by simp)]; simp [wrongType, fail]

/-- **`nat?` returns exactly the natural number of the text**, if it is written as the option `integers` asks. -/
theorem Says.nat?_ok (h : n.Says c) {i : Nat} :
    n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ n.IntegerOk x := by
  by_cases hw : d.options.integers = .whole
  · simp only [IntegerOk, hw, ite_true]
    rw [nat?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have k := JsonNumber.toNatUpTo?_ok (n := y) (b := d.options.maxZeros) (k := i)
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      rw [show y.decimal.exponent = y.exp from rfl, ← k]
      cases y.toNatUpTo? d.options.maxZeros with
      | ok i' => simp
      | error e => cases e <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [IntegerOk, hw, ite_false]
    rw [nat?_plain hw]
    cases c with
    | number x =>
      simp only [Content.number.injEq, exists_eq_left']
      by_cases hp : n.WrittenPlain
      · rcases h.natPlain?_plain hp with ⟨v, e, hv⟩ | ⟨e, hv⟩
        · rw [e, hv]
          simp only [Except.ok.injEq, Rat.natCast_inj, hp, and_true]
          try exact eq_comm
        · rw [e]; simp only [fail, reduceCtorEq, false_iff, not_and]; exact fun h' => absurd ⟨i, h'⟩ hv
      · rw [h.natPlain?_not hp]; simp [fail, hp]
    | _ => rw [h.natPlain?_wrongType (by simp)]; simp [wrongType, fail]

/-! ## Without a limit but `zeroCap` -/

/-- With `integers := .whole` and no limit: the integer of the text, with at most `zeroCap` zeros. -/
theorem Says.int?_none (h : n.Says c) (hw : d.options.integers = .whole) (hz : d.options.maxZeros = none) {i : Int} :
    n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ x.exponent.toNat ≤ zeroCap := by
  rw [h.int?_ok]; simp [IntegerOk, hw, hz, JsonNumber.Allows, zeroBound]

/-- The natural number of the text, in the same case. -/
theorem Says.nat?_none (h : n.Says c) (hw : d.options.integers = .whole) (hz : d.options.maxZeros = none) {i : Nat} :
    n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ x.exponent.toNat ≤ zeroCap := by
  rw [h.nat?_ok]; simp [IntegerOk, hw, hz, JsonNumber.Allows, zeroBound]

/-- With `integers := .plain`: the integer of the text, of any size, if it is written in plain digits. -/
theorem Says.int?_plainText (h : n.Says c) (hw : d.options.integers ≠ .whole) {i : Int} :
    n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ n.WrittenPlain := by
  rw [h.int?_ok]; simp [IntegerOk, hw]

theorem Says.nat?_plainText (h : n.Says c) (hw : d.options.integers ≠ .whole) {i : Nat} :
    n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ n.WrittenPlain := by
  rw [h.nat?_ok]; simp [IntegerOk, hw]

/-! ## Errors

On anything but a number `int?` and `nat?` return the error of `num?` (`num?_wrongType`). With `integers := .whole` there are two
errors on a number: it is not of the type asked for, or it is and needs more zeros than the limit. With `integers := .plain` a
number not in plain digits gives `notPlainInteger`, and one in plain digits can only be out of the range of `Nat`.
-/

theorem Says.int?_tooManyZeros (h : n.Says c) {k : Nat} :
    n.int? = n.fail (.tooManyZeros k) ↔ d.options.integers = .whole ∧
      ∃ x, c = .number x ∧ (∃ i : Int, x.toRat = i) ∧ k = zeroBound d.options.maxZeros ∧ k < x.exponent.toNat := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, true_and]
    rw [int?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have k := JsonNumber.toIntUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      rw [show y.decimal.exponent = y.exp from rfl, ← k]
      cases y.toIntUpTo? d.options.maxZeros with
      | ok i' => simp [fail]
      | error e => cases e <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, false_and, iff_false]
    rw [int?_plain hw]
    cases c with
    | number x =>
      by_cases hp : n.WrittenPlain
      · obtain ⟨v, e, _⟩ := h.intPlain?_plain hp; rw [e]; simp [fail]
      · rw [h.intPlain?_not hp]; simp [fail]
    | _ => rw [h.intPlain?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.int?_outOfRange (h : n.Says c) :
    n.int? = n.fail (.outOfRange "Int") ↔ d.options.integers = .whole ∧ ∃ x, c = .number x ∧ ¬ ∃ i : Int, x.toRat = i := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, true_and]
    rw [int?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have k := JsonNumber.toIntUpTo?_notInteger (n := y) (b := d.options.maxZeros)
      have k' : y.toIntUpTo? d.options.maxZeros ≠ .error .negative := by
        unfold JsonNumber.toIntUpTo?
        split
        · simp
        · rw [ne_eq, JsonNumber.limited_error]; simp
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      rw [← k]
      generalize y.toIntUpTo? d.options.maxZeros = r at k' ⊢
      cases r with
      | ok i' => simp [fail]
      | error e => cases e <;> simp_all [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, false_and, iff_false]
    rw [int?_plain hw]
    cases c with
    | number x =>
      by_cases hp : n.WrittenPlain
      · obtain ⟨v, e, _⟩ := h.intPlain?_plain hp; rw [e]; simp [fail]
      · rw [h.intPlain?_not hp]; simp [fail]
    | _ => rw [h.intPlain?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.int?_notPlain (h : n.Says c) :
    n.int? = n.fail (.notPlainInteger "Int") ↔ d.options.integers ≠ .whole ∧ ∃ x, c = .number x ∧ ¬ n.WrittenPlain := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ne_eq, not_true_eq_false, false_and, iff_false]
    rw [int?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      rw [e]
      simp only
      split
      · simp [fail]
      · next e' _ => cases e' <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, ne_eq, not_false_eq_true, true_and]
    rw [int?_plain hw]
    cases c with
    | number x =>
      simp only [Content.number.injEq, exists_eq_left']
      by_cases hp : n.WrittenPlain
      · obtain ⟨v, e, _⟩ := h.intPlain?_plain hp; rw [e]; simp [fail, hp]
      · rw [h.intPlain?_not hp]; simp [hp]
    | _ => rw [h.intPlain?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.nat?_tooManyZeros (h : n.Says c) {k : Nat} :
    n.nat? = n.fail (.tooManyZeros k) ↔ d.options.integers = .whole ∧
      ∃ x, c = .number x ∧ (∃ i : Nat, x.toRat = i) ∧ k = zeroBound d.options.maxZeros ∧ k < x.exponent.toNat := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, true_and]
    rw [nat?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have k := JsonNumber.toNatUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      rw [show y.decimal.exponent = y.exp from rfl, ← k]
      cases y.toNatUpTo? d.options.maxZeros with
      | ok i' => simp [fail]
      | error e => cases e <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, false_and, iff_false]
    rw [nat?_plain hw]
    cases c with
    | number x =>
      by_cases hp : n.WrittenPlain
      · rcases h.natPlain?_plain hp with ⟨v, e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp [fail]
      · rw [h.natPlain?_not hp]; simp [fail]
    | _ => rw [h.natPlain?_wrongType (by simp)]; simp [wrongType, fail]

/-- Not a natural number: not an integer, or negative; with `integers := .plain` written in plain digits. -/
theorem Says.nat?_outOfRange (h : n.Says c) :
    n.nat? = n.fail (.outOfRange "Nat") ↔
      ∃ x, c = .number x ∧ (¬ ∃ i : Nat, x.toRat = i) ∧ (d.options.integers ≠ .whole → n.WrittenPlain) := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ne_eq, not_true_eq_false, false_implies, and_true]
    rw [nat?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      have h1 := fun i => JsonNumber.toNatUpTo?_ok (n := y) (b := d.options.maxZeros) (k := i)
      have h2 := JsonNumber.toNatUpTo?_notInteger (n := y) (b := d.options.maxZeros)
      have h3 := JsonNumber.toNatUpTo?_negative (n := y) (b := d.options.maxZeros)
      have h4 := fun k => JsonNumber.toNatUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
      rw [e]
      simp only [Content.number.injEq, exists_eq_left']
      cases e : y.toNatUpTo? d.options.maxZeros with
      | ok i' => simp only [fail, reduceCtorEq, false_iff, Classical.not_not]; exact ⟨i', ((h1 i').1 e).1⟩
      | error e' =>
        cases e' with
        | notInteger =>
          simp only [convertError, true_iff]
          rintro ⟨i, hi⟩
          exact h2.1 e ⟨i, by rw [hi, Rat.intCast_natCast]⟩
        | negative =>
          simp only [convertError, true_iff]
          rintro ⟨i, hi⟩
          obtain ⟨j, hj, hn⟩ := h3.1 e
          rw [hi, ← Rat.intCast_natCast, Rat.intCast_inj] at hj
          omega
        | tooManyZeros k =>
          have := ((h4 k).1 e).1
          simp [convertError, fail, this]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, ne_eq, not_false_eq_true, true_implies]
    rw [nat?_plain hw]
    cases c with
    | number x =>
      simp only [Content.number.injEq, exists_eq_left']
      by_cases hp : n.WrittenPlain
      · rcases h.natPlain?_plain hp with ⟨v, e, hv⟩ | ⟨e, hv⟩
        · rw [e]; simp only [fail, reduceCtorEq, false_iff, not_and]; exact fun h' => absurd ⟨v, hv⟩ h'
        · rw [e]; simp [hv, hp]
      · rw [h.natPlain?_not hp]; simp [fail, hp]
    | _ => rw [h.natPlain?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.nat?_notPlain (h : n.Says c) :
    n.nat? = n.fail (.notPlainInteger "Nat") ↔ d.options.integers ≠ .whole ∧ ∃ x, c = .number x ∧ ¬ n.WrittenPlain := by
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ne_eq, not_true_eq_false, false_and, iff_false]
    rw [nat?_whole hw]
    cases c with
    | number x =>
      obtain ⟨y, e, rfl⟩ := h.number
      rw [e]
      simp only
      split
      · simp [fail]
      · next e' _ => cases e' <;> simp [convertError, fail]
    | _ => rw [h.num?_wrongType (by simp)]; simp [wrongType, fail]
  · simp only [hw, ne_eq, not_false_eq_true, true_and]
    rw [nat?_plain hw]
    cases c with
    | number x =>
      simp only [Content.number.injEq, exists_eq_left']
      by_cases hp : n.WrittenPlain
      · rcases h.natPlain?_plain hp with ⟨v, e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> simp [fail, hp]
      · rw [h.natPlain?_not hp]; simp [hp]
    | _ => rw [h.natPlain?_wrongType (by simp)]; simp [wrongType, fail]

end Doc.Node

end JsonLib
