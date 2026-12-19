/-
# Numbers of a document

What `num?`, `int?` and `nat?` return for a node, in terms of what the node says (`Doc.Node.Says`).
-/
module

public import JsonLibVerif.Doc
public import JsonLibVerif.Digits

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

/-- **`int?` returns exactly the integer of the text**, if the option `maxZeros` allows its zeros. -/
theorem Says.int?_ok (h : n.Says c) {i : Int} :
    n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ JsonNumber.Allows d.options.maxZeros x.exponent.toNat := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have k := JsonNumber.toIntUpTo?_ok (n := y) (b := d.options.maxZeros) (i := i)
    rw [Node.int?, e]
    simp only [Content.number.injEq, exists_eq_left']
    rw [show y.decimal.exponent = y.exp from rfl, ← k]
    cases y.toIntUpTo? d.options.maxZeros with
    | ok i' => simp
    | error e => cases e <;> simp [convertError, fail]
  | _ => rw [Node.int?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

/-- **`nat?` returns exactly the natural number of the text**, if the option `maxZeros` allows its zeros. -/
theorem Says.nat?_ok (h : n.Says c) {i : Nat} :
    n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ JsonNumber.Allows d.options.maxZeros x.exponent.toNat := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have k := JsonNumber.toNatUpTo?_ok (n := y) (b := d.options.maxZeros) (k := i)
    rw [Node.nat?, e]
    simp only [Content.number.injEq, exists_eq_left']
    rw [show y.decimal.exponent = y.exp from rfl, ← k]
    cases y.toNatUpTo? d.options.maxZeros with
    | ok i' => simp
    | error e => cases e <;> simp [convertError, fail]
  | _ => rw [Node.nat?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

/-! ## Without a limit -/

/-- The integer of the text, of any size. -/
theorem Says.int?_none (h : n.Says c) (hz : d.options.maxZeros = none) {i : Int} :
    n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i := by
  rw [h.int?_ok, hz]; simp [JsonNumber.allows_none]

/-- The natural number of the text, of any size. -/
theorem Says.nat?_none (h : n.Says c) (hz : d.options.maxZeros = none) {i : Nat} :
    n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i := by
  rw [h.nat?_ok, hz]; simp [JsonNumber.allows_none]

/-! ## Errors

On anything but a number `int?` and `nat?` return the error of `num?` (`num?_wrongType`). On a number there are two
errors: the number is not of the type asked for, or it is and needs more zeros than the limit.
-/

theorem Says.int?_tooManyZeros (h : n.Says c) {k : Nat} :
    n.int? = n.fail (.tooManyZeros k) ↔
      ∃ x, c = .number x ∧ (∃ i : Int, x.toRat = i) ∧ d.options.maxZeros = some k ∧ k < x.exponent.toNat := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have k := JsonNumber.toIntUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
    rw [Node.int?, e]
    simp only [Content.number.injEq, exists_eq_left']
    rw [show y.decimal.exponent = y.exp from rfl, ← k]
    cases y.toIntUpTo? d.options.maxZeros with
    | ok i' => simp [fail]
    | error e => cases e <;> simp [convertError, fail]
  | _ => rw [Node.int?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.int?_outOfRange (h : n.Says c) :
    n.int? = n.fail (.outOfRange "Int") ↔ ∃ x, c = .number x ∧ ¬ ∃ i : Int, x.toRat = i := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have k := JsonNumber.toIntUpTo?_notInteger (n := y) (b := d.options.maxZeros)
    have k' : y.toIntUpTo? d.options.maxZeros ≠ .error .negative := by
      unfold JsonNumber.toIntUpTo?
      split
      · simp
      · rw [ne_eq, JsonNumber.limited_error]; simp
    rw [Node.int?, e]
    simp only [Content.number.injEq, exists_eq_left']
    rw [← k]
    generalize y.toIntUpTo? d.options.maxZeros = r at k' ⊢
    cases r with
    | ok i' => simp [fail]
    | error e => cases e <;> simp_all [convertError, fail]
  | _ => rw [Node.int?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

theorem Says.nat?_tooManyZeros (h : n.Says c) {k : Nat} :
    n.nat? = n.fail (.tooManyZeros k) ↔
      ∃ x, c = .number x ∧ (∃ i : Nat, x.toRat = i) ∧ d.options.maxZeros = some k ∧ k < x.exponent.toNat := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have k := JsonNumber.toNatUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
    rw [Node.nat?, e]
    simp only [Content.number.injEq, exists_eq_left']
    rw [show y.decimal.exponent = y.exp from rfl, ← k]
    cases y.toNatUpTo? d.options.maxZeros with
    | ok i' => simp [fail]
    | error e => cases e <;> simp [convertError, fail]
  | _ => rw [Node.nat?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

/-- Not a natural number: not an integer, or negative. -/
theorem Says.nat?_outOfRange (h : n.Says c) :
    n.nat? = n.fail (.outOfRange "Nat") ↔ ∃ x, c = .number x ∧ ¬ ∃ i : Nat, x.toRat = i := by
  cases c with
  | number x =>
    obtain ⟨y, e, rfl⟩ := h.number
    have h1 := fun i => JsonNumber.toNatUpTo?_ok (n := y) (b := d.options.maxZeros) (k := i)
    have h2 := JsonNumber.toNatUpTo?_notInteger (n := y) (b := d.options.maxZeros)
    have h3 := JsonNumber.toNatUpTo?_negative (n := y) (b := d.options.maxZeros)
    have h4 := fun k => JsonNumber.toNatUpTo?_tooManyZeros (n := y) (b := d.options.maxZeros) (z := k)
    rw [Node.nat?, e]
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
  | _ => rw [Node.nat?, h.num?_wrongType (by simp)]; simp [wrongType, fail]

end Doc.Node

end JsonLib
