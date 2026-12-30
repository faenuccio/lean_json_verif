/-
# A budget for the zeros of all integers

`Doc.Node.decodeWithin?` and `fromBytesWithin?` add up the zeros that the numbers of a value need as integers
(`Doc.Node.zeros`) before anything is decoded. Within the budget they give what `decode?` and `fromBytes?` give
(`decodeWithin?_of_le`, `fromBytesWithin?_of_le`); beyond it, the error `expansionBudget` at a number that needs zeros
(`decodeWithin?_of_lt`, `fromBytesWithin?_of_lt`). For a single number the zeros are its exponent, as for the option
`maxZeros` (`Says.zeros_number`).
-/
module

public import JsonLibVerif.Read
public import JsonLibVerif.Numbers

public section

namespace JsonLib

open Internal

variable {d : Doc}

theorem Internal.overZeros?_none (d : Doc) (b p stop t : Nat) (ht : t ≤ b) :
    overZeros? d b p stop t = none ↔ t + zerosIn d p stop ≤ b := by
  rw [overZeros?, zerosIn]
  by_cases h : p < stop ∧ p < d.packed.size
  · simp only [h, and_self, ite_true]
    by_cases hb : b < t + (node d p).zerosOf
    · simp only [hb, ite_true, reduceCtorEq, false_iff]
      omega
    · simp only [hb, ite_false]
      rw [overZeros?_none d b (p + 1) stop _ (by omega)]
      omega
  · simp only [h, ite_false, Nat.add_zero, true_iff]
    exact ht
termination_by stop - p

theorem Internal.overZeros?_some {b p stop t q : Nat} (ht : t ≤ b) (h : overZeros? d b p stop t = some q) :
    q < d.packed.size ∧ 0 < (node d q).zerosOf := by
  rw [overZeros?] at h
  by_cases hc : p < stop ∧ p < d.packed.size
  · simp only [hc, and_self, ite_true] at h
    by_cases hb : b < t + (node d p).zerosOf
    · simp only [hb, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨hc.2, by omega⟩
    · simp only [hb, ite_false] at h
      exact overZeros?_some (by omega) h
  · simp only [hc, ite_false, reduceCtorEq] at h
termination_by stop - p

theorem Doc.Node.zerosOf_pos {n : d.Node} (h : 0 < n.zerosOf) : ∃ x : JsonNumber, n.num? = .ok x ∧ 0 < x.exp := by
  unfold Doc.Node.zerosOf at h
  split at h
  · next x hx => exact ⟨x, hx, by omega⟩
  · exact absurd h (Nat.lt_irrefl 0)

namespace Doc.Node

variable {α : Type} [FromJson α] {n : d.Node} {b : Nat}

/-- Within the budget, `decodeWithin?` gives what `decode?` gives. -/
theorem decodeWithin?_of_le (h : n.zeros ≤ b) : n.decodeWithin? α b = n.decode? α := by
  unfold decodeWithin?
  rw [(overZeros?_none d b _ _ 0 (Nat.zero_le b)).2 (by simpa [zeros] using h)]

/-- Beyond it, the error `expansionBudget` at a number that needs zeros, and nothing is decoded. -/
theorem decodeWithin?_of_lt (h : b < n.zeros) : ∃ (m : d.Node) (x : JsonNumber), m.num? = .ok x ∧ 0 < x.exp ∧
    n.decodeWithin? α b = .error (Doc.Error.locate ⟨m, .expansionBudget b⟩) := by
  unfold decodeWithin?
  cases hq : overZeros? d b n.slot (after d.packed n.slot) 0 with
  | none =>
    have := (overZeros?_none d b _ _ 0 (Nat.zero_le b)).1 hq
    simp only [zeros] at h
    omega
  | some q =>
    obtain ⟨_, hz⟩ := overZeros?_some (Nat.zero_le b) hq
    obtain ⟨x, hx, hp⟩ := zerosOf_pos hz
    exact ⟨node d q, x, hx, hp, rfl⟩

/-- What `decodeWithin?` reads, `decode?` reads too. -/
theorem decodeWithin?_ok {x : α} (h : n.decodeWithin? α b = .ok x) : n.decode? α = .ok x := by
  by_cases hb : n.zeros ≤ b
  · rwa [decodeWithin?_of_le hb] at h
  · obtain ⟨_, _, _, _, e⟩ := decodeWithin?_of_lt (α := α) (Nat.lt_of_not_le hb)
    rw [e] at h
    cases h

/-- For a number, `zerosOf` is the exponent that it says, as far as it is not negative: the zeros that the option `maxZeros` counts. -/
theorem Says.zerosOf_number {x : JsonSpec.Decimal} (h : n.Says (.number x)) : n.zerosOf = x.exponent.toNat := by
  obtain ⟨y, hy, rfl⟩ := h.number
  simp only [zerosOf, hy]
  rfl

/-- For a number, `zeros` is the exponent that it says, as far as it is not negative. -/
theorem Says.zeros_number {x : JsonSpec.Decimal} (h : n.Says (.number x)) : n.zeros = x.exponent.toNat := by
  have hl := h.lt_size
  have hk : kindAt d.packed n.slot = kNumber := h.code
  have hs : after d.packed n.slot = n.slot + 1 := by
    unfold kindAt at hk
    simp only [after, sizeAt, hk]
    rfl
  rw [zeros, hs, zerosIn, ite_eq_left ⟨Nat.lt_succ_self _, hl⟩, zerosIn, ite_eq_right (by omega), Nat.add_zero, node_eta,
    h.zerosOf_number]

end Doc.Node

variable {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {b : Nat}

theorem fromBytesWithin?_parse {e : ParseError} :
    fromBytesWithin? α a b o = .error (.parse e) ↔ Doc.parseBytes a o = .error e := by
  unfold fromBytesWithin?
  split
  · next h => simp [h]
  · next h => split <;> simp [h]

/-- Within the budget, `fromBytesWithin?` gives what `fromBytes?` gives. -/
theorem fromBytesWithin?_of_le {d : Doc} (hd : Doc.parseBytes a o = .ok d) (h : d.root.zeros ≤ b) :
    fromBytesWithin? α a b o = fromBytes? α a o := by
  unfold fromBytesWithin? fromBytes?
  rw [hd]
  simp only [Doc.Node.decodeWithin?_of_le h, Doc.Node.decode?]
  cases FromJson.read (α := α) d.root <;> rfl

/-- Beyond it, the error `expansionBudget`. -/
theorem fromBytesWithin?_of_lt {d : Doc} (hd : Doc.parseBytes a o = .ok d) (h : b < d.root.zeros) :
    ∃ e : DecodeError, fromBytesWithin? α a b o = .error (.decode e) ∧ e.kind = .expansionBudget b := by
  obtain ⟨m, _, _, _, e⟩ := Doc.Node.decodeWithin?_of_lt (α := α) h
  unfold fromBytesWithin?
  rw [hd]
  simp only [e]
  exact ⟨_, rfl, rfl⟩

end JsonLib
