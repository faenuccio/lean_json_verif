/-
# A budget for the zeros of all integers

`Doc.Node.decodeWithin?` and `fromBytesWithin?` add up the zeros that the numbers of a value need as integers
(`Doc.Node.zeros`) before anything is decoded. Within the budget they give what `decode?` and `fromBytes?` give
(`decodeWithin?_of_le`, `fromBytesWithin?_of_le`); beyond it, the error `expansionBudget` at a number that needs zeros
(`decodeWithin?_of_lt`, `fromBytesWithin?_of_lt`). What `zeros` adds up is said by the content: `Content.zeros` of what the
node says, the sum over all its numbers (`Says.zeros`); for a single number its exponent, as for the option `maxZeros`.
-/
module

public import JsonLibVerif.Read
public import JsonLibVerif.Numbers
public import JsonLibVerif.Kinds

public section

namespace JsonSpec

mutual
/-- The zeros that the numbers of a content need after their digits as integers, in all: for a number its exponent, if it is
not negative; for an array the sum over its elements; for an object the sum over the values of all its members, also those
under a name that is repeated (a `Content` has every member of the text); 0 for anything else. -/
@[expose] def Content.zeros : Content → Nat
  | .number x => x.exponent.toNat
  | .array cs => Content.zerosList cs
  | .object ms => Content.zerosMembers ms
  | _ => 0

/-- `Content.zeros` added up over a list. -/
@[expose] def Content.zerosList : List Content → Nat
  | [] => 0
  | c :: cs => c.zeros + Content.zerosList cs

/-- `Content.zeros` of the values added up over a list of members. -/
@[expose] def Content.zerosMembers : List (List UInt16 × Content) → Nat
  | [] => 0
  | m :: ms => m.2.zeros + Content.zerosMembers ms
end

end JsonSpec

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

/-- Beyond it, the error `expansionBudget` at a number that needs zeros (that the reader then does not run is by construction). -/
theorem decodeWithin?_of_lt (h : b < n.zeros) : ∃ m : d.Node, Doc.Error.IsTrue ⟨m, .expansionBudget b⟩ ∧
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
    exact ⟨node d q, ⟨x, hx, hp⟩, rfl⟩

/-- What `decodeWithin?` reads, `decode?` reads too. -/
theorem decodeWithin?_ok {x : α} (h : n.decodeWithin? α b = .ok x) : n.decode? α = .ok x := by
  by_cases hb : n.zeros ≤ b
  · rwa [decodeWithin?_of_le hb] at h
  · obtain ⟨_, _, e⟩ := decodeWithin?_of_lt (α := α) (Nat.lt_of_not_le hb)
    rw [e] at h
    cases h

/-- For a number, `zerosOf` is the exponent that it says, as far as it is not negative: the zeros that the option `maxZeros`
counts. -/
theorem Says.zerosOf_number {x : JsonSpec.Decimal} (h : n.Says (.number x)) :
    n.zerosOf = x.exponent.toNat := by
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


theorem _root_.JsonLib.Internal.zerosIn_eq (d : Doc) (p stop : Nat) : zerosIn d p stop =
    if p < stop ∧ p < d.packed.size then (node d p).zerosOf + zerosIn d (p + 1) stop else 0 := by
  rw [zerosIn]

theorem _root_.JsonLib.Internal.zerosIn_split (d : Doc) {p q r : Nat} (hpq : p ≤ q) (hqr : q ≤ r) :
    zerosIn d p r = zerosIn d p q + zerosIn d q r := by
  by_cases e : p = q
  · subst e; rw [zerosIn_eq d p p, ite_eq_right (by omega), Nat.zero_add]
  · by_cases hs : p < d.packed.size
    · rw [zerosIn_eq d p r, zerosIn_eq d p q, ite_eq_left ⟨by omega, hs⟩, ite_eq_left ⟨by omega, hs⟩,
        zerosIn_split d (p := p + 1) (by omega) hqr, Nat.add_assoc]
    · rw [zerosIn_eq d p r, zerosIn_eq d p q, zerosIn_eq d q r, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
termination_by q - p

/-- The entry of a leaf: its own zeros. -/
theorem zerosIn_leaf {p : Nat} {c : JsonSpec.Content} (h : (node d p).Says c) :
    zerosIn d p (p + 1) = (node d p).zerosOf := by
  have hl := h.lt_size
  rw [zerosIn_eq, ite_eq_left ⟨by simp, by simpa using hl⟩, zerosIn_eq, ite_eq_right (by omega), Nat.add_zero]

/-- What is no number has no zeros. -/
theorem zerosOf_of_code {p : Nat} {c : JsonSpec.Content} (h : (node d p).Says c) (hc : codeOf c ≠ kNumber) :
    (node d p).zerosOf = 0 := by
  simp only [zerosOf, num?, h.code, hc, ite_false]
  rfl

open JsonSpec in
/-- The zeros of the entries of a content, of its elements, and of its members, by the size of their entries. -/
theorem zerosIn_entries {T : List Char} (hT : d.HasText T) : ∀ N : Nat,
    (∀ (p : Nat) (es : List Nat) (c : Content), es.length ≤ N → Entry T (2 * p) es c → es <+: d.index.toList.drop (2 * p) →
      ∀ q, 2 * q = 2 * p + es.length → zerosIn d p q = c.zeros) ∧
    (∀ (p : Nat) (es : List Nat) (cs : List Content), es.length ≤ N → Elements T (2 * p) es cs →
      es <+: d.index.toList.drop (2 * p) → ∀ q, 2 * q = 2 * p + es.length → zerosIn d p q = Content.zerosList cs) ∧
    (∀ (p : Nat) (es : List Nat) (ms : List (List UInt16 × Content)), es.length ≤ N → Members T (2 * p) es ms →
      es <+: d.index.toList.drop (2 * p) → ∀ q, 2 * q = 2 * p + es.length → zerosIn d p q = Content.zerosMembers ms) := by
  intro N
  refine Nat.strongRecOn N ?_
  intro N ih
  have says : ∀ {p : Nat} {es : List Nat} {c : Content}, Entry T (2 * p) es c → es <+: d.index.toList.drop (2 * p) →
      (node d p).Says c := fun h hl => ⟨T, hT, _, by simpa [Node.entry] using hl, by simpa [Node.entry] using h⟩
  have entry : ∀ (p : Nat) (es : List Nat) (c : Content), es.length ≤ N → Entry T (2 * p) es c →
      es <+: d.index.toList.drop (2 * p) → ∀ q, 2 * q = 2 * p + es.length → zerosIn d p q = c.zeros := by
    intro p es c hN h hl q hq
    have hs := says h hl
    have leaf : codeOf c ≠ kArray → codeOf c ≠ kObject → codeOf c ≠ kNumber → c.zeros = 0 → zerosIn d p q = c.zeros :=
      fun ha ho hn hz => by
        rw [h.leaf ha ho] at hq
        rw [show q = p + 1 by omega, zerosIn_leaf hs, zerosOf_of_code hs hn, hz]
    cases c with
    | number x =>
      rw [h.leaf (by simp [codeOf, kNumber, kArray]) (by simp [codeOf, kNumber, kObject])] at hq
      rw [show q = p + 1 by omega, zerosIn_leaf hs, hs.zerosOf_number]; rfl
    | array cs =>
      obtain ⟨k, r, rfl, hr⟩ := h.array_inv
      simp only [List.length_cons] at hN hq
      rw [zerosIn_eq, ite_eq_left ⟨by omega, by simpa using hs.lt_size⟩,
        zerosOf_of_code hs (by simp [codeOf, kArray, kNumber]), Nat.zero_add]
      exact (ih r.length (by omega)).2.1 (p + 1) r cs (Nat.le_refl _) (by simpa [Nat.mul_add] using hr)
        (by simpa [Nat.mul_add] using prefix_tail (l := [k, _]) hl) q (by omega)
    | object ms =>
      obtain ⟨k, r, rfl, hr⟩ := h.object_inv
      simp only [List.length_cons] at hN hq
      rw [zerosIn_eq, ite_eq_left ⟨by omega, by simpa using hs.lt_size⟩,
        zerosOf_of_code hs (by simp [codeOf, kObject, kNumber]), Nat.zero_add]
      exact (ih r.length (by omega)).2.2 (p + 1) r ms (Nat.le_refl _) (by simpa [Nat.mul_add] using hr)
        (by simpa [Nat.mul_add] using prefix_tail (l := [k, _]) hl) q (by omega)
    | null => exact leaf (by decide) (by decide) (by decide) rfl
    | bool bb => cases bb <;> exact leaf (by decide) (by decide) (by decide) rfl
    | string us =>
      exact leaf (by simp [codeOf, kString, kArray]) (by simp [codeOf, kString, kObject])
        (by simp [codeOf, kString, kNumber]) rfl
  refine ⟨entry, ?_, ?_⟩
  · intro p es cs hN h hl q hq
    rcases h.uncons with ⟨rfl, rfl⟩ | ⟨e, r, c, cs, rfl, rfl, h1, h2⟩
    · rw [zerosIn_eq, ite_eq_right (by simp only [List.length_nil, Nat.add_zero] at hq; omega)]; rfl
    · have hl1 := (List.prefix_append e r).trans hl
      have he := sizeAt_eq h1 hl1
      have h2l := h1.two_le
      simp only [List.length_append] at hN hq
      have hl2 := prefix_tail hl
      rw [show 2 * p + e.length = 2 * (p + sizeAt d.packed p) by omega] at h2 hl2
      rw [zerosIn_split d (q := p + sizeAt d.packed p) (by omega) (by omega),
        entry p e c (by omega) h1 hl1 _ (by omega),
        (ih r.length (by omega)).2.1 _ r cs (Nat.le_refl _) h2 hl2 q (by omega)]
      rfl
  · intro p es ms hN h hl q hq
    rcases h.uncons with ⟨rfl, rfl⟩ | ⟨k₁, k₂, e, r, k, c, ms, rfl, rfl, hk, h1, h2⟩
    · rw [zerosIn_eq, ite_eq_right (by simp only [List.length_nil, Nat.add_zero] at hq; omega)]; rfl
    · have hl0 : e ++ r <+: d.index.toList.drop (2 * (p + 1)) := prefix_tail (l := [k₁, k₂]) hl
      have hl1 := (List.prefix_append e r).trans hl0
      have h1' : Entry T (2 * (p + 1)) e c := by simpa [Nat.mul_add] using h1
      have he := sizeAt_eq h1' hl1
      have h2l := h1.two_le
      simp only [List.length_cons, List.length_append] at hN hq
      have hl2 := prefix_tail hl0
      rw [show 2 * (p + 1) + e.length = 2 * (p + 1 + sizeAt d.packed (p + 1)) by omega] at hl2
      rw [show 2 * p + 2 + e.length = 2 * (p + 1 + sizeAt d.packed (p + 1)) by omega] at h2
      have hn : (node d p).Says (.string k) := says (.string _ hk) (by
        have := List.prefix_append [k₁, k₂] (e ++ r); simp only [List.cons_append, List.nil_append] at this
        exact this.trans hl)
      rw [zerosIn_eq, ite_eq_left ⟨by omega, by simpa using hn.lt_size⟩, zerosOf_of_code hn (by simp [codeOf, kString, kNumber]),
        Nat.zero_add, zerosIn_split d (q := p + 1 + sizeAt d.packed (p + 1)) (by omega) (by omega),
        entry (p + 1) e c (by omega) h1' hl1 _ (by omega),
        (ih r.length (by omega)).2.2 _ r ms (Nat.le_refl _) h2 hl2 q (by omega)]
      rfl

/-- **What `zeros` adds up**: the zeros of all numbers of what the node says (`Content.zeros`), also of those under a name
that is repeated. -/
theorem Says.zeros {c : JsonSpec.Content} (h : n.Says c) : n.zeros = c.zeros := by
  obtain ⟨T, hT, es, hl, he⟩ := h
  have hl' : es <+: d.index.toList.drop (2 * n.slot) := by simpa [Node.entry] using hl
  have he' : Entry T (2 * n.slot) es c := by simpa [Node.entry] using he
  have ha := after_eq he' hl'
  rw [JsonLib.Doc.Node.zeros]
  have := (zerosIn_entries hT es.length).1 n.slot es c (Nat.le_refl _) he' hl' _ ha
  simpa using this

end Doc.Node

variable {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {b : Nat}

theorem fromBytesWithin?_parse {e : ParseError} :
    fromBytesWithin? α a b o = .error (.parse e) ↔ Doc.parseBytes a o = .error e := by
  unfold fromBytesWithin?
  split
  · next h => simp only [h, Except.error.injEq, ReadError.parse.injEq]
  · next h => split <;> simp only [h, reduceCtorEq, Except.error.injEq]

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
  obtain ⟨m, _, e⟩ := Doc.Node.decodeWithin?_of_lt (α := α) h
  unfold fromBytesWithin?
  rw [hd]
  simp only [e]
  exact ⟨_, rfl, rfl⟩

end JsonLib
