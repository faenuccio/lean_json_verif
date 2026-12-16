/-
# The entries of an index stand in the order of the text

`index_ordered`: the positions in the text that the entries name increase. `Entry` does not say this; it is an
invariant of the machine.
-/
module

public import JsonLibNewVerif.Doc

public section

namespace JsonLib.Internal

/-- The entries of `t` name positions before `i`, which increase. -/
structure Ordered (t : Array Nat) (i : Nat) : Prop where
  before : ∀ m, 2 * m < t.size → numAt t (2 * m) / 8 < i
  increases : ∀ m m', m < m' → 2 * m' < t.size → numAt t (2 * m) / 8 < numAt t (2 * m') / 8

theorem numAt_push {t : Array Nat} {v p : Nat} : numAt (t.push v) p = if p = t.size then v else numAt t p := by
  unfold numAt
  by_cases h : p < t.size
  · rw [dite_eq_left (by simp; omega), dite_eq_left h, ite_eq_right (by omega), Array.getElem_push_lt h]
  · by_cases h' : p = t.size
    · subst h'; simp
    · rw [dite_eq_right (by simp; omega), dite_eq_right h, ite_eq_right h']

namespace Ordered

variable {t : Array Nat} {i : Nat}

theorem mono (h : Ordered t i) : Ordered t (i + 1) := ⟨fun m hm => by have := h.before m hm; omega, h.increases⟩

/-- The first number of a new entry. -/
theorem first (h : Ordered t i) (he : t.size % 2 = 0) {k : Nat} (hk : k < 8) : Ordered (t.push (8 * i + k)) (i + 1) := by
  constructor
  · intro m hm
    rw [Array.size_push] at hm
    rw [numAt_push]
    split
    · omega
    · have := h.before m (by omega); omega
  · intro m m' hlt hm
    rw [Array.size_push] at hm
    rw [numAt_push, numAt_push, ite_eq_right (by omega)]
    split
    · have := h.before m (by omega); omega
    · exact h.increases m m' hlt (by omega)

/-- The second number. -/
theorem second (h : Ordered t i) (he : t.size % 2 = 1) (v : Nat) : Ordered (t.push v) i := by
  constructor
  · intro m hm
    rw [Array.size_push] at hm
    rw [numAt_push, ite_eq_right (by omega)]; exact h.before m (by omega)
  · intro m m' hlt hm
    rw [Array.size_push] at hm
    rw [numAt_push, numAt_push, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h.increases m m' hlt (by omega)

theorem set (h : Ordered t i) {o : Nat} (ho : o % 2 = 0) (v : Nat) : Ordered (t.set! (o + 1) v) i := by
  have e : ∀ m, numAt (t.set! (o + 1) v) (2 * m) = numAt t (2 * m) := by
    intro m
    unfold numAt
    by_cases hm : 2 * m < t.size
    · rw [dite_eq_left (by simpa using hm), dite_eq_left hm]
      simp only [Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds_ne _ (by omega)]
    · rw [dite_eq_right (by simpa using hm), dite_eq_right hm]
  constructor
  · intro m hm; rw [e]; exact h.before m (by simpa using hm)
  · intro m m' hlt hm; rw [e, e]; exact h.increases m m' hlt (by simpa using hm)

end Ordered

/-- The open arrays and objects have their entries at even places. -/
@[expose] def EvenStack : Stack → Prop
  | .nil => True
  | .array o st | .object o st => o % 2 = 0 ∧ EvenStack st

/-- The first number of an entry has been written, but not the second. -/
@[expose] def Control.half : Control → Bool
  | .string .. | .number _ | .literal _ => true
  | _ => false

structure OrderInv (i : Nat) (s : State) : Prop where
  ordered : Ordered s.index i
  parity : s.index.size % 2 = s.control.half.toNat
  stack : EvenStack s.stack

theorem stepAfter_order {i : Nat} {b : UInt8} {t : Array Nat} {st : Stack} {s' : State} (h : Ordered t i)
    (he : t.size % 2 = 0) (hs : EvenStack st) (e : stepAfter b t st = .ok s') : OrderInv (i + 1) s' := by
  unfold stepAfter at e
  split at e
  · cases e; exact ⟨h.mono, he, hs⟩
  · split at e
    · cases e
    all_goals
      split at e
      · cases e; exact ⟨h.mono, he, hs⟩
      · split at e
        · cases e
          exact ⟨(h.set hs.1 _).mono, by simpa [close, Control.half] using he, hs.2⟩
        · cases e

theorem stepValue_order {i : Nat} {b : UInt8} {x : Expected} {t : Array Nat} {st : Stack} {s' : State}
    (h : Ordered t i) (he : t.size % 2 = 0) (hs : EvenStack st) (e : stepValue i b x t st = .ok s') :
    OrderInv (i + 1) s' := by
  have h1 : ∀ {k}, k < 8 → Ordered (t.push (8 * i + k)) (i + 1) := fun hk => h.first he hk
  have h2 : ∀ v, (t.push v).size % 2 = 1 := fun v => by rw [Array.size_push]; omega
  have h3 : ∀ v w, ((t.push v).push w).size % 2 = 0 := fun v w => by rw [Array.size_push, Array.size_push]; omega
  unfold stepValue at e
  repeat' split at e
  all_goals first
    | cases e; done
    | cases e; exact ⟨h1 (by decide), h2 _, hs⟩
    | cases e; exact ⟨(h1 (by decide)).second (h2 _) 0, h3 _ _, he, hs⟩

theorem step_order {i : Nat} {b : UInt8} {s s' : State} (h : OrderInv i s) (e : step i b s = .ok s') :
    OrderInv (i + 1) s' := by
  obtain ⟨c, t, st⟩ := s
  obtain ⟨h, he, hs⟩ := h
  simp only at h he hs
  have name : t.size % 2 = 0 → OrderInv (i + 1) ⟨.string true false .plain, t.push (8 * i + kString), st⟩ := fun he =>
    ⟨h.first he (by decide), by simp only [Array.size_push, Control.half, Bool.toNat_true]; omega, hs⟩
  cases c with
  | value =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · exact stepValue_order h he hs e
  | valueOrClose =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · split at e
      · exact stepAfter_order h he hs e
      · exact stepValue_order h he hs e
  | nameOrClose =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · split at e
      · exact stepAfter_order h he hs e
      · split at e
        · cases e; exact name he
        · cases e
  | name =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · split at e
      · cases e; exact name he
      · cases e
  | colon =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · split at e
      · cases e; exact ⟨h.mono, he, hs⟩
      · cases e
  | after => exact stepAfter_order h he hs e
  | string nm esc s =>
    have he : t.size % 2 = 1 := he
    simp only [step, stepString] at e
    repeat' split at e
    all_goals first
      | cases e; done
      | cases e; exact ⟨h.mono, he, hs⟩
      | cases e; exact ⟨(h.second he _).mono, by simp only [Array.size_push, Control.half, Bool.toNat_false]; omega, hs⟩
  | number s =>
    have he : t.size % 2 = 1 := he
    simp only [step] at e
    split at e
    · cases e; exact ⟨h.mono, he, hs⟩
    · split at e
      · exact stepAfter_order (h.second he _) (by simp only [Array.size_push]; omega) hs e
      · cases e
  | literal r =>
    have he : t.size % 2 = 1 := he
    cases r with
    | nil => cases e
    | cons x r =>
      simp only [step] at e
      repeat' split at e
      all_goals first
        | cases e; done
        | cases e; exact ⟨h.mono, he, hs⟩
        | cases e; exact ⟨(h.second he _).mono, by simp only [Array.size_push, Control.half, Bool.toNat_false]; omega, hs⟩

theorem finish_order {i : Nat} {s : State} {t : Array Nat} (h : OrderInv i s) (e : finish i s = .ok t) :
    Ordered t i ∧ t.size % 2 = 0 := by
  obtain ⟨c, t', st⟩ := s
  obtain ⟨h, he, hs⟩ := h
  simp only at h he
  unfold finish at e
  repeat' split at e
  all_goals first
    | cases e; done
    | (next e' => cases e'; cases e; exact ⟨h, he⟩)
    | (next e' => cases e'; cases e
                  have he : _ % 2 = 1 := he
                  exact ⟨h.second he _, by simp only [Array.size_push]; omega⟩)

theorem run_order {a : ByteArray} : ∀ (n i : Nat) {s : State} {t : Array Nat}, a.size - i ≤ n → OrderInv i s →
    run a i s = .ok t → (∃ j, Ordered t j) ∧ t.size % 2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro i s t hn h e
    rw [run, dite_eq_right (by omega)] at e
    split at e
    · next h' => cases e; exact ⟨⟨_, (finish_order h h').1⟩, (finish_order h h').2⟩
    · cases e
  | succ n ih =>
    intro i s t hn h e
    rw [run] at e
    split at e
    · split at e
      · next h' => exact ih _ (by omega) (step_order h h') e
      · cases e
    · split at e
      · next h' => cases e; exact ⟨⟨_, (finish_order h h').1⟩, (finish_order h h').2⟩
      · cases e

/-- **The entries stand in the order of the text.** -/
theorem index_ordered {a : ByteArray} {t : Array Nat} (hs : a.size < USize.size) (h : index a = some t) {m m' : Nat}
    (hm : 2 * m' < t.size) (hlt : m < m') : numAt t (2 * m) / 8 < numAt t (2 * m') / 8 := by
  rw [index_eq hs] at h
  cases hr : run a 0 .init with
  | error e => rw [hr] at h; cases h
  | ok t' =>
    rw [hr] at h; cases h
    have h0 : OrderInv 0 .init := ⟨⟨fun m hm => by simp [State.init] at hm, fun m m' _ hm => by simp [State.init] at hm⟩,
      rfl, trivial⟩
    obtain ⟨⟨j, h⟩, _⟩ := run_order _ 0 (Nat.le_refl _) h0 hr
    exact h.increases m m' hlt hm

end JsonLib.Internal
