/-
# The machine reads a value inside a text as it reads the value alone

`run_append`: where a text is `A ++ v ++ R`, the machine expects a value, or a value or the end of an array, at `A.size`, and `R`
begins with a byte that may follow a value, the machine reads `v` as it reads `v` alone, and then goes on as after a complete
value. Its index is the index before `v`, followed by the index of `v` alone, shifted (`shiftIdx`): with `P = A.size` and `K`
the numbers of the index before `v`, the first number `8 * i + k` of an entry becomes `8 * (i + P) + k`; the second number
grows by `P` for a number or a literal, by `2 * P` for a string or a name, and by `K` for an array or an object, where it stays
0 while the array or object is open. The stack of `v` alone stands on the stack `S` of the text, its entries shifted by `K`
(`liftStack`). The state alone `s` becomes `lift P T S s`.

The core is `step_lift`: a step that succeeds alone succeeds in the same way inside the text, since a step looks at the stack
outside the value only where alone it refuses the byte. It needs the invariant `Wf`, which the machine keeps from the beginning
(`step_wf`): the index has two numbers for each entry, the last entry is of the kind that the control reads, and the open arrays
and objects have entries of their kind. `runPiece_lift` iterates it, and `runPiece_start` adds the beginning, where the text may
also expect the end of an array. `step_end` is the byte after the value: a number ends alone with the text (`finish`), inside the
text with that byte. Names and strings differ only in the last step, which `step_lift` covers for both. `run_of_fromBytes` leads
from `fromBytes?` to the machine (`index_eq`), and `run_keeps` says that the machine changes no entry later, except the second
number of an array or object that is still open.

To place the elements of an array `[ W x0 W , ... ]` of a document in its index: each element alone has its index `ti`
(`run_of_fromBytes`); `run_append` applies to the first with the control `.valueOrClose` (white space after `[` keeps it,
`run_ws`) and to the others with `.value`, with `b` the byte after the element. `Wf` of the state of the document there comes
from `wf_init` and `runPiece_wf`, and its `StackOk` gives to `run_append_index` that the entries of the final index from `K` on
are those of `shiftIdx P K ti`. This gives the start of each child and its kind, and for a number, a literal or a string its
end; for an array or an object the end is found by `Doc.Node.stop.close`. `Placement` does this.
-/
module

public import JsonLibVerif.Reader
public import JsonLibVerif.Order
public import JsonLib.FromJson

public section

namespace JsonLib.Internal.Machine

/-! ## Shifted indexes and stacks -/

/-- The number at the place `j` of the index `t` of a value read alone, as it stands in the index of a text where the value starts
at the position `P` and `K` numbers of the index come before it. -/
@[expose] def shiftAt (P K : Nat) (t : Array Nat) (j : Nat) : Nat :=
  if j % 2 = 0 then t[j]?.getD 0 + 8 * P
  else if (t[j - 1]?.getD 0) % 8 = kString then t[j]?.getD 0 + 2 * P
  else if (t[j - 1]?.getD 0) % 8 = kArray ∨ (t[j - 1]?.getD 0) % 8 = kObject then
    if t[j]?.getD 0 = 0 then 0 else t[j]?.getD 0 + K
  else t[j]?.getD 0 + P

/-- The index `t` of a value read alone, as it stands in the index of a text where the value starts at `P` and `K` numbers come
before it. -/
@[expose] def shiftIdx (P K : Nat) (t : Array Nat) : Array Nat := Array.ofFn fun j : Fin t.size => shiftAt P K t j

/-- The stack of a value read alone, inside the arrays and objects `S` of a text, with `K` numbers of the index before it. -/
@[expose] def liftStack (K : Nat) (S : Stack) : Stack → Stack
  | .nil => S
  | .array o st => .array (K + o) (liftStack K S st)
  | .object o st => .object (K + o) (liftStack K S st)

/-- The state `s` of the machine on a value read alone, as it is in a text where the value starts at `P`, after the numbers `T` of
the index and inside the arrays and objects `S`. -/
@[expose] def lift (P : Nat) (T : Array Nat) (S : Stack) (s : State) : State :=
  ⟨s.control, T ++ shiftIdx P T.size s.index, liftStack T.size S s.stack⟩

theorem size_shiftIdx (P K : Nat) (t : Array Nat) : (shiftIdx P K t).size = t.size := Array.size_ofFn

theorem getElem_shiftIdx {P K : Nat} {t : Array Nat} {j : Nat} (h : j < (shiftIdx P K t).size) :
    (shiftIdx P K t)[j] = shiftAt P K t j := Array.getElem_ofFn ..

theorem shiftIdx_empty (P K : Nat) : shiftIdx P K #[] = #[] := rfl

theorem lift_init (P : Nat) (T : Array Nat) (S : Stack) : lift P T S .init = ⟨.value, T, S⟩ := by
  simp only [lift, State.init, shiftIdx_empty, Array.append_empty, liftStack]

theorem shiftAt_push_lt {P K : Nat} {t : Array Nat} {x j : Nat} (h : j < t.size) :
    shiftAt P K (t.push x) j = shiftAt P K t j := by
  have h1 : (t.push x)[j]? = t[j]? := by rw [Array.getElem?_push, ite_eq_right (by omega)]
  have h2 : (t.push x)[j - 1]? = t[j - 1]? := by rw [Array.getElem?_push, ite_eq_right (by omega)]
  simp only [shiftAt, h1, h2]

theorem shiftIdx_push (P K : Nat) (t : Array Nat) (x : Nat) :
    shiftIdx P K (t.push x) = (shiftIdx P K t).push (shiftAt P K (t.push x) t.size) := by
  refine Array.ext (by simp only [size_shiftIdx, Array.size_push]) fun j h1 h2 => ?_
  rw [getElem_shiftIdx, Array.getElem_push]
  split
  · next h => rw [getElem_shiftIdx, shiftAt_push_lt (by simpa only [size_shiftIdx] using h)]
  · next h => rw [size_shiftIdx] at h; rw [size_shiftIdx, Array.size_push] at h1; congr; omega

/-- The kind of the last entry. -/
@[expose] def lastKind (t : Array Nat) : Nat := (t[t.size - 1]?.getD 0) % 8

theorem shiftAt_first {P K : Nat} {t : Array Nat} (h : t.size % 2 = 0) (i k : Nat) :
    shiftAt P K (t.push (8 * i + k)) t.size = 8 * (P + i) + k := by
  simp only [shiftAt, h, ite_true, Array.getElem?_push_size, Option.getD_some]
  omega

theorem shiftAt_second {P K : Nat} {t : Array Nat} (h : t.size % 2 = 1) (x : Nat) :
    shiftAt P K (t.push x) t.size =
      if lastKind t = kString then x + 2 * P
      else if lastKind t = kArray ∨ lastKind t = kObject then (if x = 0 then 0 else x + K)
      else x + P := by
  have h1 : (t.push x)[t.size - 1]? = t[t.size - 1]? := by rw [Array.getElem?_push, ite_eq_right (by omega)]
  simp only [shiftAt, h, Nat.one_ne_zero, ite_false, Array.getElem?_push_size, Option.getD_some, h1, lastKind]
  rfl

theorem lastKind_push (t : Array Nat) (x : Nat) : lastKind (t.push x) = x % 8 := by
  simp only [lastKind, Array.size_push, Nat.add_sub_cancel, Array.getElem?_push_size, Option.getD_some]

theorem shiftIdx_set {P K : Nat} {t : Array Nat} {o : Nat} (ho : o % 2 = 0) (hlt : o + 1 < t.size)
    (hk : (t[o]?.getD 0) % 8 = kArray ∨ (t[o]?.getD 0) % 8 = kObject) :
    shiftIdx P K (t.setIfInBounds (o + 1) t.size) = (shiftIdx P K t).setIfInBounds (o + 1) (K + t.size) := by
  refine Array.ext (by simp only [size_shiftIdx, Array.size_setIfInBounds]) fun j h1 h2 => ?_
  rw [size_shiftIdx, Array.size_setIfInBounds] at h1
  rw [getElem_shiftIdx, Array.getElem_setIfInBounds (by rwa [size_shiftIdx]), getElem_shiftIdx]
  have e1 : (t.setIfInBounds (o + 1) t.size)[j - 1]? = t[j - 1]? ∨ j % 2 = 0 := by
    rw [Array.getElem?_setIfInBounds]
    by_cases h : o + 1 = j - 1
    · exact .inr (by omega)
    · exact .inl (ite_eq_right h)
  have e2 : (t.setIfInBounds (o + 1) t.size)[o]? = t[o]? := by rw [Array.getElem?_setIfInBounds, ite_eq_right (by omega)]
  by_cases hj : o + 1 = j
  · subst hj
    have e3 : (t.setIfInBounds (o + 1) t.size)[o + 1]? = some t.size := by
      rw [Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left hlt]
    simp only [shiftAt, Nat.add_sub_cancel, e2, e3, Option.getD_some, ite_true]
    have hn : t.size ≠ 0 := by omega
    have ho1 : ¬ (o + 1) % 2 = 0 := by omega
    rcases hk with hk | hk <;> simp [hk, ho1, hn, kString, kArray, kObject] <;> omega
  · rw [ite_eq_right hj]
    have e4 : (t.setIfInBounds (o + 1) t.size)[j]? = t[j]? := by rw [Array.getElem?_setIfInBounds, ite_eq_right hj]
    rcases e1 with e1 | e1
    · simp only [shiftAt, e1, e4]
    · simp only [shiftAt, e1, e4, ite_true]

theorem append_setIfInBounds (T u : Array Nat) (j v : Nat) :
    (T ++ u).setIfInBounds (T.size + j) v = T ++ u.setIfInBounds j v := by
  refine Array.ext (by simp only [Array.size_setIfInBounds, Array.size_append]) fun m h1 h2 => ?_
  rw [Array.getElem_setIfInBounds (by simpa only [Array.size_setIfInBounds] using h1), Array.getElem_append,
    Array.getElem_append]
  by_cases hm : m < T.size
  · rw [dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true hm), ite_eq_right (by omega)]
  · rw [dite_eq_right_of_eq_false (eq_false hm), dite_eq_right_of_eq_false (eq_false hm), Array.getElem_setIfInBounds]
    by_cases hj : j = m - T.size
    · rw [ite_eq_left (by omega), ite_eq_left hj]
    · rw [ite_eq_right (by omega), ite_eq_right hj]

/-! ## The invariant -/

/-- What the last entry is, while the control expects its second number. -/
@[expose] def KindOk : Control → Nat → Prop
  | .string .., k => k = kString
  | .number _, k => k = kNumber
  | .literal _, k => k = kNull ∨ k = kTrue ∨ k = kFalse
  | _, _ => True

/-- The open arrays and objects have entries at even places of `t`, of their kind, with the second number in `t`. -/
@[expose] def StackOk (t : Array Nat) : Stack → Prop
  | .nil => True
  | .array o st => o % 2 = 0 ∧ o + 1 < t.size ∧ (t[o]?.getD 0) % 8 = kArray ∧ StackOk t st
  | .object o st => o % 2 = 0 ∧ o + 1 < t.size ∧ (t[o]?.getD 0) % 8 = kObject ∧ StackOk t st

/-- What the machine keeps true from the beginning, and what the shift needs. -/
structure Wf (s : State) : Prop where
  parity : s.index.size % 2 = s.control.half.toNat
  kind : KindOk s.control (lastKind s.index)
  stack : StackOk s.index s.stack

theorem wf_init : Wf .init := ⟨rfl, trivial, trivial⟩

theorem StackOk.push {t : Array Nat} {x : Nat} : ∀ {st : Stack}, StackOk t st → StackOk (t.push x) st
  | .nil, _ => trivial
  | .array o st, ⟨h1, h2, h3, h4⟩ | .object o st, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨h1, by rw [Array.size_push]; omega, ?_, h4.push⟩
    rwa [Array.getElem?_push, ite_eq_right (by omega)]

theorem StackOk.set {t : Array Nat} {o v : Nat} (ho : o % 2 = 0) : ∀ {st : Stack}, StackOk t st →
    StackOk (t.setIfInBounds (o + 1) v) st
  | .nil, _ => trivial
  | .array o' st, ⟨h1, h2, h3, h4⟩ | .object o' st, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨h1, by rwa [Array.size_setIfInBounds], ?_, h4.set ho⟩
    rwa [Array.getElem?_setIfInBounds, ite_eq_right (by omega)]

/-! ## One step -/

section
variable {P : Nat} {T : Array Nat} {S : Stack}

theorem lift_first {t : Array Nat} (hp : t.size % 2 = 0) (i k : Nat) :
    (T ++ shiftIdx P T.size t).push (8 * (P + i) + k) = T ++ shiftIdx P T.size (t.push (8 * i + k)) := by
  rw [shiftIdx_push, shiftAt_first hp, Array.append_push]

theorem lift_second {t : Array Nat} {x y : Nat} (hy : shiftAt P T.size (t.push x) t.size = y) :
    (T ++ shiftIdx P T.size t).push y = T ++ shiftIdx P T.size (t.push x) := by
  rw [shiftIdx_push, hy, Array.append_push]

theorem lift_open {t : Array Nat} (hp : t.size % 2 = 0) (i k : Nat) (hk : k = kArray ∨ k = kObject) :
    ((T ++ shiftIdx P T.size t).push (8 * (P + i) + k)).push 0 = T ++ shiftIdx P T.size ((t.push (8 * i + k)).push 0) := by
  rw [lift_first hp, lift_second]
  rw [shiftAt_second (by rw [Array.size_push]; omega), lastKind_push]
  rcases hk with rfl | rfl <;> simp [kString, kArray, kObject]

theorem lift_scalar {t : Array Nat} (hp : t.size % 2 = 1)
    (hk : lastKind t = kNumber ∨ lastKind t = kNull ∨ lastKind t = kTrue ∨ lastKind t = kFalse) {x y : Nat} (hy : y = x + P) :
    (T ++ shiftIdx P T.size t).push y = T ++ shiftIdx P T.size (t.push x) := by
  refine lift_second ?_
  rw [shiftAt_second hp, hy]
  rcases hk with hk | hk | hk | hk <;> simp only [hk] <;> rfl

theorem lift_close {t : Array Nat} {o : Nat} {st : Stack} (ho : o % 2 = 0) (hlt : o + 1 < t.size)
    (hk : (t[o]?.getD 0) % 8 = kArray ∨ (t[o]?.getD 0) % 8 = kObject) :
    close (T.size + o) (T ++ shiftIdx P T.size t) (liftStack T.size S st) = lift P T S (close o t st) := by
  simp only [close, lift, shiftIdx_set ho hlt hk, Array.size_append, size_shiftIdx, Nat.add_assoc, append_setIfInBounds]

theorem stepValue_lift {t : Array Nat} {st : Stack} (hp : t.size % 2 = 0) (i : Nat) (b : UInt8) (x : Expected) :
    stepValue (P + i) b x (T ++ shiftIdx P T.size t) (liftStack T.size S st) = (stepValue i b x t st).map (lift P T S) := by
  unfold stepValue
  simp only [apply_ite (Except.map (lift P T S))]
  repeat' refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | rfl
    | (rw [lift_first hp]; rfl)
    | (rw [lift_open hp _ _ (by decide)]; simp only [Array.size_append, size_shiftIdx]; rfl)

theorem stepString_lift {t : Array Nat} {st : Stack} (hp : t.size % 2 = 1) (hk : lastKind t = kString) (i : Nat) (b : UInt8)
    (nm esc : Bool) (s : StringState) :
    stepString (P + i) b nm esc s (T ++ shiftIdx P T.size t) (liftStack T.size S st) =
      (stepString i b nm esc s t st).map (lift P T S) := by
  have e : (T ++ shiftIdx P T.size t).push (2 * (P + i + 1) + esc.toNat) =
      T ++ shiftIdx P T.size (t.push (2 * (i + 1) + esc.toNat)) :=
    lift_second (by rw [shiftAt_second hp, hk, ite_eq_left rfl]; omega)
  unfold stepString
  cases s <;> simp only [apply_ite (Except.map (lift P T S))]
  all_goals repeat' refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | rfl
    | (rw [e]; rfl)
    | (cases utf8Lead b <;> rfl)

theorem stepValue_expected {i : Nat} {b : UInt8} {x : Expected} {t : Array Nat} {st : Stack} {s : State}
    (h : stepValue i b x t st = .ok s) (y : Expected) : stepValue i b y t st = .ok s := by
  unfold stepValue at h ⊢
  repeat' split
  all_goals simp_all

theorem stepAfter_lift {t : Array Nat} {st : Stack} {b : UInt8} {s : State} (hs : StackOk t st)
    (h : stepAfter b t st = .ok s) : stepAfter b (T ++ shiftIdx P T.size t) (liftStack T.size S st) = .ok (lift P T S s) := by
  by_cases hw : isWs b
  · simp only [stepAfter, hw, ite_true] at h ⊢
    cases h; rfl
  cases st with
  | nil => simp only [stepAfter, hw, Bool.false_eq_true, ite_false, reduceCtorEq] at h
  | array o st' =>
    obtain ⟨h1, h2, h3, _⟩ := hs
    simp only [stepAfter, hw, Bool.false_eq_true, ite_false, liftStack] at h ⊢
    by_cases b1 : b = 0x2C
    · rw [ite_eq_left b1] at h ⊢
      cases h; rfl
    by_cases b2 : b = 0x5D
    · rw [ite_eq_right b1, ite_eq_left b2] at h ⊢
      cases h; rw [lift_close h1 h2 (.inl h3)]
    · rw [ite_eq_right b1, ite_eq_right b2] at h
      cases h
  | object o st' =>
    obtain ⟨h1, h2, h3, _⟩ := hs
    simp only [stepAfter, hw, Bool.false_eq_true, ite_false, liftStack] at h ⊢
    by_cases b1 : b = 0x2C
    · rw [ite_eq_left b1] at h ⊢
      cases h; rfl
    by_cases b2 : b = 0x7D
    · rw [ite_eq_right b1, ite_eq_left b2] at h ⊢
      cases h; rw [lift_close h1 h2 (.inr h3)]
    · rw [ite_eq_right b1, ite_eq_right b2] at h
      cases h

end

theorem stepAfter_wf {b : UInt8} {t : Array Nat} {st : Stack} {s : State} (hp : t.size % 2 = 0) (hs : StackOk t st)
    (h : stepAfter b t st = .ok s) : Wf s := by
  unfold stepAfter at h
  split at h
  · cases h; exact ⟨hp, trivial, hs⟩
  · split at h
    · cases h
    all_goals
      split at h
      · cases h; exact ⟨hp, trivial, hs⟩
      · split at h
        · cases h
          exact ⟨by simp only [close, Array.size_setIfInBounds, Control.half, Bool.toNat_false]; exact hp, trivial,
            hs.2.2.2.set hs.1⟩
        · cases h

theorem wf_open {t : Array Nat} {st : Stack} (hp : t.size % 2 = 0) (hs : StackOk t st) {c : Control} {i k : Nat}
    (hc : c.half = false) (hk : k = kArray ∨ k = kObject) :
    StackOk ((t.push (8 * i + k)).push 0) (if k = kArray then .array t.size st else .object t.size st) ∧
      Wf ⟨c, (t.push (8 * i + k)).push 0, if k = kArray then .array t.size st else .object t.size st⟩ := by
  have h1 : ((t.push (8 * i + k)).push 0)[t.size]? = some (8 * i + k) := by
    rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega), Array.getElem?_push_size]
  have h2 : StackOk ((t.push (8 * i + k)).push 0) (if k = kArray then .array t.size st else .object t.size st) := by
    rcases hk with rfl | rfl
    · exact ⟨hp, by simp only [Array.size_push]; omega, by rw [h1, Option.getD_some]; simp only [kArray]; omega,
        hs.push.push⟩
    · exact ⟨hp, by simp only [Array.size_push]; omega, by rw [h1, Option.getD_some]; simp only [kObject]; omega,
        hs.push.push⟩
  refine ⟨h2, ⟨?_, ?_, h2⟩⟩
  · simp only [Array.size_push, hc, Bool.toNat_false]; omega
  · cases c <;> first | trivial | simp only [Control.half, reduceCtorEq] at hc

theorem stepValue_wf {i : Nat} {b : UInt8} {x : Expected} {t : Array Nat} {st : Stack} {s : State} (hp : t.size % 2 = 0)
    (hs : StackOk t st) (h : stepValue i b x t st = .ok s) : Wf s := by
  have half : ∀ (c : Control) (k : Nat), c.half = true → KindOk c (k % 8) → Wf ⟨c, t.push (8 * i + k), st⟩ :=
    fun c k hc hk => ⟨by simp only [Array.size_push, hc, Bool.toNat_true]; omega,
      by rw [lastKind_push, show (8 * i + k) % 8 = k % 8 by omega]; exact hk, hs.push⟩
  unfold stepValue at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact half _ _ rfl (by simp only [KindOk]; decide))
    | (cases h; exact (wf_open (k := kArray) hp hs rfl (.inl rfl)).2)
    | (cases h; exact (wf_open (k := kObject) hp hs rfl (.inr rfl)).2)

theorem step_wf {i : Nat} {b : UInt8} {s s' : State} (h : Wf s) (e : step i b s = .ok s') : Wf s' := by
  obtain ⟨c, t, st⟩ := s
  obtain ⟨hp, hk, hs⟩ := h
  simp only at hp hk hs
  have name : t.size % 2 = 0 → Wf ⟨.string true false .plain, t.push (8 * i + kString), st⟩ := fun hp =>
    ⟨by simp only [Array.size_push, Control.half, Bool.toNat_true]; omega,
      by simp only [KindOk, lastKind_push, kString]; omega, hs.push⟩
  cases c with
  | value =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, trivial, hs⟩
    · exact stepValue_wf hp hs e
  | valueOrClose =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, trivial, hs⟩
    · split at e
      · exact stepAfter_wf hp hs e
      · exact stepValue_wf hp hs e
  | nameOrClose =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, trivial, hs⟩
    · split at e
      · exact stepAfter_wf hp hs e
      · split at e
        · cases e; exact name hp
        · cases e
  | name =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, trivial, hs⟩
    · split at e
      · cases e; exact name hp
      · cases e
  | colon =>
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, trivial, hs⟩
    · split at e
      · cases e; exact ⟨hp, trivial, hs⟩
      · cases e
  | after => exact stepAfter_wf hp hs e
  | string nm esc s =>
    have hp : t.size % 2 = 1 := hp
    simp only [step, stepString] at e
    repeat' split at e
    all_goals first
      | cases e; done
      | cases e; exact ⟨hp, hk, hs⟩
      | (cases e; exact ⟨by simp only [Array.size_push, Control.half, Bool.toNat_false]; omega, trivial, hs.push⟩)
  | number s =>
    have hp : t.size % 2 = 1 := hp
    simp only [step] at e
    split at e
    · cases e; exact ⟨hp, hk, hs⟩
    · split at e
      · exact stepAfter_wf (by simp only [Array.size_push]; omega) hs.push e
      · cases e
  | literal r =>
    have hp : t.size % 2 = 1 := hp
    cases r with
    | nil => cases e
    | cons x r =>
      simp only [step] at e
      repeat' split at e
      all_goals first
        | cases e; done
        | cases e; exact ⟨hp, hk, hs⟩
        | (cases e; exact ⟨by simp only [Array.size_push, Control.half, Bool.toNat_false]; omega, trivial, hs.push⟩)

/-- **One step of the machine is local**: a step that succeeds on a value read alone succeeds in the same way inside a text,
where the value starts at `P`, after the numbers `T` of the index and inside the arrays and objects `S`. -/
theorem step_lift (P : Nat) (T : Array Nat) (S : Stack) {i : Nat} {b : UInt8} {s s' : State} (h : Wf s)
    (e : step i b s = .ok s') : step (P + i) b (lift P T S s) = .ok (lift P T S s') := by
  obtain ⟨c, t, st⟩ := s
  obtain ⟨hp, hk, hs⟩ := h
  simp only at hp hk hs
  change step (P + i) b ⟨c, T ++ shiftIdx P T.size t, liftStack T.size S st⟩ = _
  have name : t.size % 2 = 0 → Except.ok (ε := Kind)
      ⟨.string true false .plain, (T ++ shiftIdx P T.size t).push (8 * (P + i) + kString), liftStack T.size S st⟩ =
      .ok (lift P T S ⟨.string true false .plain, t.push (8 * i + kString), st⟩) := fun hp => by
    rw [lift_first hp]; rfl
  cases c with
  | value =>
    simp only [step] at e ⊢
    split at e
    · next hw => cases e; rw [ite_eq_left hw]; rfl
    · next hw => rw [ite_eq_right hw, stepValue_lift hp, e]; rfl
  | valueOrClose =>
    simp only [step] at e ⊢
    split at e
    · next hw => cases e; rw [ite_eq_left hw]; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at e
      · next hb => rw [ite_eq_left hb, stepAfter_lift hs e]
      · next hb => rw [ite_eq_right hb, stepValue_lift hp, e]; rfl
  | nameOrClose =>
    simp only [step] at e ⊢
    split at e
    · next hw => cases e; rw [ite_eq_left hw]; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at e
      · next hb => rw [ite_eq_left hb, stepAfter_lift hs e]
      · next hb =>
        rw [ite_eq_right hb]
        split at e
        · next hq => cases e; rw [ite_eq_left hq]; exact name hp
        · cases e
  | name =>
    simp only [step] at e ⊢
    split at e
    · next hw => cases e; rw [ite_eq_left hw]; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at e
      · next hq => cases e; rw [ite_eq_left hq]; exact name hp
      · cases e
  | colon =>
    simp only [step] at e ⊢
    split at e
    · next hw => cases e; rw [ite_eq_left hw]; rfl
    · next hw =>
      rw [ite_eq_right hw]
      split at e
      · next hq => cases e; rw [ite_eq_left hq]; rfl
      · cases e
  | after => exact stepAfter_lift hs e
  | string nm esc s =>
    simp only [step] at e ⊢
    rw [stepString_lift hp hk, e]; rfl
  | number s =>
    simp only [KindOk] at hk
    simp only [step] at e ⊢
    split at e
    · cases e; rfl
    · split at e
      · next hc =>
        rw [ite_eq_left hc, lift_scalar hp (.inl hk) (Nat.add_comm P i)]
        exact stepAfter_lift hs.push e
      · cases e
  | literal r =>
    simp only [KindOk] at hk
    cases r with
    | nil => cases e
    | cons x r =>
      simp only [step] at e ⊢
      split at e
      · next hx =>
        rw [ite_eq_left hx]
        split at e
        · next hr => cases e; rw [ite_eq_left hr, lift_scalar hp (.inr hk) (x := i + 1) (by omega)]; rfl
        · next hr => cases e; rw [ite_eq_right hr]; rfl
      · cases e

/-- The machine passes over a piece inside a text as it passes over it alone: `runPiece` with `0` bytes before the piece, and
with `P`. -/
theorem runPiece_lift (P : Nat) (T : Array Nat) (S : Stack) {a : ByteArray} {j : Nat} {s s' : State} (hw : Wf s)
    (h : runPiece a 0 j s = .ok s') : Wf s' ∧ runPiece a P j (lift P T S s) = .ok (lift P T S s') := by
  fun_induction runPiece a 0 j s with
  | case1 j s hj s1 hs ih =>
    rw [Nat.zero_add] at hs
    obtain ⟨h1, h2⟩ := ih (step_wf hw hs) h
    refine ⟨h1, ?_⟩
    rw [runPiece, dite_eq_left_of_eq_true (eq_true hj), step_lift P T S hw hs]
    exact h2
  | case2 => cases h
  | case3 j s hj =>
    cases h
    exact ⟨hw, by rw [runPiece, dite_eq_right_of_eq_false (eq_false hj)]⟩

theorem runPiece_wf {a : ByteArray} {n j : Nat} {s s' : State} (hw : Wf s) (h : runPiece a n j s = .ok s') : Wf s' := by
  fun_induction runPiece a n j s with
  | case1 j s hj s1 hs ih => exact ih (step_wf hw hs) h
  | case2 => cases h
  | case3 => cases h; exact hw

/-! ## Entries that stay -/

/-- No array or object of the stack has its second number at the place `j`. -/
@[expose] def Avoids (j : Nat) : Stack → Prop
  | .nil => True
  | .array o st | .object o st => o + 1 ≠ j ∧ Avoids j st

/-- The number `v` stands at the place `j` of the index, where the machine does not change it any more. -/
structure Keeps (j v : Nat) (s : State) : Prop where
  lt : j < s.index.size
  get : s.index[j]? = some v
  avoids : Avoids j s.stack

theorem StackOk.avoids {t : Array Nat} {j : Nat} (hj : t.size ≤ j) : ∀ {st : Stack}, StackOk t st → Avoids j st
  | .nil, _ => trivial
  | .array _ _, ⟨_, h2, _, h4⟩ | .object _ _, ⟨_, h2, _, h4⟩ => ⟨by omega, h4.avoids hj⟩

theorem Keeps.push {j v : Nat} {c : Control} {t : Array Nat} {st : Stack} (h : Keeps j v ⟨c, t, st⟩) (c' : Control) (x : Nat) :
    Keeps j v ⟨c', t.push x, st⟩ :=
  have hj : j < t.size := h.lt
  ⟨by simp only [Array.size_push]; omega, by rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h.get, h.avoids⟩

theorem Keeps.control {j v : Nat} {c : Control} {t : Array Nat} {st : Stack} (h : Keeps j v ⟨c, t, st⟩) (c' : Control) :
    Keeps j v ⟨c', t, st⟩ := ⟨h.lt, h.get, h.avoids⟩

theorem stepAfter_keeps {j v : Nat} {b : UInt8} {c : Control} {t : Array Nat} {st : Stack} {s : State}
    (hk : Keeps j v ⟨c, t, st⟩) (h : stepAfter b t st = .ok s) : Keeps j v s := by
  unfold stepAfter at h
  split at h
  · cases h; exact hk.control _
  · split at h
    · cases h
    all_goals
      split at h
      · cases h; exact hk.control _
      · split at h
        · cases h
          obtain ⟨h1, h2, ⟨h3, h4⟩⟩ := hk
          refine ⟨by simpa only [close, Array.size_setIfInBounds] using h1, ?_, h4⟩
          rw [close, Array.getElem?_setIfInBounds, ite_eq_right h3]; exact h2
        · cases h

theorem stepValue_keeps {j v i : Nat} {b : UInt8} {x : Expected} {c : Control} {t : Array Nat} {st : Stack} {s : State}
    (hk : Keeps j v ⟨c, t, st⟩) (h : stepValue i b x t st = .ok s) : Keeps j v s := by
  have o : Keeps j v ⟨c, t, .array t.size st⟩ ∧ Keeps j v ⟨c, t, .object t.size st⟩ := by
    have : j < t.size := hk.lt
    exact ⟨⟨hk.lt, hk.get, by omega, hk.avoids⟩, ⟨hk.lt, hk.get, by omega, hk.avoids⟩⟩
  unfold stepValue at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (cases h; exact hk.push _ _)
    | (cases h; exact (o.1.push .valueOrClose _).push _ _)
    | (cases h; exact (o.2.push .nameOrClose _).push _ _)

/-- A step does not change an entry that the machine keeps. -/
theorem step_keeps {j v i : Nat} {b : UInt8} {s s' : State} (hk : Keeps j v s) (e : step i b s = .ok s') : Keeps j v s' := by
  obtain ⟨c, t, st⟩ := s
  cases c with
  | value | valueOrClose | nameOrClose | name | colon =>
    simp only [step] at e
    repeat' split at e
    all_goals first
      | cases e; done
      | (cases e; exact hk.control _)
      | (cases e; exact hk.push _ _)
      | exact stepAfter_keeps hk e
      | exact stepValue_keeps hk e
  | after => exact stepAfter_keeps hk e
  | string nm esc s =>
    simp only [step, stepString] at e
    repeat' split at e
    all_goals first
      | cases e; done
      | (cases e; exact hk.control _)
      | (cases e; exact hk.push _ _)
  | number s =>
    simp only [step] at e
    split at e
    · cases e; exact hk.control _
    · split at e
      · exact stepAfter_keeps (hk.push (.number s) i) e
      · cases e
  | literal r =>
    cases r with
    | nil => cases e
    | cons x r =>
      simp only [step] at e
      repeat' split at e
      all_goals first
        | cases e; done
        | (cases e; exact hk.control _)
        | (cases e; exact hk.push _ _)

theorem finish_keeps {j v i : Nat} {s : State} {t : Array Nat} (hk : Keeps j v s) (e : finish i s = .ok t) : t[j]? = some v := by
  obtain ⟨c, t', st⟩ := s
  unfold finish at e
  repeat' split at e
  all_goals first
    | cases e; done
    | (next e' => cases e'; cases e; exact hk.get)
    | (next e' => cases e'; cases e; exact (hk.push (.after) _).get)

/-- **The machine keeps its entries**: an entry that is no second number of an open array or object is in the final index. -/
theorem run_keeps {a : ByteArray} {i j v : Nat} {s : State} {t : Array Nat} (hk : Keeps j v s) (h : run a i s = .ok t) :
    t[j]? = some v := by
  fun_induction run a i s with
  | case1 i s hi s1 hs ih => exact ih (step_keeps hk hs) h
  | case2 => cases h
  | case3 i s hi t' hf => cases h; exact finish_keeps hk hf
  | case4 => cases h

/-! ## A whole value -/

/-- **White space changes nothing** where the machine expects a value, a value or the end of an array, or what follows a value. -/
theorem run_ws {a : ByteArray} {i j : Nat} (hij : i ≤ j) (hw : ∀ k, i ≤ k → k < j → ∃ h : k < a.size, isWs a[k] = true)
    {c : Control} (hc : c = .value ∨ c = .valueOrClose ∨ c = .after) (T : Array Nat) (S : Stack) :
    run a i ⟨c, T, S⟩ = run a j ⟨c, T, S⟩ := by
  induction hn : j - i generalizing i with
  | zero => rw [show i = j by omega]
  | succ n ih =>
    obtain ⟨hk, hb⟩ := hw i (Nat.le_refl _) (by omega)
    have e : step i a[i] ⟨c, T, S⟩ = .ok ⟨c, T, S⟩ := by
      rcases hc with rfl | rfl | rfl <;> simp only [step, stepAfter, hb, ite_true]
    rw [run_lt hk, e]
    exact ih (by omega) (fun k h1 h2 => hw k (by omega) h2) (by omega)

/-- `run` is `runPiece` over the whole text, then `finish`. -/
theorem run_eq_runPiece (a : ByteArray) {j : Nat} (s : State) (hj : j ≤ a.size) :
    run a j s = match runPiece a 0 j s with
      | .ok s' => (match finish a.size s' with | .ok t => .ok t | .error k => .error (a.size, k))
      | .error e => .error e := by
  have e := runPiece_eq .empty a .empty j s hj
  simp only [ByteArray.empty_append, ByteArray.append_empty, ByteArray.size_empty, Nat.zero_add] at e
  rw [e]
  cases runPiece a 0 j s with
  | ok s' => exact run_ge (Nat.le_refl _) s'
  | error => rfl

theorem stepValue_close (i : Nat) (x : Expected) (t : Array Nat) (st : Stack) :
    stepValue i 0x5D x t st = .error (.unexpected x) := rfl

/-- The beginning of a value: inside a text the machine may expect a value or the end of an array there. -/
theorem runPiece_start (P : Nat) (T : Array Nat) (S : Stack) {a : ByteArray} {j : Nat} {s s' : State}
    (h : runPiece a 0 j s = .ok s') (hs : s = .init) (hc : s'.control ≠ .value) {c : Control}
    (hc' : c = .value ∨ c = .valueOrClose) : Wf s' ∧ runPiece a P j ⟨c, T, S⟩ = .ok (lift P T S s') := by
  fun_induction runPiece a 0 j s with
  | case1 j s hj s1 hs1 ih =>
    subst hs
    rw [Nat.zero_add] at hs1
    rw [runPiece, dite_eq_left_of_eq_true (eq_true hj)]
    simp only [State.init, step] at hs1
    split at hs1
    · next hw =>
      cases hs1
      rcases hc' with rfl | rfl <;> simp only [step, ite_eq_left hw] <;> exact ih h rfl
    · next hw =>
      have e := stepValue_lift (P := P) (T := T) (S := S) (t := #[]) (st := .nil) rfl j a[j]
      simp only [shiftIdx_empty, Array.append_empty, liftStack] at e
      have hr := runPiece_lift P T S (stepValue_wf (t := #[]) (st := .nil) rfl trivial hs1) h
      refine ⟨hr.1, ?_⟩
      rcases hc' with rfl | rfl
      · simp only [step, ite_eq_right hw]
        rw [e, hs1]
        exact hr.2
      · have hb : a[j] ≠ 0x5D := fun hb => by rw [hb, stepValue_close] at hs1; cases hs1
        simp only [step, ite_eq_right hw, ite_eq_right hb]
        rw [e, stepValue_expected hs1]
        exact hr.2
  | case2 => cases h
  | case3 j s hj =>
    cases h
    subst hs
    exact absurd rfl hc

/-- **A value read alone, read inside a text**: if the machine accepts the value `v` alone, then inside a text, where `v`
starts at `P`, after the numbers `T` of the index, inside the arrays and objects `S`, and where a value or the end of an array is
expected, it passes over `v` to `lift P T S s`, where `s` is the state alone after `v`, which `finish` turns into the index
of `v`. -/
theorem run_value (P : Nat) (T : Array Nat) (S : Stack) {v : ByteArray} {t : Array Nat} (h : run v 0 .init = .ok t)
    {c : Control} (hc : c = .value ∨ c = .valueOrClose) :
    ∃ s, Wf s ∧ runPiece v P 0 ⟨c, T, S⟩ = .ok (lift P T S s) ∧ finish v.size s = .ok t := by
  rw [run_eq_runPiece v .init (Nat.zero_le _)] at h
  split at h
  · next s hs =>
    split at h
    · next t' hf =>
      cases h
      have hv : s.control ≠ .value := fun e => by
        obtain ⟨c', t'', st⟩ := s
        simp only at e
        subst e
        simp only [finish, reduceCtorEq] at hf
      obtain ⟨h1, h2⟩ := runPiece_start P T S hs rfl hv hc
      exact ⟨s, h1, h2, hf⟩
    · cases h
  · cases h

/-- A byte that may follow a value inside a text: white space, `,`, `]` or `}`. -/
@[expose] def FollowsValue (b : UInt8) : Prop := isWs b = true ∨ b = 0x2C ∨ b = 0x5D ∨ b = 0x7D

theorem step_none_of_followsValue {b : UInt8} (hb : FollowsValue b) (ns : NumberState) : ns.step b = none := by
  have : b = 0x20 ∨ b = 0x0A ∨ b = 0x0D ∨ b = 0x09 ∨ b = 0x2C ∨ b = 0x5D ∨ b = 0x7D := by
    rcases hb with h | h
    · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ((h | h) | h) | h <;> simp only [h, true_or, or_true]
    · exact .inr (.inr (.inr (.inr h)))
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases ns <;> rfl

/-- **The end of a value**: after the value, the machine inside the text goes on with the byte `b` that follows it as from the
state after a complete value, with the index of the value, shifted, behind `T`. A number ends alone at the end of the text
(`finish`), but inside the text only at the byte after it. -/
theorem step_end (P : Nat) (T : Array Nat) (S : Stack) {n : Nat} {s : State} {t : Array Nat} (hw : Wf s)
    (hf : finish n s = .ok t) {b : UInt8} (hb : FollowsValue b) :
    step (P + n) b (lift P T S s) = stepAfter b (T ++ shiftIdx P T.size t) S := by
  obtain ⟨c, t', st⟩ := s
  obtain ⟨hp, hk, _⟩ := hw
  cases c with
  | after =>
    cases st with
    | nil => cases hf; rfl
    | array => cases hf
    | object => cases hf
  | number ns =>
    simp only [finish] at hf
    split at hf
    · next hc =>
      cases st with
      | nil =>
        cases hf
        simp only [lift, liftStack, step, step_none_of_followsValue hb, ite_eq_left hc]
        rw [lift_scalar hp (.inl hk) (Nat.add_comm P n)]
      | array => cases hf
      | object => cases hf
    · cases hf
  | literal r => cases hf
  | string => cases hf
  | value | valueOrClose | nameOrClose | name | colon => cases hf

/-- **A value inside a text**: the text is `A ++ v ++ R`, the machine expects a value or the end of an array at `A.size`, with
the index `T` and the stack `S`, and `R` begins with a byte `b` that may follow a value. If the machine accepts `v` alone with the
index `t`, it reads the text from `A.size` as it reads, after `v`, the byte `b` after a complete value, with the index
`T ++ shiftIdx A.size T.size t`. -/
theorem run_append (T : Array Nat) (S : Stack) {A v R : ByteArray} {t : Array Nat} (h : run v 0 .init = .ok t)
    {c : Control} (hc : c = .value ∨ c = .valueOrClose) {b : UInt8} (hb : FollowsValue b) (hR : R[0]? = some b) :
    run (A ++ v ++ R) A.size ⟨c, T, S⟩ = match stepAfter b (T ++ shiftIdx A.size T.size t) S with
      | .ok s' => run (A ++ v ++ R) (A.size + v.size + 1) s'
      | .error k => .error (A.size + v.size, k) := by
  obtain ⟨s, hw, hr, hf⟩ := run_value A.size T S h hc
  have h0 : 0 < R.size := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [getElem?_neg R 0 (by omega)] at hR
    cases hR
  have hb' : R[0] = b := by rw [getElem?_pos R 0 h0] at hR; exact Option.some.inj hR
  have e := runPiece_eq A v R 0 ⟨c, T, S⟩ (Nat.zero_le _)
  rw [hr, Nat.add_zero] at e
  rw [e]
  have hs : (A ++ v).size = A.size + v.size := ByteArray.size_append
  have hlt : (A ++ v).size < (A ++ v ++ R).size := by simp only [ByteArray.size_append]; omega
  have byte : (A ++ v ++ R)[(A ++ v).size] = b := by
    rw [ByteArray.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, hb']
  dsimp only
  rw [run_lt hlt, byte, hs, step_end A.size T S hw hf hb]
  rfl

/-- **The index of a value inside a text**: in the situation of `run_append`, where the open arrays and objects of the text have
their entries in `T`, the index that the machine gives for the whole text has, from the place `T.size` on, the index of `v` alone,
shifted. -/
theorem run_append_index (T : Array Nat) (S : Stack) {A v R : ByteArray} {t : Array Nat} (h : run v 0 .init = .ok t)
    {c : Control} (hc : c = .value ∨ c = .valueOrClose) {b : UInt8} (hb : FollowsValue b) (hR : R[0]? = some b) (hS : StackOk T S)
    {u : Array Nat} (hu : run (A ++ v ++ R) A.size ⟨c, T, S⟩ = .ok u) {j : Nat} (hj : j < t.size) :
    u[T.size + j]? = some (shiftAt A.size T.size t j) := by
  rw [run_append T S h hc hb hR] at hu
  split at hu
  · next s' hs =>
    have hk : Keeps (T.size + j) (shiftAt A.size T.size t j) ⟨.after, T ++ shiftIdx A.size T.size t, S⟩ := by
      refine ⟨by simp only [Array.size_append, size_shiftIdx]; omega, ?_, hS.avoids (Nat.le_add_right _ _)⟩
      rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        getElem?_pos _ j (by rwa [size_shiftIdx]), getElem_shiftIdx]
    exact run_keeps (stepAfter_keeps hk hs) hu
  · cases hu

/-! ## From the library to the machine -/

/-- The index of a document is what the machine computes from its text. -/
theorem run_doc (d : Doc) : run d.bytes 0 .init = .ok (unpack d.packed) := by
  have e := index_eq d.small
  rw [d.valid] at e
  revert e
  cases run d.bytes 0 .init with
  | ok t => intro e; cases e; rfl
  | error => intro e; cases e

/-- Where `Doc.parseBytes` accepts a text without a byte order mark to skip, the machine accepts it. -/
theorem run_of_parseBytes {v : ByteArray} {o : ReadOptions} {d : Doc} (hb : o.skipBom = false) (h : Doc.parseBytes v o = .ok d) :
    d.bytes = v ∧ run v 0 .init = .ok (unpack d.packed) := by
  have e : Doc.parseBytes v o = Doc.parseFrom v o 0 := by
    simp only [Doc.parseBytes, hb, Bool.false_and, Bool.false_eq_true, ite_false]
  have c := Doc.parseFrom_cases v o 0
  rw [← e, h] at c
  cases c with
  | ok _ _ hb' => exact ⟨hb', hb' ▸ run_doc d⟩

/-- Where `fromBytes?` reads a datum from a text without a byte order mark to skip, the machine accepts the text. -/
theorem run_of_fromBytes {α : Type} [FromJson α] {v : ByteArray} {o : ReadOptions} {x : α} (hb : o.skipBom = false)
    (h : fromBytes? α v o = .ok x) : ∃ d, Doc.parseBytes v o = .ok d ∧ d.bytes = v ∧ run v 0 .init = .ok (unpack d.packed) := by
  unfold fromBytes? at h
  split at h
  · cases h
  · next d hd => exact ⟨d, hd, run_of_parseBytes hb hd⟩

end JsonLib.Internal.Machine
