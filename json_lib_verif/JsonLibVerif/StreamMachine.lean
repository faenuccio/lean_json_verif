/-
# One array, element by element: the machine without its index

Whether the machine (`JsonLib.Internal.run`) refuses a text depends only on its control and on the kinds of the open arrays and
objects, not on the index it writes nor on the positions. `astep`, `afinish` and `arun` are the machine with the index dropped:
its state is the control and the stack as a list, `true` for an object, the innermost first (`Stack.shape`). `run_ok_iff` says
that `run` accepts exactly when `arun` does.

The machine on a value inside arrays and objects does what it does on the value alone, with the stack around it (`lift`,
`astep_lift`), as long as the value goes on. The scan of the reader (`scanStep`) agrees with the machine on a value alone while
the scan goes on (`Corr`, `corr_go`, `corr_fold`): the depth is the length of the stack, the kinds of the open arrays and
objects are the bits of `kinds` (`KindsOk`), and a number or literal and a string are the same on both sides. Where the scan
stops, the machine on the value alone refuses it, or ends it (`corr_stop`). From these: if the machine refuses a value alone,
up to where the scan closed it, it refuses it in its place (`value_close`, and `name_close` for a name in the object at the
root, through `nameMap`), and a text that ends inside a value or a name is refused (`value_finish`, `name_finish`). A value
alone that ends in a number begins as one (`num_start`).
-/
module

public import JsonLibVerif.StreamTrace

public section

namespace JsonLib.StreamMachine

open Internal Internal.Stream

/-- The kinds of the open arrays and objects, the innermost first: `true` for an object. -/
@[expose] def _root_.JsonLib.Internal.Stack.shape : Stack → List Bool
  | .nil => []
  | .array _ r => false :: r.shape
  | .object _ r => true :: r.shape

/-- A state of the machine without its index. -/
abbrev Q := Control × List Bool

/-- `stepAfter` without the index. -/
@[expose] def aAfter (b : UInt8) (st : List Bool) : Option Q :=
  if isWs b then some (.after, st) else
  match st with
  | [] => none
  | false :: r => if b = 0x2C then some (.value, false :: r) else if b = 0x5D then some (.after, r) else none
  | true :: r => if b = 0x2C then some (.name, true :: r) else if b = 0x7D then some (.after, r) else none

/-- `stepValue` without the index. -/
@[expose] def aValue (b : UInt8) (st : List Bool) : Option Q :=
  if b = 0x22 then some (.string false false .plain, st)
  else if b = 0x5B then some (.valueOrClose, false :: st)
  else if b = 0x7B then some (.nameOrClose, true :: st)
  else if b = 0x2D then some (.number .minus, st)
  else if b = 0x30 then some (.number .zero, st)
  else if isDigit b then some (.number .int, st)
  else if b = 0x6E then some (.literal [0x75, 0x6C, 0x6C], st)
  else if b = 0x74 then some (.literal [0x72, 0x75, 0x65], st)
  else if b = 0x66 then some (.literal [0x61, 0x6C, 0x73, 0x65], st)
  else none

/-- `stepString` without the index. -/
@[expose] def aString (b : UInt8) (nm esc : Bool) (s : StringState) (st : List Bool) : Option Q :=
  match s with
  | .plain =>
    if b = 0x22 then some (if nm then .colon else .after, st)
    else if b = 0x5C then some (.string nm true .escape, st)
    else if isPlain b then some (.string nm esc .plain, st)
    else if b < 0x20 then none
    else match utf8Lead b with
      | some s' => some (.string nm esc s', st)
      | none => none
  | .escape =>
    if isSimpleEscape b then some (.string nm esc .plain, st)
    else if b = 0x75 then some (.string nm esc (.hex 3), st)
    else none
  | .hex n =>
    if isHex b then some (.string nm esc (match n with | 0 => .plain | n + 1 => .hex n), st) else none
  | .utf8 n lo hi =>
    if lo ≤ b ∧ b ≤ hi then some (.string nm esc (match n with | 0 => .plain | n + 1 => .utf8 n 0x80 0xBF), st)
    else none

/-- `step` without the index. -/
@[expose] def astep : Q → UInt8 → Option Q
  | (.value, st), b => if isWs b then some (.value, st) else aValue b st
  | (.valueOrClose, st), b =>
    if isWs b then some (.valueOrClose, st) else if b = 0x5D then aAfter b st else aValue b st
  | (.nameOrClose, st), b =>
    if isWs b then some (.nameOrClose, st) else if b = 0x7D then aAfter b st
    else if b = 0x22 then some (.string true false .plain, st) else none
  | (.name, st), b =>
    if isWs b then some (.name, st) else if b = 0x22 then some (.string true false .plain, st) else none
  | (.colon, st), b => if isWs b then some (.colon, st) else if b = 0x3A then some (.value, st) else none
  | (.after, st), b => aAfter b st
  | (.string nm esc s, st), b => aString b nm esc s st
  | (.number s, st), b =>
    match s.step b with
    | some s' => some (.number s', st)
    | none => if s.complete then aAfter b st else none
  | (.literal [], _), _ => none
  | (.literal (x :: r), st), b =>
    if b = x then (if r = [] then some (.after, st) else some (.literal r, st)) else none

/-- `finish` without the index. -/
@[expose] def afinish : Q → Bool
  | (.after, []) => true
  | (.number s, []) => s.complete
  | _ => false

/-- The bytes `l` from the state `q`: the state after them, or `none` if one of them is refused. -/
@[expose] def afold : List UInt8 → Q → Option Q
  | [], q => some q
  | b :: l, q => match astep q b with
    | some q' => afold l q'
    | none => none

/-- `run` without the index: whether the bytes `l` are accepted from `q`. -/
@[expose] def arun (l : List UInt8) (q : Q) : Bool :=
  match afold l q with
  | some q' => afinish q'
  | none => false

/-- The state without its index. -/
@[expose] def proj (s : State) : Q := (s.control, s.stack.shape)

/-! ## The machine and its projection -/

set_option linter.unusedSimpArgs false in
theorem aAfter_proj (b : UInt8) (t : Array Nat) (st : Stack) :
    (stepAfter b t st).toOption.map proj = aAfter b st.shape := by
  unfold stepAfter aAfter
  by_cases hw : isWs b = true
  · simp [hw, proj, Except.toOption]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases st with
    | nil => rfl
    | array o r =>
      simp only [Stack.shape]
      by_cases h1 : b = 0x2C
      · simp [h1, proj, Except.toOption, Stack.shape]
      · by_cases h2 : b = 0x5D
        · simp [h2, proj, Except.toOption, close]
        · simp [h1, h2, Except.toOption]
    | object o r =>
      simp only [Stack.shape]
      by_cases h1 : b = 0x2C
      · simp [h1, proj, Except.toOption, Stack.shape]
      · by_cases h2 : b = 0x7D
        · simp [h2, proj, Except.toOption, close]
        · simp [h1, h2, Except.toOption]

set_option linter.unusedSimpArgs false in
theorem aValue_proj (i : Nat) (b : UInt8) (x : Expected) (t : Array Nat) (st : Stack) :
    (stepValue i b x t st).toOption.map proj = aValue b st.shape := by
  unfold stepValue aValue
  by_cases h1 : b = 0x22
  · simp [h1, proj, Except.toOption]
  by_cases h2 : b = 0x5B
  · simp [h1, h2, proj, Except.toOption, Stack.shape]
  by_cases h3 : b = 0x7B
  · simp [h1, h2, h3, proj, Except.toOption, Stack.shape]
  by_cases h4 : b = 0x2D
  · simp [h1, h2, h3, h4, proj, Except.toOption]
  by_cases h5 : b = 0x30
  · simp [h1, h2, h3, h4, h5, proj, Except.toOption]
  by_cases h6 : isDigit b = true
  · simp [h1, h2, h3, h4, h5, h6, proj, Except.toOption]
  by_cases h7 : b = 0x6E
  · simp [h1, h2, h3, h4, h5, h6, h7, proj, Except.toOption, isDigit]
  by_cases h8 : b = 0x74
  · simp [h1, h2, h3, h4, h5, h6, h7, h8, proj, Except.toOption, isDigit]
  by_cases h9 : b = 0x66
  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, proj, Except.toOption, isDigit]
  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, Except.toOption]

set_option linter.unusedSimpArgs false in
theorem aString_proj (i : Nat) (b : UInt8) (nm esc : Bool) (s : StringState) (t : Array Nat) (st : Stack) :
    (stepString i b nm esc s t st).toOption.map proj = aString b nm esc s st.shape := by
  unfold stepString aString
  cases s with
  | plain =>
    simp only
    by_cases h1 : b = 0x22
    · simp [h1, proj, Except.toOption]
    by_cases h2 : b = 0x5C
    · simp [h1, h2, proj, Except.toOption]
    by_cases h3 : isPlain b = true
    · simp [h1, h2, h3, proj, Except.toOption]
    by_cases h4 : b < 0x20
    · simp [h1, h2, h3, h4, Except.toOption]
    · simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]
      cases utf8Lead b <;> simp [proj, Except.toOption]
  | escape =>
    simp only
    by_cases h1 : isSimpleEscape b = true
    · simp [h1, proj, Except.toOption]
    by_cases h2 : b = 0x75
    · subst h2; simp [proj, Except.toOption, isSimpleEscape]
    · simp [h1, h2, Except.toOption]
  | hex n =>
    simp only
    by_cases h1 : isHex b = true
    · simp only [Except.toOption, h1, ↓reduceIte, Option.map_some, proj, Option.some.injEq, Prod.mk.injEq, Control.string.injEq,
        true_and, and_true]; cases n <;> rfl
    · simp [h1, Except.toOption]
  | utf8 n lo hi =>
    simp only
    by_cases h1 : lo ≤ b ∧ b ≤ hi
    · simp only [h1, and_self, ↓reduceIte]; simp only [Except.toOption, Option.map_some, proj, Option.some.injEq, Prod.mk.injEq,
        Control.string.injEq, true_and, and_true]; cases n <;> rfl
    · simp only [h1, ↓reduceIte]; simp [Except.toOption]

theorem astep_proj (i : Nat) (b : UInt8) (s : State) : (step i b s).toOption.map proj = astep (proj s) b := by
  obtain ⟨c, t, st⟩ := s
  cases c with
  | value =>
    simp only [step, proj, astep]
    split
    · simp [Except.toOption, proj]
    · exact aValue_proj ..
  | valueOrClose =>
    simp only [step, proj, astep]
    split
    · simp [Except.toOption, proj]
    · split
      · exact aAfter_proj ..
      · exact aValue_proj ..
  | nameOrClose =>
    simp only [step, proj, astep]
    split
    · simp [Except.toOption, proj]
    · split
      · exact aAfter_proj ..
      · split <;> simp [Except.toOption, proj]
  | name =>
    simp only [step, proj, astep]
    split
    · simp [Except.toOption, proj]
    · split <;> simp [Except.toOption, proj]
  | colon =>
    simp only [step, proj, astep]
    split
    · simp [Except.toOption, proj]
    · split <;> simp [Except.toOption, proj]
  | after => exact aAfter_proj ..
  | string nm esc s => exact aString_proj ..
  | number s =>
    simp only [step, proj, astep]
    cases h : s.step b with
    | some s' => simp only [Except.toOption, Option.map_some, proj]
    | none =>
      simp only
      split
      · exact aAfter_proj ..
      · simp [Except.toOption]
  | literal rest =>
    cases rest with
    | nil => simp only [Except.toOption, step, Option.map_none, astep, proj]
    | cons x r =>
      simp only [step, proj, astep]
      split
      · split <;> simp [Except.toOption, proj]
      · simp [Except.toOption]

theorem afinish_proj (i : Nat) (s : State) : (finish i s).isOk = afinish (proj s) := by
  obtain ⟨c, t, st⟩ := s
  cases c with
  | number ns => cases ns <;> cases st <;> rfl
  | _ => cases st <;> rfl

theorem step_ok {i : Nat} {b : UInt8} {s s' : State} (h : step i b s = .ok s') : astep (proj s) b = some (proj s') := by
  rw [← astep_proj i, h]; rfl

theorem step_error {i : Nat} {b : UInt8} {s : State} {k : Kind} (h : step i b s = .error k) : astep (proj s) b = none := by
  rw [← astep_proj i, h]; rfl

/-- `run` accepts exactly when `arun` does. -/
theorem run_ok_iff (a : ByteArray) : ∀ (i : Nat) (s : State), (run a i s).isOk = arun (a.data.toList.drop i) (proj s) := by
  intro i
  induction h : a.size - i generalizing i with
  | zero =>
    intro s
    have hi : ¬ i < a.size := by omega
    have hd : a.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simp only [Array.length_toList, ByteArray.size_data]; omega)
    rw [run, dite_eq_right_iff.2 (fun h => absurd h hi), hd, arun, afold]
    have := afinish_proj i s
    revert this
    cases finish i s <;> simp [Except.isOk, Except.toBool]
  | succ n ih =>
    intro s
    have hi : i < a.size := by omega
    have hd : a.data.toList.drop i = a[i] :: a.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
    rw [run, dite_eq_left_of_eq_true (eq_true hi), hd, arun, afold]
    cases hs : step i a[i] s with
    | ok s' =>
      rw [step_ok hs]
      simp only
      rw [ih (i + 1) (by omega) s']
      rfl
    | error k =>
      rw [step_error hs]
      rfl

theorem init_proj : proj .init = (.value, []) := rfl


/-! ## Lifting: a value read alone, and inside arrays and objects -/

/-- The state `q` inside the arrays and objects `S`. -/
@[expose] def lift (q : Q) (S : List Bool) : Q := (q.1, q.2 ++ S)

theorem aAfter_cons_lift (b : UInt8) (x : Bool) (r S : List Bool) :
    aAfter b (x :: r ++ S) = (aAfter b (x :: r)).map (lift · S) := by
  unfold aAfter
  cases x <;> simp only [List.cons_append] <;> (repeat' (split <;> try simp_all [lift]))

theorem aAfter_lift {b : UInt8} {st st' : List Bool} {c : Control} (S : List Bool) (h : aAfter b st = some (c, st')) :
    aAfter b (st ++ S) = some (c, st' ++ S) := by
  rcases st with _ | ⟨x, r⟩
  · unfold aAfter at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · rw [aAfter_cons_lift, h]; rfl

theorem aAfter_lift_none {b : UInt8} {st : List Bool} (S : List Bool) (h : aAfter b st = none)
    (hc : st ≠ [] ∨ (b ≠ 0x2C ∧ b ≠ 0x5D ∧ b ≠ 0x7D)) : aAfter b (st ++ S) = none := by
  rcases st with _ | ⟨x, r⟩
  · rcases hc with hc | ⟨h1, h2, h3⟩
    · exact absurd rfl hc
    · unfold aAfter at h ⊢
      by_cases hw : isWs b = true
      · simp [hw] at h
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rcases S with _ | ⟨y, S⟩
        · rfl
        · cases y <;> simp [h1, h2, h3]
  · rw [aAfter_cons_lift, h]; rfl

theorem aValue_lift (b : UInt8) (st S : List Bool) : aValue b (st ++ S) = (aValue b st).map (lift · S) := by
  unfold aValue
  repeat' (split <;> try simp_all [lift])

theorem aString_lift (b : UInt8) (nm esc : Bool) (s : StringState) (st S : List Bool) :
    aString b nm esc s (st ++ S) = (aString b nm esc s st).map (lift · S) := by
  unfold aString
  cases s with
  | plain =>
    simp only
    repeat' (split <;> try simp_all [lift])
  | escape => simp only; repeat' (split <;> try simp_all [lift])
  | hex n => simp only; split <;> simp only [lift, Option.map_some, Option.map_none]
  | utf8 n lo hi => simp only; split <;> simp [lift]

/-- A step of the machine does not look at the stack below what it reads: it is the same on a longer stack. -/
theorem astep_lift {c c' : Control} {st st' : List Bool} {b : UInt8} (S : List Bool) (h : astep (c, st) b = some (c', st')) :
    astep (c, st ++ S) b = some (c', st' ++ S) := by
  have hv : ∀ {st0}, aValue b st0 = some (c', st') → aValue b (st0 ++ S) = some (c', st' ++ S) := fun h => by
    rw [aValue_lift, h]; rfl
  have hs : ∀ {c0 : Control} {st0 : List Bool}, some (c0, st0) = some (c', st') → some (c0, st0 ++ S) = some (c', st' ++ S) :=
    fun h => by cases h; rfl
  cases c with
  | value =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte] at h ⊢; exact hs h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hv h
  | valueOrClose =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte] at h ⊢; exact hs h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h1 : b = 0x5D
      · simp only [h1, ↓reduceIte] at h ⊢; exact aAfter_lift S h
      · simp only [h1, ↓reduceIte] at h ⊢; exact hv h
  | nameOrClose =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte] at h ⊢; exact hs h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h1 : b = 0x7D
      · simp only [h1, ↓reduceIte] at h ⊢; exact aAfter_lift S h
      · by_cases h2 : b = 0x22
        · simp only [h2, ↓reduceIte] at h ⊢; exact hs h
        · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at h
  | name =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte] at h ⊢; exact hs h
    · by_cases h2 : b = 0x22
      · simp only [h2, ↓reduceIte] at h ⊢; exact hs h
      · simp only [hw, h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | colon =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte] at h ⊢; exact hs h
    · by_cases h2 : b = 0x3A
      · simp only [h2, ↓reduceIte] at h ⊢; exact hs h
      · simp only [hw, h2, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | after => exact aAfter_lift S h
  | string nm esc s =>
    simp only [astep] at h ⊢
    rw [aString_lift, h]; rfl
  | number ns =>
    simp only [astep] at h ⊢
    cases hn : ns.step b with
    | some s' => simp only [hn] at h ⊢; exact hs h
    | none =>
      rw [hn] at h
      simp only at h ⊢
      by_cases hc : ns.complete = true
      · simp only [hc, ↓reduceIte] at h ⊢; exact aAfter_lift S h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  | literal rest =>
    cases rest with
    | nil => simp only [astep, reduceCtorEq] at h
    | cons x r =>
      simp only [astep] at h ⊢
      by_cases hx : b = x
      · by_cases hr : r = []
        · simp only [hx, hr, ↓reduceIte] at h ⊢; exact hs h
        · simp only [hx, hr, ↓reduceIte] at h ⊢; exact hs h
      · simp only [hx, ↓reduceIte, reduceCtorEq] at h

theorem astep_lift_none {c : Control} {st : List Bool} {b : UInt8} (S : List Bool) (h : astep (c, st) b = none)
    (hc : st ≠ [] ∨ (b ≠ 0x2C ∧ b ≠ 0x5D ∧ b ≠ 0x7D) ∨ ∃ nm esc s, c = .string nm esc s) :
    astep (c, st ++ S) b = none := by
  have hv : ∀ {st0}, aValue b st0 = none → aValue b (st0 ++ S) = none := fun h => by rw [aValue_lift, h]; rfl
  have ha : (∀ nm esc s, c ≠ .string nm esc s) → aAfter b st = none → aAfter b (st ++ S) = none := fun hn h => by
    rcases hc with hc | hc | ⟨nm, esc, s, hc⟩
    · exact aAfter_lift_none S h (.inl hc)
    · exact aAfter_lift_none S h (.inr hc)
    · exact absurd hc (hn nm esc s)
  cases c with
  | value =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, reduceCtorEq] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hv h
  | valueOrClose =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, reduceCtorEq] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h1 : b = 0x5D
      · subst h1; simp only [↓reduceIte] at h ⊢; exact ha (by simp) h
      · simp only [h1, ↓reduceIte] at h ⊢; exact hv h
  | nameOrClose =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, reduceCtorEq] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h1 : b = 0x7D
      · subst h1; simp only [↓reduceIte] at h ⊢; exact ha (by simp) h
      · by_cases h2 : b = 0x22
        · subst h2; simp at h
        · simp only [h1, h2, ↓reduceIte]
  | name =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, reduceCtorEq] at h
    · by_cases h2 : b = 0x22
      · subst h2; simp [isWs] at h
      · simp only [hw, h2, Bool.false_eq_true, ↓reduceIte]
  | colon =>
    simp only [astep] at h ⊢
    by_cases hw : isWs b = true
    · simp only [hw, ↓reduceIte, reduceCtorEq] at h
    · by_cases h2 : b = 0x3A
      · subst h2; simp [isWs] at h
      · simp only [hw, h2, Bool.false_eq_true, ↓reduceIte]
  | after => exact ha (by simp) h
  | string nm esc s =>
    simp only [astep] at h ⊢
    rw [aString_lift, h]; rfl
  | number ns =>
    simp only [astep] at h ⊢
    cases hn : ns.step b with
    | some s' => rw [hn] at h; cases h
    | none =>
      rw [hn] at h
      simp only at h ⊢
      by_cases hc : ns.complete = true
      · simp only [hc, ↓reduceIte] at h ⊢; exact ha (by simp) h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
  | literal rest =>
    cases rest with
    | nil => simp only [astep]
    | cons x r =>
      simp only [astep] at h ⊢
      by_cases hx : b = x
      · by_cases hr : r = [] <;> simp only [hx, hr, ↓reduceIte, reduceCtorEq] at h
      · simp only [hx, ↓reduceIte]


/-! ## The scan and the machine -/

theorem bit_iff (k : UInt64) (i : Nat) (hi : i < 64) :
    ((k >>> i.toUInt64) &&& 1 = 1) ↔ k.toNat.testBit i = true := by
  have hi' : (i.toUInt64).toNat % 64 = i := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceDvd,
    Nat.mod_mod_of_dvd, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]; omega
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, hi', Nat.testBit]
  simp [Nat.shiftRight_eq_div_pow]

theorem one_shl (j : Nat) (hj : j < 64) : ((1 : UInt64) <<< j.toUInt64).toNat = 2 ^ j := by
  have hj' : (j.toUInt64).toNat % 64 = j := by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.reducePow, Nat.reduceDvd,
    Nat.mod_mod_of_dvd, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]; omega
  rw [UInt64.toNat_shiftLeft, hj']
  simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.reducePow, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one,
    Nat.reduceAdd, gt_iff_lt]
  exact Nat.pow_lt_pow_right (by omega) hj

theorem bit_or (k : UInt64) (i j : Nat) (hj : j < 64) :
    (k ||| ((1 : UInt64) <<< j.toUInt64)).toNat.testBit i = (k.toNat.testBit i || decide (i = j)) := by
  rw [UInt64.toNat_or, one_shl j hj, Nat.testBit_or, Nat.testBit_two_pow]
  simp [eq_comm]

theorem bit_xor (k : UInt64) (i j : Nat) (hj : j < 64) :
    (k ^^^ ((1 : UInt64) <<< j.toUInt64)).toNat.testBit i = (k.toNat.testBit i ^^ decide (i = j)) := by
  rw [UInt64.toNat_xor, one_shl j hj, Nat.testBit_xor, Nat.testBit_two_pow]
  simp [eq_comm]

/-- The bits of `k` say which of the open arrays and objects `st` are objects, the outermost at bit 0, up to 64 of them, as
the scan keeps them. -/
@[expose] def KindsOk (k : UInt64) (st : List Bool) : Prop := ∀ i < 64, k.toNat.testBit i = (st.reverse[i]?.getD false)

theorem scalar_ne {b : UInt8} (h : isScalarByte b = true) :
    isWs b = false ∧ b ≠ 0x2C ∧ b ≠ 0x5D ∧ b ≠ 0x7D ∧ b ≠ 0x22 ∧ b ≠ 0x5B ∧ b ≠ 0x7B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · revert h; unfold isScalarByte isWs isDigit; generalize b = c; revert c; decide
  all_goals (rintro rfl; revert h; decide)

theorem numStep_scalar {ns ns' : NumberState} {b : UInt8} (h : ns.step b = some ns') : isScalarByte b = true := by
  cases ns <;> simp only [NumberState.step] at h <;> (repeat' split at h) <;>
    simp_all +decide only [Option.some.injEq, isScalarByte, isDigit, Std.le_refl, decide_true, UInt8.reduceLE, Bool.and_self,
      decide_false, Bool.and_true, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, Bool.true_or, not_and, UInt8.not_le,
      reduceCtorEq, Bool.or_self, Bool.or_true, Bool.or_eq_true, not_or, Bool.false_eq_true, not_false_eq_true] <;>
    (rename_i hb; rcases hb with rfl | rfl <;> decide)


theorem aAfter_none {b : UInt8} (st : List Bool) (h1 : isWs b = false) (h2 : b ≠ 0x2C) (h3 : b ≠ 0x5D) (h4 : b ≠ 0x7D) :
    aAfter b st = none := by
  unfold aAfter
  rcases st with _ | ⟨x, r⟩
  · simp [h1]
  · cases x <;> simp [h1, h2, h3, h4]

theorem aAfter_some {b : UInt8} {st : List Bool} {q' : Q} (h : aAfter b st = some q') :
    (isWs b = true ∧ q' = (.after, st)) ∨
      ∃ x r, st = x :: r ∧ isWs b = false ∧ ((b = 0x2C ∧ q' = (if x then .name else .value, st)) ∨
        (b = (if x then 0x7D else 0x5D) ∧ q' = (.after, r))) := by
  unfold aAfter at h
  by_cases hw : isWs b = true
  · simp only [hw, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨hw, h.symm⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    right
    rcases st with _ | ⟨x, r⟩
    · cases h
    · refine ⟨x, r, rfl, by simpa using hw, ?_⟩
      cases x
      · by_cases h1 : b = 0x2C
        · simp only [h1, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨h1, by rw [← h]; rfl⟩
        · by_cases h2 : b = 0x5D
          · subst h2; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact .inr ⟨rfl, h.symm⟩
          · simp [h1, h2] at h
      · by_cases h1 : b = 0x2C
        · simp only [h1, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨h1, by rw [← h]; rfl⟩
        · by_cases h2 : b = 0x7D
          · subst h2; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact .inr ⟨rfl, h.symm⟩
          · simp [h1, h2] at h

theorem aValue_some {b : UInt8} {st : List Bool} {q' : Q} (h : aValue b st = some q') :
    (b = 0x22 ∧ q' = (.string false false .plain, st)) ∨ (b = 0x5B ∧ q' = (.valueOrClose, false :: st)) ∨
      (b = 0x7B ∧ q' = (.nameOrClose, true :: st)) ∨
      (isScalarByte b = true ∧ ((∃ ns, q' = (.number ns, st)) ∨
        (b = 0x6E ∧ q' = (.literal [0x75, 0x6C, 0x6C], st)) ∨ (b = 0x74 ∧ q' = (.literal [0x72, 0x75, 0x65], st)) ∨
        (b = 0x66 ∧ q' = (.literal [0x61, 0x6C, 0x73, 0x65], st)))) := by
  unfold aValue at h
  by_cases h1 : b = 0x22
  · subst h1; simp only [↓reduceIte, Option.some.injEq] at h; exact .inl ⟨rfl, h.symm⟩
  by_cases h2 : b = 0x5B
  · subst h2; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact .inr (.inl ⟨rfl, h.symm⟩)
  by_cases h3 : b = 0x7B
  · subst h3; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact .inr (.inr (.inl ⟨rfl, h.symm⟩))
  simp only [h1, h2, h3, ↓reduceIte] at h
  refine .inr (.inr (.inr ?_))
  by_cases h4 : b = 0x2D
  · subst h4; simp only [↓reduceIte, Option.some.injEq] at h; exact ⟨by decide, .inl ⟨_, h.symm⟩⟩
  by_cases h5 : b = 0x30
  · subst h5; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact ⟨by decide, .inl ⟨_, h.symm⟩⟩
  by_cases h6 : isDigit b = true
  · simp only [h4, h5, h6, ↓reduceIte, Option.some.injEq] at h
    exact ⟨by simp [isScalarByte, h6], .inl ⟨_, h.symm⟩⟩
  by_cases h7 : b = 0x6E
  · subst h7; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact ⟨by decide, .inr (.inl ⟨rfl, h.symm⟩)⟩
  by_cases h8 : b = 0x74
  · subst h8; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact ⟨by decide, .inr (.inr (.inl ⟨rfl, h.symm⟩))⟩
  by_cases h9 : b = 0x66
  · subst h9; simp +decide only [↓reduceIte, Option.some.injEq] at h; exact ⟨by decide, .inr (.inr (.inr ⟨rfl, h.symm⟩))⟩
  simp [h4, h5, h6, h7, h8, h9] at h

/-- Not a string. -/
@[expose] def NotStr (c : Control) : Prop := ∀ nm e ss, c ≠ .string nm e ss

/-- The bytes of a literal still to come may stand in a number or a literal. -/
@[expose] def LitOk (c : Control) : Prop := ∀ l, c = .literal l → ∀ y ∈ l, isScalarByte y = true

/-- Inside a UTF-8 sequence, the next byte is at least `0x80`. -/
@[expose] def SsOk (ss : StringState) : Prop := ∀ n lo hi, ss = .utf8 n lo hi → 0x80 ≤ lo

/-- What one byte does outside a string: it opens a string, an array or an object, closes the innermost array or object, or
leaves the stack as it is, outside a string. -/
@[expose] def Cls (b : UInt8) (st : List Bool) (q' : Q) : Prop :=
  (b = 0x22 ∧ q'.2 = st ∧ ∃ nm, q'.1 = .string nm false .plain) ∨ (b = 0x5B ∧ q'.2 = false :: st ∧ q'.1 = .valueOrClose) ∨
    (b = 0x7B ∧ q'.2 = true :: st ∧ q'.1 = .nameOrClose) ∨
    (∃ x, st = x :: q'.2 ∧ b = (if x then 0x7D else 0x5D) ∧ q'.1 = .after) ∨
    (b ≠ 0x22 ∧ b ≠ 0x5B ∧ b ≠ 0x7B ∧ b ≠ 0x5D ∧ b ≠ 0x7D ∧ q'.2 = st ∧ NotStr q'.1 ∧ LitOk q'.1)

theorem cls_after {b : UInt8} {st : List Bool} {q' : Q} (ha : aAfter b st = some q') : Cls b st q' := by
  rcases aAfter_some ha with ⟨hw, rfl⟩ | ⟨x, r, rfl, hw, ⟨rfl, rfl⟩ | ⟨hb, rfl⟩⟩
  · right; right; right; right
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩ <;>
      (rintro rfl; revert hw; decide)
  · right; right; right; right
    refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, (fun _ _ _ h => by cases x <;> cases h),
      (fun _ h => by cases x <;> cases h)⟩
  · exact .inr (.inr (.inr (.inl ⟨x, rfl, hb, rfl⟩)))

theorem cls_value {b : UInt8} {st : List Bool} {q' : Q} (ha : aValue b st = some q') : Cls b st q' := by
  rcases aValue_some ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, he⟩
  · exact .inl ⟨rfl, rfl, _, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := scalar_ne hs
    right; right; right; right
    refine ⟨h4, h5, h6, h2, h3, ?_, ?_, ?_⟩ <;>
      rcases he with ⟨ns, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | rfl | (intro _ _ _ h; simp only at h; cases h) |
        (intro l hl; simp only at hl; cases hl <;> decide)

theorem cls_same {b : UInt8} {st : List Bool} {c : Control} (hc : NotStr c) (hl : LitOk c) (h1 : b ≠ 0x22) (h2 : b ≠ 0x5B)
    (h3 : b ≠ 0x7B) (h4 : b ≠ 0x5D) (h5 : b ≠ 0x7D) : Cls b st (c, st) :=
  .inr (.inr (.inr (.inr ⟨h1, h2, h3, h4, h5, rfl, hc, hl⟩)))

theorem astep_class {c : Control} {st : List Bool} {b : UInt8} {q' : Q} (hc : NotStr c) (hl : LitOk c)
    (h : astep (c, st) b = some q') :
    Cls b st q' := by
  have hw : isWs b = true → b ≠ 0x22 ∧ b ≠ 0x5B ∧ b ≠ 0x7B ∧ b ≠ 0x5D ∧ b ≠ 0x7D := fun hw => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert hw; decide)
  cases c with
  | value =>
    simp only [astep] at h
    by_cases h0 : isWs b = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨a1, a2, a3, a4, a5⟩ := hw h0; exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) a1 a2 a3 a4 a5
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h; exact cls_value h
  | valueOrClose =>
    simp only [astep] at h
    by_cases h0 : isWs b = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨a1, a2, a3, a4, a5⟩ := hw h0; exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) a1 a2 a3 a4 a5
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact cls_after h
      · exact cls_value h
  | nameOrClose =>
    simp only [astep] at h
    by_cases h0 : isWs b = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨a1, a2, a3, a4, a5⟩ := hw h0; exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) a1 a2 a3 a4 a5
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · exact cls_after h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; exact .inl ⟨by assumption, rfl, _, rfl⟩
        · cases h
  | name =>
    simp only [astep] at h
    by_cases h0 : isWs b = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨a1, a2, a3, a4, a5⟩ := hw h0; exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) a1 a2 a3 a4 a5
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact .inl ⟨by assumption, rfl, _, rfl⟩
      · cases h
  | colon =>
    simp only [astep] at h
    by_cases h0 : isWs b = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
      obtain ⟨a1, a2, a3, a4, a5⟩ := hw h0; exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) a1 a2 a3 a4 a5
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        rename_i hb; subst hb
        exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) (by decide) (by decide) (by decide) (by decide)
          (by decide)
      · cases h
  | after => exact cls_after h
  | string nm e ss => exact absurd rfl (hc nm e ss)
  | number ns =>
    simp only [astep] at h
    cases hn : ns.step b with
    | some ns' =>
      simp only [hn, Option.some.injEq] at h; subst h
      obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := scalar_ne (numStep_scalar hn)
      exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) h4 h5 h6 h2 h3
    | none =>
      simp only [hn] at h
      split at h
      · exact cls_after h
      · cases h
  | literal rest =>
    cases rest with
    | nil => simp only [astep, reduceCtorEq] at h
    | cons x r =>
      simp only [astep] at h
      split at h
      · rename_i hb
        subst hb
        have hx := hl _ rfl b (List.mem_cons_self ..)
        obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := scalar_ne hx
        split at h <;> simp only [Option.some.injEq] at h <;> subst h
        · exact cls_same (fun _ _ _ h => by cases h) (fun _ h => by cases h) h4 h5 h6 h2 h3
        · exact cls_same (fun _ _ _ h => by cases h)
            (fun l h y hy => by cases h; exact hl _ rfl y (List.mem_cons_of_mem _ hy)) h4 h5 h6 h2 h3
      · cases h


/-- The scan `s` and the machine, on a value read alone, in the state `q`, agree: a number or a literal, with as many bytes to
come as the scan says; a string, after `\` exactly when the scan says so, at the depth of the scan; or else inside as many arrays
and objects as the scan counts, with their kinds in the bits of the scan. -/
@[expose] def Corr (s : Scan) (q : Q) : Prop :=
  if s.scalar then q.2 = [] ∧
    ((s.depth = 0 ∧ ∃ ns, q.1 = .number ns) ∨
      (∃ x r, q.1 = .literal (x :: r) ∧ (x :: r).length = s.depth ∧ ∀ y ∈ x :: r, isScalarByte y = true))
  else if s.str then (∃ nm e ss, q.1 = .string nm e ss ∧ (s.esc = true ↔ ss = .escape) ∧ (q.2 = [] → nm = false) ∧ SsOk ss) ∧
    q.2.length = s.depth ∧ KindsOk s.kinds q.2
  else s.esc = false ∧ 0 < s.depth ∧ q.2.length = s.depth ∧ KindsOk s.kinds q.2 ∧ NotStr q.1 ∧ LitOk q.1

theorem getD_append_left {l : List Bool} {i : Nat} (x : Bool) (h : i < l.length) :
    (l ++ [x])[i]?.getD false = l[i]?.getD false := by
  rw [List.getElem?_append_left h]

theorem kinds_push {k : UInt64} {st : List Bool} (hk : KindsOk k st) (b : UInt8) :
    KindsOk (if st.length < 64 && b = 0x7B then k ||| ((1 : UInt64) <<< st.length.toUInt64) else k)
      (decide (b = 0x7B) :: st) := by
  intro i hi
  rw [List.reverse_cons]
  have hr : st.reverse.length = st.length := List.length_reverse
  rcases Nat.lt_trichotomy i st.length with h | h | h
  · rw [List.getElem?_append_left (by omega), ← hk i hi]
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_or _ _ _ hc.1]; simp only [Bool.or_eq_left_iff_imp, decide_eq_true_eq]; omega
    · rfl
  · subst h
    rw [List.getElem?_append_right (by omega), hr, Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    have h0 := hk st.length hi
    rw [List.getElem?_eq_none (by omega)] at h0
    simp only [Option.getD_none] at h0
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_or _ _ _ hc.1, hc.2]; simp
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      rw [h0]; simp [hc hi]
  · rw [List.getElem?_eq_none
      (by simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, Nat.zero_add]; omega)]
    have h0 := hk i hi
    rw [List.getElem?_eq_none (by omega)] at h0
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_or _ _ _ hc.1, h0]; simp only [Option.getD_none, Bool.false_or, decide_eq_false_iff_not, ne_eq]; omega
    · exact h0

theorem kinds_top {k : UInt64} {x : Bool} {r : List Bool} (hk : KindsOk k (x :: r)) (h : r.length < 64) :
    ((k >>> r.length.toUInt64) &&& 1 = 1) ↔ x = true := by
  rw [bit_iff _ _ h, hk _ h, List.reverse_cons, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
  simp

theorem kinds_pop {k : UInt64} {x : Bool} {r : List Bool} (hk : KindsOk k (x :: r)) :
    KindsOk (if (decide (r.length < 64) && decide ((k >>> r.length.toUInt64) &&& 1 = 1)) = true then
      k ^^^ ((1 : UInt64) <<< r.length.toUInt64) else k) r := by
  intro i hi
  have hr : r.reverse.length = r.length := List.length_reverse
  have h0 := hk i hi
  rw [List.reverse_cons] at h0
  rcases Nat.lt_trichotomy i r.length with h | h | h
  · rw [List.getElem?_append_left (by omega)] at h0
    rw [← h0]
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_xor _ _ _ hc.1]; simp [show i ≠ r.length by omega]
    · rfl
  · subst h
    rw [List.getElem?_eq_none (by omega)]
    rw [List.getElem?_append_right (by omega), hr, Nat.sub_self] at h0
    simp only [List.getElem?_cons_zero, Option.getD_some] at h0
    simp only [Option.getD_none]
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_xor _ _ _ hc.1, h0]
      have := (bit_iff k _ hc.1).1 hc.2
      rw [h0] at this; simp [this]
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      rw [h0]
      have := hc hi
      rw [bit_iff _ _ hi, h0] at this
      simpa using this
  · rw [List.getElem?_eq_none (by omega)]
    rw [List.getElem?_eq_none
      (by simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, Nat.zero_add]; omega)] at h0
    split
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [bit_xor _ _ _ hc.1, h0]; simp only [Option.getD_none, Bool.false_bne, decide_eq_false_iff_not, ne_eq]; omega
    · exact h0


theorem corr_scalar {d : Nat} {k : UInt64} {str esc : Bool} {q : Q} :
    Corr ⟨d, k, str, esc, true⟩ q ↔ q.2 = [] ∧ ((d = 0 ∧ ∃ ns, q.1 = .number ns) ∨
      (∃ x r, q.1 = .literal (x :: r) ∧ (x :: r).length = d ∧ ∀ y ∈ x :: r, isScalarByte y = true)) := by
  simp [Corr]

theorem corr_str {d : Nat} {k : UInt64} {esc : Bool} {q : Q} :
    Corr ⟨d, k, true, esc, false⟩ q ↔ (∃ nm e ss, q.1 = .string nm e ss ∧ (esc = true ↔ ss = .escape) ∧ (q.2 = [] → nm = false) ∧
      SsOk ss) ∧
      q.2.length = d ∧ KindsOk k q.2 := by
  simp [Corr]

theorem corr_out {d : Nat} {k : UInt64} {esc : Bool} {q : Q} :
    Corr ⟨d, k, false, esc, false⟩ q ↔ esc = false ∧ 0 < d ∧ q.2.length = d ∧ KindsOk k q.2 ∧ NotStr q.1 ∧ LitOk q.1 := by
  simp [Corr]

theorem aString_some {b : UInt8} {nm e : Bool} {ss : StringState} {st : List Bool} {q' : Q} (hss : SsOk ss)
    (h : aString b nm e ss st = some q') :
    (ss = .plain ∧ b = 0x22 ∧ q' = (if nm then .colon else .after, st)) ∨
      (∃ e' ss', q' = (.string nm e' ss', st) ∧ (ss' = .escape ↔ (ss ≠ .escape ∧ b = 0x5C)) ∧
        (ss = .escape ∨ b ≠ 0x22) ∧ SsOk ss') := by
  unfold aString at h
  cases ss with
  | plain =>
    simp only at h
    by_cases h1 : b = 0x22
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨rfl, h1, h.symm⟩
    by_cases h2 : b = 0x5C
    · subst h2; simp +decide only [↓reduceIte, Option.some.injEq] at h
      exact .inr ⟨_, _, h.symm, by simp, .inr h1, fun _ _ _ h => by cases h⟩
    by_cases h3 : isPlain b = true
    · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h
      exact .inr ⟨_, _, h.symm, by simp [h2], .inr h1, fun _ _ _ h => by cases h⟩
    by_cases h4 : b < 0x20
    · simp [h1, h2, h3, h4] at h
    simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true] at h
    revert h
    cases hl : utf8Lead b with
    | none => intro h; cases h
    | some s' =>
      intro h; simp only [Option.some.injEq] at h
      refine .inr ⟨_, _, h.symm, ?_, .inr h1, ?_⟩
      · simp only [h2, and_false, iff_false]
        intro he; subst he
        unfold utf8Lead at hl
        repeat' split at hl
        all_goals simp at hl
      · intro n lo hi he; subst he
        unfold utf8Lead at hl
        repeat' split at hl
        all_goals (simp only [Option.some.injEq, StringState.utf8.injEq, reduceCtorEq] at hl)
        all_goals (obtain ⟨-, rfl, -⟩ := hl; decide)
  | escape =>
    simp only at h
    by_cases h1 : isSimpleEscape b = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      exact .inr ⟨_, _, h.symm, by simp, .inl rfl, fun _ _ _ h => by cases h⟩
    by_cases h2 : b = 0x75
    · subst h2; simp +decide only [↓reduceIte, Option.some.injEq] at h
      exact .inr ⟨_, _, h.symm, by simp, .inl rfl, fun _ _ _ h => by cases h⟩
    · simp [h1, h2] at h
  | hex n =>
    simp only at h
    by_cases h1 : isHex b = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      have hb : b ≠ 0x5C := by rintro rfl; revert h1; decide
      have hb' : b ≠ 0x22 := by rintro rfl; revert h1; decide
      refine .inr ⟨_, _, h.symm, by cases n <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, hb, and_false], .inr hb',
        fun _ _ _ h => by cases n <;> cases h⟩
    · simp [h1] at h
  | utf8 n lo hi =>
    simp only at h
    by_cases h1 : lo ≤ b ∧ b ≤ hi
    · simp only [h1, and_self, ↓reduceIte, Option.some.injEq] at h
      have hl := hss n lo hi rfl
      have hb : b ≠ 0x5C := by rintro rfl; have := h1.1; revert hl this; generalize lo = x; revert x; decide
      have hb' : b ≠ 0x22 := by rintro rfl; have := h1.1; revert hl this; generalize lo = x; revert x; decide
      refine .inr ⟨_, _, h.symm, by cases n <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, hb, and_false], .inr hb', ?_⟩
      intro n' lo' hi' he; cases n <;> simp only [StringState.utf8.injEq, reduceCtorEq] at he
      obtain ⟨-, rfl, -⟩ := he; decide
    · simp only [h1, ↓reduceIte, reduceCtorEq] at h


theorem scanStep_close {d : Nat} {k : UInt64} {esc x : Bool} {b : UInt8} (hb : b = if x then 0x7D else 0x5D)
    (hbit : d < 64 → (((k >>> d.toUInt64) &&& 1 = 1) ↔ x = true)) :
    scanStep ⟨d + 1, k, false, esc, false⟩ b =
      if d = 0 then .stop 1 .closed ⟨0, if (decide (d < 64) && decide ((k >>> d.toUInt64) &&& 1 = 1)) = true then
        k ^^^ ((1 : UInt64) <<< d.toUInt64) else k, false, esc, false⟩
      else .go ⟨d, if (decide (d < 64) && decide ((k >>> d.toUInt64) &&& 1 = 1)) = true then
        k ^^^ ((1 : UInt64) <<< d.toUInt64) else k, false, esc, false⟩ := by
  have hc : (decide (d < 64) && ((decide (d < 64) && decide ((k >>> d.toUInt64) &&& 1 = 1)) != decide (b = 0x7D))) = false := by
    by_cases h64 : d < 64
    · have := hbit h64; subst hb; cases x <;> simp_all
    · simp [h64]
  have h1 : b ≠ 0x22 := by subst hb; cases x <;> decide
  have h2 : (b = 0x5B || b = 0x7B) = false := by subst hb; cases x <;> decide
  have h3 : (b = 0x5D || b = 0x7D) = true := by subst hb; cases x <;> decide
  unfold scanStep
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Nat.add_sub_cancel, Nat.add_one_ne_zero, decide_false,
    Bool.false_or, hc]

/-- A byte that the scan takes and goes on keeps the agreement. -/
theorem corr_go {s s' : Scan} {q q' : Q} {b : UInt8} (hc : Corr s q) (hg : scanStep s b = .go s')
    (hq : astep q b = some q') : Corr s' q' := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  obtain ⟨c, st⟩ := q
  cases scl with
  | true =>
    rw [corr_scalar] at hc
    obtain ⟨hst, hc⟩ := hc
    simp only at hst; subst hst
    simp only [scanStep, ↓reduceIte] at hg
    by_cases hsb : isScalarByte b = true
    · obtain ⟨hw, h1, h2, h3, -⟩ := scalar_ne hsb
      simp only [hsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
      rcases hc with ⟨rfl, ns, rfl⟩ | ⟨x, r, rfl, hlen, hall⟩
      · simp only [↓reduceIte, Step.go.injEq] at hg; subst hg
        simp only [astep] at hq
        cases hn : ns.step b with
        | some ns' =>
          simp only [hn, Option.some.injEq] at hq; subst hq
          rw [corr_scalar]; exact ⟨rfl, .inl ⟨rfl, _, rfl⟩⟩
        | none =>
          simp only [hn] at hq
          split at hq
          · rw [aAfter_none [] hw h1 h2 h3] at hq; cases hq
          · cases hq
      · simp only [List.length_cons] at hlen
        have hd0 : d ≠ 0 := by omega
        simp only [hd0, ↓reduceIte] at hg
        by_cases hd1 : d = 1
        · simp [hd1] at hg
        simp only [hd1, ↓reduceIte, Step.go.injEq] at hg; subst hg
        simp only [astep] at hq
        have hr : r ≠ [] := by rintro rfl; simp only [List.length_nil, Nat.zero_add] at hlen; omega
        by_cases hx : b = x
        · simp only [hx, hr, ↓reduceIte, Option.some.injEq] at hq; subst hq
          rw [corr_scalar]
          obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
          exact ⟨rfl, .inr ⟨y, r', rfl, by simp only [List.length_cons] at hlen ⊢; omega,
            fun z hz => hall z (List.mem_cons_of_mem _ hz)⟩⟩
        · simp [hx] at hq
    · simp [hsb] at hg
  | false =>
  cases str with
  | true =>
    rw [corr_str] at hc
    obtain ⟨⟨nm, e, ss, hc1, hesc, hnm, hss⟩, hl, hk⟩ := hc
    simp only at hc1; subst hc1
    simp only [astep] at hq
    simp only [scanStep, Bool.false_eq_true, ↓reduceIte] at hg
    rcases aString_some hss hq with ⟨hp, hb, rfl⟩ | ⟨e', ss', rfl, hss', hne, hok⟩
    · -- the closing quote
      have hesc' : esc = false := by cases esc <;> simp_all
      subst hesc' hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hg
      by_cases hd : d = 0
      · simp [hd] at hg
      simp +decide only [↓reduceIte, hd, Step.go.injEq] at hg; subst hg
      rw [corr_out]
      exact ⟨rfl, by omega, hl, hk, (by cases nm <;> exact fun _ _ _ h => by cases h),
        (by cases nm <;> exact fun _ h => by cases h)⟩
    · cases esc with
      | true =>
        simp only [↓reduceIte, Step.go.injEq] at hg; subst hg
        have : ss = .escape := hesc.1 rfl
        rw [corr_str]
        exact ⟨⟨nm, e', ss', rfl, (by simp [hss', this]), hnm, hok⟩, hl, hk⟩
      | false =>
        have hne' : ss ≠ .escape := fun h => by simp_all
        simp only [Bool.false_eq_true, ↓reduceIte] at hg
        by_cases h5 : b = 0x5C
        · simp only [h5, ↓reduceIte, Step.go.injEq] at hg; subst hg
          rw [corr_str]
          exact ⟨⟨nm, e', ss', rfl, (by simp [hss', hne', h5]), hnm, hok⟩, hl, hk⟩
        · have h2 : b ≠ 0x22 := hne.resolve_left hne'
          simp only [h5, ↓reduceIte, h2, Step.go.injEq] at hg; subst hg
          rw [corr_str]
          exact ⟨⟨nm, e', ss', rfl, (by simp [hss', h5]), hnm, hok⟩, hl, hk⟩
  | false =>
    rw [corr_out] at hc
    obtain ⟨hesc, hd, hl, hk, hns, hlit⟩ := hc
    subst hesc
    simp only at hl hk hns hlit
    have hC := astep_class hns hlit hq
    simp only [scanStep, Bool.false_eq_true, ↓reduceIte] at hg
    rcases hC with ⟨rfl, h2, nm, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨x, hx, hb, h1⟩ |
        ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · simp only [↓reduceIte, Step.go.injEq] at hg; subst hg
      obtain ⟨c', st'⟩ := q'; simp only at h1 h2; subst h1 h2
      rw [corr_str]
      exact ⟨⟨nm, false, .plain, rfl, (by simp), (fun h => by subst h; simp only [List.length_nil] at hl; omega),
        (fun _ _ _ h => by cases h)⟩, hl, hk⟩
    · simp +decide only [↓reduceIte, decide_false, Bool.and_false, Bool.false_eq_true, Step.go.injEq] at hg; subst hg
      obtain ⟨c', st'⟩ := q'; simp only at h1 h2; subst h1 h2
      rw [corr_out]
      refine ⟨rfl, by omega, (by simp [hl]), ?_, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
      have := kinds_push hk 0x5B
      rw [hl] at this
      simpa using this
    · simp +decide only [↓reduceIte, decide_true, Bool.and_true, decide_eq_true_eq, Nat.toUInt64_eq,
        Step.go.injEq] at hg; subst hg
      obtain ⟨c', st'⟩ := q'; simp only at h1 h2; subst h1 h2
      rw [corr_out]
      refine ⟨rfl, by omega, (by simp [hl]), ?_, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
      have := kinds_push hk 0x7B
      rw [hl] at this
      simpa using this
    · obtain ⟨c', st'⟩ := q'; simp only at hx h1; subst h1 hx
      simp only [List.length_cons] at hl; subst hl
      have hpop := kinds_pop hk
      have e := scanStep_close (esc := false) (k := k) hb (fun h64 => kinds_top hk h64)
      unfold scanStep at e
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      rw [e] at hg
      by_cases h0 : st'.length = 0
      · simp [h0] at hg
      · simp only [h0, ↓reduceIte, Step.go.injEq] at hg; subst hg
        rw [corr_out]
        exact ⟨rfl, by omega, rfl, hpop, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
    · simp only [h1, ↓reduceIte, h2, decide_false, h3, Bool.or_self, Bool.false_eq_true, h4, h5, Step.go.injEq] at hg; subst hg
      obtain ⟨c', st'⟩ := q'; simp only at h6 h7 h8; subst h6
      rw [corr_out]
      exact ⟨rfl, hd, hl, hk, h7, h8⟩


/-- Where the scan stops at a byte: at a bracket that does not match, the machine refuses the byte; at the end of the value, the
machine has read the whole value; and only a number or a literal stops before the byte, which cannot stand in it. -/
theorem corr_stop {s s' : Scan} {q : Q} {b : UInt8} {n : Nat} {st : Stop} (hc : Corr s q) (hg : scanStep s b = .stop n st s') :
    (st = .cut → astep q b = none) ∧ (st = .closed → n = 1 → ∀ q', astep q b = some q' → q' = (.after, [])) ∧
      (n = 0 → s.scalar = true ∧ isScalarByte b = false) ∧ (n ≠ 0 → n = 1) := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  obtain ⟨c, sk⟩ := q
  cases scl with
  | true =>
    rw [corr_scalar] at hc
    obtain ⟨hst, hc⟩ := hc
    simp only at hst; subst hst
    simp only [scanStep, ↓reduceIte] at hg
    by_cases hsb : isScalarByte b = true
    · simp only [hsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
      rcases hc with ⟨rfl, ns, rfl⟩ | ⟨x, r, rfl, hlen, hall⟩
      · simp at hg
      · simp only [List.length_cons] at hlen
        have hd0 : d ≠ 0 := by omega
        simp only [hd0, ↓reduceIte] at hg
        by_cases hd1 : d = 1
        · simp only [hd1, ↓reduceIte, Step.stop.injEq] at hg
          obtain ⟨rfl, rfl, -⟩ := hg
          refine ⟨(fun h => by cases h), (fun _ _ q' hq => ?_), (fun h => by cases h), (fun _ => rfl)⟩
          have hr : r = [] := by subst hd1; exact List.eq_nil_of_length_eq_zero (by omega)
          subst hr
          simp only [astep] at hq
          split at hq
          · simpa using hq.symm
          · cases hq
        · simp [hd1] at hg
    · simp only [hsb, Bool.not_false, ↓reduceIte, Step.stop.injEq] at hg
      obtain ⟨rfl, rfl, -⟩ := hg
      exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ => ⟨rfl, by simpa using hsb⟩), (fun h => absurd rfl h)⟩
  | false =>
  cases str with
  | true =>
    rw [corr_str] at hc
    obtain ⟨⟨nm, e, ss, hc1, hesc, hnm, hss⟩, hl, hk⟩ := hc
    simp only at hc1; subst hc1
    simp only [scanStep, Bool.false_eq_true, ↓reduceIte] at hg
    cases esc with
    | true => simp only [↓reduceIte, reduceCtorEq] at hg
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hg
      by_cases h5 : b = 0x5C
      · simp [h5] at hg
      by_cases h2 : b = 0x22
      · by_cases hd : d = 0
        · simp only [h2, hd, ↓reduceIte] at hg
          obtain ⟨rfl, rfl, -⟩ := hg
          refine ⟨(fun h => by cases h), (fun _ _ q' hq => ?_), (fun h => by cases h), (fun _ => rfl)⟩
          simp only at hl hnm
          have hsk : sk = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hnm' := hnm hsk
          subst hsk hnm'
          simp only [astep] at hq
          rcases aString_some hss hq with ⟨-, -, rfl⟩ | ⟨-, -, -, -, hne, -⟩
          · rfl
          · rcases hne with h | h
            · exact absurd h (by simpa using hesc)
            · exact absurd h2 h
        · simp [h2, hd] at hg
      · simp [h5, h2] at hg
  | false =>
    rw [corr_out] at hc
    obtain ⟨hesc, hd, hl, hk, hns, hlit⟩ := hc
    subst hesc
    simp only at hl hk hns hlit
    -- the scan stops only at a closing bracket
    have hbr : b = 0x5D ∨ b = 0x7D := by
      unfold scanStep at hg
      simp only [Bool.false_eq_true, ↓reduceIte] at hg
      by_cases h1 : b = 0x22
      · simp [h1] at hg
      by_cases h2 : (b = 0x5B || b = 0x7B) = true
      · simp only [h1, h2, ↓reduceIte, reduceCtorEq] at hg
      by_cases h3 : (b = 0x5D || b = 0x7D) = true
      · simpa using h3
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hg
    have hn1 : n = 1 := by
      unfold scanStep at hg
      rcases hbr with rfl | rfl <;> simp only [Bool.false_eq_true, ↓reduceIte] at hg <;> (repeat' split at hg) <;>
        simp_all
    subst hn1
    -- if the machine takes the byte, the bracket matches the innermost array or object
    have key : ∀ q', astep (c, sk) b = some q' → st = .closed ∧ q' = (.after, []) := by
      intro q' hq
      rcases astep_class hns hlit hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨x, hx, hb, h1⟩ | ⟨-, -, -, h4, h5, -⟩
      · simp at hbr
      · simp at hbr
      · simp at hbr
      · obtain ⟨c', st'⟩ := q'; simp only at hx h1; subst hx h1
        simp only [List.length_cons] at hl; subst hl
        have e := scanStep_close (esc := false) (k := k) hb (fun h64 => kinds_top hk h64)
        rw [e] at hg
        by_cases h0 : st'.length = 0
        · simp only [h0, ↓reduceIte, Step.stop.injEq] at hg
          obtain ⟨-, rfl, -⟩ := hg
          exact ⟨rfl, by rw [List.eq_nil_of_length_eq_zero h0]⟩
        · simp [h0] at hg
      · rcases hbr with h | h
        · exact absurd h h4
        · exact absurd h h5
    refine ⟨(fun hcut => ?_), (fun hcl _ q' hq => (key q' hq).2), (fun h => by cases h), (fun _ => rfl)⟩
    cases hq : astep (c, sk) b with
    | none => rfl
    | some q' => have := (key q' hq).1; simp_all


/-- After the first byte of a value, read alone, the machine and the scan agree. -/
theorem corr_first {b : UInt8} {q : Q} (hw : isWs b = false) (h : astep (.value, []) b = some q) :
    Corr (firstScan b).norm q := by
  simp only [astep] at h
  split at h
  · rename_i hw'; rw [hw] at hw'; cases hw'
  rcases aValue_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, he⟩
  · rw [show (firstScan 0x22).norm = ⟨0, 0, true, false, false⟩ by decide, corr_str]
    exact ⟨⟨false, false, .plain, rfl, by simp, fun _ => rfl, fun _ _ _ h => by cases h⟩, rfl, fun i _ => by simp⟩
  · rw [show (firstScan 0x5B).norm = ⟨1, 0, false, false, false⟩ by decide, corr_out]
    refine ⟨rfl, by omega, rfl, fun i _ => ?_, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
    rcases i with _ | i <;> simp
  · rw [show (firstScan 0x7B).norm = ⟨1, 1, false, false, false⟩ by decide, corr_out]
    refine ⟨rfl, by omega, rfl, fun i _ => ?_, (fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
    rcases i with _ | i
    · decide
    · simp [Nat.testBit_succ]
  · obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := scalar_ne hs
    have hf : ∀ d, (firstScan b).norm.depth = d → (firstScan b).norm.scalar = true →
        (Corr (firstScan b).norm q ↔ q.2 = [] ∧ ((d = 0 ∧ ∃ ns, q.1 = .number ns) ∨
          (∃ x r, q.1 = .literal (x :: r) ∧ (x :: r).length = d ∧ ∀ y ∈ x :: r, isScalarByte y = true))) := by
      intro d hd hsc
      generalize (firstScan b).norm = sc at hd hsc ⊢
      obtain ⟨d', k', st', e', sc'⟩ := sc
      simp only at hd hsc; subst hd hsc; exact corr_scalar
    have hsc : (firstScan b).norm.scalar = true := by simp only [Scan.norm, firstScan, h5, ↓reduceIte, h6, h4, Bool.or_eq_true,
      decide_eq_true_eq]
    rcases he with ⟨ns, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hn : b ≠ 0x74 ∧ b ≠ 0x6E ∧ b ≠ 0x66 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; simp +decide only [aValue, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          reduceCtorEq, and_true] at h)
      rw [hf 0 (by simp [firstScan, Scan.norm, h4, h5, h6, hn.1, hn.2.1, hn.2.2]) hsc]
      exact ⟨rfl, .inl ⟨rfl, ns, rfl⟩⟩
    · rw [hf 3 (by decide) hsc]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl, by decide⟩⟩
    · rw [hf 3 (by decide) hsc]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl, by decide⟩⟩
    · rw [hf 4 (by decide) hsc]; exact ⟨rfl, .inr ⟨_, _, rfl, rfl, by decide⟩⟩


/-- A byte that the scan takes, refused by the machine on the value alone, is refused inside arrays and objects. -/
theorem corr_lift_none {s : Scan} {q : Q} {b : UInt8} (S : List Bool) (hc : Corr s q)
    (hb : s.scalar = true → isScalarByte b = true) (h : astep q b = none) : astep (lift q S) b = none := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  obtain ⟨c, st⟩ := q
  apply astep_lift_none S h
  cases scl with
  | true =>
    obtain ⟨-, h1, h2, h3, -⟩ := scalar_ne (hb rfl)
    exact .inr (.inl ⟨h1, h2, h3⟩)
  | false =>
    cases str with
    | true =>
      rw [corr_str] at hc
      obtain ⟨⟨nm, e, ss, hc1, -⟩, -⟩ := hc
      exact .inr (.inr ⟨nm, e, ss, hc1⟩)
    | false =>
      rw [corr_out] at hc
      obtain ⟨-, hd, hl, -⟩ := hc
      exact .inl fun h => by simp only at hl h; rw [h] at hl; simp only [List.length_nil] at hl; omega

/-- A number or a literal that the machine has not completed, followed by a byte that cannot stand in it, is refused, inside
any arrays and objects. -/
theorem corr_final {s : Scan} {q : Q} {b : UInt8} (S : List Bool) (hc : Corr s q) (hs : s.scalar = true)
    (hf : afinish q = false) (hb : isScalarByte b = false) : astep (q.1, S) b = none := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  simp only at hs; subst hs
  rw [corr_scalar] at hc
  obtain ⟨c, st⟩ := q
  obtain ⟨hst, hc⟩ := hc
  simp only at hst; subst hst
  rcases hc with ⟨-, ns, hns⟩ | ⟨x, r, hx, -, hall⟩
  · simp only at hns; subst hns
    simp only [afinish] at hf
    simp only [astep]
    cases hn : ns.step b with
    | some _ => rw [numStep_scalar hn] at hb; cases hb
    | none => simp [hf]
  · simp only at hx; subst hx
    simp only [astep]
    have : b ≠ x := fun h => by rw [h, hall x (List.mem_cons_self ..)] at hb; cases hb
    simp [this]

theorem afold_append (l1 l2 : List UInt8) (q : Q) : afold (l1 ++ l2) q = (afold l1 q).bind (afold l2) := by
  induction l1 generalizing q with
  | nil => rfl
  | cons b l ih =>
    simp only [List.cons_append, afold]
    cases astep q b with
    | none => rfl
    | some q' => exact ih q'

theorem afold_lift (S : List Bool) : ∀ (l : List UInt8) {c c' : Control} {st st' : List Bool},
    afold l (c, st) = some (c', st') → afold l (c, st ++ S) = some (c', st' ++ S)
  | [], _, _, _, _, h => by cases h; rfl
  | b :: l, c, c', st, st', h => by
    simp only [afold] at h ⊢
    revert h
    cases hq : astep (c, st) b with
    | none => intro h; cases h
    | some q1 =>
      intro h
      obtain ⟨c1, st1⟩ := q1
      rw [astep_lift S hq]
      exact afold_lift S l h

theorem arun_of_afold {l : List UInt8} {q q' : Q} (h : afold l q = some q') : arun l q = afinish q' := by
  rw [arun, h]

theorem arun_none {l : List UInt8} {q : Q} (h : afold l q = none) : arun l q = false := by
  rw [arun, h]

/-- The reference scan on a list of bytes, from the position `i`. -/
@[expose] def scanL : Scan → List UInt8 → Nat → ScanOut
  | s, [], i => s.out i .more
  | s, b :: l, i => match scanStep s b with
    | .go s' => scanL s' l (i + 1)
    | .stop n st s' => s'.out (i + n) st

theorem scanRef_eq_scanL (a : ByteArray) (e : Nat) :
    ∀ (s : Scan) (i : Nat), scanRef a e s i = scanL s ((a.data.toList.drop i).take (e - i)) i := by
  intro s i
  induction h : a.size - i generalizing s i with
  | zero =>
    have hd : a.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simp only [Array.length_toList, ByteArray.size_data]; omega)
    rw [hd, List.take_nil, scanL, scanRef_end (by omega)]
  | succ n ih =>
    by_cases he : i < e
    · have hi : i < a.size := by omega
      have hd : (a.data.toList.drop i).take (e - i) = a[i] :: (a.data.toList.drop (i + 1)).take (e - (i + 1)) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi), show e - i = e - (i + 1) + 1 by omega, List.take_succ_cons]
        rfl
      rw [hd, scanL]
      cases hs : scanStep s a[i] with
      | go s' => rw [scanRef_go he hi hs, ih s' (i + 1) (by omega)]
      | stop n st s' => rw [scanRef_stop he hi hs]
    · rw [show e - i = 0 by omega, List.take_zero, scanL, scanRef_end (by omega)]

theorem carry_eq {s s' : Scan} (h : s'.scalar = s.scalar) (o : ScanOut) : s'.carry o = s.carry o := by
  obtain ⟨_, _, _, _, sc⟩ := s; obtain ⟨_, _, _, _, sc'⟩ := s'; simp only at h; subst h; rfl

theorem scanL_stop {s : Scan} {l : List UInt8} {i : Nat} (h : (scanL s l i).stop = .more) (b : UInt8) (l' : List UInt8)
    (hl : l = b :: l') : ∃ s', scanStep s b = .go s' ∧ scanL s l i = scanL s' l' (i + 1) := by
  subst hl
  simp only [scanL] at h ⊢
  revert h
  cases hs : scanStep s b with
  | go s' => intro _; exact ⟨s', rfl, rfl⟩
  | stop n st s' => intro h; exact absurd h (scanStep_stop hs)

/-- **The scan and the machine.** While the scan of a value goes on, the machine on the value alone agrees with it, and the
machine on the value inside arrays and objects, or more generally under any `F` that commutes with the bytes the scan takes in
the states where `G` holds, does the same. -/
theorem corr_fold (F : Q → Q) (G : Scan → Prop) (hG : ∀ s b s', G s → scanStep s b = .go s' → G s')
    (hF : ∀ s q b, G s → Corr s q → (s.scalar = true → isScalarByte b = true) → astep (F q) b = (astep q b).map F) :
    ∀ (l : List UInt8) (s : Scan) (q : Q) (i : Nat), G s → Corr s q → (scanL s l i).stop = .more →
      afold l (F q) = (afold l q).map F ∧ ∀ q', afold l q = some q' → Corr (s.carry (scanL s l i)) q'
  | [], s, q, i, _, hc, _ => ⟨rfl, fun q' h => by cases h; simpa [scanL, carry_out] using hc⟩
  | b :: l, s, q, i, hg, hc, hm => by
    obtain ⟨s', hs, he⟩ := scanL_stop hm b l rfl
    have hb : s.scalar = true → isScalarByte b = true := fun hsc => by
      simp only [scanStep, hsc, ↓reduceIte] at hs
      by_cases h : isScalarByte b = true
      · exact h
      · simp [h] at hs
    have hsc : s'.scalar = s.scalar := scanStep_scalar hs
    rw [he] at hm ⊢
    simp only [afold]
    rw [hF s q b hg hc hb]
    cases hq : astep q b with
    | none => exact ⟨rfl, fun _ h => by cases h⟩
    | some q1 =>
      have ih := corr_fold F G hG hF l s' q1 (i + 1) (hG s b s' hg hs) (corr_go hc hs hq) hm
      rw [← carry_eq hsc]
      exact ih

/-- The lift into arrays and objects commutes with the bytes the scan takes. -/
theorem lift_comm (S : List Bool) (s : Scan) (q : Q) (b : UInt8) (hc : Corr s q) (hb : s.scalar = true → isScalarByte b = true) :
    astep (lift q S) b = (astep q b).map (lift · S) := by
  cases h : astep q b with
  | none => exact corr_lift_none S hc hb h
  | some q' =>
    obtain ⟨c, st⟩ := q; obtain ⟨c', st'⟩ := q'
    exact astep_lift S h


theorem afinish_cons {c : Control} {st : List Bool} (h : st ≠ []) : afinish (c, st) = false := by
  rcases st with _ | ⟨x, r⟩
  · exact absurd rfl h
  · cases c <;> rfl

theorem astep_valueOrClose {b : UInt8} {st : List Bool} (hw : isWs b = false) (h5 : b ≠ 0x5D) :
    astep (.valueOrClose, st) b = astep (.value, st) b := by
  simp [astep, hw, h5]

theorem astep_value_lift (b : UInt8) (S : List Bool) : astep (.value, S) b = (astep (.value, []) b).map (lift · S) := by
  simp only [astep]
  split
  · simp [lift]
  · rw [← aValue_lift]; rfl

/-- **An element that the reader closes.** The scan of the bytes `x0 :: xs` went on, and stopped at the byte `b`, after it if
`n = 1`, before it if `n = 0`. If the machine refuses the value, the bytes up to where the scan stopped, read alone, then it
refuses `x0 :: xs ++ [b]` after `[` or `,` (in the state `cv`), inside the arrays and objects `S`. -/
theorem value_close {x0 b : UInt8} {xs : List UInt8} {S : List Bool} {cv : Control} {n : Nat} {st : Stop} {s'' : Scan}
    (hcv : cv = .value ∨ cv = .valueOrClose) (hw : isWs x0 = false) (h5 : cv = .valueOrClose → x0 ≠ 0x5D)
    (hm : (scanL (firstScan x0).norm xs 1).stop = .more)
    (hstop : scanStep ((firstScan x0).norm.carry (scanL (firstScan x0).norm xs 1)) b = .stop n st s'')
    (hbad : arun (x0 :: xs ++ (if n = 1 then [b] else [])) (.value, []) = false) :
    afold (x0 :: xs ++ [b]) (cv, S) = none := by
  have hv : astep (cv, S) x0 = astep (.value, S) x0 := by
    rcases hcv with rfl | rfl
    · rfl
    · exact astep_valueOrClose hw (h5 rfl)
  simp only [List.cons_append, afold, hv, astep_value_lift x0 S]
  simp only [arun, List.cons_append, afold] at hbad
  cases h0 : astep (.value, []) x0 with
  | none => rfl
  | some q0 =>
    rw [h0] at hbad
    simp only at hbad
    simp only [Option.map_some]
    have hc0 := corr_first hw h0
    obtain ⟨hF, hC⟩ := corr_fold (lift · S) (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun s q b _ hc hb => lift_comm S s q b hc hb) xs _ q0 1 trivial hc0 hm
    rw [afold_append, hF]
    rw [afold_append] at hbad
    cases h1 : afold xs q0 with
    | none => rfl
    | some q1 =>
      rw [h1] at hbad
      have hc1 := hC q1 h1
      obtain ⟨hcut, hcl, h0n, hn1⟩ := corr_stop hc1 hstop
      simp only [Option.map_some, Option.bind_some, afold]
      by_cases hn : n = 0
      · subst hn
        obtain ⟨hsc, hsb⟩ := h0n rfl
        simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Option.bind_some, afold] at hbad
        rw [show lift q1 S = (q1.1, q1.2 ++ S) from rfl, corr_final (q1.2 ++ S) hc1 hsc hbad hsb]
      · have hn' := hn1 hn; subst hn'
        simp only [↓reduceIte, Option.bind_some, afold] at hbad
        have hb : ((firstScan x0).norm.carry (scanL (firstScan x0).norm xs 1)).scalar = true → isScalarByte b = true := by
          intro hsc
          generalize (firstScan x0).norm.carry (scanL (firstScan x0).norm xs 1) = sc at hstop hsc
          simp only [scanStep, hsc, ↓reduceIte] at hstop
          by_cases h : isScalarByte b = true
          · exact h
          · simp [h] at hstop
        rw [lift_comm S _ q1 b hc1 hb]
        cases h2 : astep q1 b with
        | none => rfl
        | some q2 =>
          rw [h2] at hbad
          cases st with
          | more => exact absurd rfl (scanStep_stop hstop)
          | cut => rw [hcut rfl] at h2; cases h2
          | closed =>
            have := hcl rfl rfl q2 h2
            subst this
            simp [afinish] at hbad

/-- **The end of the text inside an element.** If the scan of `x0 :: xs` goes on to the end, the machine inside arrays and
objects `S` does not accept the text there. -/
theorem value_finish {x0 : UInt8} {xs : List UInt8} {S : List Bool} {cv : Control} (hS : S ≠ [])
    (hcv : cv = .value ∨ cv = .valueOrClose) (hw : isWs x0 = false) (h5 : cv = .valueOrClose → x0 ≠ 0x5D)
    (hm : (scanL (firstScan x0).norm xs 1).stop = .more) : arun (x0 :: xs) (cv, S) = false := by
  have hv : astep (cv, S) x0 = astep (.value, S) x0 := by
    rcases hcv with rfl | rfl
    · rfl
    · exact astep_valueOrClose hw (h5 rfl)
  simp only [arun, afold, hv, astep_value_lift x0 S]
  cases h0 : astep (.value, []) x0 with
  | none => rfl
  | some q0 =>
    simp only [Option.map_some]
    obtain ⟨hF, -⟩ := corr_fold (lift · S) (fun _ => True) (fun _ _ _ _ _ => trivial)
      (fun s q b _ hc hb => lift_comm S s q b hc hb) xs _ q0 1 trivial (corr_first hw h0) hm
    rw [hF]
    cases afold xs q0 with
    | none => rfl
    | some q1 => exact afinish_cons (by simp [hS])


/-! ## Names -/

/-- A string read alone, seen as a name in the object at the root: the same string state, a name, inside the object; at its end,
`:` is expected. -/
@[expose] def nameMap (q : Q) : Q :=
  (match q.1 with | .string _ e ss => .string true e ss | .after => .colon | c => c, q.2 ++ [true])

theorem aString_nm (b : UInt8) (e : Bool) (ss : StringState) (st : List Bool) :
    aString b true e ss (st ++ [true]) = (aString b false e ss st).map nameMap := by
  unfold aString
  cases ss with
  | plain =>
    simp only
    repeat' (split <;> try simp_all [nameMap])
  | escape => simp only; repeat' (split <;> try simp_all [nameMap])
  | hex n => simp only; split <;> simp only [Option.map_some, nameMap, Option.map_none]
  | utf8 n lo hi => simp only; split <;> simp [nameMap]

theorem name_comm (s : Scan) (q : Q) (b : UInt8) (hg : s.str = true ∧ s.depth = 0 ∧ s.scalar = false) (hc : Corr s q) :
    astep (nameMap q) b = (astep q b).map nameMap := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  obtain ⟨h1, h2, h3⟩ := hg
  simp only at h1 h2 h3; subst h1 h2 h3
  rw [corr_str] at hc
  obtain ⟨⟨nm, e, ss, hc1, -, hnm, -⟩, hl, -⟩ := hc
  obtain ⟨c, st⟩ := q
  simp only at hc1 hl hnm; subst hc1
  have hst : st = [] := List.eq_nil_of_length_eq_zero hl
  subst hst
  have := hnm rfl; subst this
  simp only [nameMap, astep]
  rw [show ([] : List Bool) ++ [true] = [] ++ [true] from rfl, aString_nm]

/-- A step of the scan inside a string outside arrays and objects stays inside a string outside arrays and objects. -/
theorem topStr_go (s : Scan) (b : UInt8) (s' : Scan) (hg : s.str = true ∧ s.depth = 0 ∧ s.scalar = false)
    (h : scanStep s b = .go s') : s'.str = true ∧ s'.depth = 0 ∧ s'.scalar = false := by
  obtain ⟨d, k, str, esc, scl⟩ := s
  obtain ⟨h1, h2, h3⟩ := hg
  simp only at h1 h2 h3; subst h1 h2 h3
  simp only [scanStep, Bool.false_eq_true, ↓reduceIte] at h
  cases esc with
  | true => simp only [↓reduceIte, Step.go.injEq] at h; subst h; simp only [and_self]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases h5 : b = 0x5C
    · simp only [h5, ↓reduceIte, Step.go.injEq] at h; subst h; simp
    by_cases h2 : b = 0x22
    · simp [h2] at h
    · simp only [h5, ↓reduceIte, h2, Step.go.injEq] at h; subst h; simp

theorem name_first {cn : Control} (hcn : cn = .name ∨ cn = .nameOrClose) :
    astep (cn, [true]) 0x22 = some (nameMap (.string false false .plain, [])) := by
  rcases hcn with rfl | rfl <;> rfl

/-- **A name that the reader closes.** If the machine refuses the name, read alone, then it refuses it in the object at the root,
after `{` or `,` (in the state `cn`). -/
theorem name_close {xs : List UInt8} {cn : Control} (hcn : cn = .name ∨ cn = .nameOrClose)
    (hm : (scanL (firstScan 0x22).norm xs 1).stop = .more)
    (hsc : (firstScan 0x22).norm.carry (scanL (firstScan 0x22).norm xs 1) = ⟨0, 0, true, false, false⟩)
    (hbad : arun (0x22 :: xs ++ [0x22]) (.value, []) = false) :
    afold (0x22 :: xs ++ [0x22]) (cn, [true]) = none := by
  simp only [List.cons_append, afold, name_first hcn]
  simp only [arun, List.cons_append, afold, show astep (.value, []) 0x22 = some (.string false false .plain, []) from rfl]
    at hbad
  have hc0 : Corr (firstScan 0x22).norm (.string false false .plain, []) := corr_first (by decide) rfl
  obtain ⟨hF, hC⟩ := corr_fold nameMap (fun s => s.str = true ∧ s.depth = 0 ∧ s.scalar = false) topStr_go
    (fun s q b hg hc _ => name_comm s q b hg hc) xs _ _ 1 (by decide) hc0 hm
  rw [afold_append, hF]
  rw [afold_append] at hbad
  cases h1 : afold xs (.string false false .plain, []) with
  | none => rfl
  | some q1 =>
    rw [h1] at hbad
    have hc1 := hC q1 h1
    rw [hsc] at hc1
    simp only [Option.map_some, Option.bind_some, afold]
    rw [name_comm _ q1 0x22 (by decide) hc1]
    obtain ⟨-, hcl, -, -⟩ := corr_stop hc1
      (show scanStep ⟨0, 0, true, false, false⟩ 0x22 = .stop 1 .closed ⟨0, 0, false, false, false⟩ from rfl)
    cases h2 : astep q1 0x22 with
    | none => rfl
    | some q2 =>
      have := hcl rfl rfl q2 h2
      subst this
      simp [h2, afold, afinish] at hbad

/-- **The end of the text inside a name.** -/
theorem name_finish {xs : List UInt8} {cn : Control} (hcn : cn = .name ∨ cn = .nameOrClose)
    (hm : (scanL (firstScan 0x22).norm xs 1).stop = .more) : arun (0x22 :: xs) (cn, [true]) = false := by
  simp only [arun, afold, name_first hcn]
  have hc0 : Corr (firstScan 0x22).norm (.string false false .plain, []) := corr_first (by decide) rfl
  obtain ⟨hF, -⟩ := corr_fold nameMap (fun s => s.str = true ∧ s.depth = 0 ∧ s.scalar = false) topStr_go
    (fun s q b hg hc _ => name_comm s q b hg hc) xs _ _ 1 (by decide) hc0 hm
  rw [hF]
  cases afold xs (.string false false .plain, []) with
  | none => rfl
  | some q1 => exact afinish_cons (by simp)

/-! ## A value read alone -/

/-- Outside arrays and objects, after the first byte of a value that is not a number, the machine is never in a number, nor
expecting a value or a name. -/
@[expose] def NoNum (q : Q) : Prop :=
  LitOk q.1 ∧ (q.2 = [] → q.1 = .after ∨ (∃ l, q.1 = .literal l) ∨ ∃ e ss, q.1 = .string false e ss)

theorem aString_shape {b : UInt8} {nm e : Bool} {ss : StringState} {st : List Bool} {q' : Q}
    (h : aString b nm e ss st = some q') :
    q'.2 = st ∧ ((∃ e' ss', q'.1 = .string nm e' ss') ∨ q'.1 = (if nm then .colon else .after)) := by
  unfold aString at h
  cases ss with
  | plain =>
    simp only at h
    split at h
    · cases h; exact ⟨rfl, .inr rfl⟩
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    split at h
    · cases h
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    · cases h
  | escape =>
    simp only at h
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    · cases h
  | hex n =>
    simp only at h
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    · cases h
  | utf8 n lo hi =>
    simp only at h
    split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    · cases h

theorem astep_noNum {q q' : Q} {b : UInt8} (hq : NoNum q) (h : astep q b = some q') : NoNum q' := by
  obtain ⟨c, st⟩ := q
  obtain ⟨hl, hn⟩ := hq
  simp only at hl hn
  by_cases hs : ∃ nm e ss, c = .string nm e ss
  · obtain ⟨nm, e, ss, rfl⟩ := hs
    simp only [astep] at h
    obtain ⟨h2, h1⟩ := aString_shape h
    refine ⟨?_, fun h0 => ?_⟩
    · rcases h1 with ⟨e', ss', h1⟩ | h1 <;> rw [h1]
      · exact fun _ h => by cases h
      · cases nm <;> exact fun _ h => by cases h
    · rw [h2] at h0
      rcases hn h0 with h | ⟨l, h⟩ | ⟨e', ss', h⟩
      · cases h
      · cases h
      · simp only [Control.string.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        rcases h1 with ⟨e', ss', h1⟩ | h1
        · exact .inr (.inr ⟨e', ss', h1⟩)
        · exact .inl h1
  · have hns : NotStr c := fun nm e ss h => hs ⟨nm, e, ss, h⟩
    -- at the root, only `after` and a literal are outside a string
    have hroot : st = [] → (c = .after ∨ ∃ l, c = .literal l) := fun h0 => by
      rcases hn h0 with h | h | ⟨e, ss, h⟩
      · exact .inl h
      · exact .inr h
      · exact absurd ⟨false, e, ss, h⟩ hs
    rcases astep_class hns hl h with ⟨hb, h2, nm, h1⟩ | ⟨-, h2, h1⟩ | ⟨-, h2, h1⟩ | ⟨x, hx, -, h1⟩ |
        ⟨-, -, -, -, -, h2, h3, h4⟩
    · refine ⟨(by rw [h1]; exact fun _ h => by cases h), fun h0 => ?_⟩
      rw [h2] at h0
      subst hb h0
      rcases hroot rfl with rfl | ⟨l, rfl⟩
      · simp [astep, aAfter, isWs] at h
      · rcases l with _ | ⟨x, r⟩
        · simp [astep] at h
        · have := hl _ rfl x (List.mem_cons_self ..)
          simp only [astep] at h
          split at h
          · rename_i hx; subst hx; exact absurd this (by decide)
          · cases h
    · exact ⟨(by rw [h1]; exact fun _ h => by cases h), by rw [h2]; simp only [reduceCtorEq, Bool.exists_bool, false_implies]⟩
    · exact ⟨(by rw [h1]; exact fun _ h => by cases h), by rw [h2]; simp only [reduceCtorEq, Bool.exists_bool, false_implies]⟩
    · exact ⟨(by rw [h1]; exact fun _ h => by cases h), fun _ => .inl h1⟩
    · refine ⟨h4, fun h0 => ?_⟩
      rw [h2] at h0
      subst h0
      obtain ⟨c', st'⟩ := q'
      simp only at h2; subst h2
      rcases hroot rfl with rfl | ⟨l, rfl⟩
      · simp only [astep] at h
        rcases aAfter_some h with ⟨-, h⟩ | ⟨x, r, h, -⟩
        · simp only [Prod.mk.injEq] at h; exact .inl h.1
        · cases h
      · rcases l with _ | ⟨x, r⟩
        · simp [astep] at h
        · simp only [astep] at h
          split at h
          · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
            · exact .inl rfl
            · exact .inr (.inl ⟨_, rfl⟩)
          · cases h

theorem afold_noNum : ∀ {l : List UInt8} {q q' : Q}, NoNum q → afold l q = some q' → NoNum q'
  | [], _, _, hq, h => by cases h; exact hq
  | b :: l, q, q', hq, h => by
    simp only [afold] at h
    revert h
    cases h1 : astep q b with
    | none => intro h; cases h
    | some q1 => intro h; exact afold_noNum (astep_noNum hq h1) h

/-- A value read alone that ends in a number begins as a number. -/
theorem num_start {x0 : UInt8} {xs : List UInt8} {ns : NumberState} (hw : isWs x0 = false)
    (h : afold (x0 :: xs) (.value, []) = some (.number ns, [])) : x0 = 0x2D ∨ (0x30 ≤ x0 ∧ x0 ≤ 0x39) := by
  simp only [afold] at h
  revert h
  cases h0 : astep (.value, []) x0 with
  | none => intro h; cases h
  | some q0 =>
    intro h
    simp only [astep, hw, Bool.false_eq_true, ↓reduceIte] at h0
    by_cases hn : x0 = 0x2D ∨ (0x30 ≤ x0 ∧ x0 ≤ 0x39)
    · exact hn
    exfalso
    have hq0 : NoNum q0 := by
      rcases aValue_some h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, ⟨ns', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨(fun _ h => by cases h), (fun _ => .inr (.inr ⟨_, _, rfl⟩))⟩
      · exact ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
      · exfalso; apply hn
        unfold aValue at h0
        by_cases h1 : x0 = 0x2D
        · exact .inl h1
        by_cases h2 : x0 = 0x30
        · exact .inr ⟨by rw [h2]; decide, by rw [h2]; decide⟩
        by_cases h3 : isDigit x0 = true
        · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h3; exact .inr h3
        · simp only [h1, h2, h3] at h0; repeat' split at h0
          all_goals simp_all
      · exact ⟨(fun _ h y hy => by cases h; revert y; decide), (fun _ => .inr (.inl ⟨_, rfl⟩))⟩
      · exact ⟨(fun _ h y hy => by cases h; revert y; decide), (fun _ => .inr (.inl ⟨_, rfl⟩))⟩
      · exact ⟨(fun _ h y hy => by cases h; revert y; decide), (fun _ => .inr (.inl ⟨_, rfl⟩))⟩
    obtain ⟨-, hn'⟩ := afold_noNum hq0 h
    rcases hn' rfl with h | ⟨l, h⟩ | ⟨_, _, h⟩ <;> cases h

end JsonLib.StreamMachine
