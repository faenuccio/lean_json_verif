/-
# The error is the one of the machine from the beginning

`parseError_eq`: where the indexer has stopped, `parseError` gives the error that the machine gives when it reads the whole text
byte by byte. So everything that is proved about the errors of the machine
holds for those of the parser.
-/
module

public import JsonLibVerif.Index
public import JsonLibVerif.Packed

public section

namespace JsonLib.Internal

section
variable {a : ByteArray} (ha : a.size < USize.size)
include ha

theorem run_stringSkip (nm : Bool) (i : USize) (esc : Bool) (t : Array Nat) (st : Stack) :
    run a i.toNat ⟨.string nm esc .plain, t, st⟩ =
      run a (stringSkip a i esc).1.toNat ⟨.string nm (stringSkip a i esc).2 .plain, t, st⟩ := by
  fun_induction stringSkip a i esc with
  | case1 i esc j h b hb k hk ih =>
    have n := run_not_plain nm esc i h t st
    have hb : a.uget (plainEnd a i) (lt_size h) = 0x5C := hb
    simp only [stepString, hb, ite_eq_right (show ¬ (0x5C : UInt8) = 0x22 by decide), ite_true] at n
    rw [n, (run_escape ha nm true t st).of_ne (ne_zero_of_lt hk)]
    exact ih
  | case4 i esc j h b hb h8 k hk ih =>
    have n := run_not_plain nm esc i h t st
    have hp : isPlain (a.uget (plainEnd a i) (lt_size h)) = false := plainEnd_end h
    have h8 : ¬ a.uget (plainEnd a i) (lt_size h) < 0x80 := h8
    have h1 : ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 := fun e => h8 (by rw [e]; decide)
    have h3 : ¬ a.uget (plainEnd a i) (lt_size h) < 0x20 := fun e => h8 (by
      rw [UInt8.lt_iff_toNat_lt] at e ⊢; exact Nat.lt_trans e (by decide))
    simp only [stepString, ite_eq_right h1, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x5C from hb), hp,
      Bool.false_eq_true, ite_false, ite_eq_right h3] at n
    rw [n]
    exact (run_utf8End ha _ _ (ne_zero_of_lt hk) nm esc t st _).trans ih
  | _ => exact run_plain nm _ _ t st

theorem run_skip (i : USize) (s : State) : run a i.toNat s = run a (skip a i s).1.toNat (skip a i s).2 := by
  unfold skip
  split
  · exact run_stringSkip ha ..
  · exact run_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h]) i
  · exact run_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h]) i
  · exact run_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h]) i
  · rfl
  · rfl
  · rfl
  · next c t st _ _ _ _ h1 h2 h3 =>
    apply run_skipWs
    intro i b h
    cases c with
    | string => exact (h1 _ _ _ rfl).elim
    | number => exact (h2 _ rfl).elim
    | literal => exact (h3 _ rfl).elim
    | _ => simp [step, stepAfter, h]

/-- The machine that jumps computes what `run` computes. -/
theorem runFrom_eq (i : USize) (s : State) : runFrom a i s = run a i.toNat s := by
  fun_induction runFrom a i s with
  | case1 i s p h s' hs ih => rw [run_skip ha, run_uget h, hs]; exact ih
  | case2 i s p h k hs => rw [run_skip ha, run_uget h, hs]
  | case3 i s p h t hs => rw [run_skip ha, run_ge (size_le ha h), hs]
  | case4 i s p h k hs => rw [run_skip ha, run_ge (size_le ha h), hs]

end

/-! ## An error does not depend on the index -/

/-- The same arrays and objects are open, whatever the positions of their entries. -/
@[expose] def Alike : Stack → Stack → Prop
  | .nil, .nil => True
  | .array _ st, .array _ st' => Alike st st'
  | .object _ st, .object _ st' => Alike st st'
  | _, _ => False

theorem Alike.refl : ∀ st : Stack, Alike st st
  | .nil => trivial
  | .array _ st => Alike.refl st
  | .object _ st => Alike.refl st

theorem Alike.double : ∀ st : Stack, Alike (double st) st
  | .nil => trivial
  | .array _ st => Alike.double st
  | .object _ st => Alike.double st

/-- The same error, or none on both sides. -/
@[expose] def SameError {ε α β : Type} (r : α → β → Prop) : Except ε α → Except ε β → Prop
  | .ok x, .ok y => r x y
  | .error e, .error e' => e = e'
  | _, _ => False

/-- The machine expects the same in both states. -/
@[expose] def SameControl (s s' : State) : Prop := s.control = s'.control ∧ Alike s.stack s'.stack

theorem stepAfter_alike (b : UInt8) (t t' : Array Nat) {st st' : Stack} (h : Alike st st') :
    SameError SameControl (stepAfter b t st) (stepAfter b t' st') := by
  unfold stepAfter
  cases st <;> cases st' <;> first | exact h.elim | skip
  all_goals
    simp only
    repeat' split
    all_goals first | rfl | exact ⟨rfl, h⟩

theorem stepValue_alike (i : Nat) (b : UInt8) (x : Expected) (t t' : Array Nat) {st st' : Stack} (h : Alike st st') :
    SameError SameControl (stepValue i b x t st) (stepValue i b x t' st') := by
  unfold stepValue
  repeat' split
  all_goals first | rfl | exact ⟨rfl, h⟩

theorem stepString_alike (i : Nat) (b : UInt8) (nm esc : Bool) (s : StringState) (t t' : Array Nat) {st st' : Stack}
    (h : Alike st st') : SameError SameControl (stepString i b nm esc s t st) (stepString i b nm esc s t' st') := by
  unfold stepString
  repeat' split
  all_goals first | rfl | exact ⟨rfl, h⟩

theorem step_alike (i : Nat) (b : UInt8) (c : Control) (t t' : Array Nat) {st st' : Stack} (h : Alike st st') :
    SameError SameControl (step i b ⟨c, t, st⟩) (step i b ⟨c, t', st'⟩) := by
  cases c with
  | string nm esc s => exact stepString_alike i b nm esc s t t' h
  | after => exact stepAfter_alike b t t' h
  | number s =>
    simp only [step]
    cases s.step b with
    | some s' => exact ⟨rfl, h⟩
    | none => simp only; split <;> first | rfl | exact stepAfter_alike b _ _ h
  | literal r =>
    cases r with
    | nil => rfl
    | cons x r => simp only [step]; repeat' split
                  all_goals first | rfl | exact ⟨rfl, h⟩
  | _ =>
    simp only [step]
    repeat' split
    all_goals first | rfl | exact ⟨rfl, h⟩ | exact stepAfter_alike b _ _ h | exact stepValue_alike i b _ _ _ h

theorem finish_alike (i : Nat) (c : Control) (t t' : Array Nat) {st st' : Stack} (h : Alike st st') :
    SameError (fun _ _ => True) (finish i ⟨c, t, st⟩) (finish i ⟨c, t', st'⟩) := by
  cases st <;> cases st' <;> first | exact h.elim | skip
  all_goals
    cases c <;> simp only [finish]
    all_goals first | rfl | trivial | (split <;> first | rfl | trivial)

/-- With another index, and the same arrays and objects open, the machine gives the same error. -/
theorem run_alike (a : ByteArray) : ∀ (n i : Nat) (c : Control) (t t' : Array Nat) {st st' : Stack}, a.size - i ≤ n →
    Alike st st' → SameError (fun _ _ => True) (run a i ⟨c, t, st⟩) (run a i ⟨c, t', st'⟩) := by
  intro n
  induction n with
  | zero =>
    intro i c t t' st st' hn h
    have := finish_alike i c t t' h
    rw [run_ge (by omega), run_ge (by omega)]
    revert this
    cases finish i ⟨c, t, st⟩ <;> cases finish i ⟨c, t', st'⟩ <;> intro this <;> first | trivial | exact this.elim | exact congrArg _ this
  | succ n ih =>
    intro i c t t' st st' hn h
    by_cases hi : i < a.size
    · have := step_alike i a[i] c t t' h
      rw [run_lt hi, run_lt hi]
      revert this
      cases step i a[i] ⟨c, t, st⟩ <;> cases step i a[i] ⟨c, t', st'⟩ <;> intro this
      · exact congrArg _ this
      · exact this.elim
      · exact this.elim
      · next s s' =>
        obtain ⟨c, t, st⟩ := s
        obtain ⟨c', t', st'⟩ := s'
        obtain ⟨rfl, h⟩ := this
        exact ih (i + 1) c t t' (by omega) h
    · exact ih i c t t' (by omega) h

/-- **The error of a text that is not JSON is the error of the machine that reads it from the beginning**, at the same position. -/
theorem parseError_eq {a : ByteArray} (ha : a.size < USize.size) {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    (h : indexText a = .stopped m i t st) (offset : Nat) : ∃ j k, run a 0 .init = .error (j, k) ∧
      parseError a offset m i t st = ⟨position a offset j, convertKind a j k⟩ := by
  have agrees := indexText_agrees ha
  rw [h] at agrees
  have e := runFrom_eq ha i ⟨m.resume t st, #[], st⟩
  have alike := run_alike a _ i.toNat (m.resume t st) (unpack t) #[] (Nat.le_refl _) (Alike.double st)
  rw [← agrees.2, ← e] at alike
  cases hr : run a 0 .init with
  | ok t' => rw [hr] at agrees; cases agrees.1
  | error x =>
    rw [hr] at alike
    refine ⟨x.1, x.2, rfl, ?_⟩
    unfold parseError
    cases hf : runFrom a i ⟨m.resume t st, #[], st⟩ with
    | ok _ => rw [hf] at alike; exact alike.elim
    | error y => rw [hf] at alike; cases (show x = y from alike); rfl

end JsonLib.Internal
