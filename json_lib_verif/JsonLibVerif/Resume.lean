/-
# The error is the one of the machine from the beginning

`parseError_eq`: where the indexer has stopped, `parseError` gives the error that the machine gives when it reads the whole text
byte by byte. So everything that is proved about the errors of the machine
holds for those of the parser.
-/
module

public import JsonLibVerif.Index
public import JsonLib.Doc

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

/-- **The error of a text that is not JSON is the error of the machine that reads it from the beginning**, at the same position. -/
theorem parseError_eq {a : ByteArray} (ha : a.size < USize.size) {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    (h : indexText a = .stopped m i t st) (offset : Nat) : ∃ j k, run a 0 .init = .error (j, k) ∧
      parseError a offset m i t st = ⟨position a offset j, convertKind a j k⟩ := by
  have e := (runFrom_eq ha i ⟨m.resume t st, t, st⟩).trans (run_stopped ha h).symm
  have none : (run a 0 .init).toOption = none := by rw [← index_eq ha, index, h]
  cases hr : run a 0 .init with
  | ok t' => rw [hr] at none; cases none
  | error x => exact ⟨x.1, x.2, rfl, by unfold parseError; rw [e, hr]⟩

end JsonLib.Internal
