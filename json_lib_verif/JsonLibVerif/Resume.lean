/-
# The error is the one of the machine from the beginning

`parseError_eq`: where the indexer has stopped, `parseError` gives the error that the machine gives when it reads the whole text
byte by byte, with the line and the column that `position` gives. So everything that is proved about the errors of the machine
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

/-- Line and column in words, counted from 0, are those of `positionFrom`. -/
theorem placeFrom_eq (i j line column : USize) (hl : line.toNat + (a.size - j.toNat) < USize.size)
    (hc : column.toNat + (a.size - j.toNat) < USize.size) :
    ((placeFrom a i j line column).1.toNat + 1, (placeFrom a i j line column).2.toNat + 1) =
      positionFrom a i.toNat j.toNat (line.toNat + 1) (column.toNat + 1) := by
  have succ : ∀ x : USize, x.toNat + 1 < USize.size → (x + 1).toNat = x.toNat + 1 := by
    intro x h; rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt h
  fun_induction placeFrom a i j line column with
  | case1 j line column h hi b hb ih =>
    have h1 := toNat_succ h
    have h2 := lt_size h
    have h3 := succ line (by omega)
    rw [ih (by omega) (by rw [USize.toNat_zero]; omega), h1, h3]
    conv => rhs; rw [positionFrom, dite_eq_left h2, ite_eq_left (USize.lt_iff_toNat_lt.1 hi)]
    exact (ite_eq_left hb).symm
  | case2 j line column h hi b hb ih =>
    have h1 := toNat_succ h
    have h2 := lt_size h
    have h3 := succ column (by omega)
    have ih := ih (by omega) (by split <;> omega)
    refine ih.trans ?_
    conv => rhs; rw [positionFrom, dite_eq_left h2, ite_eq_left (USize.lt_iff_toNat_lt.1 hi)]
    refine Eq.trans ?_ (ite_eq_right hb).symm
    have e : (if b &&& 0xC0 = 0x80 then column else column + 1).toNat + 1 =
        if b &&& 0xC0 = 0x80 then column.toNat + 1 else column.toNat + 1 + 1 := by split <;> simp only [h3]
    rw [h1]; exact congrArg (positionFrom a i.toNat (j.toNat + 1) (line.toNat + 1)) e
  | case3 j line column h hi =>
    rw [positionFrom, dite_eq_left (lt_size h), ite_eq_right (fun h' => hi (USize.lt_iff_toNat_lt.2 h'))]
  | case4 j line column h =>
    rw [positionFrom, dite_eq_right (Nat.not_lt.2 (size_le ha h))]

end

/-- An error is at a byte of the text or at its end. -/
theorem run_error_le {a : ByteArray} {i j : Nat} {s : State} {k : Kind} (h : run a i s = .error (j, k)) (hi : i ≤ a.size) :
    j ≤ a.size := by
  fun_induction run a i s with
  | case1 i s hi s' hs ih => exact ih h (by omega)
  | case2 i s hi k' hs => cases h; omega
  | case3 => cases h
  | case4 i s hi k' hs => cases h; omega

/-- **The error of a text that is not JSON is the error of the machine that reads it from the beginning**, at the same position. -/
theorem parseError_eq {a : ByteArray} (ha : a.size < USize.size) {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    (h : outcome a = .stopped m i t st) (offset : Nat) : ∃ j k, run a 0 .init = .error (j, k) ∧
      parseError a offset m i t st = ⟨position a offset j, convertKind a j k⟩ := by
  have agrees := outcome_agrees ha
  rw [h] at agrees
  have e := runFrom_eq ha i ⟨m.resume t st, t, st⟩
  rw [← agrees.2] at e
  cases hr : run a 0 .init with
  | ok t' => rw [hr] at agrees; cases agrees.1
  | error x =>
    obtain ⟨j, k⟩ := x
    refine ⟨j, k, rfl, ?_⟩
    have hj := run_error_le hr (Nat.zero_le _)
    have ej : j.toUSize.toNat = j := by
      simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj ha)
    rw [hr] at e
    unfold parseError
    rw [e]
    have p := placeFrom_eq ha j.toUSize 0 0 0 (by simpa using ha) (by simpa using ha)
    rw [ej] at p
    show (⟨⟨offset + j, _, _⟩, _⟩ : ParseError) = ⟨position a offset j, _⟩
    unfold position
    simp only [USize.toNat_zero, Nat.zero_add] at p
    rw [← p]

end JsonLib.Internal
