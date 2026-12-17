/-
# The fast indexer computes the index of the machine

`index_eq`: for a text shorter than `USize.size`, `index a` is what the machine computes, with one number for
each entry and errors forgotten. `run_stopped`: where the indexer stops, the machine can go on, and gives the error
that it gives from the beginning. For each kind of token a lemma says that the machine, started inside the token,
arrives where the function of the indexer says; the theorem is an induction on the number of bytes left.
-/
module

public import JsonLib.Internal.Resume
public import JsonLibVerif.Packed

public section

namespace JsonLib.Internal

/-- What the machine computes from a position, without the error. -/
@[expose] def result (a : ByteArray) (i : Nat) (s : State) : Option (Array Nat) := (run a i s).toOption

theorem run_lt {a : ByteArray} {i : Nat} (h : i < a.size) (s : State) :
    run a i s = match step i a[i] s with | .ok s' => run a (i + 1) s' | .error k => .error (i, k) := by
  rw [run, dite_eq_left h]
  cases step i a[i] s <;> rfl

theorem run_ge {a : ByteArray} {i : Nat} (h : a.size ≤ i) (s : State) :
    run a i s = match finish i s with | .ok t => .ok t | .error k => .error (i, k) := by
  rw [run, dite_eq_right (Nat.not_lt.2 h)]
  cases finish i s <;> rfl

theorem result_lt {a : ByteArray} {i : Nat} (h : i < a.size) (s : State) :
    result a i s = match step i a[i] s with | .ok s' => result a (i + 1) s' | .error _ => none := by
  rw [result, run_lt h]
  cases step i a[i] s <;> rfl

theorem result_ge {a : ByteArray} {i : Nat} (h : a.size ≤ i) (s : State) :
    result a i s = (finish i s).toOption := by
  rw [result, run_ge h]
  cases finish i s <;> rfl

/-- `x` is what the machine computes from inside a token. If the token ends at `e`, this is `y`, what it computes from the end on; if
it is not correct, `e = 0`, and `x` is an error. -/
@[expose] def Ends (x : Except (Nat × Kind) (Array Nat)) (e : USize) (y : Except (Nat × Kind) (Array Nat)) : Prop :=
  if e = 0 then x.toOption = none else x = y

theorem Ends.error {x y : Except (Nat × Kind) (Array Nat)} (h : x.toOption = none) : Ends x 0 y := by
  rw [Ends, ite_eq_left rfl]; exact h

theorem Ends.eq {x y : Except (Nat × Kind) (Array Nat)} {e : USize} (he : e ≠ 0) (h : x = y) : Ends x e y := by
  rw [Ends, ite_eq_right he]; exact h

theorem Ends.of_ne {x y : Except (Nat × Kind) (Array Nat)} {e : USize} (h : Ends x e y) (he : e ≠ 0) : x = y := by
  rwa [Ends, ite_eq_right he] at h

theorem Ends.of_zero {x y : Except (Nat × Kind) (Array Nat)} {e : USize} (h : Ends x e y) (he : e = 0) : x.toOption = none := by
  rwa [Ends, ite_eq_left he] at h

section
variable {a : ByteArray} (ha : a.size < USize.size)
include ha

theorem usize_toNat : a.usize.toNat = a.size := by
  simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt ha

theorem size_le {i : USize} (h : ¬ i < a.usize) : a.size ≤ i.toNat := by
  rw [USize.lt_iff_toNat_lt, usize_toNat ha] at h; omega

omit ha in
/-- A step of the machine at a position of the indexer. -/
theorem run_uget {i : USize} (h : i < a.usize) (s : State) :
    run a i.toNat s = match step i.toNat (a.uget i (lt_size h)) s with
      | .ok s' => run a (i + 1).toNat s' | .error k => .error (i.toNat, k) := by
  rw [run_lt (lt_size h), toNat_succ h]; rfl

/-! ## Loops -/

omit ha in
theorem run_skipWs (s : State) (hs : ∀ i b, isWs b = true → step i b s = .ok s) (i : USize) :
    run a i.toNat s = run a (skipWs a i).toNat s := by
  fun_induction skipWs a i with
  | case1 i h hb ih => rw [run_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem skipWs_end {i : USize} (h : skipWs a i < a.usize) :
    isWs (a.uget (skipWs a i) (lt_size h)) = false := by
  fun_induction skipWs a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

omit ha in
theorem run_digitsEnd (s : State) (hs : ∀ i b, isDigit b = true → step i b s = .ok s) (i : USize) :
    run a i.toNat s = run a (digitsEnd a i).toNat s := by
  fun_induction digitsEnd a i with
  | case1 i h hb ih => rw [run_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem digitsEnd_end {i : USize} (h : digitsEnd a i < a.usize) :
    isDigit (a.uget (digitsEnd a i) (lt_size h)) = false := by
  fun_induction digitsEnd a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

omit ha in
theorem run_plainEnd (s : State) (hs : ∀ i b, isPlain b = true → step i b s = .ok s) (i : USize) :
    run a i.toNat s = run a (plainEnd a i).toNat s := by
  fun_induction plainEnd a i with
  | case1 i h hb ih => rw [run_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem plainEnd_end {i : USize} (h : plainEnd a i < a.usize) :
    isPlain (a.uget (plainEnd a i) (lt_size h)) = false := by
  fun_induction plainEnd a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

/-! ## Numbers -/

/-- The machine computes `x` from inside a number or literal that ends at `e`, or is not correct if `e = 0`. -/
@[expose] def AfterToken (a : ByteArray) (x : Except (Nat × Kind) (Array Nat)) (e : USize) (t : Array Nat) (st : Stack) : Prop :=
  Ends x e (run a e.toNat ⟨.after, t.push e.toNat, st⟩)

omit ha in
theorem ne_zero_of_lt {i e : USize} (h : i < e) : e ≠ 0 := by
  rintro rfl; exact absurd h (USize.not_lt_zero)

/-- A complete number that does not go on has ended. -/
theorem run_number_end {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) = none) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number s, t, st⟩) i t st := by
  refine .eq hi ?_
  by_cases h : i < a.usize
  · rw [run_uget h, run_uget h]
    simp only [step, hs h, hc, ite_true]
  · rw [run_ge (size_le ha h), run_ge (size_le ha h)]
    cases st <;> simp [finish, hc]

theorem run_exp {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number .exp, t, st⟩) (digitsEnd a i) t st := by
  rw [run_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h])]
  apply run_number_end ha rfl
  · have := le_digitsEnd a i
    intro h; apply hi; rw [h] at this; exact USize.toNat_inj.1 (by simpa using this)
  · intro h; simp [NumberState.step, digitsEnd_end h]

omit ha in
theorem digits1_eq {i : USize} (h : digits1 a i ≠ 0) : digits1 a i = digitsEnd a i := by
  simp only [digits1] at h ⊢
  split
  · rfl
  · next hlt => simp [hlt] at h
omit ha in
theorem digits1_end {i : USize} (h : digits1 a i ≠ 0) (h' : digits1 a i < a.usize) :
    isDigit (a.uget (digits1 a i) (lt_size h')) = false := by
  have key : ∀ (j : USize) (hj : j < a.usize), j = digitsEnd a i → isDigit (a.uget j (lt_size hj)) = false := by
    rintro _ hj rfl; exact digitsEnd_end hj
  exact key _ h' (digits1_eq h)

/-- One or more digits, after which a number is in the state `s'`. -/
theorem run_digits1 {s s' : NumberState} {i : USize} (hc : s.complete = false)
    (hd : ∀ b, isDigit b = true → s.step b = some s')
    (hn : ∀ h : i < a.usize, isDigit (a.uget i (lt_size h)) = false → s.step (a.uget i (lt_size h)) = none)
    (hd' : ∀ b, isDigit b = true → s'.step b = some s') (t : Array Nat) (st : Stack) :
    Ends (run a i.toNat ⟨.number s, t, st⟩) (digits1 a i) (run a (digits1 a i).toNat ⟨.number s', t, st⟩) := by
  unfold digits1
  by_cases h : i < a.usize
  · by_cases hb : isDigit (a.uget i (lt_size h)) = true
    · have e : digitsEnd a i = digitsEnd a (i + 1) := by rw [digitsEnd, dite_eq_left h, ite_eq_left hb]
      have hlt : i < digitsEnd a i := by
        rw [e, USize.lt_iff_toNat_lt]
        have := le_digitsEnd a (i + 1); have := toNat_succ h; omega
      simp only [hlt, ite_true]
      refine .eq (ne_zero_of_lt hlt) ?_
      rw [run_uget h]
      simp only [step, hd _ hb]
      rw [e, run_digitsEnd _ (by intro i b h; simp [step, hd' _ h])]
    · have hb : isDigit (a.uget i (lt_size h)) = false := by simpa using hb
      have e : digitsEnd a i = i := by rw [digitsEnd, dite_eq_left h, ite_eq_right (by simp [hb])]
      rw [run_uget h]
      simp only [e, USize.lt_irrefl, step, hn h hb, hc, ite_false, Bool.false_eq_true]
      exact .error rfl
  · have e : digitsEnd a i = i := by rw [digitsEnd, dite_eq_right h]
    rw [run_ge (size_le ha h)]
    simp only [e, USize.lt_irrefl, finish, hc, ite_false, Bool.false_eq_true]
    exact .error rfl

theorem run_exponentEnd (i : USize) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number .e, t, st⟩) (exponentEnd a i) t st := by
  have key : ∀ (s : NumberState) (i : USize), s.complete = false →
      (∀ b, isDigit b = true → s.step b = some .exp) →
      (∀ h : i < a.usize, isDigit (a.uget i (lt_size h)) = false → s.step (a.uget i (lt_size h)) = none) →
      AfterToken a (run a i.toNat ⟨.number s, t, st⟩) (digits1 a i) t st := by
    intro s i hc hd hn
    have h1 := run_digits1 ha hc hd hn (s' := .exp) (by intro b h; simp [NumberState.step, h]) t st
    by_cases h : digits1 a i = 0
    · rw [h]; exact .error (h1.of_zero h)
    · rw [h1.of_ne h]
      have h2 := run_exp ha h t st
      have : digitsEnd a (digits1 a i) = digits1 a i := by
        rw [digitsEnd]
        split
        · next h' => rw [ite_eq_right (by simp [digits1_end h h'])]
        · rfl
      rwa [this] at h2
  unfold exponentEnd
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [run_uget h]
      have hb' : NumberState.step .e (a.uget i (lt_size h)) = some .sign := by
        rcases hb with hb | hb <;> rw [hb] <;> rfl
      simp only [step, hb']
      exact key .sign _ rfl (by intro b h; simp [NumberState.step, h]) (by intro _ h; simp [NumberState.step, h])
    · next hb =>
      exact key .e _ rfl (by intro b h; simp [NumberState.step, h])
        (by intro _ h; simp only [NumberState.step, h, hb, Bool.false_eq_true, ite_false])
  · rw [run_ge (size_le ha h)]
    simp only [h, dite_false]
    exact .error rfl

/-- Where a complete number may have an exponent. -/
theorem run_exponent? {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) =
      if a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45 then some .e else none)
    (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number s, t, st⟩) (exponent? a i) t st := by
  unfold exponent?
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [run_uget h]
      have hs' := hs h
      rw [ite_eq_left hb] at hs'
      simp only [step, hs']
      exact run_exponentEnd ha _ t st
    · next hb => exact run_number_end ha hc hi (by intro h; rw [hs h, ite_eq_right hb]) t st
  · simp only [h, dite_false]
    exact run_number_end ha hc hi (fun h' => absurd h' h) t st

theorem run_fraction? {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) =
      if a.uget i (lt_size h) = 0x2E then some .point
      else if a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45 then some .e else none)
    (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number s, t, st⟩) (fraction? a i) t st := by
  unfold fraction?
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [run_uget h]
      have hs' := hs h
      rw [ite_eq_left hb] at hs'
      simp only [step, hs']
      have h1 := run_digits1 ha (s := .point) (s' := .frac) (i := i + 1) rfl (by intro b h; simp [NumberState.step, h])
        (by intro _ h; simp [NumberState.step, h]) (by intro b h; simp [NumberState.step, h]) t st
      by_cases h0 : digits1 a (i + 1) = 0
      · rw [ite_eq_left h0]; exact .error (h1.of_zero h0)
      · rw [h1.of_ne h0, ite_eq_right h0]
        apply run_exponent? ha rfl h0
        intro h'
        have := digits1_end h0 h'
        simp [NumberState.step, this]
    · next hb => exact run_exponent? ha hc hi (by intro h; rw [hs h, ite_eq_right hb]) t st
  · simp only [h, dite_false]
    exact run_number_end ha hc hi (fun h' => absurd h' h) t st

omit ha in
theorem succ_ne_zero {i : USize} (h : i < a.usize) : i + 1 ≠ 0 := by
  intro e; have := toNat_succ h; rw [e] at this; simp at this

theorem run_zero {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number .zero, t, st⟩) (fraction? a i) t st :=
  run_fraction? ha rfl hi (by intro h; rfl) t st

theorem run_int {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number .int, t, st⟩) (fraction? a (digitsEnd a i)) t st := by
  rw [run_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h])]
  apply run_fraction? ha rfl
  · have := le_digitsEnd a i
    intro h; apply hi; rw [h] at this; exact USize.toNat_inj.1 (by simpa using this)
  · intro h; simp [NumberState.step, digitsEnd_end h]

theorem run_minus (i : USize) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.number .minus, t, st⟩) (integerEnd a i) t st := by
  unfold integerEnd
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    rw [run_uget h]
    generalize a.uget i (lt_size h) = b
    by_cases hb : b = 0x30
    · simp only [step, NumberState.step, hb, ite_true]; exact run_zero ha (succ_ne_zero h) t st
    · by_cases hd : isDigit b = true
      · simp only [step, NumberState.step, hb, hd, ite_true, ite_false]
        exact run_int ha (succ_ne_zero h) t st
      · simp only [step, NumberState.step, hb, hd, NumberState.complete, ite_false, Bool.false_eq_true]; exact .error rfl
  · rw [run_ge (size_le ha h)]
    simp only [h, dite_false]
    exact .error rfl

/-! ## Literals -/

theorem run_literal (x : UInt8) (r : List UInt8) (i : USize) (t : Array Nat) (st : Stack) :
    AfterToken a (run a i.toNat ⟨.literal (x :: r), t, st⟩) (literalEnd a i (x :: r)) t st := by
  induction r generalizing x i with
  | nil =>
    unfold literalEnd
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step, literalEnd]
      by_cases hb : a.uget i (lt_size h) = x
      · simp only [hb, ite_true]; exact .eq (succ_ne_zero h) (by rw [toNat_succ h])
      · simp only [hb, ite_false]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl
  | cons y r ih =>
    rw [literalEnd]
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step]
      by_cases hb : a.uget i (lt_size h) = x
      · simp only [hb, reduceCtorEq, ite_true, ite_false]; exact ih y (i + 1)
      · simp only [hb, ite_false]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl

/-! ## Strings -/

/-- The machine computes `x` from inside an escape or a UTF-8 sequence that ends at `e`, or is not correct if `e = 0`. -/
@[expose] def InsideString (a : ByteArray) (x : Except (Nat × Kind) (Array Nat)) (e : USize) (nm esc : Bool) (t : Array Nat)
    (st : Stack) : Prop :=
  Ends x e (run a e.toNat ⟨.string nm esc .plain, t, st⟩)

theorem run_hex (n : Nat) {i : USize} (nm esc : Bool) (t : Array Nat) (st : Stack) :
    InsideString a (run a i.toNat ⟨.string nm esc (.hex n), t, st⟩) (hexEnd a i (n + 1)) nm esc t st := by
  induction n generalizing i with
  | zero =>
    rw [hexEnd]
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step, stepString, hexEnd]
      by_cases hb : isHex (a.uget i (lt_size h)) = true
      · simp only [hb, ite_true]; exact .eq (succ_ne_zero h) rfl
      · simp only [hb, ite_false, Bool.false_eq_true]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl
  | succ n ih =>
    rw [hexEnd]
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : isHex (a.uget i (lt_size h)) = true
      · simp only [hb, ite_true]; exact ih
      · simp only [hb, ite_false, Bool.false_eq_true]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl

theorem run_escape {i : USize} (nm esc : Bool) (t : Array Nat) (st : Stack) :
    InsideString a (run a i.toNat ⟨.string nm esc .escape, t, st⟩) (escapeEnd a i) nm esc t st := by
  unfold escapeEnd
  by_cases h : i < a.usize
  · rw [run_uget h]
    simp only [h, dite_true, step, stepString]
    by_cases hb : isSimpleEscape (a.uget i (lt_size h)) = true
    · simp only [hb, ite_true]; exact .eq (succ_ne_zero h) rfl
    · by_cases hu : a.uget i (lt_size h) = 0x75
      · rw [ite_eq_right hb, ite_eq_left hu, ite_eq_right hb, ite_eq_left hu]; exact run_hex ha 3 nm esc t st
      · simp only [hb, hu, ite_false, Bool.false_eq_true]; exact .error rfl
  · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl

theorem run_utf8Rest (n : Nat) {i : USize} (lo hi : UInt8) (nm esc : Bool) (t : Array Nat) (st : Stack) :
    InsideString a (run a i.toNat ⟨.string nm esc (.utf8 n lo hi), t, st⟩) (utf8Rest a i lo hi n) nm esc t st := by
  induction n generalizing i lo hi with
  | zero =>
    rw [utf8Rest]
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi
      · simp only [hb, and_self, ite_true]; exact .eq (succ_ne_zero h) rfl
      · simp only [hb, ite_false]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl
  | succ n ih =>
    rw [utf8Rest]
    by_cases h : i < a.usize
    · rw [run_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi
      · simp only [hb, and_self, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact ih 0x80 0xBF
      · simp only [hb, ite_false]; exact .error rfl
    · rw [run_ge (size_le ha h)]; simp only [h, dite_false]; exact .error rfl

/-! ## Progress -/

/-- `e` is 0 or a later position. -/
@[expose] def Later (a : ByteArray) (i e : USize) : Prop := e = 0 ∨ i.toNat < e.toNat ∧ e.toNat ≤ a.size

omit ha in
theorem Later.trans {i j e : USize} (h : i.toNat ≤ j.toNat) (h' : Later a j e) : Later a i e :=
  h'.imp id (fun h' => ⟨by omega, h'.2⟩)
omit ha in
theorem Later.succ {i : USize} (h : i < a.usize) : Later a i (i + 1) := by
  have := toNat_succ h; have := lt_size h; exact .inr (by omega)
omit ha in
theorem Later.next {i e : USize} (h : i < a.usize) (h' : Later a (i + 1) e) : Later a i e :=
  h'.trans (by have := toNat_succ h; omega)
omit ha in
theorem Later.zero (i : USize) : Later a i 0 := .inl rfl

omit ha in
theorem later_hexEnd : ∀ (n : Nat) {i : USize}, Later a i (hexEnd a i (n + 1))
  | 0, i => by
    simp only [hexEnd]
    split
    · next h => split <;> first | exact .succ h | exact .zero _
    · exact .zero _
  | n + 1, i => by
    rw [hexEnd]
    split
    · next h => split <;> first | exact .next h (later_hexEnd n) | exact .zero _
    · exact .zero _
omit ha in
theorem later_escapeEnd (i : USize) : Later a i (escapeEnd a i) := by
  unfold escapeEnd
  split
  · next h =>
    dsimp only; split
    · exact .succ h
    · split <;> first | exact .next h (later_hexEnd 3) | exact .zero _
  · exact .zero _
omit ha in
theorem later_utf8Rest (n : Nat) {i : USize} (lo hi : UInt8) : Later a i (utf8Rest a i lo hi n) := by
  induction n generalizing i lo hi with
  | zero =>
    rw [utf8Rest]; split
    · next h => dsimp only; split <;> first | exact .succ h | exact .zero _
    · exact .zero _
  | succ n ih =>
    rw [utf8Rest]; split
    · next h => dsimp only; split <;> first | exact .next h (ih _ _) | exact .zero _
    · exact .zero _
omit ha in
theorem later_literalEnd (x : UInt8) (r : List UInt8) (i : USize) : Later a i (literalEnd a i (x :: r)) := by
  induction r generalizing x i with
  | nil =>
    simp only [literalEnd]; split
    · next h => split <;> first | exact .succ h | exact .zero _
    · exact .zero _
  | cons y r ih =>
    rw [literalEnd]; split
    · next h => split <;> first | exact .next h (ih _ _) | exact .zero _
    · exact .zero _

omit ha in
theorem digitsEnd_le (i : USize) (h : i.toNat ≤ a.size) : (digitsEnd a i).toNat ≤ a.size := by
  fun_induction digitsEnd a i with
  | case1 i h' _ ih => have := lt_size h'; exact ih (by rw [toNat_succ h']; omega)
  | _ => exact h
omit ha in
theorem later_digits1 (i : USize) (h : i.toNat ≤ a.size) : Later a i (digits1 a i) := by
  unfold digits1; dsimp only; split
  · next hlt => exact .inr ⟨USize.lt_iff_toNat_lt.1 hlt, digitsEnd_le i h⟩
  · exact .zero _
omit ha in
theorem succ_le {i : USize} (h : i < a.usize) : (i + 1).toNat ≤ a.size := by
  have := toNat_succ h; have := lt_size h; omega
omit ha in
theorem later_exponentEnd (i : USize) : Later a i (exponentEnd a i) := by
  unfold exponentEnd; split
  · next h =>
    dsimp only; split
    · exact .next h (later_digits1 _ (succ_le h))
    · exact later_digits1 _ (Nat.le_of_lt (lt_size h))
  · exact .zero _
omit ha in
theorem later_exponent? {i j : USize} (h : i.toNat < j.toNat ∧ j.toNat ≤ a.size) :
    Later a i (exponent? a j) := by
  unfold exponent?; split
  · next hj =>
    dsimp only; split
    · exact .trans (by have := toNat_succ hj; omega) (later_exponentEnd _)
    · exact .inr h
  · exact .inr h
omit ha in
theorem later_fraction? {i j : USize} (h : i.toNat < j.toNat ∧ j.toNat ≤ a.size) :
    Later a i (fraction? a j) := by
  unfold fraction?; split
  · next hj =>
    dsimp only; split
    · rcases later_digits1 _ (succ_le hj) with h' | h'
      · simp [h', Later]
      · split
        · exact .zero _
        · exact later_exponent? (by have := toNat_succ hj; omega)
    · exact later_exponent? h
  · exact .inr h
omit ha in
theorem later_integerEnd (i : USize) : Later a i (integerEnd a i) := by
  unfold integerEnd; split
  · next h =>
    have h1 := toNat_succ h
    have h2 := succ_le h
    dsimp only; split
    · exact later_fraction? (by omega)
    · split
      · have := le_digitsEnd a (i + 1)
        have := digitsEnd_le _ h2
        exact later_fraction? (by omega)
      · exact .zero _
  · exact .zero _

/-! ## A whole string -/

omit ha in
theorem later_utf8End (i : USize) (b : UInt8) : Later a i (utf8End a i b) := by
  unfold utf8End; split
  · exact later_utf8Rest _ _ _
  · exact .zero _

omit ha in
theorem ite_later {α : Type} {i j e : USize} (hj : i.toNat ≤ j.toNat) (h : Later a j e) (x : α) (f : α) :
    (if i < e then x else f) = if e = 0 then f else x := by
  rcases h with rfl | h
  · simp [USize.not_lt_zero]
  · have : i < e := USize.lt_iff_toNat_lt.2 (by omega)
    simp only [this, ite_true, ne_zero_of_lt this, ite_false]

omit ha in
/-- `v` is 0 or describes the end of a string. -/
theorem stringEnd_le (i : USize) (esc : Bool) :
    stringEnd a i esc = 0 ∨ i.toNat < stringEnd a i esc / 2 ∧ stringEnd a i esc / 2 ≤ a.size := by
  fun_induction stringEnd a i esc with
  | case1 i esc j h b hb =>
    have h0 : i.toNat ≤ j.toNat := le_plainEnd a i
    have := toNat_succ h
    have := lt_size h
    have := Bool.toNat_lt esc
    exact .inr (by omega)
  | case2 i esc j h b _ _ k hk ih => have := USize.lt_iff_toNat_lt.1 hk; omega
  | case5 i esc j h b _ _ _ k hk ih => have := USize.lt_iff_toNat_lt.1 hk; omega
  | _ => exact .inl rfl

omit ha in
theorem zero_of_not_lt {i j e : USize} (hj : i.toNat ≤ j.toNat) (h : Later a j e) (hn : ¬ i < e) : e = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (USize.lt_iff_toNat_lt.2 (by omega)) hn

/-- A correct sequence of two to four bytes, of which the first, `b`, has been read. -/
theorem run_utf8End (i : USize) (b : UInt8) (h : utf8End a i b ≠ 0) (nm esc : Bool) (t : Array Nat) (st : Stack) (n : Nat) :
    (match (match utf8Lead b with
        | some s' => .ok ⟨.string nm esc s', t, st⟩
        | none => .error .invalidUtf8 : Except Kind State) with
      | .ok s' => run a i.toNat s'
      | .error k => .error (n, k)) = run a (utf8End a i b).toNat ⟨.string nm esc .plain, t, st⟩ := by
  unfold utf8End at h ⊢
  cases hl : utf8Lead b with
  | none => simp [hl] at h
  | some s' =>
    cases s' <;> simp only [hl, ne_eq, not_true_eq_false] at h ⊢
    exact (run_utf8Rest ha _ _ _ nm esc t st).of_ne h

theorem run_utf8End_zero (i : USize) (b : UInt8) (h : utf8End a i b = 0) (nm esc : Bool) (t : Array Nat) (st : Stack)
    (n : Nat) :
    (match (match utf8Lead b with
        | some s' => .ok ⟨.string nm esc s', t, st⟩
        | none => .error .invalidUtf8 : Except Kind State) with
      | .ok s' => run a i.toNat s'
      | .error k => .error (n, k)).toOption = none := by
  unfold utf8End at h
  cases hl : utf8Lead b with
  | none => rfl
  | some s' =>
    have hs : ∃ n lo hi, s' = .utf8 n lo hi := by
      unfold utf8Lead at hl
      repeat' split at hl
      all_goals first | (cases hl; exact ⟨_, _, _, rfl⟩) | cases hl
    obtain ⟨n, lo, hi, rfl⟩ := hs
    simp only [hl] at h ⊢
    exact (run_utf8Rest ha _ _ _ nm esc t st).of_zero h

omit ha in
theorem run_plain (nm esc : Bool) (i : USize) (t : Array Nat) (st : Stack) :
    run a i.toNat ⟨.string nm esc .plain, t, st⟩ = run a (plainEnd a i).toNat ⟨.string nm esc .plain, t, st⟩ := by
  apply run_plainEnd
  intro i b h
  have h1 : b ≠ 0x22 := by rintro rfl; simp [isPlain] at h
  have h2 : b ≠ 0x5C := by rintro rfl; simp [isPlain] at h
  simp [step, stepString, h, h1, h2]

omit ha in
/-- The first byte of a string that does not stand for itself. -/
theorem run_not_plain (nm esc : Bool) (i : USize) (h : plainEnd a i < a.usize) (t : Array Nat) (st : Stack) :
    run a i.toNat ⟨.string nm esc .plain, t, st⟩ =
      match stepString (plainEnd a i).toNat (a.uget (plainEnd a i) (lt_size h)) nm esc .plain t st with
      | .ok s' => run a (plainEnd a i + 1).toNat s'
      | .error k => .error ((plainEnd a i).toNat, k) := by
  rw [run_plain, run_uget h]; rfl

/-- If the string ends, `stringEnd a i esc` is its second number in the index, and half of it the position after it. -/
theorem run_stringEnd (nm : Bool) (i : USize) (esc : Bool) (t : Array Nat) (st : Stack) :
    if stringEnd a i esc = 0 then (run a i.toNat ⟨.string nm esc .plain, t, st⟩).toOption = none
    else run a i.toNat ⟨.string nm esc .plain, t, st⟩ =
      run a (stringEnd a i esc / 2) ⟨if nm then .colon else .after, t.push (stringEnd a i esc), st⟩ := by
  fun_induction stringEnd a i esc with
  | case1 i esc j h b hb =>
    have e : (2 * (j + 1).toNat + esc.toNat) / 2 = (j + 1).toNat := by have := Bool.toNat_lt esc; omega
    have n := run_not_plain nm esc i h t st
    simp only [stepString, show a.uget (plainEnd a i) (lt_size h) = 0x22 from hb, ite_true] at n
    rw [e, ite_eq_right (by have := toNat_succ h; omega), toNat_succ h, n, toNat_succ h]
  | case2 i esc j h b h1 hb k hk ih =>
    have n := run_not_plain nm esc i h t st
    simp only [stepString, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 from h1),
      ite_eq_left (show a.uget (plainEnd a i) (lt_size h) = 0x5C from hb)] at n
    rw [n, (run_escape ha nm true t st).of_ne (ne_zero_of_lt hk)]
    exact ih
  | case3 i esc j h b h1 hb k hk =>
    have hk0 := zero_of_not_lt (le_plainEnd a i) (.next h (later_escapeEnd (a := a) (j + 1))) hk
    have n := run_not_plain nm esc i h t st
    simp only [stepString, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 from h1),
      ite_eq_left (show a.uget (plainEnd a i) (lt_size h) = 0x5C from hb)] at n
    rw [n, ite_eq_left rfl]; exact (run_escape ha nm true t st).of_zero hk0
  | case4 i esc j h b h1 h2 hb =>
    have hp : isPlain (a.uget (plainEnd a i) (lt_size h)) = false := plainEnd_end h
    have n := run_not_plain nm esc i h t st
    simp only [stepString, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 from h1),
      ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x5C from h2), hp, Bool.false_eq_true, ite_false,
      ite_eq_left (show a.uget (plainEnd a i) (lt_size h) < 0x20 from hb)] at n
    rw [n, ite_eq_left rfl]; rfl
  | case5 i esc j h b h1 h2 h3 k hk ih =>
    have hp : isPlain (a.uget (plainEnd a i) (lt_size h)) = false := plainEnd_end h
    have n := run_not_plain nm esc i h t st
    simp only [stepString, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 from h1),
      ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x5C from h2), hp, Bool.false_eq_true, ite_false,
      ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) < 0x20 from h3)] at n
    suffices e : run a i.toNat ⟨.string nm esc .plain, t, st⟩ = run a k.toNat ⟨.string nm esc .plain, t, st⟩ by
      rw [e]; exact ih
    rw [n]
    exact run_utf8End ha _ _ (ne_zero_of_lt hk) nm esc t st _
  | case6 i esc j h b h1 h2 h3 k hk =>
    have hp : isPlain (a.uget (plainEnd a i) (lt_size h)) = false := plainEnd_end h
    have hk0 := zero_of_not_lt (le_plainEnd a i) (.next h (later_utf8End (a := a) (j + 1) b)) hk
    have n := run_not_plain nm esc i h t st
    simp only [stepString, ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x22 from h1),
      ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) = 0x5C from h2), hp, Bool.false_eq_true, ite_false,
      ite_eq_right (show ¬ a.uget (plainEnd a i) (lt_size h) < 0x20 from h3)] at n
    rw [n, ite_eq_left rfl]
    exact run_utf8End_zero ha _ _ hk0 nm esc t st _
  | case7 i esc j h =>
    rw [run_plain, run_ge (size_le ha h), ite_eq_left rfl]; rfl

/-! ## Tokens as the indexer reads them -/

/-- The position that the indexer takes from the second number of a string. -/
theorem toNat_stringEnd (j : USize) : (stringEnd a j false / 2).toUSize.toNat = stringEnd a j false / 2 := by
  have h := stringEnd_le (a := a) j false
  have h' : stringEnd a j false / 2 < USize.size := by rcases h with e | h <;> omega
  simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt h'

theorem run_string_token (nm : Bool) (j : USize) (t : Array Nat) (st : Stack) :
    Later a j (stringEnd a j false / 2).toUSize ∧
    Ends (run a j.toNat ⟨.string nm false .plain, t, st⟩) (stringEnd a j false / 2).toUSize
      (run a (stringEnd a j false / 2).toUSize.toNat
        ⟨if nm then .colon else .after, t.push (stringEnd a j false), st⟩) := by
  have key := run_stringEnd ha nm j false t st
  have h := stringEnd_le (a := a) j false
  generalize stringEnd a j false = v at *
  rcases h with rfl | h
  · exact ⟨.zero _, .error (by rwa [ite_eq_left rfl] at key)⟩
  · have e : (v / 2).toUSize.toNat = v / 2 := by
      simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 ha)
    rw [ite_eq_right (by omega)] at key
    refine ⟨.inr (by omega), .eq ?_ (by rw [e]; exact key)⟩
    intro h0; rw [h0] at e; simp at e; omega

/-- A number whose first byte `b` is at `j`. -/
theorem run_number_token {j : USize} (h : j < a.usize) (x : Expected)
    (hb : a.uget j (lt_size h) = 0x2D ∨ isDigit (a.uget j (lt_size h)) = true) (t : Array Nat) (st : Stack) :
    ∃ s, stepValue j.toNat (a.uget j (lt_size h)) x t st = .ok s ∧
      Later a j (integerEnd a (if a.uget j (lt_size h) = 0x2D then j + 1 else j)) ∧
      AfterToken a (run a (j + 1).toNat s) (integerEnd a (if a.uget j (lt_size h) = 0x2D then j + 1 else j))
        (t.push (8 * j.toNat + kNumber)) st := by
  by_cases hm : a.uget j (lt_size h) = 0x2D
  · simp only [hm, ite_true]
    exact ⟨_, rfl, .next h (later_integerEnd _), run_minus ha _ _ _⟩
  · have hd : isDigit (a.uget j (lt_size h)) = true := hb.resolve_left hm
    rw [ite_eq_right hm]
    have hq : a.uget j (lt_size h) ≠ 0x22 := by intro e; rw [e] at hd; simp [isDigit] at hd
    have hq1 : a.uget j (lt_size h) ≠ 0x5B := by intro e; rw [e] at hd; simp [isDigit] at hd
    have hq2 : a.uget j (lt_size h) ≠ 0x7B := by intro e; rw [e] at hd; simp [isDigit] at hd
    have hl : Later a j (integerEnd a j) := later_integerEnd _
    by_cases h0 : a.uget j (lt_size h) = 0x30
    · refine ⟨⟨.number .zero, t.push (8 * j.toNat + kNumber), st⟩, ?_, hl, ?_⟩
      · unfold stepValue
        rw [ite_eq_right hq, ite_eq_right hq1, ite_eq_right hq2, ite_eq_right hm, ite_eq_left h0]
      · have e : integerEnd a j = fraction? a (j + 1) := by rw [integerEnd, dite_eq_left h]; exact ite_eq_left h0
        rw [e]; exact run_zero ha (succ_ne_zero h) _ _
    · refine ⟨⟨.number .int, t.push (8 * j.toNat + kNumber), st⟩, ?_, hl, ?_⟩
      · unfold stepValue
        rw [ite_eq_right hq, ite_eq_right hq1, ite_eq_right hq2, ite_eq_right hm, ite_eq_right h0, ite_eq_left hd]
      · have e : integerEnd a j = fraction? a (digitsEnd a (j + 1)) := by
          rw [integerEnd, dite_eq_left h]; exact (ite_eq_right h0).trans (ite_eq_left hd)
        rw [e]; exact run_int ha (succ_ne_zero h) _ _

end

/-! ## The text -/

/-- The stack of the machine: there the position of an entry counts numbers, of which an entry has two. -/
@[expose] def double : Stack → Stack
  | .nil => .nil
  | .array o st => .array (2 * o) (double st)
  | .object o st => .object (2 * o) (double st)

/-- The open arrays and objects have their entries among the first `n` of the index, each after the one around it. -/
@[expose] def Nested (t : Array Nat) : Stack → Nat → Prop
  | .nil, _ => True
  | .array o st, n => o + 1 ≤ n ∧ kindAt t o = kArray ∧ Nested t st o
  | .object o st, n => o + 1 ≤ n ∧ kindAt t o = kObject ∧ Nested t st o

theorem Nested.mono {t : Array Nat} : ∀ {st : Stack} {n m : Nat}, Nested t st n → n ≤ m → Nested t st m
  | .nil, _, _, _, _ => trivial
  | .array .., _, _, h, hm => ⟨Nat.le_trans h.1 hm, h.2⟩
  | .object .., _, _, h, hm => ⟨Nat.le_trans h.1 hm, h.2⟩

/-- Only the kinds of the first `n` entries matter. -/
theorem Nested.congr {t t' : Array Nat} : ∀ {st : Stack} {n : Nat}, Nested t st n → (∀ o < n, kindAt t' o = kindAt t o) →
    Nested t' st n
  | .nil, _, _, _ => trivial
  | .array o _, _, h, e => ⟨h.1, (e o h.1).trans h.2.1, h.2.2.congr fun p hp => e p (Nat.lt_trans hp h.1)⟩
  | .object o _, _, h, e => ⟨h.1, (e o h.1).trans h.2.1, h.2.2.congr fun p hp => e p (Nat.lt_trans hp h.1)⟩

theorem Nested.push {t : Array Nat} {st : Stack} (h : Nested t st t.size) (x : Nat) : Nested (t.push x) st t.size :=
  h.congr fun o ho => by rw [kindAt, kindAt, entryAt_push, ite_eq_right (Nat.ne_of_lt ho)]

/-- What holds whenever the indexer is called. Where a value or a name may come directly after `[` or `{`, the array or object does
not end there. Otherwise the index has grown since the innermost array or object began. -/
@[expose] def Ready (a : ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) : Prop :=
  (∃ n, n < t.size ∧ Nested t st n) ∨
  Nested t st t.size ∧ m ≠ .after ∧ ∀ h : skipWs a i < a.usize,
    (m.resume t st = .valueOrClose → a.uget (skipWs a i) (lt_size h) ≠ 0x5D) ∧
    (m.resume t st = .nameOrClose → a.uget (skipWs a i) (lt_size h) ≠ 0x7D)

theorem Ready.fits {a : ByteArray} {m : Mode} {i : USize} {t : Array Nat} {st : Stack} (h : Ready a m i t st) :
    Nested t st t.size := by
  rcases h with ⟨n, hn, h⟩ | h
  · exact h.mono (Nat.le_of_lt hn)
  · exact h.1

theorem resume_later {t : Array Nat} {st : Stack} {n : Nat} (hn : n < t.size) (h : Nested t st n) (m : Mode) :
    m.resume t st = match m with | .value => .value | .name => .name | .after => .after := by
  cases m <;> cases st <;> simp only [Mode.resume] <;> (rw [ite_eq_right (by have := h.1; omega)])

theorem resume_value (t : Array Nat) (st : Stack) :
    Mode.resume .value t st = .value ∨ Mode.resume .value t st = .valueOrClose := by
  unfold Mode.resume; split <;> (try split) <;> simp_all

theorem resume_name (t : Array Nat) (st : Stack) :
    Mode.resume .name t st = .name ∨ Mode.resume .name t st = .nameOrClose := by
  unfold Mode.resume; split <;> (try split) <;> simp_all

theorem Ready.not_close {a : ByteArray} {m : Mode} {i : USize} {t : Array Nat} {st : Stack} (h : Ready a m i t st)
    (hj : skipWs a i < a.usize) :
    (m.resume t st = .valueOrClose → a.uget (skipWs a i) (lt_size hj) ≠ 0x5D) ∧
    (m.resume t st = .nameOrClose → a.uget (skipWs a i) (lt_size hj) ≠ 0x7D) := by
  rcases h with ⟨n, hn, h⟩ | h
  · rw [resume_later hn h]; cases m <;> exact ⟨nofun, nofun⟩
  · exact h.2.2 hj

theorem run_start (a : ByteArray) (m : Mode) (i : USize) (t T : Array Nat) (st S : Stack) :
    run a i.toNat ⟨m.resume t st, T, S⟩ = run a (skipWs a i).toNat ⟨m.resume t st, T, S⟩ := by
  apply run_skipWs
  intro i b h
  unfold Mode.resume
  split <;> (try split) <;> simp [step, stepAfter, h]

/-- What is known of the result `o` of the indexer, if the machine computes `x` from the same place. If the indexer stops, the
machine gives an error, and the same error if it goes on from where the indexer has stopped. -/
@[expose] def Agrees (a : ByteArray) (x : Except (Nat × Kind) (Array Nat)) : Indexed → Prop
  | .complete t => x = .ok (unpack t)
  | .stopped m i t st => x.toOption = none ∧ x = run a i.toNat ⟨m.resume t st, unpack t, double st⟩

theorem agrees_token {a : ByteArray} {x y : Except (Nat × Kind) (Array Nat)} {i j e : USize} {o : Indexed} {m : Mode}
    {t : Array Nat} {st : Stack} (hj : i.toNat ≤ j.toNat) (hl : Later a j e) (hx : Ends x e y)
    (hs : x = run a j.toNat ⟨m.resume t st, unpack t, double st⟩) (ho : i.toNat < e.toNat → j.toNat ≤ e.toNat → Agrees a y o) :
    Agrees a x (if i < e then o else .stopped m j t st) := by
  split
  · next h =>
    rw [hx.of_ne (ne_zero_of_lt h)]
    exact ho (USize.lt_iff_toNat_lt.1 h) (Nat.le_of_lt (hl.resolve_left (ne_zero_of_lt h)).1)
  · next h => exact ⟨hx.of_zero (zero_of_not_lt hj hl h), hs⟩

theorem skipWs_skipWs (a : ByteArray) (i : USize) : skipWs a (skipWs a i) = skipWs a i := by
  fun_induction skipWs a i with
  | case1 i h hb ih => exact ih
  | case2 i h hb => rw [skipWs, dite_eq_left h]; exact ite_eq_right hb
  | case3 i h => rw [skipWs, dite_eq_right h]

/-- The indexer agrees with the machine, from each place to which it comes. -/
theorem go_agrees {a : ByteArray} (ha : a.size < USize.size) (m : Mode) (i : USize) (t : Array Nat) (st : Stack)
    (hr : Ready a m i t st) : Agrees a (run a i.toNat ⟨m.resume t st, unpack t, double st⟩) (go a m i t st) := by
  induction hn : a.size - i.toNat using Nat.strongRecOn generalizing m i t st with
  | _ n ih =>
  subst hn
  have rec_ : ∀ (m : Mode) (k : USize) t st, i.toNat < k.toNat → i.toNat < a.size → Ready a m k t st →
      Agrees a (run a k.toNat ⟨m.resume t st, unpack t, double st⟩) (go a m k t st) :=
    fun m k t st hk hi hr => ih (a.size - k.toNat) (by omega) m k t st hr rfl
  have rest : ∀ (m : Mode) (k : USize) (x c v : Nat), unpack (t.push x) = ((unpack t).push c).push v → i.toNat < k.toNat →
      i.toNat < a.size → Agrees a (run a k.toNat
        ⟨match m with | .value => .value | .name => .name | .after => .after, ((unpack t).push c).push v, double st⟩)
        (go a m k (t.push x) st) := by
    intro m k x c v hx hk hi
    have h1 : t.size < (t.push x).size := by simp only [Array.size_push]; omega
    rw [← hx, ← resume_later h1 (hr.fits.push x) m]
    exact rec_ m k _ st hk hi (.inl ⟨t.size, h1, hr.fits.push x⟩)
  have closed : ∀ (k : USize) (t' : Array Nat) (st' : Stack) (n : Nat), n < t'.size → Nested t' st' n → i.toNat < k.toNat →
      i.toNat < a.size → Agrees a (run a k.toNat ⟨.after, unpack t', double st'⟩) (go a .after k t' st') :=
    fun k t' st' n h1 h2 hk hi => rec_ .after k t' st' hk hi (.inl ⟨n, h1, h2⟩)
  rw [run_start, go.eq_def]
  have h0 := le_skipWs a i
  have hc := hr.not_close
  by_cases h : skipWs a i < a.usize
  · have hw := skipWs_end h
    have h1 := toNat_succ h
    have h2 := lt_size h
    have hk := le_skipWs a (skipWs a i + 1)
    replace hc := hc h
    simp only [h, dite_true]
    generalize skipWs a i = j at *
    cases m with
    | value =>
      -- the first byte of a value, which the machine reads as `stepValue` does
      have first : ∃ x, run a j.toNat ⟨Mode.resume .value t st, unpack t, double st⟩ =
          match stepValue j.toNat (a.uget j (lt_size h)) x (unpack t) (double st) with
          | .ok s' => run a (j + 1).toNat s'
          | .error k => .error (j.toNat, k) := by
        rw [run_uget h]
        rcases resume_value t st with e | e
        · refine ⟨.value, ?_⟩
          rw [e]; simp only [step, hw, Bool.false_eq_true, ite_false]
        · refine ⟨.valueOrBracket, ?_⟩
          have := hc.1 e
          rw [e]; simp only [step, hw, this, Bool.false_eq_true, ite_false]
      obtain ⟨x, first⟩ := first
      have ok : ∀ s, stepValue j.toNat (a.uget j (lt_size h)) x (unpack t) (double st) = .ok s →
          run a j.toNat ⟨Mode.resume .value t st, unpack t, double st⟩ = run a (j + 1).toNat s := by
        intro s hs; rw [first, hs]
      generalize hR : run a j.toNat ⟨Mode.resume .value t st, unpack t, double st⟩ = R at *
      have literal : ∀ (y : UInt8) (r : List UInt8) (c : Nat) (hc : c < 8) (_ : c ≠ kString) (_ : c ≠ kArray) (_ : c ≠ kObject),
          stepValue j.toNat (a.uget j (lt_size h)) x (unpack t) (double st) =
            .ok ⟨.literal (y :: r), (unpack t).push (8 * j.toNat + c), double st⟩ →
          Agrees a R (if i < literalEnd a (j + 1) (y :: r) then
              go a .after (literalEnd a (j + 1) (y :: r)) (t.push (scalarEntry j (literalEnd a (j + 1) (y :: r)) (USize.ofNat c))) st
            else .stopped .value j t st) := by
        intro y r c hc c1 c2 c3 hs
        have ec := toNat_kind hc
        refine agrees_token h0 (.next h (later_literalEnd _ _ _)) ?_ hR.symm (fun hlt hje =>
          rest .after _ _ _ _ (unpack_scalarEntry t (by omega) (by omega) (by omega) (by omega) hje) hlt (by omega))
        rw [ok _ hs, ec]; exact run_literal ha _ _ _ _ _
      dsimp only
      generalize hb : a.uget j (lt_size h) = b at *
      by_cases b1 : b = 0x22
      · rw [ite_eq_left b1]
        have hs : stepValue j.toNat b x (unpack t) (double st) = .ok
            ⟨.string false false .plain, (unpack t).push (8 * j.toNat + kString), double st⟩ := by
          unfold stepValue; rw [ite_eq_left b1]
        have tk := run_string_token ha false (j + 1) ((unpack t).push (8 * j.toNat + kString)) (double st)
        rw [← ok _ hs] at tk
        exact agrees_token h0 (.next h tk.1) tk.2 hR.symm (fun hlt hje =>
          rest .after _ _ _ _ (unpack_stringEntry t (toNat_stringEnd ha _) hje) hlt (by omega))
      by_cases b2 : b = 0x5B
      · rw [ite_eq_right b1, ite_eq_left b2]
        have hs : stepValue j.toNat b x (unpack t) (double st) =
            .ok ⟨.valueOrClose, unpack (t.push (openEntry j 2)), double (.array t.size st)⟩ := by
          have ek : (USize.ofNat 2).toNat = kArray := toNat_kind (by decide)
          have e := unpack_openEntry t (i := j) (k := 2) (.inl ek)
          rw [e, show (USize.toNat 2) = kArray from ek, double, ← size_unpack]
          unfold stepValue; rw [ite_eq_right b1, ite_eq_left b2]
        have e := ok _ hs
        have size : (t.push (openEntry j 2)).size = t.size + 1 := by simp only [Array.size_push]
        have kind : kindAt (t.push (openEntry j 2)) t.size = kArray :=
          (kindAt_openEntry t (k := 2) (by rw [show (USize.toNat 2) = _ from toNat_kind (by decide)]; decide)).trans
              (toNat_kind (by decide))
        have nest := hr.fits.push (openEntry j 2)
        generalize t.push (openEntry j 2) = t' at *
        have hm : Mode.resume .value t' (.array t.size st) = .valueOrClose := ite_eq_left (by omega)
        rw [run_skipWs _ (by intro i b h; simp [step, h])] at e
        split
        · next h' =>
          have h3 := toNat_succ h'
          split
          · next hq =>
            have : run a (skipWs a (j + 1)).toNat ⟨.valueOrClose, unpack t', double (.array t.size st)⟩ =
                run a (skipWs a (j + 1) + 1).toNat ⟨.after, unpack (setRest t' t.size (t'.size - t.size)), double st⟩ := by
              rw [run_uget h', ← close_setRest (by omega) (.inl kind)]; simp only [step, hq, stepAfter, double]; rfl
            rw [e, this]
            exact closed _ _ _ t.size (by rw [size_setRest]; omega) (nest.congr fun _ _ => kindAt_setRest ..) (by omega) (by omega)
          · next hq =>
            rw [e, ← hm]
            refine rec_ .value _ _ _ (by omega) (by omega) (.inr ⟨⟨by omega, kind, nest⟩, nofun, fun h'' => ⟨fun _ => ?_, ?_⟩⟩)
            · have key : ∀ (k : USize) (hk : k < a.usize), k = skipWs a (j + 1) → a.uget k (lt_size hk) ≠ 0x5D := by
                rintro _ _ rfl; exact hq
              exact key _ h'' (skipWs_skipWs ..)
            · rw [hm]; nofun
        · next h' =>
          refine ⟨?_, hR.symm⟩
          rw [e, run_ge (size_le ha h')]; rfl
      by_cases b3 : b = 0x7B
      · rw [ite_eq_right b1, ite_eq_right b2, ite_eq_left b3]
        have hs : stepValue j.toNat b x (unpack t) (double st) =
            .ok ⟨.nameOrClose, unpack (t.push (openEntry j 3)), double (.object t.size st)⟩ := by
          have ek : (USize.ofNat 3).toNat = kObject := toNat_kind (by decide)
          have e := unpack_openEntry t (i := j) (k := 3) (.inr ek)
          rw [e, show (USize.toNat 3) = kObject from ek, double, ← size_unpack]
          unfold stepValue; rw [ite_eq_right b1, ite_eq_right b2, ite_eq_left b3]
        have e := ok _ hs
        have size : (t.push (openEntry j 3)).size = t.size + 1 := by simp only [Array.size_push]
        have kind : kindAt (t.push (openEntry j 3)) t.size = kObject :=
          (kindAt_openEntry t (k := 3) (by rw [show (USize.toNat 3) = _ from toNat_kind (by decide)]; decide)).trans
              (toNat_kind (by decide))
        have nest := hr.fits.push (openEntry j 3)
        generalize t.push (openEntry j 3) = t' at *
        have hm : Mode.resume .name t' (.object t.size st) = .nameOrClose := ite_eq_left (by omega)
        rw [run_skipWs _ (by intro i b h; simp [step, h])] at e
        split
        · next h' =>
          have h3 := toNat_succ h'
          split
          · next hq =>
            have : run a (skipWs a (j + 1)).toNat ⟨.nameOrClose, unpack t', double (.object t.size st)⟩ =
                run a (skipWs a (j + 1) + 1).toNat ⟨.after, unpack (setRest t' t.size (t'.size - t.size)), double st⟩ := by
              rw [run_uget h', ← close_setRest (by omega) (.inr kind)]; simp only [step, hq, stepAfter, double]; rfl
            rw [e, this]
            exact closed _ _ _ t.size (by rw [size_setRest]; omega) (nest.congr fun _ _ => kindAt_setRest ..) (by omega) (by omega)
          · next hq =>
            rw [e, ← hm]
            refine rec_ .name _ _ _ (by omega) (by omega) (.inr ⟨⟨by omega, kind, nest⟩, nofun, fun h'' => ⟨?_, fun _ => ?_⟩⟩)
            · rw [hm]; nofun
            · have key : ∀ (k : USize) (hk : k < a.usize), k = skipWs a (j + 1) → a.uget k (lt_size hk) ≠ 0x7D := by
                rintro _ _ rfl; exact hq
              exact key _ h'' (skipWs_skipWs ..)
        · next h' =>
          refine ⟨?_, hR.symm⟩
          rw [e, run_ge (size_le ha h')]; rfl
      rw [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3]
      by_cases b4 : b = 0x2D ∨ isDigit b = true
      · rw [ite_eq_left b4]
        obtain ⟨s, hs, hl, tk⟩ := run_number_token ha h x (by rw [hb]; exact b4) (unpack t) (double st)
        rw [hb] at hs hl tk
        rw [← ok _ hs] at tk
        have ek : (USize.ofNat 0).toNat = kNumber := toNat_kind (by decide)
        have e0 := fun e he => unpack_scalarEntry t (i := j) (e := e) (k := 0) (by rw [show (USize.toNat 0) = _ from ek]; decide)
          (by rw [show (USize.toNat 0) = _ from ek]; decide) (by rw [show (USize.toNat 0) = _ from ek]; decide)
          (by rw [show (USize.toNat 0) = _ from ek]; decide) he
        rw [show (USize.toNat 0) = kNumber from ek] at e0
        exact agrees_token h0 hl tk hR.symm (fun hlt hje => rest .after _ _ _ _ (e0 _ hje) hlt (by omega))
      rw [ite_eq_right b4]
      obtain ⟨b4, b4'⟩ := not_or.1 b4
      have b5 : b ≠ 0x30 := by rintro rfl; exact b4' rfl
      have hs : stepValue j.toNat b x (unpack t) (double st) = _ := rfl
      conv at hs =>
        rhs
        unfold stepValue
        rw [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3, ite_eq_right b4, ite_eq_right b5, ite_eq_right b4']
      by_cases b6 : b = 0x6E
      · rw [ite_eq_left b6] at hs; rw [ite_eq_left b6]; exact literal _ _ _ (by decide) (by decide) (by decide) (by decide) hs
      by_cases b7 : b = 0x74
      · rw [ite_eq_right b6, ite_eq_left b7] at hs; rw [ite_eq_right b6, ite_eq_left b7]; exact literal _ _ _ (by decide) (by decide)
          (by decide) (by decide) hs
      by_cases b8 : b = 0x66
      · rw [ite_eq_right b6, ite_eq_right b7, ite_eq_left b8] at hs
        rw [ite_eq_right b6, ite_eq_right b7, ite_eq_left b8]; exact literal _ _ _ (by decide) (by decide) (by decide) (by decide) hs
      rw [ite_eq_right b6, ite_eq_right b7, ite_eq_right b8] at hs
      rw [ite_eq_right b6, ite_eq_right b7, ite_eq_right b8]
      refine ⟨?_, hR.symm⟩
      rw [first, hs]; rfl
    | name =>
      have first : run a j.toNat ⟨Mode.resume .name t st, unpack t, double st⟩ =
          if a.uget j (lt_size h) = 0x22 then
            run a (j + 1).toNat ⟨.string true false .plain, (unpack t).push (8 * j.toNat + kString), double st⟩
          else run a j.toNat ⟨Mode.resume .name t st, unpack t, double st⟩ := by
        split
        · next hq =>
          rw [run_uget h]
          rcases resume_name t st with e | e <;> rw [e] <;> simp only [step, hq] <;> rfl
        · rfl
      have wrong : a.uget j (lt_size h) ≠ 0x22 → (run a j.toNat ⟨Mode.resume .name t st, unpack t, double st⟩).toOption = none := by
        intro hq
        rw [run_uget h]
        rcases resume_name t st with e | e
        · rw [e]; simp only [step, hw, hq, Bool.false_eq_true, ite_false]; rfl
        · have := hc.2 e
          rw [e]; simp only [step, hw, hq, this, Bool.false_eq_true, ite_false]; rfl
      generalize hR : run a j.toNat ⟨Mode.resume .name t st, unpack t, double st⟩ = R at *
      dsimp only
      generalize hb : a.uget j (lt_size h) = b at *
      by_cases b1 : b = 0x22
      · rw [ite_eq_left b1] at first ⊢
        have tk := run_string_token ha true (j + 1) ((unpack t).push (8 * j.toNat + kString)) (double st)
        rw [← first] at tk
        refine agrees_token h0 (.next h tk.1) tk.2 hR.symm (fun hlt hje => ?_)
        have hx := unpack_stringEntry t (toNat_stringEnd ha (j + 1)) hje
        have e := tk.2.of_ne (by intro e; rw [e] at hlt; simp at hlt)
        generalize stringEnd a (j + 1) false = v at *
        have hc := le_skipWs a (v / 2).toUSize
        simp only [ite_true] at e ⊢
        rw [run_skipWs _ (by intro i b h; simp [step, h])] at e ⊢
        split
        · next h' =>
          have h3 := toNat_succ h'
          have hw' := skipWs_end h'
          split
          · next hq =>
            have : run a (skipWs a (v / 2).toUSize).toNat ⟨.colon, ((unpack t).push (8 * j.toNat + kString)).push v, double st⟩ =
                run a (skipWs a (v / 2).toUSize + 1).toNat ⟨.value, ((unpack t).push (8 * j.toNat + kString)).push v, double st⟩ := by
              rw [run_uget h']; simp only [step, hq, ite_true]; rfl
            rw [this]; exact rest .value _ _ _ _ hx (by omega) (by omega)
          · next hq =>
            refine ⟨?_, by rw [← e, hR]⟩
            rw [run_uget h']; simp only [step, hw', hq, Bool.false_eq_true, ite_false]; rfl
        · next h' =>
          refine ⟨?_, by rw [← e, hR]⟩
          rw [run_ge (size_le ha h')]; rfl
      · rw [ite_eq_right b1]
        exact ⟨wrong b1, hR.symm⟩
    | after =>
      obtain ⟨n, hn, hf⟩ : ∃ n, n < t.size ∧ Nested t st n := hr.resolve_right (fun h => h.2.1 rfl)
      have first : ∀ s, stepAfter (a.uget j (lt_size h)) (unpack t) (double st) = .ok s →
          run a j.toNat ⟨Mode.resume .after t st, unpack t, double st⟩ = run a (j + 1).toNat s := by
        intro s hs; rw [run_uget h]; simp only [Mode.resume, step, hs]
      have wrong : ∀ k, stepAfter (a.uget j (lt_size h)) (unpack t) (double st) = .error k →
          Agrees a (run a j.toNat ⟨Mode.resume .after t st, unpack t, double st⟩) (.stopped .after j t st) := by
        intro s hs; refine ⟨?_, rfl⟩; rw [run_uget h]; simp only [Mode.resume, step, hs]; rfl
      dsimp only
      generalize hb : a.uget j (lt_size h) = b at *
      cases st with
      | nil => exact wrong (.unexpected .endOfInput) (by simp only [stepAfter, double, hw, Bool.false_eq_true, ite_false])
      | array o st' =>
        dsimp only
        by_cases b1 : b = 0x2C
        · rw [ite_eq_left b1, first ⟨.value, unpack t, double (.array o st')⟩ (by simp only [stepAfter, b1, ite_true, double]; rfl)]
          have := rec_ .value (j + 1) t (.array o st') (by omega) (by omega) (.inl ⟨n, hn, hf⟩)
          rwa [resume_later hn hf] at this
        by_cases b2 : b = 0x5D
        · rw [ite_eq_right b1, ite_eq_left b2, first _ (by simp only
            [stepAfter, double, hw, b1, ite_eq_left b2, Bool.false_eq_true, ite_false]; rfl),
            close_setRest (by have := hf.1; omega) (.inl hf.2.1)]
          exact closed _ _ _ o (by rw [size_setRest]; have := hf.1; omega) (hf.2.2.congr fun _ _ => kindAt_setRest ..) (by omega) (by omega)
        rw [ite_eq_right b1, ite_eq_right b2]
        exact wrong (.unexpected .commaOrBracket) (by simp only [stepAfter, double, hw, b1, b2, Bool.false_eq_true, ite_false])
      | object o st' =>
        dsimp only
        by_cases b1 : b = 0x2C
        · rw [ite_eq_left b1, first ⟨.name, unpack t, double (.object o st')⟩ (by simp only [stepAfter, b1, ite_true, double]; rfl)]
          have := rec_ .name (j + 1) t (.object o st') (by omega) (by omega) (.inl ⟨n, hn, hf⟩)
          rwa [resume_later hn hf] at this
        by_cases b2 : b = 0x7D
        · rw [ite_eq_right b1, ite_eq_left b2, first _ (by simp only
            [stepAfter, double, hw, b1, ite_eq_left b2, Bool.false_eq_true, ite_false]; rfl),
            close_setRest (by have := hf.1; omega) (.inr hf.2.1)]
          exact closed _ _ _ o (by rw [size_setRest]; have := hf.1; omega) (hf.2.2.congr fun _ _ => kindAt_setRest ..) (by omega) (by omega)
        rw [ite_eq_right b1, ite_eq_right b2]
        exact wrong (.unexpected .commaOrBrace) (by simp only [stepAfter, double, hw, b1, b2, Bool.false_eq_true, ite_false])
  · have e := run_ge (size_le ha h) ⟨m.resume t st, unpack t, double st⟩
    simp only [h, dite_false]
    cases m with
    | after =>
      cases st with
      | nil => exact e
      | array => exact ⟨by rw [e]; rfl, rfl⟩
      | object => exact ⟨by rw [e]; rfl, rfl⟩
    | value =>
      refine ⟨?_, rfl⟩
      rw [e]; rcases resume_value t st with e | e <;> rw [e] <;> rfl
    | name =>
      refine ⟨?_, rfl⟩
      rw [e]; rcases resume_name t st with e | e <;> rw [e] <;> rfl

theorem indexText_agrees {a : ByteArray} (ha : a.size < USize.size) : Agrees a (run a 0 .init) (indexText a) := by
  have h := go_agrees ha .value 0 #[] .nil (.inr ⟨trivial, nofun, fun _ => ⟨nofun, nofun⟩⟩)
  have e : indexText a = go a .value 0 #[] .nil := by
    unfold indexText
    simp only [tight_eq]
    change (match go a .value 0 #[] .nil with | .complete t => Indexed.complete t | o => o) = _
    cases go a .value 0 #[] .nil <;> rfl
  rw [e]; exact h

theorem index_complete {a : ByteArray} {t : Array Nat} (h : indexText a = .complete t) : index a = some t := by
  rw [index, h]

/-- For a text shorter than `USize.size`, `index a` is what the machine computes, with one number for each entry and errors
forgotten. -/
theorem index_eq {a : ByteArray} (ha : a.size < USize.size) : (index a).map unpack = (run a 0 .init).toOption := by
  have h := indexText_agrees ha
  unfold index
  split <;> next e => rw [e] at h; first | exact (congrArg Except.toOption h).symm | exact h.1.symm

/-- If the indexer stops, the machine gives from there the error that it gives from the beginning. -/
theorem run_stopped {a : ByteArray} (ha : a.size < USize.size) {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    (h : indexText a = .stopped m i t st) : run a 0 .init = run a i.toNat ⟨m.resume t st, unpack t, double st⟩ := by
  have := indexText_agrees ha
  rw [h] at this; exact this.2

end JsonLib.Internal
