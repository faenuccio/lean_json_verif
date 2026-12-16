/-
# The fast indexer computes the index of the machine

`index_eq`: for a text shorter than `USize.size`, `index a` is what the machine computes, errors
forgotten. For each kind of token a lemma says that the machine, started inside the token, arrives where
the function of the indexer says; the theorem is an induction on the number of bytes left.
-/
module

public import JsonLibNew.Internal.Index

public section

namespace JsonLib.Internal

/-- What the machine computes from a position, without the error. -/
@[expose] def result (a : ByteArray) (i : Nat) (s : State) : Option (Array Nat) := (run a i s).toOption

theorem result_lt {a : ByteArray} {i : Nat} (h : i < a.size) (s : State) :
    result a i s = match step i a[i] s with | .ok s' => result a (i + 1) s' | .error _ => none := by
  rw [result, run]
  simp only [h, dite_true]
  cases step i a[i] s <;> rfl

theorem result_ge {a : ByteArray} {i : Nat} (h : a.size ≤ i) (s : State) :
    result a i s = (finish i s).toOption := by
  rw [result, run]
  simp only [Nat.not_lt.2 h, dite_false]
  cases finish i s <;> rfl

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
theorem result_uget {i : USize} (h : i < a.usize) (s : State) :
    result a i.toNat s = match step i.toNat (a.uget i (lt_size h)) s with
      | .ok s' => result a (i + 1).toNat s' | .error _ => none := by
  rw [result_lt (lt_size h), toNat_succ h]; rfl

/-! ## Loops -/

omit ha in
theorem result_skipWs (s : State) (hs : ∀ i b, isWs b = true → step i b s = .ok s) (i : USize) :
    result a i.toNat s = result a (skipWs a i).toNat s := by
  fun_induction skipWs a i with
  | case1 i h hb ih => rw [result_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem skipWs_end {i : USize} (h : skipWs a i < a.usize) :
    isWs (a.uget (skipWs a i) (lt_size h)) = false := by
  fun_induction skipWs a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

omit ha in
theorem result_digitsEnd (s : State) (hs : ∀ i b, isDigit b = true → step i b s = .ok s) (i : USize) :
    result a i.toNat s = result a (digitsEnd a i).toNat s := by
  fun_induction digitsEnd a i with
  | case1 i h hb ih => rw [result_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem digitsEnd_end {i : USize} (h : digitsEnd a i < a.usize) :
    isDigit (a.uget (digitsEnd a i) (lt_size h)) = false := by
  fun_induction digitsEnd a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

omit ha in
theorem result_plainEnd (s : State) (hs : ∀ i b, isPlain b = true → step i b s = .ok s) (i : USize) :
    result a i.toNat s = result a (plainEnd a i).toNat s := by
  fun_induction plainEnd a i with
  | case1 i h hb ih => rw [result_uget h, hs _ _ hb]; exact ih
  | _ => rfl
omit ha in
theorem plainEnd_end {i : USize} (h : plainEnd a i < a.usize) :
    isPlain (a.uget (plainEnd a i) (lt_size h)) = false := by
  fun_induction plainEnd a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

/-! ## Numbers -/

/-- After a token that ends at `e`, or is not correct if `e = 0`. -/
@[expose] def afterToken (a : ByteArray) (e : USize) (t : Array Nat) (st : Stack) : Option (Array Nat) :=
  if e = 0 then none else result a e.toNat ⟨.after, t.push e.toNat, st⟩

omit ha in
theorem ne_zero_of_lt {i e : USize} (h : i < e) : e ≠ 0 := by
  rintro rfl; exact absurd h (USize.not_lt_zero)

/-- A complete number that does not go on has ended. -/
theorem result_complete {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) = none) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number s, t, st⟩ = afterToken a i t st := by
  simp only [afterToken, hi, ite_false]
  by_cases h : i < a.usize
  · rw [result_uget h, result_uget h]
    simp only [step, hs h, hc, ite_true]
  · rw [result_ge (size_le ha h), result_ge (size_le ha h)]
    cases st <;> simp [finish, hc]

theorem result_exp {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number .exp, t, st⟩ = afterToken a (digitsEnd a i) t st := by
  rw [result_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h])]
  apply result_complete ha rfl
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
theorem result_digits1 {s s' : NumberState} {i : USize} (hc : s.complete = false)
    (hd : ∀ b, isDigit b = true → s.step b = some s')
    (hn : ∀ h : i < a.usize, isDigit (a.uget i (lt_size h)) = false → s.step (a.uget i (lt_size h)) = none)
    (hd' : ∀ b, isDigit b = true → s'.step b = some s') (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number s, t, st⟩ =
      if digits1 a i = 0 then none else result a (digits1 a i).toNat ⟨.number s', t, st⟩ := by
  unfold digits1
  by_cases h : i < a.usize
  · by_cases hb : isDigit (a.uget i (lt_size h)) = true
    · have e : digitsEnd a i = digitsEnd a (i + 1) := by rw [digitsEnd, dite_eq_left h, ite_eq_left hb]
      have hlt : i < digitsEnd a i := by
        rw [e, USize.lt_iff_toNat_lt]
        have := le_digitsEnd a (i + 1); have := toNat_succ h; omega
      simp only [hlt, ite_true, ne_zero_of_lt hlt, ite_false]
      rw [result_uget h]
      simp only [step, hd _ hb]
      rw [e, result_digitsEnd _ (by intro i b h; simp [step, hd' _ h])]
    · have hb : isDigit (a.uget i (lt_size h)) = false := by simpa using hb
      have e : digitsEnd a i = i := by rw [digitsEnd, dite_eq_left h, ite_eq_right (by simp [hb])]
      rw [result_uget h]
      simp [e, USize.lt_irrefl, step, hn h hb, hc]
  · have e : digitsEnd a i = i := by rw [digitsEnd, dite_eq_right h]
    rw [result_ge (size_le ha h)]
    simp [e, USize.lt_irrefl, finish, hc, Except.toOption]

theorem result_exponentEnd (i : USize) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number .e, t, st⟩ = afterToken a (exponentEnd a i) t st := by
  have key : ∀ (s : NumberState) (i : USize), s.complete = false →
      (∀ b, isDigit b = true → s.step b = some .exp) →
      (∀ h : i < a.usize, isDigit (a.uget i (lt_size h)) = false → s.step (a.uget i (lt_size h)) = none) →
      result a i.toNat ⟨.number s, t, st⟩ = afterToken a (digits1 a i) t st := by
    intro s i hc hd hn
    rw [result_digits1 ha hc hd hn (by intro b h; simp [NumberState.step, h])]
    split
    · next h => simp [afterToken, h]
    · next h =>
      rw [result_exp ha h]
      have : digitsEnd a (digits1 a i) = digits1 a i := by
        rw [digitsEnd]
        split
        · next h' => rw [ite_eq_right (by simp [digits1_end h h'])]
        · rfl
      rw [this]
  unfold exponentEnd
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [result_uget h]
      have hb' : NumberState.step .e (a.uget i (lt_size h)) = some .sign := by
        rcases hb with hb | hb <;> rw [hb] <;> rfl
      simp only [step, hb']
      exact key .sign _ rfl (by intro b h; simp [NumberState.step, h]) (by intro _ h; simp [NumberState.step, h])
    · next hb =>
      exact key .e _ rfl (by intro b h; simp [NumberState.step, h])
        (by intro _ h; simp only [NumberState.step, h, hb, Bool.false_eq_true, ite_false])
  · rw [result_ge (size_le ha h)]
    simp only [h, dite_false, afterToken, ite_true]
    rfl

/-- Where a complete number may have an exponent. -/
theorem result_exponent? {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) =
      if a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45 then some .e else none)
    (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number s, t, st⟩ = afterToken a (exponent? a i) t st := by
  unfold exponent?
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [result_uget h]
      have hs' := hs h
      rw [ite_eq_left hb] at hs'
      simp only [step, hs']
      exact result_exponentEnd ha _ t st
    · next hb => exact result_complete ha hc hi (by intro h; rw [hs h, ite_eq_right hb]) t st
  · simp only [h, dite_false]
    exact result_complete ha hc hi (fun h' => absurd h' h) t st

theorem result_fraction? {s : NumberState} (hc : s.complete = true) {i : USize} (hi : i ≠ 0)
    (hs : ∀ h : i < a.usize, s.step (a.uget i (lt_size h)) =
      if a.uget i (lt_size h) = 0x2E then some .point
      else if a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45 then some .e else none)
    (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number s, t, st⟩ = afterToken a (fraction? a i) t st := by
  unfold fraction?
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    split
    · next hb =>
      rw [result_uget h]
      have hs' := hs h
      rw [ite_eq_left hb] at hs'
      simp only [step, hs']
      rw [result_digits1 ha (s' := .frac) rfl (by intro b h; simp [NumberState.step, h])
        (by intro _ h; simp [NumberState.step, h]) (by intro b h; simp [NumberState.step, h])]
      split
      · simp [afterToken]
      · next h0 =>
        apply result_exponent? ha rfl h0
        intro h'
        have := digits1_end h0 h'
        simp [NumberState.step, this]
    · next hb => exact result_exponent? ha hc hi (by intro h; rw [hs h, ite_eq_right hb]) t st
  · simp only [h, dite_false]
    exact result_complete ha hc hi (fun h' => absurd h' h) t st

omit ha in
theorem succ_ne_zero {i : USize} (h : i < a.usize) : i + 1 ≠ 0 := by
  intro e; have := toNat_succ h; rw [e] at this; simp at this

theorem result_zero {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number .zero, t, st⟩ = afterToken a (fraction? a i) t st :=
  result_fraction? ha rfl hi (by intro h; rfl) t st

theorem result_int {i : USize} (hi : i ≠ 0) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number .int, t, st⟩ = afterToken a (fraction? a (digitsEnd a i)) t st := by
  rw [result_digitsEnd _ (by intro i b h; simp [step, NumberState.step, h])]
  apply result_fraction? ha rfl
  · have := le_digitsEnd a i
    intro h; apply hi; rw [h] at this; exact USize.toNat_inj.1 (by simpa using this)
  · intro h; simp [NumberState.step, digitsEnd_end h]

theorem result_minus (i : USize) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.number .minus, t, st⟩ = afterToken a (integerEnd a i) t st := by
  unfold integerEnd
  by_cases h : i < a.usize
  · simp only [h, dite_true]
    rw [result_uget h]
    generalize a.uget i (lt_size h) = b
    by_cases hb : b = 0x30
    · simp only [step, NumberState.step, hb, ite_true]; exact result_zero ha (succ_ne_zero h) t st
    · by_cases hd : isDigit b = true
      · simp only [step, NumberState.step, hb, hd, ite_true, ite_false]
        exact result_int ha (succ_ne_zero h) t st
      · simp [step, NumberState.step, hb, hd, NumberState.complete, afterToken]
  · rw [result_ge (size_le ha h)]
    simp only [h, dite_false, afterToken, ite_true]
    rfl

/-! ## Literals -/

theorem result_literal (x : UInt8) (r : List UInt8) (i : USize) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.literal (x :: r), t, st⟩ = afterToken a (literalEnd a i (x :: r)) t st := by
  induction r generalizing x i with
  | nil =>
    unfold literalEnd
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step, literalEnd]
      by_cases hb : a.uget i (lt_size h) = x
      · simp only [hb, ite_true, afterToken, succ_ne_zero h, ite_false, toNat_succ h]
      · simp only [hb, ite_false, ite_true, afterToken]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, afterToken, ite_true]; rfl
  | cons y r ih =>
    rw [literalEnd]
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step]
      by_cases hb : a.uget i (lt_size h) = x
      · simp only [hb, reduceCtorEq, ite_true, ite_false]; exact ih y (i + 1)
      · simp only [hb, ite_false, ite_true, afterToken]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, afterToken, ite_true]; rfl

/-! ## Strings -/

/-- After an escape or a UTF-8 sequence that ends at `e`, or is not correct if `e = 0`. -/
@[expose] def insideString (a : ByteArray) (e : USize) (nm esc : Bool) (t : Array Nat) (st : Stack) :
    Option (Array Nat) :=
  if e = 0 then none else result a e.toNat ⟨.string nm esc .plain, t, st⟩

theorem result_hex (n : Nat) {i : USize} (nm esc : Bool) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.string nm esc (.hex n), t, st⟩ = insideString a (hexEnd a i (n + 1)) nm esc t st := by
  induction n generalizing i with
  | zero =>
    rw [hexEnd]
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step, stepString, hexEnd]
      by_cases hb : isHex (a.uget i (lt_size h)) = true
      · simp only [hb, ite_true, insideString, succ_ne_zero h, ite_false]
      · simp only [hb, ite_false, ite_true, insideString, Bool.false_eq_true]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, insideString, ite_true]; rfl
  | succ n ih =>
    rw [hexEnd]
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : isHex (a.uget i (lt_size h)) = true
      · simp only [hb, ite_true]; exact ih
      · simp only [hb, ite_false, ite_true, insideString, Bool.false_eq_true]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, insideString, ite_true]; rfl

theorem result_escape {i : USize} (nm esc : Bool) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.string nm esc .escape, t, st⟩ = insideString a (escapeEnd a i) nm esc t st := by
  unfold escapeEnd
  by_cases h : i < a.usize
  · rw [result_uget h]
    simp only [h, dite_true, step, stepString]
    by_cases hb : isSimpleEscape (a.uget i (lt_size h)) = true
    · simp only [hb, ite_true, insideString, succ_ne_zero h, ite_false]
    · by_cases hu : a.uget i (lt_size h) = 0x75
      · rw [ite_eq_right hb, ite_eq_left hu, ite_eq_right hb, ite_eq_left hu]; exact result_hex ha 3 nm esc t st
      · simp only [hb, hu, ite_false, ite_true, insideString, Bool.false_eq_true]
  · rw [result_ge (size_le ha h)]; simp only [h, dite_false, insideString, ite_true]; rfl

theorem result_utf8Rest (n : Nat) {i : USize} (lo hi : UInt8) (nm esc : Bool) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.string nm esc (.utf8 n lo hi), t, st⟩ =
      insideString a (utf8Rest a i lo hi n) nm esc t st := by
  induction n generalizing i lo hi with
  | zero =>
    rw [utf8Rest]
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi
      · simp only [hb, and_self, ite_true, insideString, succ_ne_zero h, ite_false]
      · simp only [hb, ite_false, insideString, ite_true]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, insideString, ite_true]; rfl
  | succ n ih =>
    rw [utf8Rest]
    by_cases h : i < a.usize
    · rw [result_uget h]
      simp only [h, dite_true, step, stepString]
      by_cases hb : lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi
      · simp only [hb, and_self, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        exact ih 0x80 0xBF
      · simp only [hb, ite_false, insideString, ite_true]
    · rw [result_ge (size_le ha h)]; simp only [h, dite_false, insideString, ite_true]; rfl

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

theorem result_stringEnd (nm : Bool) (i : USize) (esc : Bool) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨.string nm esc .plain, t, st⟩ =
      if stringEnd a i esc = 0 then none
      else result a (stringEnd a i esc / 2)
        ⟨if nm then .colon else .after, t.push (stringEnd a i esc), st⟩ := by
  have plain : ∀ (esc : Bool) (i : USize), result a i.toNat ⟨.string nm esc .plain, t, st⟩ =
      result a (plainEnd a i).toNat ⟨.string nm esc .plain, t, st⟩ := by
    intro esc i
    apply result_plainEnd
    intro i b h
    have h1 : b ≠ 0x22 := by rintro rfl; simp [isPlain] at h
    have h2 : b ≠ 0x5C := by rintro rfl; simp [isPlain] at h
    simp [step, stepString, h, h1, h2]
  fun_induction stringEnd a i esc with
  | case1 i esc j h b hb =>
    have e : (2 * (j + 1).toNat + esc.toNat) / 2 = (j + 1).toNat := by have := Bool.toNat_lt esc; omega
    rw [plain, result_uget h, e, ite_eq_right (by have := toNat_succ h; omega), toNat_succ h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, hb, ite_true]
  | case2 i esc j h b h1 hb k hk ih =>
    rw [plain, result_uget h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, ite_eq_right h1, ite_eq_left hb]
    rw [result_escape ha, insideString, ite_eq_right (ne_zero_of_lt hk)]
    exact ih
  | case3 i esc j h b h1 hb k hk =>
    have hk0 : k = 0 := by
      have := ite_later (α := Bool) (le_plainEnd a i) (.next h (later_escapeEnd (a := a) (j + 1))) true false
      simp only [show escapeEnd a (j + 1) = k from rfl, hk, ite_false] at this
      split at this
      · assumption
      · cases this
    rw [plain, result_uget h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, ite_eq_right h1, ite_eq_left hb]
    rw [result_escape ha, insideString, ite_eq_left hk0]; simp
  | case4 i esc j h b h1 h2 hb =>
    have hp : isPlain b = false := plainEnd_end h
    rw [plain, result_uget h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, h1, h2, hb, hp, ite_true, ite_false, Bool.false_eq_true]
  | case5 i esc j h b h1 h2 h3 k hk ih =>
    have hp : isPlain b = false := plainEnd_end h
    rw [plain, result_uget h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, h1, h2, h3, hp, ite_false, Bool.false_eq_true]
    rw [← ih]
    have hk' : utf8End a (j + 1) b ≠ 0 := ne_zero_of_lt hk
    rw [show k = utf8End a (j + 1) b from rfl]
    unfold utf8End at hk' ⊢
    cases hl : utf8Lead b with
    | none => simp [hl] at hk'
    | some s' =>
      cases s' <;> simp only [hl, ne_eq, not_true_eq_false] at hk' ⊢
      rw [result_utf8Rest ha, insideString, ite_eq_right hk']
  | case6 i esc j h b h1 h2 h3 k hk =>
    have hp : isPlain b = false := plainEnd_end h
    have hk0 : utf8End a (j + 1) b = 0 := by
      have := ite_later (α := Bool) (le_plainEnd a i) (.next h (later_utf8End (a := a) (j + 1) b)) true false
      simp only [show utf8End a (j + 1) b = k from rfl, hk, ite_false] at this
      split at this
      · assumption
      · cases this
    rw [plain, result_uget h]
    change (match step _ b _ with | .ok s' => _ | .error _ => _) = _
    simp only [step, stepString, h1, h2, h3, hp, ite_false, Bool.false_eq_true]
    unfold utf8End at hk0
    cases hl : utf8Lead b with
    | none => simp
    | some s' =>
      have hs : ∃ n lo hi, s' = .utf8 n lo hi := by
        unfold utf8Lead at hl
        repeat' split at hl
        all_goals first | (cases hl; exact ⟨_, _, _, rfl⟩) | cases hl
      obtain ⟨n, lo, hi, rfl⟩ := hs
      simp only [hl] at hk0 ⊢
      rw [result_utf8Rest ha, insideString, ite_eq_left hk0]; simp
  | case7 i esc j h =>
    rw [plain, result_ge (size_le ha h)]; rfl

/-! ## Tokens as the indexer reads them -/

omit ha in
theorem afterToken_eq {i j e : USize} (hj : i.toNat ≤ j.toNat) (h : Later a j e) (t : Array Nat)
    (st : Stack) : afterToken a e t st =
      if i < e then result a e.toNat ⟨.after, t.push e.toNat, st⟩ else none :=
  (ite_later hj h _ _).symm

theorem result_string_token (nm : Bool) {i j : USize} (hj : i.toNat ≤ j.toNat) (t : Array Nat)
    (st : Stack) : result a j.toNat ⟨.string nm false .plain, t, st⟩ =
      if i < (stringEnd a j false / 2).toUSize then
        result a (stringEnd a j false / 2).toUSize.toNat
          ⟨if nm then .colon else .after, t.push (stringEnd a j false), st⟩
      else none := by
  rw [result_stringEnd ha]
  have h := stringEnd_le (a := a) j false
  generalize stringEnd a j false = v at *
  rcases h with rfl | h
  · rw [ite_eq_right (show ¬ i < (0 / 2 : Nat).toUSize from USize.not_lt_zero)]; rfl
  · have e : (v / 2).toUSize.toNat = v / 2 := by
      simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 ha)
    have : i < (v / 2).toUSize := USize.lt_iff_toNat_lt.2 (by omega)
    rw [ite_eq_right (by omega), ite_eq_left this, e]

omit ha in
/-- At a byte that is not whitespace, where a value is expected. -/
theorem result_value {j : USize} (h : j < a.usize) (hw : isWs (a.uget j (lt_size h)) = false)
    (t : Array Nat) (st : Stack) : result a j.toNat ⟨.value, t, st⟩ =
      match stepValue j.toNat (a.uget j (lt_size h)) .value t st with
      | .ok s' => result a (j + 1).toNat s' | .error _ => none := by
  rw [result_uget h]; simp only [step, hw, Bool.false_eq_true, ite_false]

omit ha in
theorem stepValue_expected (i : Nat) (b : UInt8) (x y : Expected) (t : Array Nat) (st : Stack)
    (f : State → Option (Array Nat)) :
    (match stepValue i b x t st with | .ok s' => f s' | .error _ => none) =
      match stepValue i b y t st with | .ok s' => f s' | .error _ => none := by
  have h : (stepValue i b x t st).toOption = (stepValue i b y t st).toOption := by
    unfold stepValue; simp only [apply_ite Except.toOption]; rfl
  revert h
  cases stepValue i b x t st <;> cases stepValue i b y t st <;> intro h <;> cases h <;> rfl

theorem result_number {i j : USize} (hj : i.toNat ≤ j.toNat) (h : j < a.usize)
    (hw : isWs (a.uget j (lt_size h)) = false)
    (hb : a.uget j (lt_size h) = 0x2D ∨ isDigit (a.uget j (lt_size h)) = true) (t : Array Nat) (st : Stack) :
    result a j.toNat ⟨.value, t, st⟩ =
      let e := integerEnd a (if a.uget j (lt_size h) = 0x2D then j + 1 else j)
      if i < e then result a e.toNat ⟨.after, (t.push (8 * j.toNat + kNumber)).push e.toNat, st⟩ else none := by
  rw [result_value h hw]
  have h1 := toNat_succ h
  by_cases hm : a.uget j (lt_size h) = 0x2D
  · simp only [hm, ite_true]
    rw [← afterToken_eq (j := j + 1) (by omega) (later_integerEnd _)]
    exact result_minus ha _ _ _
  · have hd : isDigit (a.uget j (lt_size h)) = true := hb.resolve_left hm
    simp only [hm, ite_false]
    rw [← afterToken_eq hj (later_integerEnd _)]
    rw [integerEnd, dite_eq_left h]
    simp only [hd, ite_true]
    have hq : a.uget j (lt_size h) ≠ 0x22 := by intro e; rw [e] at hd; simp [isDigit] at hd
    have hq1 : a.uget j (lt_size h) ≠ 0x5B := by intro e; rw [e] at hd; simp [isDigit] at hd
    have hq2 : a.uget j (lt_size h) ≠ 0x7B := by intro e; rw [e] at hd; simp [isDigit] at hd
    unfold stepValue
    rw [ite_eq_right hq, ite_eq_right hq1, ite_eq_right hq2, ite_eq_right hm]
    by_cases h0 : a.uget j (lt_size h) = 0x30
    · rw [ite_eq_left h0, ite_eq_left h0]; exact result_zero ha (succ_ne_zero h) _ _
    · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left hd]; exact result_int ha (succ_ne_zero h) _ _

end

/-! ## The text -/

@[expose] def Mode.control : Mode → Control
  | .value => .value
  | .after => .after
  | .name => .name

theorem result_start (a : ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) :
    result a i.toNat ⟨m.control, t, st⟩ = result a (skipWs a i).toNat ⟨m.control, t, st⟩ :=
  result_skipWs _ (by intro i b h; cases m <;> simp [Mode.control, step, stepAfter, h]) i

theorem go_eq {a : ByteArray} (ha : a.size < USize.size) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) :
    go a m i t st = result a i.toNat ⟨m.control, t, st⟩ := by
  have vclose : ∀ (j : USize) (t : Array Nat) (st : Stack) (o : Nat), result a j.toNat ⟨.valueOrClose, t, .array o st⟩ =
      if h' : skipWs a j < a.usize then
        if a.uget (skipWs a j) (lt_size h') = 0x5D then
          result a (skipWs a j + 1).toNat ⟨.after, t.set! (o + 1) t.size, st⟩
        else result a (skipWs a j).toNat ⟨.value, t, .array o st⟩
      else none := by
    intro j t st o
    rw [result_skipWs _ (by intro i b h; simp [step, h])]
    split
    · next h' =>
      have hw := skipWs_end h'
      rw [result_uget h']
      by_cases hb : a.uget (skipWs a j) (lt_size h') = 0x5D
      · simp only [step, hb, ite_true, stepAfter]; rfl
      · rw [ite_eq_right hb, result_value h' hw]
        simp only [step, hw, hb, ite_false, Bool.false_eq_true]
        exact stepValue_expected ..
    · next h' => rw [result_ge (size_le ha h')]; rfl
  have nclose : ∀ (j : USize) (t : Array Nat) (st : Stack) (o : Nat), result a j.toNat ⟨.nameOrClose, t, .object o st⟩ =
      if h' : skipWs a j < a.usize then
        if a.uget (skipWs a j) (lt_size h') = 0x7D then
          result a (skipWs a j + 1).toNat ⟨.after, t.set! (o + 1) t.size, st⟩
        else result a (skipWs a j).toNat ⟨.name, t, .object o st⟩
      else none := by
    intro j t st o
    rw [result_skipWs _ (by intro i b h; simp [step, h])]
    split
    · next h' =>
      have hw := skipWs_end h'
      rw [result_uget h']
      by_cases hb : a.uget (skipWs a j) (lt_size h') = 0x7D
      · simp only [step, hb, ite_true, stepAfter]; rfl
      · rw [ite_eq_right hb, result_uget h']
        simp only [step, hw, hb, ite_false, Bool.false_eq_true]
        by_cases hq : a.uget (skipWs a j) (lt_size h') = 0x22
        · simp only [hq, ite_true]
        · simp only [hq, ite_false]
    · next h' => rw [result_ge (size_le ha h')]; rfl
  induction hn : a.size - i.toNat using Nat.strongRecOn generalizing m i t st with
  | _ n ih =>
  subst hn
  have rec_ : ∀ (m : Mode) (k : USize) t st, i.toNat < k.toNat → i.toNat < a.size →
      go a m k t st = result a k.toNat ⟨m.control, t, st⟩ :=
    fun m k t st hk hi => ih (a.size - k.toNat) (by omega) m k t st rfl
  rw [result_start, go.eq_def]
  have h0 := le_skipWs a i
  by_cases h : skipWs a i < a.usize
  · have hw := skipWs_end h
    have h1 := toNat_succ h
    have h2 := lt_size h
    have hk := le_skipWs a (skipWs a i + 1)
    simp only [h, dite_true]
    generalize skipWs a i = j at *
    generalize hb : a.uget j (lt_size h) = b at *
    cases m with
    | value =>
      simp only [Mode.control]
      have tok : ∀ (x : UInt8) (r : List UInt8) (c : Nat),
          stepValue j.toNat b .value t st = .ok ⟨.literal (x :: r), t.push (8 * j.toNat + c), st⟩ →
          (if i < literalEnd a (j + 1) (x :: r) then
              go a .after (literalEnd a (j + 1) (x :: r))
                ((t.push (8 * j.toNat + c)).push (literalEnd a (j + 1) (x :: r)).toNat) st
            else none) = result a j.toNat ⟨.value, t, st⟩ := by
        intro x r c hs
        rw [result_value h (by rw [hb]; exact hw), hb, hs]
        simp only
        rw [result_literal ha, afterToken_eq (i := i) (by omega) (later_literalEnd _ _ _)]
        split
        · next hlt => exact rec_ .after _ _ _ (USize.lt_iff_toNat_lt.1 hlt) (by omega)
        · rfl
      have hv := result_value h (by rw [hb]; exact hw) t st
      rw [hb] at hv
      by_cases b1 : b = 0x22
      · rw [hv]; subst b1
        simp only [ite_true, stepValue]
        rw [result_string_token ha false (i := i) (by omega)]
        split
        · next hlt => exact rec_ .after _ _ _ (USize.lt_iff_toNat_lt.1 hlt) (by omega)
        · rfl
      by_cases b2 : b = 0x5B
      · rw [hv]; subst b2
        simp only [ite_eq_right b1, ite_true, stepValue]
        rw [vclose]
        split
        · next h' =>
          have := toNat_succ h'
          split
          · exact rec_ .after _ _ _ (by omega) (by omega)
          · exact rec_ .value _ _ _ (by omega) (by omega)
        · rfl
      by_cases b3 : b = 0x7B
      · rw [hv]; subst b3
        simp only [ite_eq_right b1, ite_eq_right b2, ite_true, stepValue]
        rw [nclose]
        split
        · next h' =>
          have := toNat_succ h'
          split
          · exact rec_ .after _ _ _ (by omega) (by omega)
          · exact rec_ .name _ _ _ (by omega) (by omega)
        · rfl
      by_cases b4 : b = 0x2D ∨ isDigit b = true
      · simp only [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3, ite_eq_left b4]
        rw [result_number ha h0 h (by rw [hb]; exact hw) (by rw [hb]; exact b4), hb]
        dsimp only
        generalize integerEnd a (if b = 0x2D then j + 1 else j) = e
        split
        · next hlt => exact rec_ .after _ _ _ (USize.lt_iff_toNat_lt.1 hlt) (by omega)
        · rfl
      obtain ⟨b4, b4'⟩ := not_or.1 b4
      have b5 : b ≠ 0x30 := by rintro rfl; exact b4' rfl
      have hs : stepValue j.toNat b .value t st = _ := rfl
      conv at hs =>
        rhs
        unfold stepValue
        rw [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3, ite_eq_right b4, ite_eq_right b5, ite_eq_right b4']
      simp only [ite_eq_right b1, ite_eq_right b2, ite_eq_right b3, ite_eq_right (not_or.2 ⟨b4, b4'⟩)]
      by_cases b6 : b = 0x6E
      · rw [ite_eq_left b6] at hs; rw [ite_eq_left b6]; exact tok _ _ _ hs
      by_cases b7 : b = 0x74
      · rw [ite_eq_right b6, ite_eq_left b7] at hs; rw [ite_eq_right b6, ite_eq_left b7]; exact tok _ _ _ hs
      by_cases b8 : b = 0x66
      · rw [ite_eq_right b6, ite_eq_right b7, ite_eq_left b8] at hs; rw [ite_eq_right b6, ite_eq_right b7, ite_eq_left b8]; exact tok _ _ _ hs
      rw [ite_eq_right b6, ite_eq_right b7, ite_eq_right b8] at hs
      rw [ite_eq_right b6, ite_eq_right b7, ite_eq_right b8, hv, hs]
    | name =>
      simp only [Mode.control]
      rw [result_uget h, hb]
      simp only [step, hw, Bool.false_eq_true, ite_false]
      by_cases b1 : b = 0x22
      · simp only [b1, ite_true]
        rw [result_string_token ha true (i := i) (by omega)]
        split
        · next hlt =>
          have hlt := USize.lt_iff_toNat_lt.1 hlt
          generalize stringEnd a (j + 1) false = v at *
          simp only [ite_true]
          rw [result_skipWs _ (by intro i b h; simp [step, h])]
          have hc := le_skipWs a (v / 2).toUSize
          split
          · next h' =>
            have := toNat_succ h'
            have hw' := skipWs_end h'
            rw [result_uget h']
            simp only [step, hw', Bool.false_eq_true, ite_false]
            split
            · next hq => dsimp only; exact rec_ .value _ _ _ (by omega) (by omega)
            · next hq => rfl
          · next h' => rw [result_ge (size_le ha h')]; rfl
        · rfl
      · simp only [b1, ite_false]
    | after =>
      simp only [Mode.control]
      rw [result_uget h, hb]
      simp only [step, stepAfter, hw, Bool.false_eq_true, ite_false]
      cases st with
      | nil => rfl
      | array o st' =>
        dsimp only
        by_cases b1 : b = 0x2C
        · simp only [ite_eq_left b1]; exact rec_ .value _ _ _ (by omega) (by omega)
        by_cases b2 : b = 0x5D
        · simp only [ite_eq_right b1, ite_eq_left b2]; exact rec_ .after _ _ _ (by omega) (by omega)
        simp only [ite_eq_right b1, ite_eq_right b2]
      | object o st' =>
        dsimp only
        by_cases b1 : b = 0x2C
        · simp only [ite_eq_left b1]; exact rec_ .name _ _ _ (by omega) (by omega)
        by_cases b2 : b = 0x7D
        · simp only [ite_eq_right b1, ite_eq_left b2]; exact rec_ .after _ _ _ (by omega) (by omega)
        simp only [ite_eq_right b1, ite_eq_right b2]
  · rw [result_ge (size_le ha h)]
    cases m <;> cases st <;> (try simp only [h, dite_false]) <;> rfl

theorem index_eq {a : ByteArray} (ha : a.size < USize.size) : index a = (run a 0 .init).toOption := by
  have h : index a = go a .value 0 #[] .nil := by
    unfold index
    simp only [tight_eq]
    change (match go a .value 0 #[] .nil with | some t => some t | none => none) = _
    split <;> simp_all
  rw [h]
  exact go_eq ha .value 0 #[] .nil

end JsonLib.Internal
