/-
# One more piece of a text: the fast way and the machine agree

`pass_spec`: if `pass` finds nothing wrong in the new bytes of a text, then whatever follows them, the machine gives the same error from
where `pass` has come to as from the old place, or none. So `Reader` may go on from there, and no error has been passed over.

Nothing is proved of a token that the end of the bytes cuts, except that the machine reads it again. All other tokens are the same if
more bytes follow (`stringEnd_append`, `integerEnd_append` and so on); a number at the end may go on, and is recognized by its last byte
(`integerEnd_last`; no other token ends in a digit).
-/
module

public import JsonLibVerif.Resume
public import JsonLib.Internal.Pieces

public section

namespace JsonLib.Internal

section
variable {a r : ByteArray} (hb : (a ++ r).size < USize.size)
include hb

theorem small_left : a.size < USize.size := by rw [ByteArray.size_append] at hb; omega

theorem lt_append {i : USize} (h : i < a.usize) : i < (a ++ r).usize := by
  rw [USize.lt_iff_toNat_lt, usize_toNat hb, ByteArray.size_append]; have := lt_size h; omega

omit hb in
theorem uget_append {i : USize} (h : i < a.usize) (h' : i < (a ++ r).usize) :
    (a ++ r).uget i (lt_size h') = a.uget i (lt_size h) := ByteArray.getElem_append_left (lt_size h)

/-! ## Tokens that end before the end of the bytes are the same if more bytes follow -/

theorem digitsEnd_append {i : USize} (h : digitsEnd a i < a.usize) : digitsEnd (a ++ r) i = digitsEnd a i := by
  fun_induction digitsEnd a i with
  | case1 i h' hb' ih => rw [digitsEnd, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_left hb']; exact ih h
  | case2 i h' hb' => rw [digitsEnd, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_right hb']
  | case3 i h' => exact absurd h h'

theorem skipWs_append {i : USize} (h : skipWs a i < a.usize) : skipWs (a ++ r) i = skipWs a i := by
  fun_induction skipWs a i with
  | case1 i h' hb' ih => rw [skipWs, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_left hb']; exact ih h
  | case2 i h' hb' => rw [skipWs, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_right hb']
  | case3 i h' => exact absurd h h'

theorem plainEnd_append {i : USize} (h : plainEnd a i < a.usize) : plainEnd (a ++ r) i = plainEnd a i := by
  fun_induction plainEnd a i with
  | case1 i h' hb' ih => rw [plainEnd, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_left hb']; exact ih h
  | case2 i h' hb' => rw [plainEnd, dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_right hb']
  | case3 i h' => exact absurd h h'

theorem hexEnd_append {n : Nat} {i : USize} (h : hexEnd a i n ≠ 0) : hexEnd (a ++ r) i n = hexEnd a i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [hexEnd] at h ⊢
    split at h
    · next h' =>
      rw [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), hexEnd, dite_eq_left h']
      split at h
      · next hx => rw [ite_eq_left hx, ite_eq_left hx]; exact ih h
      · exact absurd rfl h
    · exact absurd rfl h

theorem escapeEnd_append {i : USize} (h : escapeEnd a i ≠ 0) : escapeEnd (a ++ r) i = escapeEnd a i := by
  unfold escapeEnd at h ⊢
  split at h
  · next h' =>
    simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h'] at h ⊢
    split at h
    · next hx => rw [ite_eq_left hx, ite_eq_left hx]
    · next hx =>
      rw [ite_eq_right hx, ite_eq_right hx]
      split at h
      · next hy => rw [ite_eq_left hy, ite_eq_left hy]; exact hexEnd_append hb h
      · exact absurd rfl h
  · exact absurd rfl h

theorem utf8Rest_append {n : Nat} {i : USize} {lo hi : UInt8} (h : utf8Rest a i lo hi n ≠ 0) :
    utf8Rest (a ++ r) i lo hi n = utf8Rest a i lo hi n := by
  induction n generalizing i lo hi with
  | zero =>
    rw [utf8Rest] at h
    rw [utf8Rest.eq_def (a ++ r), utf8Rest.eq_def a]
    split at h
    · next h' => simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h', ite_true]
    · exact absurd rfl h
  | succ n ih =>
    rw [utf8Rest] at h
    rw [utf8Rest.eq_def (a ++ r), utf8Rest.eq_def a]
    split at h
    · next h' =>
      simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h', Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel] at h ⊢
      split at h
      · next hx => rw [ite_eq_left hx, ite_eq_left hx]; exact ih h
      · exact absurd rfl h
    · exact absurd rfl h

theorem utf8End_append {i : USize} {b : UInt8} (h : utf8End a i b ≠ 0) : utf8End (a ++ r) i b = utf8End a i b := by
  unfold utf8End at h ⊢
  split
  · next e => simp only [e] at h; exact utf8Rest_append hb h
  · rfl

theorem literalEnd_append {l : List UInt8} {i : USize} (h : literalEnd a i l ≠ 0) :
    literalEnd (a ++ r) i l = literalEnd a i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [literalEnd] at h ⊢
    split at h
    · next h' =>
      rw [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), literalEnd, dite_eq_left h']
      split at h
      · next hx => rw [ite_eq_left hx, ite_eq_left hx]; exact ih h
      · exact absurd rfl h
    · exact absurd rfl h

theorem stringEnd_append {i : USize} {esc : Bool} (h : stringEnd a i esc ≠ 0) :
    stringEnd (a ++ r) i esc = stringEnd a i esc := by
  fun_induction stringEnd a i esc with
  | case1 i esc j h' b hx =>
    have h' : plainEnd a i < a.usize := h'
    have hx : a.uget (plainEnd a i) (lt_size h') = 0x22 := hx
    rw [stringEnd]; simp only [plainEnd_append hb h', dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), hx, ite_true]; rfl
  | case2 i esc j h' b h1 hx k hk ih =>
    have h' : plainEnd a i < a.usize := h'
    have h1 : ¬ a.uget (plainEnd a i) (lt_size h') = 0x22 := h1
    have hx : a.uget (plainEnd a i) (lt_size h') = 0x5C := hx
    have hk : i < escapeEnd a (plainEnd a i + 1) := hk
    rw [stringEnd]
    simp only [plainEnd_append hb h', dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_right h1, ite_eq_left hx,
      escapeEnd_append hb (ne_zero_of_lt hk), ite_eq_left hk]
    exact ih h
  | case5 i esc j h' b h1 h2 h3 k hk ih =>
    have h' : plainEnd a i < a.usize := h'
    have h1 : ¬ a.uget (plainEnd a i) (lt_size h') = 0x22 := h1
    have h2 : ¬ a.uget (plainEnd a i) (lt_size h') = 0x5C := h2
    have h3 : ¬ a.uget (plainEnd a i) (lt_size h') < 0x20 := h3
    have hk : i < utf8End a (plainEnd a i + 1) (a.uget (plainEnd a i) (lt_size h')) := hk
    rw [stringEnd]
    simp only [plainEnd_append hb h', dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), ite_eq_right h1, ite_eq_right h2,
      ite_eq_right h3, utf8End_append hb (ne_zero_of_lt hk), ite_eq_left hk]
    exact ih h
  | _ => exact absurd rfl h

theorem digits1_append {i : USize} (h0 : digits1 a i ≠ 0) (h : digits1 a i < a.usize) : digits1 (a ++ r) i = digits1 a i := by
  have e := digits1_eq h0
  rw [e] at h ⊢
  unfold digits1 at h0 ⊢
  rw [digitsEnd_append hb h]
  dsimp only at h0 ⊢
  split at h0
  · next hx => exact ite_eq_left hx
  · exact absurd rfl h0

theorem exponentEnd_append {i : USize} (h0 : exponentEnd a i ≠ 0) (h : exponentEnd a i < a.usize) :
    exponentEnd (a ++ r) i = exponentEnd a i := by
  unfold exponentEnd at h0 h ⊢
  split at h0
  · next h' =>
    simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h'] at h0 h ⊢
    split at h0
    · next hx => rw [ite_eq_left hx] at h; rw [ite_eq_left hx, ite_eq_left hx]; exact digits1_append hb h0 h
    · next hx => rw [ite_eq_right hx] at h; rw [ite_eq_right hx, ite_eq_right hx]; exact digits1_append hb h0 h
  · exact absurd rfl h0

theorem exponent?_append {i : USize} (h0 : exponent? a i ≠ 0) (h : exponent? a i < a.usize) :
    exponent? (a ++ r) i = exponent? a i := by
  unfold exponent? at h0 h ⊢
  by_cases h' : i < a.usize
  · simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h'] at h0 h ⊢
    split at h0
    · next hx => rw [ite_eq_left hx] at h; rw [ite_eq_left hx, ite_eq_left hx]; exact exponentEnd_append hb h0 h
    · next hx => rw [ite_eq_right hx, ite_eq_right hx]
  · rw [dite_eq_right h'] at h; exact absurd h h'

theorem fraction?_append {i : USize} (h0 : fraction? a i ≠ 0) (h : fraction? a i < a.usize) :
    fraction? (a ++ r) i = fraction? a i := by
  unfold fraction? at h0 h ⊢
  by_cases h' : i < a.usize
  · simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h'] at h0 h ⊢
    by_cases hx : a.uget i (lt_size h') = 0x2E
    · simp only [ite_eq_left hx] at h0 h ⊢
      by_cases hd : digits1 a (i + 1) = 0
      · exact absurd (ite_eq_left hd) h0
      · rw [ite_eq_right hd] at h0 h
        have hl : digits1 a (i + 1) < a.usize := by
          refine Decidable.byContradiction fun hn => ?_
          rw [exponent?, dite_eq_right hn] at h; exact hn h
        rw [digits1_append hb hd hl, ite_eq_right hd, ite_eq_right hd]; exact exponent?_append hb h0 h
    · rw [ite_eq_right hx] at h0 h; rw [ite_eq_right hx, ite_eq_right hx]; exact exponent?_append hb h0 h
  · rw [dite_eq_right h'] at h; exact absurd h h'

theorem integerEnd_append {i : USize} (h0 : integerEnd a i ≠ 0) (h : integerEnd a i < a.usize) :
    integerEnd (a ++ r) i = integerEnd a i := by
  unfold integerEnd at h0 h ⊢
  by_cases h' : i < a.usize
  · simp only [dite_eq_left (lt_append hb h'), uget_append h' (lt_append hb h'), dite_eq_left h'] at h0 h ⊢
    by_cases hx : a.uget i (lt_size h') = 0x30
    · rw [ite_eq_left hx] at h0 h; rw [ite_eq_left hx, ite_eq_left hx]; exact fraction?_append hb h0 h
    · rw [ite_eq_right hx] at h0 h; rw [ite_eq_right hx, ite_eq_right hx]
      by_cases hd : isDigit (a.uget i (lt_size h')) = true
      · rw [ite_eq_left hd] at h0 h
        have hl : digitsEnd a (i + 1) < a.usize := by
          refine Decidable.byContradiction fun hn => ?_
          rw [fraction?, dite_eq_right hn] at h; exact hn h
        rw [ite_eq_left hd, ite_eq_left hd, digitsEnd_append hb hl]; exact fraction?_append hb h0 h
      · exact absurd (ite_eq_right hd) h0
  · exact absurd (dite_eq_right h') h0

end

/-! ## The last byte -/

section
variable {a : ByteArray} (ha : a.size < USize.size)
include ha

/-- The last byte is at `i`. -/
theorem endsInDigit_eq {i : USize} (h : i < a.usize) (h' : ¬ i + 1 < a.usize) :
    endsInDigit a = isDigit (a.uget i (lt_size h)) := by
  have h1 := lt_size h
  have h2 := size_le ha h'
  rw [toNat_succ h] at h2
  have e : a.size - 1 = i.toNat := by omega
  unfold endsInDigit
  rw [dite_eq_left (by omega)]
  simp only [e]; rfl

theorem digitsEnd_last {i : USize} (hp : ¬ i < a.usize → endsInDigit a = true) (h : ¬ digitsEnd a i < a.usize) :
    endsInDigit a = true := by
  fun_induction digitsEnd a i with
  | case1 i h' hd ih => exact ih (fun hn => (endsInDigit_eq ha h' hn).trans hd) h
  | case2 i h' hd => exact absurd h' h
  | case3 i h' => exact hp h'

theorem digits1_last {i : USize} (h0 : digits1 a i ≠ 0) (h : ¬ digits1 a i < a.usize) : endsInDigit a = true := by
  have e := digits1_eq h0
  rw [e] at h
  by_cases hi : i < a.usize
  · exact digitsEnd_last ha (absurd hi) h
  · unfold digits1 at h0
    rw [digitsEnd, dite_eq_right hi] at h0
    exact absurd (ite_eq_right (USize.lt_irrefl _)) h0

theorem exponentEnd_last {i : USize} (h0 : exponentEnd a i ≠ 0) (h : ¬ exponentEnd a i < a.usize) : endsInDigit a = true := by
  unfold exponentEnd at h0 h
  split at h0
  · next h' =>
    rw [dite_eq_left h'] at h
    dsimp only at h0 h
    split at h0
    · next hx => rw [ite_eq_left hx] at h; exact digits1_last ha h0 h
    · next hx => rw [ite_eq_right hx] at h; exact digits1_last ha h0 h
  · exact absurd rfl h0

theorem exponent?_last {i : USize} (hp : ¬ i < a.usize → endsInDigit a = true) (h0 : exponent? a i ≠ 0)
    (h : ¬ exponent? a i < a.usize) : endsInDigit a = true := by
  by_cases h' : i < a.usize
  · unfold exponent? at h0 h
    rw [dite_eq_left h'] at h0 h
    dsimp only at h0 h
    split at h0
    · next hx => rw [ite_eq_left hx] at h; exact exponentEnd_last ha h0 h
    · next hx => rw [ite_eq_right hx] at h; exact absurd h' h
  · exact hp h'

theorem fraction?_last {i : USize} (hp : ¬ i < a.usize → endsInDigit a = true) (h0 : fraction? a i ≠ 0)
    (h : ¬ fraction? a i < a.usize) : endsInDigit a = true := by
  by_cases h' : i < a.usize
  · unfold fraction? at h0 h
    rw [dite_eq_left h'] at h0 h
    dsimp only at h0 h
    split at h0
    · next hx =>
      rw [ite_eq_left hx] at h
      split at h0
      · exact absurd rfl h0
      · next hd => rw [ite_eq_right hd] at h; exact exponent?_last ha (digits1_last ha hd) h0 h
    · next hx => rw [ite_eq_right hx] at h; exact exponent?_last ha hp h0 h
  · exact hp h'

/-- A number that ends with the bytes ends in a digit. -/
theorem integerEnd_last {i : USize} (h0 : integerEnd a i ≠ 0) (h : ¬ integerEnd a i < a.usize) : endsInDigit a = true := by
  unfold integerEnd at h0 h
  split at h0
  · next h' =>
    rw [dite_eq_left h'] at h
    dsimp only at h0 h
    split at h0
    · next hx =>
      rw [ite_eq_left hx] at h
      exact fraction?_last ha (fun hn => (endsInDigit_eq ha h' hn).trans (by rw [hx]; rfl)) h0 h
    · next hx =>
      rw [ite_eq_right hx] at h
      split at h0
      · next hd =>
        rw [ite_eq_left hd] at h
        exact fraction?_last ha (digitsEnd_last ha (fun hn => (endsInDigit_eq ha h' hn).trans hd)) h0 h
      · exact absurd rfl h0
  · exact absurd rfl h0

theorem skipWs_last {i : USize} (hp : ¬ i < a.usize → endsInDigit a = false) (h : ¬ skipWs a i < a.usize) :
    endsInDigit a = false := by
  fun_induction skipWs a i with
  | case1 i h' hd ih =>
    refine ih (fun hn => (endsInDigit_eq ha h' hn).trans ?_) h
    generalize a.uget i (lt_size h') = b at hd
    revert hd
    simp only [isWs, isDigit, Bool.or_eq_true, beq_iff_eq]
    rintro (((rfl | rfl) | rfl) | rfl) <;> rfl
  | case2 i h' hd => exact absurd h' h
  | case3 i h' => exact hp h'

theorem literalEnd_last {l : List UInt8} (hl : ∀ x ∈ l, isDigit x = false) {i : USize}
    (hp : ¬ i < a.usize → endsInDigit a = false) (h0 : literalEnd a i l ≠ 0) (h : ¬ literalEnd a i l < a.usize) :
    endsInDigit a = false := by
  induction l generalizing i with
  | nil => exact hp h
  | cons x l ih =>
    rw [literalEnd] at h0 h
    split at h0
    · next h' =>
      rw [dite_eq_left h'] at h
      split at h0
      · next hx =>
        rw [ite_eq_left hx] at h
        exact ih (fun y hy => hl y (.tail _ hy))
          (fun hn => (endsInDigit_eq ha h' hn).trans (by rw [hx]; exact hl x (.head _))) h0 h
      · exact absurd rfl h0
    · exact absurd rfl h0

theorem stringEnd_last {i : USize} {esc : Bool} (h0 : stringEnd a i esc ≠ 0) (h : a.size ≤ stringEnd a i esc / 2) :
    endsInDigit a = false := by
  fun_induction stringEnd a i esc with
  | case1 i esc j h' b hx =>
    have e : (2 * (j + 1).toNat + esc.toNat) / 2 = (j + 1).toNat := by have := Bool.toNat_lt esc; omega
    rw [e] at h
    have hn : ¬ j + 1 < a.usize := by rw [USize.lt_iff_toNat_lt, usize_toNat ha]; omega
    exact (endsInDigit_eq ha h' hn).trans (by rw [show a.uget j (lt_size h') = 0x22 from hx]; rfl)
  | case2 i esc j h' b h1 hx k hk ih => exact ih h0 h
  | case5 i esc j h' b h1 h2 h3 k hk ih => exact ih h0 h
  | _ => exact absurd rfl h0

end

/-! ## The machine with jumps -/

/-- The same error, or none in both. -/
@[expose] def SameRun (x y : Except (Nat × Kind) (Array Nat)) : Prop := SameError (fun _ _ => True) x y

theorem SameRun.refl (x : Except (Nat × Kind) (Array Nat)) : SameRun x x := by cases x <;> trivial

theorem SameRun.trans {x y z : Except (Nat × Kind) (Array Nat)} (h : SameRun x y) (h' : SameRun y z) : SameRun x z := by
  cases x <;> cases y <;> cases z <;> first | trivial | exact h.elim | exact h'.elim | exact Eq.trans h h'

theorem same_run (b : ByteArray) (i : Nat) (c : Control) (t t' : Array Nat) {st st' : Stack} (h : Alike st st') :
    SameRun (run b i ⟨c, t, st⟩) (run b i ⟨c, t', st'⟩) := run_alike b _ i c t t' (Nat.le_refl _) h

theorem run_error_ge {b : ByteArray} {i : Nat} {s : State} {p : Nat} {k : Kind} (h : run b i s = .error (p, k)) : i ≤ p := by
  fun_induction run b i s with
  | case1 i s hi s' hs ih => have := ih h; omega
  | case2 i s hi k' hs => cases h; exact Nat.le_refl _
  | case3 i s hi t hs => cases h
  | case4 i s hi k' hs => cases h; exact Nat.le_refl _

theorem skipWs_le {a : ByteArray} (i : USize) (h : i.toNat ≤ a.size) : (skipWs a i).toNat ≤ a.size := by
  fun_induction skipWs a i with
  | case1 i h' _ ih => have := lt_size h'; exact ih (by rw [toNat_succ h']; omega)
  | _ => exact h

theorem plainEnd_le {a : ByteArray} (i : USize) (h : i.toNat ≤ a.size) : (plainEnd a i).toNat ≤ a.size := by
  fun_induction plainEnd a i with
  | case1 i h' _ ih => have := lt_size h'; exact ih (by rw [toNat_succ h']; omega)
  | _ => exact h

theorem stringSkip_le {a : ByteArray} (i : USize) (esc : Bool) (h : i.toNat ≤ a.size) : (stringSkip a i esc).1.toNat ≤ a.size := by
  fun_induction stringSkip a i esc with
  | case1 i esc j h' b hb k hk ih => exact ih ((later_escapeEnd (j + 1)).resolve_left (ne_zero_of_lt hk)).2
  | case4 i esc j h' b hb hb' k hk ih => exact ih ((later_utf8End (j + 1) b).resolve_left (ne_zero_of_lt hk)).2
  | _ => exact plainEnd_le _ h

theorem skip_le {a : ByteArray} (i : USize) (s : State) (h : i.toNat ≤ a.size) : (skip a i s).1.toNat ≤ a.size := by
  unfold skip
  split <;> first | exact stringSkip_le _ _ h | exact digitsEnd_le _ h | exact h | exact skipWs_le _ h

section
variable {a r : ByteArray} (hb : (a ++ r).size < USize.size)
include hb

/-- A step of the machine at a position before the end of the first bytes. -/
theorem run_first {i : USize} (h : i < a.usize) (s : State) :
    run (a ++ r) i.toNat s = match step i.toNat (a.uget i (lt_size h)) s with
      | .ok s' => run (a ++ r) (i + 1).toNat s' | .error k => .error (i.toNat, k) := by
  rw [run_uget (lt_append hb h), uget_append h (lt_append hb h)]; rfl

theorem run_skipWs_first (s : State) (hs : ∀ i b, isWs b = true → step i b s = .ok s) (i : USize) :
    run (a ++ r) i.toNat s = run (a ++ r) (skipWs a i).toNat s := by
  fun_induction skipWs a i with
  | case1 i h hd ih => rw [run_first hb h, hs _ _ hd]; exact ih
  | _ => rfl

theorem run_digitsEnd_first (s : State) (hs : ∀ i b, isDigit b = true → step i b s = .ok s) (i : USize) :
    run (a ++ r) i.toNat s = run (a ++ r) (digitsEnd a i).toNat s := by
  fun_induction digitsEnd a i with
  | case1 i h hd ih => rw [run_first hb h, hs _ _ hd]; exact ih
  | _ => rfl

theorem run_plainEnd_first (nm esc : Bool) (t : Array Nat) (st : Stack) (i : USize) :
    run (a ++ r) i.toNat ⟨.string nm esc .plain, t, st⟩ =
      run (a ++ r) (plainEnd a i).toNat ⟨.string nm esc .plain, t, st⟩ := by
  fun_induction plainEnd a i with
  | case1 i h hd ih =>
    have h1 : a.uget i (lt_size h) ≠ 0x22 := by intro e; rw [e] at hd; simp [isPlain] at hd
    have h2 : a.uget i (lt_size h) ≠ 0x5C := by intro e; rw [e] at hd; simp [isPlain] at hd
    rw [run_first hb h]; simp only [step, stepString, hd, h1, h2, ite_false, ite_true]; exact ih
  | _ => rfl

theorem run_stringSkip_first (nm : Bool) (i : USize) (esc : Bool) (t : Array Nat) (st : Stack) :
    run (a ++ r) i.toNat ⟨.string nm esc .plain, t, st⟩ =
      run (a ++ r) (stringSkip a i esc).1.toNat ⟨.string nm (stringSkip a i esc).2 .plain, t, st⟩ := by
  fun_induction stringSkip a i esc with
  | case1 i esc j h b hx k hk ih =>
    have hx : a.uget j (lt_size h) = 0x5C := hx
    rw [run_plainEnd_first hb, run_first hb h]
    simp only [step, stepString, hx, ite_eq_right (show ¬ (0x5C : UInt8) = 0x22 by decide), ite_true]
    have hk0 : escapeEnd a (j + 1) ≠ 0 := ne_zero_of_lt hk
    have e := escapeEnd_append hb hk0
    have := (run_escape hb (i := j + 1) nm true t st).of_ne (by rw [e]; exact hk0)
    rw [e] at this
    exact this.trans ih
  | case4 i esc j h b hx h8 k hk ih =>
    have hp : isPlain (a.uget j (lt_size h)) = false := plainEnd_end h
    have h8 : ¬ a.uget j (lt_size h) < 0x80 := h8
    have hx : ¬ a.uget j (lt_size h) = 0x5C := hx
    have h1 : ¬ a.uget j (lt_size h) = 0x22 := fun e => h8 (by rw [e]; decide)
    have h3 : ¬ a.uget j (lt_size h) < 0x20 := fun e => h8 (by
      rw [UInt8.lt_iff_toNat_lt] at e ⊢; exact Nat.lt_trans e (by decide))
    rw [run_plainEnd_first hb, run_first hb h]
    simp only [step, stepString, ite_eq_right h1, ite_eq_right hx, hp, Bool.false_eq_true, ite_false, ite_eq_right h3]
    have hk0 : utf8End a (j + 1) (a.uget j (lt_size h)) ≠ 0 := ne_zero_of_lt hk
    have e := utf8End_append hb hk0
    have := run_utf8End hb (j + 1) (a.uget j (lt_size h)) (by rw [e]; exact hk0) nm esc t st j.toNat
    rw [e] at this
    exact this.trans ih
  | _ => exact run_plainEnd_first hb ..

theorem run_skip_first (i : USize) (s : State) :
    run (a ++ r) i.toNat s = run (a ++ r) (skip a i s).1.toNat (skip a i s).2 := by
  unfold skip
  split
  · exact run_stringSkip_first hb ..
  · exact run_digitsEnd_first hb _ (by intro i b h; simp [step, NumberState.step, h]) i
  · exact run_digitsEnd_first hb _ (by intro i b h; simp [step, NumberState.step, h]) i
  · exact run_digitsEnd_first hb _ (by intro i b h; simp [step, NumberState.step, h]) i
  · rfl
  · rfl
  · rfl
  · next c t st _ _ _ _ h1 h2 h3 =>
    apply run_skipWs_first hb
    intro i b h
    cases c with
    | string => exact (h1 _ _ _ rfl).elim
    | number => exact (h2 _ rfl).elim
    | literal => exact (h3 _ rfl).elim
    | _ => simp [step, stepAfter, h]

/-- Whatever follows the bytes `a`, the machine may go on from where `advance` has brought it. -/
theorem advance_spec {i : USize} {s : State} {stop : Bool} {p : USize} {s' : State} (h : advance a i s stop = some (p, s'))
    (hi : i.toNat ≤ a.size) : run (a ++ r) i.toNat s = run (a ++ r) p.toNat s' ∧ p.toNat ≤ a.size ∧
      (¬ p < a.usize ∨ stop = true ∧ s'.control.mode?.isSome = true) := by
  fun_induction advance a i s stop with
  | case1 i s hs => cases h; exact ⟨rfl, hi, .inr (by simpa using hs)⟩
  | case2 i s hs q hq s1 h1 ih =>
    obtain ⟨e, h2⟩ := ih h (by rw [toNat_succ hq]; exact lt_size hq)
    refine ⟨?_, h2⟩
    rw [run_skip_first hb, run_first hb hq, h1]; exact e
  | case3 => cases h
  | case4 i s hs q hq =>
    have e := Option.some.inj h
    have e1 : (skip a i s).1 = p := congrArg (·.1) e
    have e2 : (skip a i s).2 = s' := congrArg (·.2) e
    subst e1 e2
    exact ⟨run_skip_first hb i s, skip_le i s hi, .inl hq⟩

/-! ## The indexer -/

/-- Whatever follows the bytes `a`: if all is right up to their end, the machine gives there the error of `x`, or none. -/
@[expose] def ErrorFrom (a r : ByteArray) (x : Except (Nat × Kind) (Array Nat)) (o : Indexed) : Prop :=
  ∀ c st, follow a o = some (c, st) → SameRun x (run (a ++ r) a.size ⟨c, #[], st⟩)

theorem errorFrom_restart {x : Except (Nat × Kind) (Array Nat)} {o : Indexed} {c : Control} {i : USize} {st : Stack}
    (e : restart a o = (c, i, st)) (hi : i.toNat ≤ a.size) (h : SameRun x (run (a ++ r) i.toNat ⟨c, #[], st⟩)) :
    ErrorFrom a r x o := by
  intro c' st' hf
  unfold follow at hf
  rw [e] at hf
  dsimp only at hf
  split at hf
  · cases hf
  · next p s' hs =>
    cases hf
    obtain ⟨e1, h1, h2⟩ := advance_spec hb hs hi
    have hp : p.toNat = a.size := Nat.le_antisymm h1 (size_le (small_left hb) (h2.resolve_right (by simp)))
    rw [e1, hp] at h
    obtain ⟨c, t, st⟩ := s'
    exact h.trans (same_run _ _ _ _ _ (Alike.refl st))

theorem errorFrom_stopped {x : Except (Nat × Kind) (Array Nat)} {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    (hi : i.toNat ≤ a.size) (hd : ¬ i < a.usize → m = .after → endsInDigit a = false)
    (h : SameRun x (run (a ++ r) i.toNat ⟨m.control, #[], st⟩)) : ErrorFrom a r x (.stopped m i t st) := by
  refine errorFrom_restart hb ?_ hi h
  cases m with
  | after =>
    unfold restart
    exact ite_eq_right fun h' => by rw [hd h'.1 rfl] at h'; exact absurd h'.2 (by simp)
  | _ => rfl

omit hb in
theorem go_end {i : USize} (hi : ¬ i < a.usize) (t : Array Nat) (st : Stack) :
    go a .after i t st = match st with | .nil => .complete t | st => .stopped .after i t st := by
  have e : skipWs a i = i := by rw [skipWs, dite_eq_right hi]
  rw [go.eq_def, e]
  simp only [hi, dite_false]
  cases st <;> rfl

/-- The bytes end after a value, which is not a number. -/
theorem errorFrom_end {x : Except (Nat × Kind) (Array Nat)} {i : USize} {t : Array Nat} {st : Stack}
    (hi : ¬ i < a.usize) (hi' : i.toNat ≤ a.size) (hd : endsInDigit a = false)
    (h : SameRun x (run (a ++ r) i.toNat ⟨.after, #[], st⟩)) : ErrorFrom a r x (go a .after i t st) := by
  rw [go_end hi]
  split
  · refine errorFrom_restart hb (c := .after) (i := a.usize) (st := .nil) ?_ (Nat.le_of_eq (usize_toNat (small_left hb))) ?_
    · unfold restart; exact ite_eq_right (by rw [hd]; simp)
    · rwa [usize_toNat (small_left hb), ← Nat.le_antisymm hi' (size_le (small_left hb) hi)]
  · exact errorFrom_stopped hb hi' (fun _ _ => hd) h

/-- The bytes end with a number, which may go on. -/
theorem errorFrom_number {x : Except (Nat × Kind) (Array Nat)} {j e : USize} {t : Array Nat} {st : Stack}
    (he : ¬ e < a.usize) (hj : j.toNat ≤ e.toNat) (hj' : j.toNat ≤ a.size) (hd : endsInDigit a = true)
    (h : SameRun x (run (a ++ r) j.toNat ⟨.value, #[], st⟩)) : ErrorFrom a r x (go a .after e (t.push (scalarEntry j e 0)) st) := by
  have hs : (startAt (t.push (scalarEntry j e 0)) ((t.push (scalarEntry j e 0)).size - 1)).toUSize = j := by
    have h0 : (0 : USize).toNat = 0 := rfl
    have e1 := (scalarEntry_parts (i := j) (e := e) (k := 0) (by rw [h0]; decide) hj).1
    rw [startAt, Array.size_push, Nat.add_sub_cancel, entryAt_push, ite_eq_left rfl, e1, h0, Nat.shiftRight_eq_div_pow,
      show (8 * j.toNat + 0) / 2 ^ 3 = j.toNat by omega]
    exact USize.ofNat_toNat
  rw [go_end he]
  split
  · refine errorFrom_restart hb (c := .value) (i := j) (st := .nil) ?_ hj' h
    exact (ite_eq_left hd).trans (by rw [hs])
  · refine errorFrom_restart hb (c := .value) (i := j) (st := st) ?_ hj' h
    exact (ite_eq_left ⟨he, hd⟩).trans (by rw [hs])

omit hb in
/-- If a value is right where a value is expected, it is right after `[`. -/
theorem stepValue_ok {i : Nat} {b : UInt8} {x y : Expected} {t : Array Nat} {st : Stack} {s : State}
    (h : stepValue i b x t st = .ok s) : stepValue i b y t st = .ok s := by
  revert h
  unfold stepValue
  repeat' split
  all_goals first | exact id | contradiction | exact nofun

/-- Directly after `[` or `{`, where this is not closed at once, the machine goes on as after a comma, if all is right. -/
theorem sameRun_open {k : USize} (hk : k < a.usize) {c c' : Control} {t : Array Nat} {st : Stack} {s1 : State}
    (hs : ∀ s, step k.toNat (a.uget k (lt_size hk)) ⟨c, t, st⟩ = .ok s →
      step k.toNat (a.uget k (lt_size hk)) ⟨c', t, st⟩ = .ok s)
    (h : SameRun (run (a ++ r) k.toNat ⟨c, t, st⟩) (run (a ++ r) a.size s1)) :
    SameRun (run (a ++ r) k.toNat ⟨c', t, st⟩) (run (a ++ r) a.size s1) := by
  rw [run_first hb hk] at h ⊢
  cases e : step k.toNat (a.uget k (lt_size hk)) ⟨c, t, st⟩ with
  | ok s => rw [e] at h; rw [hs s e]; exact h
  | error x =>
    rw [e] at h
    cases hr : run (a ++ r) a.size s1 with
    | ok _ => rw [hr] at h; exact h.elim
    | error y =>
      rw [hr] at h
      have e' : (k.toNat, x) = y := h
      subst e'
      have := run_error_ge hr
      have := lt_size hk
      omega

theorem errorFrom_open {k : USize} (hk : k < a.usize) {c c' : Control} {t : Array Nat} {st : Stack} {o : Indexed}
    (hs : ∀ s, step k.toNat (a.uget k (lt_size hk)) ⟨c, t, st⟩ = .ok s →
      step k.toNat (a.uget k (lt_size hk)) ⟨c', t, st⟩ = .ok s)
    (h : ErrorFrom a r (run (a ++ r) k.toNat ⟨c, t, st⟩) o) : ErrorFrom a r (run (a ++ r) k.toNat ⟨c', t, st⟩) o :=
  fun c1 st1 hf => sameRun_open hb hk hs (h c1 st1 hf)

/-- `afterOpen` changes no error behind the bytes `a`. -/
theorem sameRun_afterOpen {i : USize} {c : Control} {st : Stack} {s1 : State}
    (h : SameRun (run (a ++ r) i.toNat ⟨afterOpen a i c, #[], st⟩) (run (a ++ r) a.size s1)) :
    SameRun (run (a ++ r) i.toNat ⟨c, #[], st⟩) (run (a ++ r) a.size s1) := by
  unfold afterOpen at h
  split at h
  · dsimp only at h
    split at h
    · next hj =>
      split at h
      · exact h
      · next hx =>
        rw [run_skipWs_first hb _ (by intro i b h; simp [step, h])] at h ⊢
        refine sameRun_open hb hj (fun s hs => ?_) h
        have hw := skipWs_end hj
        simp only [step, hw, Bool.false_eq_true, ite_false, hx] at hs ⊢
        exact stepValue_ok hs
    · exact h
  · exact h

/-- The indexer reads from `i` on, where the machine expects the same. The numbers in the stack of the machine, and its index, are of no
importance. -/
theorem go_errorFrom (m : Mode) (i : USize) (t T : Array Nat) (st S : Stack) (hS : Alike S st) (hi : i.toNat ≤ a.size)
    (hd : ¬ i < a.usize → m = .after → endsInDigit a = false) :
    ErrorFrom a r (run (a ++ r) i.toNat ⟨m.control, T, S⟩) (go a m i t st) := by
  induction hn : a.size - i.toNat using Nat.strongRecOn generalizing m i t T st S with
  | _ n ih =>
  subst hn
  have ha := small_left hb
  have h0 := le_skipWs a i
  have hj := skipWs_le i hi
  rw [run_skipWs_first hb ⟨m.control, T, S⟩ (by intro i b h; cases m <;> simp [Mode.control, step, stepAfter, h]), go.eq_def]
  by_cases h : skipWs a i < a.usize
  · have hw := skipWs_end h
    have h1 := toNat_succ h
    have h2 := lt_size h
    simp only [h, dite_true]
    generalize skipWs a i = j at *
    have cont : ∀ (m : Mode) (k : USize) (t T : Array Nat) (st S : Stack), Alike S st → i.toNat < k.toNat → k.toNat ≤ a.size →
        (¬ k < a.usize → m = .after → endsInDigit a = false) →
        ErrorFrom a r (run (a ++ r) k.toNat ⟨m.control, T, S⟩) (go a m k t st) :=
      fun m k t T st S hS h1 h2 hd => ih _ (by omega) m k t T st S hS h2 hd rfl
    have stop : ∀ t', ErrorFrom a r (run (a ++ r) j.toNat ⟨m.control, T, S⟩) (.stopped m j t' st) :=
      fun t' => errorFrom_stopped hb hj (fun h' => absurd h h') (same_run _ _ _ _ _ hS)
    have token : ∀ {x} (e : USize) (o o' : Indexed), ErrorFrom a r x o' → (i < e → ErrorFrom a r x o) →
        ErrorFrom a r x (if i < e then o else o') := by
      intro x e o o' h1 h2; split
      · next h => exact h2 h
      · exact h1
    have first := run_first hb h ⟨m.control, T, S⟩
    -- the byte that closes an array or object, or a comma, is the last one
    have last : ∀ {k : USize} (hk : k < a.usize), isDigit (a.uget k (lt_size hk)) = false → ¬ k + 1 < a.usize →
        endsInDigit a = false := fun hk hx hn => (endsInDigit_eq ha hk hn).trans hx
    have ws : ∀ (k : USize) (c : Control) (T : Array Nat) (S : Stack),
        (∀ i b, isWs b = true → step i b ⟨c, T, S⟩ = .ok ⟨c, T, S⟩) →
        run (a ++ r) k.toNat ⟨c, T, S⟩ = run (a ++ r) (skipWs a k).toNat ⟨c, T, S⟩ :=
      fun k c T S hs => run_skipWs_first hb _ hs k
    cases m with
    | value =>
      have val : ∀ {s}, stepValue j.toNat (a.uget j (lt_size h)) .value T S = .ok s →
          run (a ++ r) j.toNat ⟨Mode.control .value, T, S⟩ = run (a ++ r) (j + 1).toNat s := by
        intro s hs
        rw [first]; simp only [Mode.control, step, hw, Bool.false_eq_true, ite_false, hs]
      have literal : ∀ (y : UInt8) (l : List UInt8) (c : Nat) (u : USize), (∀ x ∈ y :: l, isDigit x = false) →
          isDigit (a.uget j (lt_size h)) = false →
          stepValue j.toNat (a.uget j (lt_size h)) .value T S = .ok ⟨.literal (y :: l), T.push c, S⟩ →
          ErrorFrom a r (run (a ++ r) j.toNat ⟨Mode.control .value, T, S⟩) (if i < literalEnd a (j + 1) (y :: l) then
              go a .after (literalEnd a (j + 1) (y :: l)) (t.push (scalarEntry j (literalEnd a (j + 1) (y :: l)) u)) st
            else .stopped .value j t st) := by
        intro y l c u hl hx hs
        refine token _ _ _ (stop t) fun hlt => ?_
        have hne := ne_zero_of_lt hlt
        have e := literalEnd_append hb hne
        have hr := (run_literal hb y l (j + 1) (T.push c) S).of_ne (by rw [e]; exact hne)
        rw [e] at hr
        rw [val hs, hr]
        exact cont .after _ _ _ _ _ hS (USize.lt_iff_toNat_lt.1 hlt) ((later_literalEnd y l (j + 1)).resolve_left hne).2
          fun hn _ => literalEnd_last ha hl (last h hx) hne hn
      dsimp only
      by_cases b1 : a.uget j (lt_size h) = 0x22
      · rw [ite_eq_left b1]
        refine token _ _ _ (stop t) fun hlt => ?_
        have hne := ne_zero_of_lt hlt
        have hv : stringEnd a (j + 1) false ≠ 0 := by intro e; rw [e] at hne; exact hne rfl
        have e := stringEnd_append hb hv
        have hr := (run_string_token hb false (j + 1) (T.push (8 * j.toNat + kString)) S).2.of_ne (by rw [e]; exact hne)
        rw [e] at hr
        rw [val (s := ⟨.string false false .plain, T.push (8 * j.toNat + kString), S⟩) (by rw [b1]; rfl), hr]
        have hle := (stringEnd_le (a := a) (j + 1) false).resolve_left hv
        have ht := toNat_stringEnd ha (j + 1)
        exact cont .after _ _ _ _ _ hS (USize.lt_iff_toNat_lt.1 hlt) (by rw [ht]; exact hle.2)
          fun hn _ => stringEnd_last ha hv (by have := size_le ha hn; rwa [ht] at this)
      rw [ite_eq_right b1]
      by_cases b2 : a.uget j (lt_size h) = 0x5B
      · rw [ite_eq_left b2]
        have hk := le_skipWs a (j + 1)
        split
        · next hk' =>
          have hw' := skipWs_end hk'
          have hs := toNat_succ hk'
          have hl := lt_size hk'
          rw [val (s := ⟨.valueOrClose, (T.push (8 * j.toNat + kArray)).push 0, .array T.size S⟩)
            (by rw [b2]; rfl), ws _ _ _ _ (by intro i b h; simp [step, h])]
          generalize skipWs a (j + 1) = k at *
          split
          · next hc =>
            rw [run_first hb hk', hc]
            exact cont .after (k + 1) _ _ _ _ hS (by omega) (by omega) fun hn _ => last hk' (by rw [hc]; rfl) hn
          · next hc =>
            refine errorFrom_open hb hk' (c := .value) ?_ (cont .value k _ _ _ (.array T.size S) hS (by omega) (by omega)
              fun hn => absurd hk' hn)
            intro s hs
            simp only [step, hw', hc, Bool.false_eq_true, ite_false] at hs ⊢
            exact stepValue_ok hs
        · exact stop t
      rw [ite_eq_right b2]
      by_cases b3 : a.uget j (lt_size h) = 0x7B
      · rw [ite_eq_left b3]
        have hk := le_skipWs a (j + 1)
        split
        · next hk' =>
          have hw' := skipWs_end hk'
          have hs := toNat_succ hk'
          have hl := lt_size hk'
          rw [val (s := ⟨.nameOrClose, (T.push (8 * j.toNat + kObject)).push 0, .object T.size S⟩)
            (by rw [b3]; rfl), ws _ _ _ _ (by intro i b h; simp [step, h])]
          generalize skipWs a (j + 1) = k at *
          split
          · next hc =>
            rw [run_first hb hk', hc]
            exact cont .after (k + 1) _ _ _ _ hS (by omega) (by omega) fun hn _ => last hk' (by rw [hc]; rfl) hn
          · next hc =>
            refine errorFrom_open hb hk' (c := .name) ?_ (cont .name k _ _ _ (.object T.size S) hS (by omega) (by omega)
              fun hn => absurd hk' hn)
            intro s hs
            simp only [step, hw', hc, Bool.false_eq_true, ite_false] at hs ⊢
            split at hs
            · next hq => rw [ite_eq_left hq]; exact hs
            · cases hs
        · exact stop t
      rw [ite_eq_right b3]
      by_cases b4 : a.uget j (lt_size h) = 0x2D ∨ isDigit (a.uget j (lt_size h)) = true
      · rw [ite_eq_left b4]
        refine token _ _ _ (stop t) fun hlt => ?_
        obtain ⟨s, hs, _, hr⟩ := run_number_token hb (lt_append hb h) .value
          (by rw [uget_append h (lt_append hb h)]; exact b4) T S
        rw [uget_append h (lt_append hb h)] at hs hr
        have hl : Later a j (integerEnd a (if a.uget j (lt_size h) = 0x2D then j + 1 else j)) := by
          split
          · exact .next h (later_integerEnd _)
          · exact later_integerEnd _
        generalize (if a.uget j (lt_size h) = 0x2D then j + 1 else j) = q at *
        have hne := ne_zero_of_lt hlt
        have hl := hl.resolve_left hne
        by_cases he : integerEnd a q < a.usize
        · have e := integerEnd_append hb hne he
          have hr := hr.of_ne (by rw [e]; exact hne)
          rw [e] at hr
          rw [val hs, hr]
          exact cont .after _ _ _ _ _ hS (USize.lt_iff_toNat_lt.1 hlt) hl.2 fun hn => absurd he hn
        · exact errorFrom_number hb he (Nat.le_of_lt hl.1) hj (integerEnd_last ha hne he) (same_run _ _ _ _ _ hS)
      rw [ite_eq_right b4]
      have b5 : isDigit (a.uget j (lt_size h)) = false := by simpa using fun h => b4 (.inr h)
      by_cases n1 : a.uget j (lt_size h) = 0x6E
      · rw [ite_eq_left n1]
        exact literal _ _ _ _ (by decide) b5 (by rw [n1]; rfl)
      rw [ite_eq_right n1]
      by_cases n2 : a.uget j (lt_size h) = 0x74
      · rw [ite_eq_left n2]
        exact literal _ _ _ _ (by decide) b5 (by rw [n2]; rfl)
      rw [ite_eq_right n2]
      by_cases n3 : a.uget j (lt_size h) = 0x66
      · rw [ite_eq_left n3]
        exact literal _ _ _ _ (by decide) b5 (by rw [n3]; rfl)
      rw [ite_eq_right n3]
      exact stop t
    | name =>
      dsimp only
      split
      · next b1 =>
        refine token _ _ _ (stop t) fun hlt => ?_
        have hne := ne_zero_of_lt hlt
        have hv : stringEnd a (j + 1) false ≠ 0 := by intro e; rw [e] at hne; exact hne rfl
        have e := stringEnd_append hb hv
        have hr := (run_string_token hb true (j + 1) (T.push (8 * j.toNat + kString)) S).2.of_ne (by rw [e]; exact hne)
        rw [e] at hr
        split
        · next hc =>
          split
          · next b2 =>
            have h3 := le_skipWs a (stringEnd a (j + 1) false / 2).toUSize
            have h4 := USize.lt_iff_toNat_lt.1 hlt
            have hs := toNat_succ hc
            have hl := lt_size hc
            have hj : step j.toNat (a.uget j (lt_size h)) ⟨Mode.control .name, T, S⟩ =
              .ok ⟨.string true false .plain, T.push (8 * j.toNat + kString), S⟩ := by rw [b1]; rfl
            rw [first, hj]
            dsimp only
            rw [hr, ws _ _ _ _ (by intro i b h; simp [step, h]), run_first hb hc, b2]
            exact cont .value _ _ _ _ _ hS (by omega) (by omega) fun _ h => by cases h
          · exact stop t
        · exact stop t
      · exact stop t
    | after =>
      dsimp only
      cases st with
      | nil => exact stop t
      | array o st' =>
        cases S with
        | array o' S' =>
          dsimp only
          split
          · next b1 =>
            rw [first, b1]
            exact cont .value (j + 1) _ _ _ (.array o' S') hS (by omega) (by omega) fun _ h => by cases h
          · next b1 =>
            split
            · next b2 =>
              rw [first, b2]
              exact cont .after (j + 1) _ _ _ S' hS (by omega) (by omega) fun hn _ => last h (by rw [b2]; rfl) hn
            · exact stop t
        | _ => exact hS.elim
      | object o st' =>
        cases S with
        | object o' S' =>
          dsimp only
          split
          · next b1 =>
            rw [first, b1]
            exact cont .name (j + 1) _ _ _ (.object o' S') hS (by omega) (by omega) fun _ h => by cases h
          · next b1 =>
            split
            · next b2 =>
              rw [first, b2]
              exact cont .after (j + 1) _ _ _ S' hS (by omega) (by omega) fun hn _ => last h (by rw [b2]; rfl) hn
            · exact stop t
        | _ => exact hS.elim
  · have hd' : m = .after → endsInDigit a = false := fun hm => skipWs_last ha (fun hn => hd hn hm) h
    have fin := errorFrom_stopped hb (t := t) hj (fun _ => hd') (same_run (a ++ r) (skipWs a i).toNat m.control T #[] hS)
    simp only [h, dite_false]
    cases m with
    | after =>
      have e := errorFrom_end hb (t := t) h hj (hd' rfl) (same_run (a ++ r) (skipWs a i).toNat .after T #[] hS)
      rw [go_end h] at e
      cases st <;> exact e
    | _ => exact fin

/-- **If `pass` finds nothing wrong**, then whatever follows the bytes, the machine gives the same error from where `pass` has come to as
from where it began, or none. -/
theorem pass_spec {n : USize} {c c' : Control} {st st' : Stack} (hn : n.toNat ≤ a.size) (h : pass a n c st = some (c', st')) :
    SameRun (run (a ++ r) n.toNat ⟨c, #[], st⟩) (run (a ++ r) a.size ⟨c', #[], st'⟩) := by
  unfold pass at h
  split at h
  · cases h
  · next i s hs =>
    obtain ⟨e, h1, h2⟩ := advance_spec hb hs hn
    obtain ⟨c1, t1, st1⟩ := s
    refine sameRun_afterOpen hb ?_
    rw [e]
    split at h
    · next hi =>
      split at h
      · cases h
      · next m hm =>
        have hc : c1 = m.control := by cases c1 <;> cases hm <;> rfl
        subst hc
        exact go_errorFrom hb m i _ t1 st1 st1 (Alike.refl _) h1 (fun hn => absurd hi hn) c' st' h
    · next hi =>
      cases h
      rw [Nat.le_antisymm h1 (size_le (small_left hb) hi)]
      exact same_run _ _ _ _ _ (Alike.refl st1)

end

end JsonLib.Internal
