/-
# Derived readers read in a window of a text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The readers from the text of derived structures and inductive types (`JsonLib.Internal.FromFields`,
`JsonLib.Internal.FromVariants`)
read in a window of a text as in the text (`Local`, see `JsonLib.Internal.TextWindow`), where their readers of the fields
do. Their
steps do: the names of members (`memberFrom_win`, `nameAt_win`, `plainNameAt_win`), values skipped (`skipFrom_win`), the next
member (`nextMember_win`), and the end of an object (`closeAt_win`). Where a step finds nothing in the text, it finds nothing in
the window either (`memberFrom_unwin`, `plainNameAt_zero_win`, `nextMember_zero_win`): for that the other direction is
proved, from
the window to the text. The readers are composed field by field (`fieldText_local`, `closeText_local`, `objectText_local`) and
constructor by constructor (`variantText_local`), as their laws are; the deriving handler generates the proof from these parts.
-/
module

public import JsonLib.Internal.FromVariants
public import JsonLib.Internal.TextWindow
public import JsonLib.Internal.Cursor

public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

open JsonLib.Internal.RawName JsonLib.Internal.Cursor

/-! ## Names -/

/-- `rawStringFrom`, with its end in `Nat`. -/
theorem rawStringFrom_eq {a : ByteArray} (hs : a.size < USize.size) (j : USize) (s : String) :
    rawStringFrom a j s =
      if h : j.toNat + 1 + s.utf8ByteSize < a.size then
        if a[j.toNat + 1 + s.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) s 0 then (j.toNat + 1 + s.utf8ByteSize).toUSize + 1
        else 0
      else 0 := by
  obtain ⟨hiff, heq⟩ := raw_end hs j s.utf8ByteSize
  unfold rawStringFrom
  dsimp only
  by_cases hn : j.toNat + 1 + s.utf8ByteSize < a.size
  · rw [dite_eq_left (hiff.2 hn), dite_eq_left hn]
    have hu : (j.toNat + 1 + s.utf8ByteSize).toUSize.toNat = j.toNat + 1 + s.utf8ByteSize := usize_toNat_lt hs hn
    simp only [heq hn, (uget_of_toNat _ (by rw [hu]; exact hn) hu).2]
  · rw [dite_eq_right (mt hiff.1 hn), dite_eq_right hn]

/-- Where `key` answers, it answers as `nameAt` does. -/
theorem key_eq {a : ByteArray} {cur : USize} {first : Bool} {s : String} (hs : a.size < USize.size)
    (h : key a cur first s ≠ 0) : key a cur first s = nameAt a cur first s := plainNameAt_eq hs h


/-- What `fits` tests, field by field: none of the four limits, no lone surrogate or repeated name to refuse, no byte order mark
to skip, and positions in a `USize`. -/
theorem fits_iff {o : ReadOptions} {a : ByteArray} :
    fits o a = true ↔
      o.limits.maxBytes = none ∧ o.limits.maxDepth = none ∧ o.limits.maxDigits = none ∧ o.limits.maxStringLength = none ∧
      o.loneSurrogates ≠ .reject ∧ o.repeatedNames ≠ .reject ∧ o.skipBom = false ∧ a.size < USize.size := by
  rcases o with ⟨rn, ls, ⟨b, d, g, st⟩, bom⟩
  cases rn <;> cases ls <;>
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Option.isNone_iff_eq_none, ne_eq,
      reduceCtorEq, not_false_eq_true, not_true_eq_false, Bool.false_eq_true, and_true, and_false, false_and, true_and,
      and_assoc]

theorem directFits_of_fits {o : ReadOptions} {a : ByteArray} (h : fits o a = true) : directFits a o = true := by
  obtain ⟨hb, hd, hg, hst, hls, hrn, hbom, hs⟩ := fits_iff.1 h
  have hl : o.limits = {} := by
    rcases hlim : o.limits with ⟨_, _, _, _⟩
    simp only [hlim] at hb hd hg hst
    subst hb hd hg hst
    rfl
  simp [directFits, hl, hls, hrn, hbom, hs]


/-- `memberFrom` in the window, for tests `okA` in the text and `okB` in the window that agree on names that end inside the
window. -/
theorem memberFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) {okA okB : USize → Nat → Bool}
    (hok : ∀ j v, s.toNat ≤ j.toNat → j.toNat + 2 ≤ v / 2 → v / 2 ≤ s.toNat + b.size → okA j v = true →
      okB (j - s) (v - 2 * s.toNat) = true)
    {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : memberFrom a i okA ≠ 0)
    (hE : (memberFrom a i okA).toNat ≤ s.toNat + b.size) : memberFrom b (i - s) okB = memberFrom a i okA - s := by
  have hsm := w.small
  have hle := w.le
  unfold memberFrom at h0 hE ⊢
  dsimp only at h0 hE ⊢
  have hJi := le_skipWs a i
  generalize hJ : skipWs a i = J at h0 hE hJi ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hq : a.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 hE ⊢
  generalize hV : stringEnd a (J + 1) false = V at h0 hE ⊢
  generalize he : (V / 2).toUSize = e at h0 hE ⊢
  by_cases hc : i < e ∧ okA J V = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 hE ⊢
  have hCe := le_skipWs a e
  generalize hC : skipWs a e = C at h0 hE hCe ⊢
  by_cases hk : C < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 hE ⊢
  by_cases hd : a.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd] at hE ⊢
  have hsC := toNat_succ hk
  have hsJ := toNat_succ hj
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : V ≠ 0 := by
    intro h; rw [h] at he; rw [← he] at hie; simp at hie
  have bd := stringEnd_bound a (J + 1) false (by rw [hV]; exact hV0)
  rw [hV] at bd
  have heN : e.toNat = V / 2 := by rw [← he]; exact toUSize_toNat_ws (by omega)
  have hJ' : skipWs a i = J := hJ
  rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
  have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ← Win.succ_sub,
    stringEnd_win w (by omega) (by rw [hV]; exact hV0) (by rw [hV]; omega), hV]
  have heB : ((V - 2 * s.toNat) / 2).toUSize = e - s :=
    usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega)]; omega)
  rw [heB, ite_eq_left ⟨usub_lt_ws h1 (by omega) hc.1, hok J V (by omega) (by omega) (by omega) hc.2⟩]
  rw [← hC, skipWs_eq_ws w (by omega) (by rw [hC]; omega), hC]
  have hb2 := (w.lt_iff (show s.toNat ≤ C.toNat by omega)).2 (show C.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb2, w.uget (by omega) hb2 hk, ite_eq_left hd, Win.succ_sub]

/-- Where `memberFrom` finds a name and a colon, the position after the colon is after `i` and not beyond the text. -/
theorem memberFrom_bound (a : ByteArray) (i : USize) (ok : USize → Nat → Bool) (h0 : memberFrom a i ok ≠ 0) :
    i.toNat < (memberFrom a i ok).toNat ∧ (memberFrom a i ok).toNat ≤ a.size := by
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  split at h0
  case isFalse => exact absurd rfl h0
  next hj =>
  rw [dite_eq_left hj]
  split at h0
  case isFalse => exact absurd rfl h0
  next hq =>
  rw [ite_eq_left hq]
  split at h0
  case isFalse => exact absurd rfl h0
  next hc =>
  rw [ite_eq_left hc]
  split at h0
  case isFalse => exact absurd rfl h0
  next hk =>
  rw [dite_eq_left hk]
  split at h0
  case isFalse => exact absurd rfl h0
  next hd =>
  rw [ite_eq_left hd, toNat_succ hk]
  have := lt_size hk
  have := USize.lt_iff_toNat_lt.1 hc.1
  have := le_skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize
  omega

/-- `memberAt` in the window, for functions `fA` in the text and `fB` in the window that agree where `fA` ends inside the
window. -/
theorem memberAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {fA fB : USize → USize}
    (hf : ∀ i, s.toNat ≤ i.toNat → fA i ≠ 0 → (fA i).toNat ≤ s.toNat + b.size → fB (i - s) = fA i - s)
    (hfb : ∀ i, fA i ≠ 0 → i.toNat < (fA i).toNat)
    {cur : USize} {first : Bool} (h1 : s.toNat ≤ cur.toNat) (h0 : memberAt a cur first fA ≠ 0)
    (hE : (memberAt a cur first fA).toNat ≤ s.toNat + b.size) :
    memberAt b (cur - s) first fB = memberAt a cur first fA - s := by
  unfold memberAt at h0 hE ⊢
  dsimp only at h0 hE ⊢
  have hJi := le_skipWs a cur
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  have hsJ := toNat_succ hj
  cases first with
  | true =>
    simp only [ite_true] at h0 hE ⊢
    by_cases hc : a.uget (skipWs a cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hc] at h0; exact absurd rfl h0
    rw [ite_eq_right hc] at h0 hE ⊢
    have := hfb _ h0
    rw [skipWs_eq_ws w h1 (by omega)]
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a cur).toNat by omega)).2 (by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_right hc]
    exact hf _ (by omega) h0 hE
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 hE ⊢
    by_cases hc : a.uget (skipWs a cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
    rw [ite_eq_left hc] at h0 hE ⊢
    have := hfb _ h0
    rw [skipWs_eq_ws w h1 (by omega)]
    have hb := (w.lt_iff (show s.toNat ≤ (skipWs a cur).toNat by omega)).2 (by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hc, ← Win.succ_sub]
    exact hf _ (by omega) h0 hE

/-- `nameIs` in the window, for a name that ends inside the window. -/
theorem nameIs_win {a b : ByteArray} {s : USize} (w : Win a b s) {str : String} (j : USize) (v : Nat)
    (h1 : s.toNat ≤ j.toNat) (h2 : j.toNat + 2 ≤ v / 2) (h3 : v / 2 ≤ s.toNat + b.size) (h : nameIs a j v str = true) :
    nameIs b (j - s) (v - 2 * s.toNat) str = true := by
  have hle := w.le
  have hj : j < a.usize := w.a_lt (by omega)
  have hs := toNat_succ hj
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨hm, hn⟩, he⟩ := h
  have hb := (w.lt_iff h1).2 (show j.toNat < s.toNat + b.size by omega)
  have hs' := toNat_succ hb
  rw [Win.sub_toNat h1] at hs'
  refine ⟨⟨by omega, by rw [hs']; omega⟩, ?_⟩
  rw [← Win.succ_sub, equalFrom_win w (j + 1) 0 (by omega) (by omega)]
  exact he

/-- Where `nameAt` finds the name, the position of the value is after `cur` and not beyond the text. -/
theorem nameAt_bound (a : ByteArray) (cur : USize) (first : Bool) (str : String) (h0 : nameAt a cur first str ≠ 0) :
    cur.toNat < (nameAt a cur first str).toNat ∧ (nameAt a cur first str).toNat ≤ a.size := by
  unfold nameAt memberAt at h0 ⊢
  dsimp only at h0 ⊢
  have hJi := le_skipWs a cur
  split at h0
  case isFalse => exact absurd rfl h0
  next hj =>
  rw [dite_eq_left hj]
  have := toNat_succ hj
  cases first with
  | true =>
    simp only [ite_true] at h0 ⊢
    split at h0
    case isTrue => exact absurd rfl h0
    next hc =>
    rw [ite_eq_right hc]
    have := memberFrom_bound a _ _ h0
    simp only [nameFrom] at this ⊢
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 ⊢
    split at h0
    case isFalse => exact absurd rfl h0
    next hc =>
    rw [ite_eq_left hc]
    have := memberFrom_bound a _ _ h0
    simp only [nameFrom] at this ⊢
    omega

/-- `nameAt` in the window: where the next member has the name `str` in the text, and its value begins inside the window, the
same holds in the window, with the position shifted by `s`. -/
theorem nameAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h0 : nameAt a cur first str ≠ 0) (hE : (nameAt a cur first str).toNat ≤ s.toNat + b.size) :
    nameAt b (cur - s) first str = nameAt a cur first str - s := by
  unfold nameAt at h0 hE ⊢
  refine memberAt_win w (fun i hi h0 hE => ?_) (fun i h0 => (memberFrom_bound a i _ h0).1) h1 h0 hE
  exact memberFrom_win w (fun j v hj h2 h3 h => nameIs_win w j v hj h2 h3 h) hi h0 hE

/-! ## A given string, as a value -/

/-- `rawStringFrom` in the window, where the string ends inside the window. -/
theorem rawStringFrom_win {a b : ByteArray} {s : USize} (w : Win a b s) {j : USize} {str : String} (h1 : s.toNat ≤ j.toNat)
    (h0 : rawStringFrom a j str ≠ 0) (hE : (rawStringFrom a j str).toNat ≤ s.toNat + b.size) :
    rawStringFrom b (j - s) str = rawStringFrom a j str - s := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hsm] at h0 hE ⊢
  rw [rawStringFrom_eq hbs]
  by_cases hn : j.toNat + 1 + str.utf8ByteSize < a.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 hE ⊢
  by_cases hc : a[j.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at hE ⊢
  have hu : (j.toNat + 1 + str.utf8ByteSize).toUSize.toNat = j.toNat + 1 + str.utf8ByteSize := toUSize_toNat_ws (by omega)
  have hus : ((j.toNat + 1 + str.utf8ByteSize).toUSize + 1).toNat = j.toNat + 1 + str.utf8ByteSize + 1 := by
    rw [USize.toNat_add, hu, USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  rw [hus] at hE
  have hjs := Win.sub_toNat h1
  have hn' : (j - s).toNat + 1 + str.utf8ByteSize < b.size := by omega
  rw [dite_eq_left hn']
  have hg := w.get _ hn'
  have e1 : s.toNat + ((j - s).toNat + 1 + str.utf8ByteSize) = j.toNat + 1 + str.utf8ByteSize := by omega
  simp only [e1] at hg
  have hj : j < a.usize := w.a_lt (by omega)
  rw [← Win.succ_sub, equalFrom_win w (j + 1) 0 (by have := toNat_succ hj; omega)
    (by have := toNat_succ hj; omega), hg, ite_eq_left hc]
  refine usub_eq_ws (by omega) ?_
  rw [hus, USize.toNat_add, toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Where `rawStringFrom` reads a name, it ends after its start and inside the text. -/
theorem rawStringFrom_bound_ws {a : ByteArray} {j : USize} {str : String} (hs : a.size < USize.size)
    (h0 : rawStringFrom a j str ≠ 0) : j.toNat < (rawStringFrom a j str).toNat := by
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hs] at h0 ⊢
  by_cases hn : j.toNat + 1 + str.utf8ByteSize < a.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 ⊢
  by_cases hc : a[j.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom a (j + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc, USize.toNat_add, toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega


/-! ## Values skipped -/

section
variable {a b : ByteArray} {s : USize}


/-- Where `skipScalar` skips a value, it ends after the white space before it, and not beyond the text. -/
theorem skipScalar_bound (hs : a.size < USize.size) {i : USize} (h0 : skipScalar a i ≠ 0) :
    (skipWs a i).toNat < (skipScalar a i).toNat ∧ (skipScalar a i).toNat ≤ a.size := by
  unfold skipScalar at h0 ⊢
  dsimp only at h0 ⊢
  generalize hJ : skipWs a i = J at h0 ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  have hsJ := toNat_succ hj
  by_cases c1 : a.uget J (lt_size hj) = 0x22
  · rw [ite_eq_left c1] at h0 ⊢
    by_cases hie : i < (stringEnd a (J + 1) false / 2).toUSize
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie]
    have hV0 : stringEnd a (J + 1) false ≠ 0 := by
      intro h; rw [h] at hie; simp [USize.lt_iff_toNat_lt] at hie
    have bd := stringEnd_bound a (J + 1) false hV0
    rw [toUSize_toNat_wk (by omega)]; omega
  rw [ite_eq_right c1] at h0 ⊢
  by_cases c2 : a.uget J (lt_size hj) = 0x2D ∨ isDigit (a.uget J (lt_size hj)) = true
  · rw [ite_eq_left c2] at h0 ⊢
    by_cases hie : i < numberEnd a J (a.uget J (lt_size hj))
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie]
    have hne := ne_zero_ws hie
    unfold numberEnd at hne ⊢
    by_cases hm : a.uget J (lt_size hj) = 0x2D
    · simp only [hm, ite_true] at hne ⊢
      have := later_pos_wn (later_integerEnd (a := a) _) hne; omega
    · simp only [hm, ite_false] at hne ⊢
      have := later_pos_wn (later_integerEnd (a := a) _) hne; omega
  rw [ite_eq_right c2] at h0 ⊢
  have lit : ∀ (x : UInt8) (r : List UInt8), (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r)
      else 0) ≠ 0 →
      J.toNat < (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ∧
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ≤ a.size := by
    intro x r h
    by_cases hie : i < literalEnd a (J + 1) (x :: r)
    case neg => rw [ite_eq_right hie] at h; exact absurd rfl h
    rw [ite_eq_left hie]
    have := later_pos_wn (later_literalEnd (a := a) x r (J + 1)) (ne_zero_ws hie)
    omega
  by_cases c3 : a.uget J (lt_size hj) = 0x6E
  · rw [ite_eq_left c3] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c3] at h0 ⊢
  by_cases c4 : a.uget J (lt_size hj) = 0x74
  · rw [ite_eq_left c4] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c4] at h0 ⊢
  by_cases c5 : a.uget J (lt_size hj) = 0x66
  · rw [ite_eq_left c5] at h0 ⊢; exact lit _ _ h0
  rw [ite_eq_right c5] at h0; exact absurd rfl h0

/-- `if i < e then e else 0` in the window, where `e` is shifted. -/
theorem ite_lt_win_wk {i e e' : USize} (h1 : s.toNat ≤ i.toNat) (hie : i < e) (he : e' = e - s) :
    (if i - s < e' then e' else 0) = (if i < e then e else 0) - s := by
  have := USize.lt_iff_toNat_lt.1 hie
  rw [he, ite_eq_left hie, ite_eq_left ((sub_lt_sub_wn h1 (by omega)).2 hie)]

/-- `skipScalar` in the window, where the value ends inside the window. -/
theorem skipScalar_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : skipScalar a i ≠ 0)
    (hE : (skipScalar a i).toNat ≤ s.toNat + b.size) : skipScalar b (i - s) = skipScalar a i - s := by
  have hsm := w.small
  have hle := w.le
  have bd := skipScalar_bound hsm h0
  have hJi := le_skipWs a i
  unfold skipScalar at h0 hE bd ⊢
  dsimp only at h0 hE bd ⊢
  generalize hJ : skipWs a i = J at h0 hE bd hJi ⊢
  have hJ' : skipWs a i = J := hJ
  rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE bd ⊢
  have hsJ := toNat_succ hj
  have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb, w.uget (by omega) hb hj]
  by_cases c1 : a.uget J (lt_size hj) = 0x22
  · rw [ite_eq_left c1] at h0 hE bd; rw [ite_eq_left c1, ite_eq_left c1]
    by_cases hie : i < (stringEnd a (J + 1) false / 2).toUSize
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie] at hE bd
    have hV0 : stringEnd a (J + 1) false ≠ 0 := by
      intro h; rw [h] at hie; simp [USize.lt_iff_toNat_lt] at hie
    have sb := stringEnd_bound a (J + 1) false hV0
    rw [toUSize_toNat_wk (by omega)] at hE
    refine ite_lt_win_wk h1 hie ?_
    rw [← Win.succ_sub, stringEnd_win w (by omega) hV0 (by omega)]
    exact usub_eq_ws (by rw [toUSize_toNat_wk (by omega)]; omega)
      (by rw [toUSize_toNat_wk (by omega), toUSize_toNat_wk (by omega)]; omega)
  rw [ite_eq_right c1] at h0 hE bd; rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : a.uget J (lt_size hj) = 0x2D ∨ isDigit (a.uget J (lt_size hj)) = true
  · rw [ite_eq_left c2] at h0 hE bd; rw [ite_eq_left c2, ite_eq_left c2]
    by_cases hie : i < numberEnd a J (a.uget J (lt_size hj))
    case neg => rw [ite_eq_right hie] at h0; exact absurd rfl h0
    rw [ite_eq_left hie] at hE bd
    refine ite_lt_win_wk h1 hie ?_
    have hne := ne_zero_ws hie
    unfold numberEnd at hne hE ⊢
    by_cases hm : a.uget J (lt_size hj) = 0x2D
    · simp only [hm, ite_true] at hne hE ⊢
      rw [← Win.succ_sub]; exact integerEnd_win w (by omega) hne hE
    · simp only [hm, ite_false] at hne hE ⊢
      exact integerEnd_win w (by omega) hne hE
  rw [ite_eq_right c2] at h0 hE bd; rw [ite_eq_right c2, ite_eq_right c2]
  have lit : ∀ (x : UInt8) (r : List UInt8), (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r)
      else 0) ≠ 0 →
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0).toNat ≤ s.toNat + b.size →
      (if i - s < literalEnd b (J - s + 1) (x :: r) then literalEnd b (J - s + 1) (x :: r) else 0) =
      (if i < literalEnd a (J + 1) (x :: r) then literalEnd a (J + 1) (x :: r) else 0) - s := by
    intro x r h h'
    by_cases hie : i < literalEnd a (J + 1) (x :: r)
    case neg => rw [ite_eq_right hie] at h; exact absurd rfl h
    rw [ite_eq_left hie] at h'
    refine ite_lt_win_wk h1 hie ?_
    rw [← Win.succ_sub]; exact literalEnd_win w _ (by omega) (ne_zero_ws hie) h'
  by_cases c3 : a.uget J (lt_size hj) = 0x6E
  · rw [ite_eq_left c3] at h0 hE; rw [ite_eq_left c3, ite_eq_left c3]; exact lit _ _ h0 hE
  rw [ite_eq_right c3] at h0 hE; rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : a.uget J (lt_size hj) = 0x74
  · rw [ite_eq_left c4] at h0 hE; rw [ite_eq_left c4, ite_eq_left c4]; exact lit _ _ h0 hE
  rw [ite_eq_right c4] at h0 hE; rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : a.uget J (lt_size hj) = 0x66
  · rw [ite_eq_left c5] at h0 hE; rw [ite_eq_left c5, ite_eq_left c5]; exact lit _ _ h0 hE
  rw [ite_eq_right c5] at h0; exact absurd rfl h0

/-! ## Any value -/

/-- One step of `skipFrom`, with the calls one step further given as `rec`: `skipFrom a (n + 1)` is this step with
`rec := skipFrom a n` (`skipFrom_succ_wk`). -/
def skipBody_wk (a : ByteArray) (rec : Nat → SkipMode → USize → USize) (depth : Nat) (m : SkipMode) (i : USize) : USize :=
  match m with
  | .value =>
    let j := skipWs a i
    if h : j < a.usize then
      let b := a.uget j (lt_size h)
      if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x5D then k + 1
          else if depth = 0 then 0 else rec (depth - 1) .elems k
        else 0
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x7D then k + 1
          else if depth = 0 then 0 else rec (depth - 1) .members k
        else 0
      else skipScalar a i
    else 0
  | .elems =>
    let c := rec depth .value i
    if c = 0 then 0
    else
      let j := skipWs a c
      if h : j < a.usize then
        let b := a.uget j (lt_size h)
        if b = 0x2C then rec depth .elems (j + 1)
        else if b = 0x5D then j + 1 else 0
      else 0
  | .members =>
    let c := memberFrom a i fun _ _ => true
    if c = 0 then 0
    else
      let c := rec depth .value c
      if c = 0 then 0
      else
        let j := skipWs a c
        if h : j < a.usize then
          let b := a.uget j (lt_size h)
          if b = 0x2C then rec depth .members (j + 1)
          else if b = 0x7D then j + 1 else 0
        else 0

/-- `skipFrom` with one more unit of fuel is one step of `skipBody_wk`, with `n` units for what it skips inside. -/
theorem skipFrom_succ_wk (a : ByteArray) (n d : Nat) (m : SkipMode) (i : USize) :
    skipFrom a (n + 1) d m i = skipBody_wk a (skipFrom a n) d m i := by
  cases m <;> rw [skipFrom] <;> rfl

/-- A step of `skipFrom` in the window, where the calls one step further read in the window as in the text: those that the
step makes after `i`, or that end before the step ends. -/
theorem skipBody_win (w : Win a b s) {ra rb : Nat → SkipMode → USize → USize} {d : Nat} {m : SkipMode} {i : USize}
    (hbd : ∀ d' m' j, ra d' m' j ≠ 0 → j.toNat < (ra d' m' j).toNat ∧ (ra d' m' j).toNat ≤ a.size)
    (hrec : ∀ d' m' j, i.toNat ≤ j.toNat → ra d' m' j ≠ 0 → (ra d' m' j).toNat ≤ (skipBody_wk a ra d m i).toNat →
      (i.toNat < j.toNat ∨ (ra d' m' j).toNat < (skipBody_wk a ra d m i).toNat) → rb d' m' (j - s) = ra d' m' j - s)
    (h1 : s.toNat ≤ i.toNat) (h0 : skipBody_wk a ra d m i ≠ 0)
    (hE : (skipBody_wk a ra d m i).toNat ≤ s.toNat + b.size) :
    skipBody_wk b rb d m (i - s) = skipBody_wk a ra d m i - s := by
  have hsm := w.small
  have hle := w.le
  generalize hP : skipBody_wk a ra d m i = P at hrec h0 hE ⊢
  cases m with
  | value =>
    simp only [skipBody_wk] at hP ⊢
    have hJi := le_skipWs a i
    generalize hJ : skipWs a i = J at hP hJi
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hopen : ∀ (o c : UInt8) (m' : SkipMode), a.uget J (lt_size hj) = o →
        (let k := skipWs a (J + 1)
         if h' : k < a.usize then
           if a.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else ra (d - 1) m' k
         else 0) = P →
        (let k := skipWs b (J - s + 1)
         if h' : k < b.usize then
           if b.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else rb (d - 1) m' k
         else 0) = P - s := by
      intro o c m' _ hP
      dsimp only at hP ⊢
      have hKi := le_skipWs a (J + 1)
      generalize hK : skipWs a (J + 1) = K at hP hKi
      by_cases hk : K < a.usize
      case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
      rw [dite_eq_left hk] at hP
      have hsK := toNat_succ hk
      have hKP : K.toNat < P.toNat := by
        by_cases c2 : a.uget K (lt_size hk) = c
        · rw [ite_eq_left c2] at hP; rw [← hP]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; exact this.1
      rw [← Win.succ_sub, skipWs_eq_ws w (by omega) (by rw [hK]; omega), hK]
      have hb2 := (w.lt_iff (show s.toNat ≤ K.toNat by omega)).2 (show K.toNat < s.toNat + b.size by omega)
      rw [dite_eq_left hb2, w.uget (by omega) hb2 hk]
      by_cases c2 : a.uget K (lt_size hk) = c
      · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
      rw [ite_eq_right c2] at hP; rw [ite_eq_right c2]
      by_cases hd : d = 0
      · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
      rw [ite_eq_right hd] at hP; rw [ite_eq_right hd, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x5B
      · rw [ite_eq_left c1] at hP
        have hKi := le_skipWs a (J + 1)
        generalize hK : skipWs a (J + 1) = K at hP hKi
        by_cases hk : K < a.usize
        case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
        rw [dite_eq_left hk] at hP
        by_cases c2 : a.uget K (lt_size hk) = 0x5D
        · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c3 : a.uget J (lt_size hj) = 0x7B
      · rw [ite_eq_left c3] at hP
        have hKi := le_skipWs a (J + 1)
        generalize hK : skipWs a (J + 1) = K at hP hKi
        by_cases hk : K < a.usize
        case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
        rw [dite_eq_left hk] at hP
        by_cases c2 : a.uget K (lt_size hk) = 0x7D
        · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; omega
        rw [ite_eq_right c2] at hP
        by_cases hd : d = 0
        · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
        rw [ite_eq_right hd] at hP
        have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c3] at hP
      have := skipScalar_bound hsm (by rw [hP]; exact h0)
      rw [hP, hJ] at this; exact this.1
    rw [skipWs_eq_ws w h1 (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x5B
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1]; exact hopen _ _ _ c1 hP
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c3 : a.uget J (lt_size hj) = 0x7B
    · rw [ite_eq_left c3] at hP; rw [ite_eq_left c3]; exact hopen _ _ _ c3 hP
    rw [ite_eq_right c3] at hP; rw [ite_eq_right c3, ← hP]
    exact skipScalar_win w h1 (by rw [hP]; exact h0) (by rw [hP]; exact hE)
  | elems =>
    simp only [skipBody_wk] at hP ⊢
    by_cases hc : ra d .value i = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    have hrc := hrec d .value i (Nat.le_refl _) hc
    generalize hC : ra d .value i = C at hP hci hc hrc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x2C
      · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c2 : a.uget J (lt_size hj) = 0x5D
      · rw [ite_eq_left c2] at hP; rw [← hP]; omega
      rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
    have eC : rb d .value (i - s) = C - s := hrc (by omega) (.inr (by omega))
    rw [eC, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    rw [skipWs_eq_ws w (by omega) (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1, ← Win.succ_sub, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c2 : a.uget J (lt_size hj) = 0x5D
    · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
  | members =>
    simp only [skipBody_wk] at hP ⊢
    by_cases hm : memberFrom a i (fun _ _ => true) = 0
    · rw [ite_eq_left hm] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hm] at hP
    have hmi := memberFrom_bound a i _ hm
    generalize hM : memberFrom a i (fun _ _ => true) = M at hP hmi hm
    by_cases hc : ra d .value M = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    have hrc := hrec d .value M (by omega) hc
    generalize hC : ra d .value M = C at hP hci hc hrc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hJP : J.toNat < P.toNat := by
      by_cases c1 : a.uget J (lt_size hj) = 0x2C
      · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
      rw [ite_eq_right c1] at hP
      by_cases c2 : a.uget J (lt_size hj) = 0x7D
      · rw [ite_eq_left c2] at hP; rw [← hP]; omega
      rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
    have eM : memberFrom b (i - s) (fun _ _ => true) = M - s := by
      rw [← hM]
      exact memberFrom_win w (fun _ _ _ _ _ _ => rfl) h1 (by rw [hM]; exact hm) (by rw [hM]; omega)
    rw [eM, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    have eC : rb d .value (M - s) = C - s := hrc (by omega) (.inr (by omega))
    rw [eC, ite_eq_right (sub_ne_zero_wk (by omega) (by omega))]
    rw [skipWs_eq_ws w (by omega) (by rw [hJ]; omega), hJ]
    have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
    rw [dite_eq_left hb, w.uget (by omega) hb hj]
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; rw [ite_eq_left c1, ← Win.succ_sub, ← hP]
      exact hrec _ _ _ (by omega) (by rw [hP]; exact h0) (by rw [hP]; omega) (.inl (by omega))
    rw [ite_eq_right c1] at hP; rw [ite_eq_right c1]
    by_cases c2 : a.uget J (lt_size hj) = 0x7D
    · rw [ite_eq_left c2] at hP; rw [ite_eq_left c2, ← hP, Win.succ_sub]
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0

/-- A step of `skipFrom`: where it skips something, it ends after `i` and not beyond the text, if the calls one step further
do. -/
theorem skipBody_bound (hs : a.size < USize.size) {ra : Nat → SkipMode → USize → USize} {d : Nat} {m : SkipMode} {i : USize}
    (hbd : ∀ d' m' j, ra d' m' j ≠ 0 → j.toNat < (ra d' m' j).toNat ∧ (ra d' m' j).toNat ≤ a.size)
    (h0 : skipBody_wk a ra d m i ≠ 0) :
    i.toNat < (skipBody_wk a ra d m i).toNat ∧ (skipBody_wk a ra d m i).toNat ≤ a.size := by
  generalize hP : skipBody_wk a ra d m i = P at h0 ⊢
  cases m with
  | value =>
    simp only [skipBody_wk] at hP
    have hJi := le_skipWs a i
    generalize hJ : skipWs a i = J at hP hJi
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have hopen : ∀ (c : UInt8) (m' : SkipMode),
        (let k := skipWs a (J + 1)
         if h' : k < a.usize then
           if a.uget k (lt_size h') = c then k + 1
           else if d = 0 then 0 else ra (d - 1) m' k
         else 0) = P → i.toNat < P.toNat ∧ P.toNat ≤ a.size := by
      intro c m' hP
      dsimp only at hP
      have hKi := le_skipWs a (J + 1)
      generalize hK : skipWs a (J + 1) = K at hP hKi
      by_cases hk : K < a.usize
      case neg => rw [dite_eq_right hk] at hP; exact absurd hP.symm h0
      rw [dite_eq_left hk] at hP
      by_cases c2 : a.uget K (lt_size hk) = c
      · rw [ite_eq_left c2] at hP; rw [← hP, toNat_succ hk]; have := lt_size hk; omega
      rw [ite_eq_right c2] at hP
      by_cases hd : d = 0
      · rw [ite_eq_left hd] at hP; exact absurd hP.symm h0
      rw [ite_eq_right hd] at hP
      have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    by_cases c1 : a.uget J (lt_size hj) = 0x5B
    · rw [ite_eq_left c1] at hP; exact hopen _ _ hP
    rw [ite_eq_right c1] at hP
    by_cases c3 : a.uget J (lt_size hj) = 0x7B
    · rw [ite_eq_left c3] at hP; exact hopen _ _ hP
    rw [ite_eq_right c3] at hP
    have := skipScalar_bound hs (by rw [hP]; exact h0)
    rw [hP] at this; have := le_skipWs a i; omega
  | elems =>
    simp only [skipBody_wk] at hP
    by_cases hc : ra d .value i = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    generalize hC : ra d .value i = C at hP hci hc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have := lt_size hj
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    rw [ite_eq_right c1] at hP
    by_cases c2 : a.uget J (lt_size hj) = 0x5D
    · rw [ite_eq_left c2] at hP; rw [← hP]; omega
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0
  | members =>
    simp only [skipBody_wk] at hP
    by_cases hm : memberFrom a i (fun _ _ => true) = 0
    · rw [ite_eq_left hm] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hm] at hP
    have hmi := memberFrom_bound a i _ hm
    generalize hM : memberFrom a i (fun _ _ => true) = M at hP hmi hm
    by_cases hc : ra d .value M = 0
    · rw [ite_eq_left hc] at hP; exact absurd hP.symm h0
    rw [ite_eq_right hc] at hP
    have hci := hbd _ _ _ hc
    generalize hC : ra d .value M = C at hP hci hc
    have hJC := le_skipWs a C
    generalize hJ : skipWs a C = J at hP hJC
    by_cases hj : J < a.usize
    case neg => rw [dite_eq_right hj] at hP; exact absurd hP.symm h0
    rw [dite_eq_left hj] at hP
    have hsJ := toNat_succ hj
    have := lt_size hj
    by_cases c1 : a.uget J (lt_size hj) = 0x2C
    · rw [ite_eq_left c1] at hP; have := hbd _ _ _ (by rw [hP]; exact h0); rw [hP] at this; omega
    rw [ite_eq_right c1] at hP
    by_cases c2 : a.uget J (lt_size hj) = 0x7D
    · rw [ite_eq_left c2] at hP; rw [← hP]; omega
    rw [ite_eq_right c2] at hP; exact absurd hP.symm h0

/-- Where `skipFrom` skips something, it ends after `i` and not beyond the text. -/
theorem skipFrom_bound (hs : a.size < USize.size) : ∀ (n d : Nat) (m : SkipMode) (i : USize), skipFrom a n d m i ≠ 0 →
    i.toNat < (skipFrom a n d m i).toNat ∧ (skipFrom a n d m i).toNat ≤ a.size
  | 0, d, m, i, h0 => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, h0 => by
    rw [skipFrom_succ_wk] at h0 ⊢
    exact skipBody_bound hs (fun d' m' j h => skipFrom_bound hs n d' m' j h) h0

/-- `skipFrom` in the window, with the same fuel, where what it skips ends inside the window. -/
theorem skipFrom_win (w : Win a b s) : ∀ (n d : Nat) (m : SkipMode) (i : USize), s.toNat ≤ i.toNat →
    skipFrom a n d m i ≠ 0 → (skipFrom a n d m i).toNat ≤ s.toNat + b.size →
    skipFrom b n d m (i - s) = skipFrom a n d m i - s
  | 0, d, m, i, _, h0, _ => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, h1, h0, hE => by
    rw [skipFrom_succ_wk] at h0 hE ⊢
    rw [skipFrom_succ_wk]
    exact skipBody_win w (fun d' m' j h => skipFrom_bound w.small n d' m' j h)
      (fun d' m' j hij hj hle _ => skipFrom_win w n d' m' j (by omega) hj (by omega)) h1 h0 hE

/-- The window of a text that is the whole text. -/
theorem win_self_wk (hs : a.size < USize.size) : Win a a 0 where
  small := hs
  le := by simp
  get := fun k h => by simp

/-- `skipFrom` needs no more fuel than the number of bytes it skips, plus one: with any fuel from there on, it gives the
same. -/
theorem skipFrom_fuel (hs : a.size < USize.size) : ∀ (n d : Nat) (m : SkipMode) (i : USize) (n' : Nat),
    skipFrom a n d m i ≠ 0 → (skipFrom a n d m i).toNat - i.toNat + 1 ≤ n' → skipFrom a n' d m i = skipFrom a n d m i
  | 0, d, m, i, _, h0, _ => by cases m <;> simp [skipFrom] at h0
  | n + 1, d, m, i, n', h0, hn => by
    have bd := skipFrom_bound hs (n + 1) d m i h0
    cases n' with
    | zero => omega
    | succ n' =>
      rw [skipFrom_succ_wk] at h0 hn bd ⊢
      rw [skipFrom_succ_wk]
      have e := skipBody_win (win_self_wk hs) (ra := skipFrom a n) (rb := skipFrom a n')
        (fun d' m' j h => skipFrom_bound hs n d' m' j h)
        (fun d' m' j hij hj hle hor => by
          rw [USize.sub_zero, USize.sub_zero]
          exact skipFrom_fuel hs n d' m' j n' hj (by omega)) (by simp) h0 (by simp; omega)
      simpa using e

end

/-! ## From the window to the text -/


section
variable {a b : ByteArray} {s : USize}

/-! ## Positions -/

/-- Back from the window to the text: adding `s` to a position inside the window does not overflow. -/
theorem addNat_uw (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) : (j + s).toNat = j.toNat + s.toNat := by
  have := w.le; have := w.small
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)

/-- A position inside the window, shifted by `s`, is inside the text. -/
theorem lt_uw (w : Win a b s) {j : USize} (hj : j < b.usize) : j + s < a.usize := by
  have := lt_size hj
  rw [USize.lt_iff_toNat_lt, w.ausize_toNat, addNat_uw w (by omega)]; have := w.le; omega

/-- The byte at a position of the window is the byte of the text at that position shifted by `s`. -/
theorem uget_uw (w : Win a b s) {j : USize} (hj : j < b.usize) :
    a.uget (j + s) (lt_size (lt_uw w hj)) = b.uget j (lt_size hj) := by
  have := lt_size hj
  have h1 : s.toNat ≤ (j + s).toNat := by rw [addNat_uw w (by omega)]; omega
  have hb : j + s - s < b.usize := by rw [USize.add_sub_cancel]; exact hj
  have e := w.uget h1 hb (lt_uw w hj)
  rw [← e]
  simp only [USize.add_sub_cancel]

/-- `+ 1` and `+ s` commute on `USize`. -/
theorem succ_add_uw (j s : USize) : j + 1 + s = j + s + 1 := by
  rw [USize.add_assoc, USize.add_comm 1, ← USize.add_assoc]

/-- A position of the window that is not before its end is its end. -/
theorem not_lt_uw (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : ¬ j < b.usize) : j.toNat = b.size := by
  rw [USize.lt_iff_toNat_lt, w.usize_toNat] at h; omega

/-- Two `USize` with the same value are equal. -/
theorem usize_eq_uw {x y : USize} (h : x.toNat = y.toNat) : x = y := USize.toNat_inj.1 h

/-- `skipWs` back in the text, where it stops inside the window. -/
theorem skipWs_unwin (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : skipWs b j < b.usize) :
    skipWs a (j + s) = skipWs b j + s := by
  have e := skipWs_win w (j + s) (by rw [addNat_uw w hj]; omega) (by rw [addNat_uw w hj]; omega)
  rw [USize.add_sub_cancel] at e
  have hl := lt_size h
  have := le_skipWs a (j + s)
  have := addNat_uw w hj
  apply usize_eq_uw
  rw [addNat_uw w (by omega)]
  omega

/-- `plainEnd` back in the text, where it stops inside the window. -/
theorem plainEnd_unwin (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : plainEnd b j < b.usize) :
    plainEnd a (j + s) = plainEnd b j + s := by
  have e := plainEnd_win w (j + s) (by rw [addNat_uw w hj]; omega) (by rw [addNat_uw w hj]; omega)
  rw [USize.add_sub_cancel] at e
  have hl := lt_size h
  have := le_plainEnd a (j + s)
  have := addNat_uw w hj
  apply usize_eq_uw
  rw [addNat_uw w (by omega)]
  omega

/-! ## Escapes and UTF-8 sequences -/

theorem hexEnd_unwin (w : Win a b s) : ∀ (n : Nat) (j : USize), j.toNat ≤ b.size → hexEnd b j n ≠ 0 →
    hexEnd a (j + s) n = hexEnd b j n + s
  | 0, j, _, _ => by simp [hexEnd]
  | n + 1, j, _, h0 => by
    simp only [hexEnd] at h0 ⊢
    by_cases hb : j < b.usize
    · rw [dite_eq_left hb] at h0 ⊢
      rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
      by_cases hx : isHex (b.uget j (lt_size hb)) = true
      · rw [ite_eq_left hx] at h0 ⊢
        rw [ite_eq_left hx, ← succ_add_uw]
        have := lt_size hb; have := toNat_succ hb
        exact hexEnd_unwin w n (j + 1) (by omega) h0
      · rw [ite_eq_right hx] at h0; exact absurd rfl h0
    · rw [dite_eq_right hb] at h0; exact absurd rfl h0

theorem escapeEnd_unwin (w : Win a b s) {j : USize} (_hj : j.toNat ≤ b.size) (h0 : escapeEnd b j ≠ 0) :
    escapeEnd a (j + s) = escapeEnd b j + s := by
  unfold escapeEnd at h0 ⊢
  by_cases hb : j < b.usize
  case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
  rw [dite_eq_left hb] at h0 ⊢
  rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
  dsimp only at h0 ⊢
  have := lt_size hb; have := toNat_succ hb
  by_cases c1 : isSimpleEscape (b.uget j (lt_size hb)) = true
  · rw [ite_eq_left c1, ite_eq_left c1, succ_add_uw]
  · rw [ite_eq_right c1] at h0; rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : b.uget j (lt_size hb) = 0x75
    · rw [ite_eq_left c2] at h0; rw [ite_eq_left c2, ite_eq_left c2, ← succ_add_uw]
      exact hexEnd_unwin w 4 (j + 1) (by omega) h0
    · rw [ite_eq_right c2] at h0; exact absurd rfl h0

theorem utf8Rest_unwin (w : Win a b s) : ∀ (n : Nat) (j : USize) (lo hi : UInt8), j.toNat ≤ b.size →
    utf8Rest b j lo hi n ≠ 0 → utf8Rest a (j + s) lo hi n = utf8Rest b j lo hi n + s := by
  intro n
  induction n with
  | zero =>
    intro j lo hi hj h0
    simp only [utf8Rest_zero_ws] at h0 ⊢
    by_cases hb : j < b.usize
    case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
    rw [dite_eq_left hb] at h0 ⊢
    rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
    split
    · rw [succ_add_uw]
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  | succ n ih =>
    intro j lo hi hj h0
    simp only [utf8Rest_succ] at h0 ⊢
    by_cases hb : j < b.usize
    case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
    rw [dite_eq_left hb] at h0 ⊢
    rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
    have := lt_size hb; have := toNat_succ hb
    split
    · next hc =>
      rw [ite_eq_left hc] at h0
      rw [← succ_add_uw]; exact ih (j + 1) _ _ (by omega) h0
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0

theorem utf8End_unwin (w : Win a b s) {j : USize} (c : UInt8) (hj : j.toNat ≤ b.size) (h0 : utf8End b j c ≠ 0) :
    utf8End a (j + s) c = utf8End b j c + s := by
  unfold utf8End at h0 ⊢
  split
  · next n lo hi _ =>
    simp only [*] at h0
    exact utf8Rest_unwin w n j lo hi hj h0
  · next hn =>
    split at h0
    · next n lo hi e => exact absurd e (hn n lo hi)
    · exact absurd rfl h0

/-- A position given by a reader that is not 0 lies after the start and inside the window. -/
theorem later_pos_uw {x y : USize} (h : Later b x y) (h0 : y ≠ 0) : x.toNat < y.toNat ∧ y.toNat ≤ b.size := by
  rcases h with h | h
  · exact absurd h h0
  · exact h

end

/-! ## The end of a string -/

theorem stringEnd_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) (j : USize) (esc : Bool)
    (hj : j.toNat ≤ b.size) (h0 : stringEnd b j esc ≠ 0) : stringEnd a (j + s) esc = stringEnd b j esc + 2 * s.toNat := by
  fun_induction stringEnd b j esc with
  | case1 i esc q hq c hc =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hl := lt_size hq'
    have hs := toNat_succ hq'
    have hs' : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := hs
    have hp := plainEnd_unwin w hj hq'
    rw [stringEnd, hp]
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_left hc', ← succ_add_uw, addNat_uw w (by omega), hs']
    omega
  | case2 i esc q hq c hc hbs k hk ih =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hbs' : b.uget (plainEnd b i) (lt_size hq') = 0x5C := hbs
    have hk' : i < escapeEnd b (plainEnd b i + 1) := hk
    have hl := lt_size hq'
    have hs : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := toNat_succ hq'
    have hle := le_plainEnd b i
    have lat := later_pos_uw (later_escapeEnd (a := b) (plainEnd b i + 1)) (ne_zero_ws hk')
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have he := escapeEnd_unwin w (j := plainEnd b i + 1) (by omega) (ne_zero_ws hk')
    rw [stringEnd, plainEnd_unwin w hj hq']
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_right hc', ite_eq_left hbs', ← succ_add_uw, he]
    have hlt : i + s < escapeEnd b (plainEnd b i + 1) + s := by
      rw [USize.lt_iff_toNat_lt, addNat_uw w hj, addNat_uw w lat.2]; omega
    rw [ite_eq_left hlt]
    exact ih lat.2 h0
  | case5 i esc q hq c hc hbs hlt k hk ih =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hbs' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x5C := hbs
    have hlt' : ¬ b.uget (plainEnd b i) (lt_size hq') < 0x20 := hlt
    have hk' : i < utf8End b (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) := hk
    have hl := lt_size hq'
    have hs : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := toNat_succ hq'
    have hle := le_plainEnd b i
    have lat := later_pos_uw (later_utf8End (a := b) (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')))
      (ne_zero_ws hk')
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have he := utf8End_unwin w (j := plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) (by omega) (ne_zero_ws hk')
    rw [stringEnd, plainEnd_unwin w hj hq']
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_right hc', ite_eq_right hbs', ite_eq_right hlt',
      ← succ_add_uw, he]
    have hlt2 : i + s < utf8End b (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) + s := by
      rw [USize.lt_iff_toNat_lt, addNat_uw w hj, addNat_uw w lat.2]; omega
    rw [ite_eq_left hlt2]
    exact ih lat.2 h0
  | _ => exact absurd rfl h0

/-- `stringEnd` back in the text: where it accepts a string in the window, it accepts it in the text, with its end shifted by
`s`. -/
theorem stringEnd_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} {esc : Bool} (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat ≤ s.toNat + b.size) (h0 : stringEnd b (i - s) esc ≠ 0) :
    stringEnd a i esc = stringEnd b (i - s) esc + 2 * s.toNat := by
  have := stringEnd_unwin_core w (i - s) esc (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

/-! ## Names -/

/-- `nameIs` back in the text. -/
theorem nameIs_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {str : String} (j : USize) (v : Nat)
    (h2 : j.toNat + 2 ≤ v / 2) (h3 : v / 2 ≤ b.size) (h : nameIs b j v str = true) :
    nameIs a (j + s) (v + 2 * s.toNat) str = true := by
  have hle := w.le
  have hj : j < b.usize := by rw [USize.lt_iff_toNat_lt, w.usize_toNat]; omega
  have hs := toNat_succ hj
  have ha := lt_uw w hj
  have hs2 := toNat_succ ha
  have hjs := addNat_uw w (j := j) (by omega)
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨hm, hn⟩, he⟩ := h
  refine ⟨⟨by omega, by rw [hs2]; omega⟩, ?_⟩
  have e := equalFrom_win w (str := str) (j + 1 + s) 0 (by rw [addNat_uw w (by omega)]; omega)
    (by rw [addNat_uw w (by omega)]; omega)
  rw [USize.add_sub_cancel] at e
  rw [← succ_add_uw, ← e, he]

/-- `memberFrom` back in the text. -/
theorem memberFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {okA okB : USize → Nat → Bool}
    (hok : ∀ j v, j.toNat + 2 ≤ v / 2 → v / 2 ≤ b.size → okB j v = true → okA (j + s) (v + 2 * s.toNat) = true)
    {i : USize} (hi : i.toNat ≤ b.size) (h0 : memberFrom b i okB ≠ 0) :
    memberFrom a (i + s) okA = memberFrom b i okB + s := by
  have hsm := w.small; have hle := w.le
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  have hJi := le_skipWs b i
  by_cases hj : skipWs b i < b.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hi hj]
  generalize hJ : skipWs b i = J at h0 hJi hj ⊢
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left (lt_uw w hj), uget_uw w hj]
  by_cases hq : b.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 ⊢
  rw [ite_eq_left hq]
  have hJs := toNat_succ hj
  have hJl := lt_size hj
  by_cases hc : i < (stringEnd b (J + 1) false / 2).toUSize ∧ okB J (stringEnd b (J + 1) false) = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 ⊢
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : stringEnd b (J + 1) false ≠ 0 := by intro h; rw [h] at hie; simp at hie
  have bd := stringEnd_bound b _ false hV0
  have hst := stringEnd_unwin_core w (J + 1) false (by omega) hV0
  rw [← succ_add_uw, hst]
  generalize hV : stringEnd b (J + 1) false = V at h0 hc hie hV0 bd hst ⊢
  have heN : (V / 2).toUSize.toNat = V / 2 := toUSize_toNat_ws (by omega)
  have heA : ((V + 2 * s.toNat) / 2).toUSize = (V / 2).toUSize + s :=
    usize_eq_uw (by rw [addNat_uw w (by omega), toUSize_toNat_ws (by omega), heN]; omega)
  have his := addNat_uw w hi
  rw [heA, ite_eq_left ⟨by rw [USize.lt_iff_toNat_lt, his, addNat_uw w (by omega)]; omega,
    hok J V (by omega) (by omega) hc.2⟩]
  have hCe := le_skipWs b (V / 2).toUSize
  by_cases hk : skipWs b (V / 2).toUSize < b.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [skipWs_unwin w (by omega) hk]
  generalize hC : skipWs b (V / 2).toUSize = C at h0 hk hCe ⊢
  rw [dite_eq_left hk] at h0 ⊢
  rw [dite_eq_left (lt_uw w hk), uget_uw w hk]
  by_cases hd : b.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd, ite_eq_left hd, succ_add_uw]

/-- `memberAt` back in the text. -/
theorem memberAt_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {fA fB : USize → USize}
    (hf : ∀ i, i.toNat ≤ b.size → fB i ≠ 0 → fA (i + s) = fB i + s)
    {cur : USize} {first : Bool} (hc : cur.toNat ≤ b.size) (h0 : memberAt b cur first fB ≠ 0) :
    memberAt a (cur + s) first fA = memberAt b cur first fB + s := by
  unfold memberAt at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hj : skipWs b cur < b.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hc hj]
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left (lt_uw w hj), uget_uw w hj]
  have hJs := toNat_succ hj
  have hJl := lt_size hj
  cases first with
  | true =>
    simp only [ite_true] at h0 ⊢
    by_cases hb : b.uget (skipWs b cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hb] at h0; exact absurd rfl h0
    rw [ite_eq_right hb] at h0 ⊢
    rw [ite_eq_right hb]
    exact hf _ (by omega) h0
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 ⊢
    by_cases hb : b.uget (skipWs b cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
    rw [ite_eq_left hb] at h0 ⊢
    rw [ite_eq_left hb, ← succ_add_uw]
    exact hf _ (by omega) h0

/-- `nameAt` back in the text: where the next member has the name `str` in the window, it has it in the text, with the position
of its value shifted by `s`. -/
theorem nameAt_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : nameAt b (cur - s) first str ≠ 0) :
    nameAt a cur first str = nameAt b (cur - s) first str + s := by
  have e := memberAt_unwin w (fA := fun i => nameFrom a i str) (fB := fun i => nameFrom b i str) (first := first)
    (fun i hi h0 => memberFrom_unwin w (fun j v h2 h3 h => nameIs_unwin w j v h2 h3 h) hi h0)
    (cur := cur - s) (by rw [Win.sub_toNat h1]; omega) h0
  rw [USize.sub_add_cancel] at e
  exact e

/-! ## Strings and names compared byte for byte -/

/-- `rawStringFrom` back in the text, with the bound of its end. -/
theorem rawStringFrom_unwin_le {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (hq : q.toNat ≤ b.size) (h0 : rawStringFrom b q str ≠ 0) :
    rawStringFrom a (q + s) str = rawStringFrom b q str + s ∧ (rawStringFrom b q str).toNat ≤ b.size := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hbs] at h0 ⊢
  rw [rawStringFrom_eq hsm]
  by_cases hn : q.toNat + 1 + str.utf8ByteSize < b.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 ⊢
  by_cases hc : b[q.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom b (q + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc]
  have hqs := addNat_uw w hq
  have hn' : (q + s).toNat + 1 + str.utf8ByteSize < a.size := by omega
  rw [dite_eq_left hn']
  have hg := w.get _ hn
  have e1 : s.toNat + (q.toNat + 1 + str.utf8ByteSize) = (q + s).toNat + 1 + str.utf8ByteSize := by omega
  simp only [e1] at hg
  have hql : q < b.usize := by rw [USize.lt_iff_toNat_lt, w.usize_toNat]; omega
  have hq1 := toNat_succ hql
  have e := equalFrom_win w (str := str) (q + 1 + s) 0 (by rw [addNat_uw w (by omega)]; omega)
    (by rw [addNat_uw w (by omega)]; omega)
  rw [USize.add_sub_cancel] at e
  rw [← hg, ← succ_add_uw, ← e, ite_eq_left hc]
  have hu : (q.toNat + 1 + str.utf8ByteSize).toUSize.toNat = q.toNat + 1 + str.utf8ByteSize := toUSize_toNat_ws (by omega)
  have hus : ((q.toNat + 1 + str.utf8ByteSize).toUSize + 1).toNat = q.toNat + 1 + str.utf8ByteSize + 1 := by
    rw [USize.toNat_add, hu, USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨usize_eq_uw ?_, by rw [hus]; omega⟩
  rw [addNat_uw w (j := (q.toNat + 1 + str.utf8ByteSize).toUSize + 1) (by rw [hus]; omega), hus, USize.toNat_add,
    toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `rawStringFrom` back in the text. -/
theorem rawStringFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (h1 : s.toNat ≤ q.toNat) (h2 : q.toNat ≤ s.toNat + b.size) (h0 : rawStringFrom b (q - s) str ≠ 0) :
    rawStringFrom a q str = rawStringFrom b (q - s) str + s := by
  have := (rawStringFrom_unwin_le w (q := q - s) (by rw [Win.sub_toNat h1]; omega) h0).1
  rwa [USize.sub_add_cancel] at this

/-- `rawNameFrom` is `rawStringFrom` followed by white space and a colon. -/
theorem rawNameFrom_split_uw (x : ByteArray) (q : USize) (str : String) :
    rawNameFrom x q str = if rawStringFrom x q str = 0 then 0 else
      (if hc : skipWs x (rawStringFrom x q str) < x.usize then
        (if x.uget (skipWs x (rawStringFrom x q str)) (lt_size hc) = 0x3A then skipWs x (rawStringFrom x q str) + 1 else 0)
      else 0) := by
  unfold rawNameFrom rawStringFrom
  dsimp only
  by_cases h : str.utf8ByteSize < x.size ∧ q < q + 1 + str.utf8ByteSize.toUSize ∧ q + 1 + str.utf8ByteSize.toUSize < x.usize
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hc : x.uget (q + 1 + str.utf8ByteSize.toUSize) (lt_size h.2.2) = 0x22 ∧
      equalFrom x (q + 1) str 0 = true
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (ne_zero_ws (i := q + 1 + str.utf8ByteSize.toUSize)
        (USize.lt_iff_toNat_lt.2 (by rw [toNat_succ h.2.2]; omega)))]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_left rfl]

/-- `rawNameFrom` back in the text. -/
theorem rawNameFrom_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (hq : q.toNat ≤ b.size) (h0 : rawNameFrom b q str ≠ 0) : rawNameFrom a (q + s) str = rawNameFrom b q str + s := by
  rw [rawNameFrom_split_uw] at h0 ⊢
  rw [rawNameFrom_split_uw]
  by_cases hr : rawStringFrom b q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 ⊢
  obtain ⟨hra, hrl⟩ := rawStringFrom_unwin_le w hq hr
  have hrs := addNat_uw w hrl
  have hra0 : rawStringFrom a (q + s) str ≠ 0 := by
    rw [hra]; intro h; have h' := congrArg USize.toNat h; rw [hrs, USize.toNat_zero] at h'
    have := rawStringFrom_bound_ws (by have := w.le; have := w.small; omega) hr; omega
  rw [ite_eq_right hra0, hra]
  by_cases hk : skipWs b (rawStringFrom b q str) < b.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hrl hk]
  rw [dite_eq_left hk] at h0 ⊢
  rw [dite_eq_left (lt_uw w hk), uget_uw w hk]
  by_cases hd : b.uget (skipWs b (rawStringFrom b q str)) (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd, ite_eq_left hd, succ_add_uw]

/-- `rawNameFrom` back in the text. -/
theorem rawNameFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (h1 : s.toNat ≤ q.toNat) (h2 : q.toNat ≤ s.toNat + b.size) (h0 : rawNameFrom b (q - s) str ≠ 0) :
    rawNameFrom a q str = rawNameFrom b (q - s) str + s := by
  have := rawNameFrom_unwin_core w (q := q - s) (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

/-! ## `key` -/

theorem key_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) {j : USize} {first : Bool} {str : String}
    (hj : j.toNat ≤ b.size) (h0 : key b j first str ≠ 0) : key a (j + s) first str = key b j first str + s := by
  by_cases hp : plainName str = true
  case neg =>
    simp only [key, plainNameAt, hp, Bool.false_eq_true, ite_false] at h0 ⊢
    have := nameAt_unwin w (cur := j + s) (first := first) (str := str) (by rw [addNat_uw w hj]; omega)
      (by rw [addNat_uw w hj]; omega) (by rw [USize.add_sub_cancel]; exact h0)
    rwa [USize.add_sub_cancel] at this
  simp only [key, plainNameAt, hp, ite_true] at h0 ⊢
  by_cases hJ : skipWs b j < b.usize
  case neg => rw [dite_eq_right hJ] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hj hJ]
  rw [dite_eq_left hJ] at h0 ⊢
  rw [dite_eq_left (lt_uw w hJ), uget_uw w hJ]
  have hJs := toNat_succ hJ
  have hJl := lt_size hJ
  cases first with
  | true =>
    simp only [Bool.true_or, ite_true] at h0 ⊢
    rw [dite_eq_left hJ] at h0 ⊢
    rw [dite_eq_left (lt_uw w hJ), uget_uw w hJ]
    by_cases hq : b.uget (skipWs b j) (lt_size hJ) = 0x22
    case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
    rw [ite_eq_left hq] at h0 ⊢
    rw [ite_eq_left hq]
    exact rawNameFrom_unwin_core w (by omega) h0
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false] at h0 ⊢
    by_cases hc : (b.uget (skipWs b j) (lt_size hJ) == 0x2C) = true
    case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
    rw [ite_eq_left hc] at h0 ⊢
    rw [ite_eq_left hc]
    have hQi := le_skipWs b (skipWs b j + 1)
    by_cases hQ : skipWs b (skipWs b j + 1) < b.usize
    case neg => rw [dite_eq_right hQ] at h0; exact absurd rfl h0
    rw [← succ_add_uw, skipWs_unwin w (by omega) hQ]
    rw [dite_eq_left hQ] at h0 ⊢
    rw [dite_eq_left (lt_uw w hQ), uget_uw w hQ]
    have hQl := lt_size hQ
    by_cases hq : b.uget (skipWs b (skipWs b j + 1)) (lt_size hQ) = 0x22
    case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
    rw [ite_eq_left hq] at h0 ⊢
    rw [ite_eq_left hq]
    exact rawNameFrom_unwin_core w (by omega) h0

/-- `key` back in the text: where the next member has the name `str` in the window, it has it in the text, with the position
of its value shifted by `s`. So where `key` fails in the text, it fails in the window. -/
theorem key_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : key b (cur - s) first str ≠ 0) :
    key a cur first str = key b (cur - s) first str + s := by
  have := key_unwin_core w (j := cur - s) (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

/-! ## Keys and the end of an object -/

section
variable {a b : ByteArray} {s : USize}

/-- `closeAt` in the window. -/
theorem closeAt_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : closeAt a i ≠ 0)
    (hE : (closeAt a i).toNat ≤ s.toNat + b.size) : closeAt b (i - s) = closeAt a i - s := by
  unfold closeAt at h0 hE ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7D
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at hE ⊢
  rw [toNat_succ hj] at hE
  obtain ⟨hb, e, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
  rw [dite_eq_left hb, hu, ite_eq_left hc, e, Win.succ_sub]

theorem closeAt_bound {i : USize} (h0 : closeAt a i ≠ 0) : i.toNat < (closeAt a i).toNat ∧ (closeAt a i).toNat ≤ a.size := by
  unfold closeAt at h0 ⊢
  by_cases hj : skipWs a i < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  by_cases hc : a.uget (skipWs a i) (lt_size hj) = 0x7D
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc, toNat_succ hj]
  have := le_skipWs a i; have := lt_size hj; omega

/-! ## Names compared byte for byte -/

/-- `rawNameFrom` is `rawStringFrom`, then a colon. -/
theorem rawNameFrom_split (q : USize) (str : String) :
    rawNameFrom a q str =
      if rawStringFrom a q str = 0 then 0
      else
        let c := skipWs a (rawStringFrom a q str)
        if hc : c < a.usize then (if a.uget c (lt_size hc) = 0x3A then c + 1 else 0) else 0 := by
  unfold rawNameFrom rawStringFrom
  dsimp only
  by_cases h : str.utf8ByteSize < a.size ∧ q < q + 1 + str.utf8ByteSize.toUSize ∧ q + 1 + str.utf8ByteSize.toUSize < a.usize
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hc : a.uget (q + 1 + str.utf8ByteSize.toUSize) (lt_size h.2.2) = 0x22 ∧ equalFrom a (q + 1) str 0 = true
    · have hne : q + 1 + str.utf8ByteSize.toUSize + 1 ≠ 0 := by
        intro e; have := toNat_succ h.2.2; rw [e] at this; simp at this
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hne]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_left rfl]

theorem rawNameFrom_bound {q : USize} {str : String} (hs : a.size < USize.size) (h0 : rawNameFrom a q str ≠ 0) :
    q.toNat < (rawNameFrom a q str).toNat ∧ (rawNameFrom a q str).toNat ≤ a.size := by
  rw [rawNameFrom_split] at h0 ⊢
  by_cases hr : rawStringFrom a q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hc : skipWs a (rawStringFrom a q str) < a.usize
  case neg => rw [dite_eq_right hc] at h0; exact absurd rfl h0
  rw [dite_eq_left hc] at h0 ⊢
  by_cases hk : a.uget (skipWs a (rawStringFrom a q str)) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hk] at h0; exact absurd rfl h0
  rw [ite_eq_left hk, toNat_succ hc]
  have := rawStringFrom_bound_ws hs hr
  have := le_skipWs a (rawStringFrom a q str); have := lt_size hc; omega

/-- `rawNameFrom` in the window. -/
theorem rawNameFrom_win (w : Win a b s) {q : USize} {str : String} (h1 : s.toNat ≤ q.toNat) (h0 : rawNameFrom a q str ≠ 0)
    (hE : (rawNameFrom a q str).toNat ≤ s.toNat + b.size) : rawNameFrom b (q - s) str = rawNameFrom a q str - s := by
  rw [rawNameFrom_split] at h0 hE ⊢
  rw [rawNameFrom_split]
  by_cases hr : rawStringFrom a q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 hE ⊢
  dsimp only at h0 hE ⊢
  by_cases hc : skipWs a (rawStringFrom a q str) < a.usize
  case neg => rw [dite_eq_right hc] at h0; exact absurd rfl h0
  rw [dite_eq_left hc] at h0 hE ⊢
  by_cases hk : a.uget (skipWs a (rawStringFrom a q str)) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hk] at h0; exact absurd rfl h0
  rw [ite_eq_left hk] at hE ⊢
  rw [toNat_succ hc] at hE
  have hq := rawStringFrom_bound_ws w.small hr
  have hsk := le_skipWs a (rawStringFrom a q str)
  have er := rawStringFrom_win w h1 hr (by omega)
  have hr' : rawStringFrom b (q - s) str ≠ 0 := by rw [er]; exact sub_ne_zero_cl (by omega) (by omega)
  rw [ite_eq_right hr', er]
  obtain ⟨hb, e, hu⟩ := skipWs_byte_cl w (i := rawStringFrom a q str) (by omega) hc (by omega)
  rw [dite_eq_left hb, hu, ite_eq_left hk, e, Win.succ_sub]

/-! ## Keys -/

theorem key_bound {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size) (h0 : key a cur first str ≠ 0) :
    cur.toNat < (key a cur first str).toNat ∧ (key a cur first str).toNat ≤ a.size := by
  have e := key_eq hs h0
  rw [e] at h0 ⊢
  exact nameAt_bound a cur first str h0

/-- `key` in the window. -/
theorem key_win (w : Win a b s) {cur : USize} {first : Bool} {str : String} (h1 : s.toNat ≤ cur.toNat)
    (h0 : key a cur first str ≠ 0) (hE : (key a cur first str).toNat ≤ s.toNat + b.size) :
    key b (cur - s) first str = key a cur first str - s := by
  by_cases hp : plainName str = true
  case neg =>
    simp only [key, plainNameAt, hp, Bool.false_eq_true, ite_false] at h0 hE ⊢
    exact nameAt_win w h1 h0 hE
  have bd := key_bound w.small h0
  simp only [key, plainNameAt, hp, ite_true] at h0 hE bd ⊢
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE bd ⊢
  have hsj := le_skipWs a cur
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 hE bd ⊢
  generalize hQ : (if first = true then skipWs a cur else skipWs a (skipWs a cur + 1)) = Q at h0 hE bd
  by_cases hq : Q < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 hE bd ⊢
  by_cases hb : a.uget Q (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  rw [ite_eq_left hb] at h0 hE bd ⊢
  have hrb := rawNameFrom_bound w.small h0
  have hjQ : (skipWs a cur).toNat ≤ Q.toNat := by
    subst hQ; split
    · exact Nat.le_refl _
    · have := le_skipWs a (skipWs a cur + 1); have := toNat_succ hj; omega
  obtain ⟨hjb, ej, hu⟩ := skipWs_byte_cl w h1 hj (by omega)
  rw [dite_eq_left hjb, hu, ite_eq_left hf]
  have eQ : (if first = true then skipWs b (cur - s) else skipWs b (skipWs b (cur - s) + 1)) = Q - s := by
    subst hQ
    cases first
    · simp only [Bool.false_eq_true, ite_false] at hq hrb hE hjQ ⊢
      rw [ej, ← Win.succ_sub]
      have := toNat_succ hj
      exact skipWs_eq_ws w (by omega) (by omega)
    · simp only [ite_true]; exact ej
  have hQs : s.toNat ≤ Q.toNat := by omega
  have hqb : Q - s < b.usize := (w.lt_iff hQs).2 (by omega)
  simp only [eQ]
  rw [dite_eq_left hqb, w.uget hQs hqb hq, ite_eq_left hb]
  exact rawNameFrom_win w hQs h0 hE


/-- Where `key` finds no member named `str` in the text, it finds none in the window either, from a position inside it. -/
theorem key_zero_win (w : Win a b s) {cur : USize} {first : Bool} {str : String} (h1 : s.toNat ≤ cur.toNat)
    (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : key a cur first str = 0) : key b (cur - s) first str = 0 := by
  by_cases hb0 : key b (cur - s) first str = 0
  · exact hb0
  exfalso
  have hb := hb0
  have hbs : b.size < USize.size := by have := w.le; have := w.small; omega
  have bd := key_bound (a := b) hbs hb
  have e := key_unwin w h1 h2 hb
  rw [h0] at e
  have := congrArg USize.toNat e
  rw [USize.toNat_add, USize.toNat_zero] at this
  have hp : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [Nat.mod_eq_of_lt (by have := w.le; have := w.small; omega)] at this
  omega


/-- `skipAt` in the window, where the value ends inside the window: the fuel in the window, smaller than in the text, is
enough. -/
theorem skipAt_win (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat) (h0 : skipAt a i ≠ 0)
    (hE : (skipAt a i).toNat ≤ s.toNat + b.size) : skipAt b (i - s) = skipAt a i - s := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  unfold skipAt at h0 hE ⊢
  have bd := skipFrom_bound hsm _ _ _ _ h0
  generalize hp : skipFrom a (2 * a.size + 2) 1023 .value i = p at h0 hE bd
  have ef := skipFrom_fuel hsm _ _ _ _ (p.toNat - i.toNat + 1) (by rw [hp]; exact h0) (by rw [hp]; omega)
  rw [hp] at ef
  have ew := skipFrom_win w _ _ _ _ h1 (by rw [ef]; exact h0) (by rw [ef]; exact hE)
  rw [ef] at ew
  have hps : (p - s).toNat = p.toNat - s.toNat := Win.sub_toNat (by omega)
  have his : (i - s).toNat = i.toNat - s.toNat := Win.sub_toNat h1
  have e2 := skipFrom_fuel hbs _ _ _ _ (2 * b.size + 2) (by rw [ew]; exact sub_ne_zero_wk (by omega) (by omega))
    (by rw [ew, hps, his]; omega)
  rw [e2, ew]


end

end JsonLib.Internal
