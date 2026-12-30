/-
# One array, element by element: a piece in two

Reading the piece `a ++ b` from a byte of `a` is reading `a` to its end, then `b` (`feedFrom_append`). Where a name, an element
or another member goes on from `a` into `b`, the run on `a ++ b` is first moved to the end of `a` (`resume_elem`, `resume_other`,
`resume_name`), where `feedFrom_shift` takes over.
-/
module

public import JsonLibVerif.StreamShift

public section

namespace JsonLib.ArrayReader

open Internal Internal.Stream

/-! ## Numbers and literals -/

theorem scanStep_scalar_go {s s' : Scan} {b : UInt8} (hk : s.scalar = true) (h : scanStep s b = .go s') :
    (s.depth = 0 ∧ s' = s) ∨ (2 ≤ s.depth ∧ s'.depth = s.depth - 1 ∧ s'.scalar = true) := by
  unfold scanStep at h
  simp only [hk, ↓reduceIte] at h
  repeat' split at h
  all_goals cases h
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by omega, rfl, rfl⟩

theorem scanStep_scalar_stop {s s' : Scan} {b : UInt8} {n : Nat} {st : Stop} (hk : s.scalar = true)
    (h : scanStep s b = .stop n st s') : st = .closed ∧ ((n = 0 ∧ s' = s) ∨ (n = 1 ∧ s.depth = 1 ∧ s'.depth = 0)) := by
  unfold scanStep at h
  simp only [hk, ↓reduceIte] at h
  repeat' split at h
  all_goals cases h
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, by assumption, rfl⟩⟩

/-- The reference scan of a number or a literal: where it stops, and with what depth. -/
theorem scanRef_scalar {a : ByteArray} (e : Nat) {s : Scan} (i : Nat) (hk : s.scalar = true) :
    i ≤ (scanRef a e s i).i ∧ (s.depth = 0 → (scanRef a e s i).depth = 0) ∧
    ((scanRef a e s i).stop = .more → s.depth ≠ 0 →
      (scanRef a e s i).i < i + s.depth ∧ (scanRef a e s i).depth + ((scanRef a e s i).i - i) = s.depth) ∧
    ((scanRef a e s i).stop = .closed → (s.depth = 0 ∨ (scanRef a e s i).i < i + s.depth) → (scanRef a e s i).i < e) := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    rcases scanStep_scalar_go hk hs with ⟨h0, rfl⟩ | ⟨h2, hd, hsc⟩
    · obtain ⟨i1, i2, _, i4⟩ := ih hk
      exact ⟨by omega, i2, fun _ hd => absurd h0 hd, fun hc _ => i4 hc (.inl h0)⟩
    · obtain ⟨i1, _, i3, i4⟩ := ih hsc
      refine ⟨by omega, fun h0 => by omega, fun hm _ => ?_, fun hc hd' => i4 hc (.inr (by omega))⟩
      obtain ⟨j1, j2⟩ := i3 hm (by omega)
      exact ⟨by omega, by omega⟩
  | case2 s i h n st s' hs =>
    obtain ⟨rfl, h2⟩ := scanStep_scalar_stop hk hs
    refine ⟨?_, fun h0' => ?_, fun hm => by simp [Scan.out] at hm, fun _ h' => ?_⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h1, h0⟩ <;> simp only [Scan.out] at * <;> omega
  | case3 s i h =>
    simp only [Scan.out]
    exact ⟨Nat.le_refl _, id, fun _ _ => ⟨by omega, by omega⟩, fun hc => by cases hc⟩

section
variable {a : ByteArray} (ha : a.size < USize.size)
include ha

theorem scan_scalar {e i : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e) (hk : sc.scalar = true) :
    i ≤ (scan a e sc i).i ∧ (sc.depth = 0 → (scan a e sc i).depth = 0) ∧
    ((scan a e sc i).stop = .more → sc.depth ≠ 0 →
      (scan a e sc i).i < i + sc.depth ∧ (scan a e sc i).depth + ((scan a e sc i).i - i) = sc.depth) ∧
    ((scan a e sc i).stop = .closed → (sc.depth = 0 ∨ (scan a e sc i).i < i + sc.depth) → (scan a e sc i).i < e) := by
  rw [scan_eq ha he hi (Or.inl hk) (fun h => by simp [hk] at h)]
  have := scanRef_scalar (a := a) e (s := sc.norm) i (by rw [norm_scalar]; exact hk)
  rwa [norm_depth] at this

/-- A scan that read the byte after the value stopped before the end of the window. -/
theorem scan_reads_lt {e i : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e) (hc : (scan a e sc i).stop = .closed)
    (hr : readsNext sc i (max (scan a e sc i).i i) = true) : max (scan a e sc i).i i < e := by
  unfold readsNext at hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  obtain ⟨i1, -, -, i4⟩ := scan_scalar ha he hi hr.1
  rw [Nat.max_eq_left i1] at hr ⊢
  exact i4 hc hr.2

/-- After a `.more` stop, the scan that goes on reads the byte after the value where the first one would have. -/
theorem readsNext_carry {e i J : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e) (hm : (scan a e sc i).stop = .more) :
    readsNext (sc.carry (scan a e sc i)) (scan a e sc i).i J = readsNext sc i J := by
  unfold readsNext
  cases hk : sc.scalar
  · simp [Scan.carry, hk]
  · obtain ⟨i1, i2, i3, _⟩ := scan_scalar ha he hi hk
    simp only [Scan.carry, hk, Bool.true_and]
    by_cases h0 : sc.depth = 0
    · simp [h0, i2 h0]
    · obtain ⟨j1, j2⟩ := i3 hm h0
      have h1 : (scan a e sc i).depth ≠ 0 := by omega
      simp only [h1, h0, decide_false, Bool.false_or, decide_eq_decide]
      omega

/-- After a `.more` stop, the scan that goes on is in the form that `scan` reads. -/
theorem scan_carry_norm {e i : Nat} {sc : Scan} (he : e ≤ a.size) (hi : i ≤ e) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) (hm : (scan a e sc i).stop = .more) :
    (sc.carry (scan a e sc i)).norm = sc.carry (scan a e sc i) := by
  rw [scan_eq ha he hi hv hd] at hm ⊢
  rw [← carry_norm]; exact (scanRef_carry (norm_norm sc) (norm_valid hv) hm).1

end

theorem peek_append_left {a b : ByteArray} (sc : Scan) (i j : Nat) (s : ScanOut)
    (h : s.stop = .closed → readsNext sc i j = true → j < a.size) : peek (a ++ b) sc i j s = peek a sc i j s := by
  unfold peek
  by_cases hc : (decide (s.stop = .closed) && readsNext sc i j) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hj := h hc.1 hc.2
    rw [dite_eq_left (show j < (a ++ b).size by rw [ByteArray.size_append]; omega), dite_eq_left hj,
      ByteArray.getElem_append_left hj]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem peek_congr {X : ByteArray} {sc sc' : Scan} {i i' j : Nat} (s : ScanOut) (h : readsNext sc' i' j = readsNext sc i j) :
    peek X sc' i' j s = peek X sc i j s := by
  unfold peek; rw [h]

/-! ## Taking bytes twice -/

theorem take_eq (r : ArrayReader) (X : ByteArray) (i j : Nat) :
    r.take X i j = { r with buf := r.buf ++ X.extract i j, pos := r.pos + (j - i) } := by
  simp only [take]; split
  · next h => rw [ByteArray.size_eq_zero_iff.1 h, ByteArray.empty_append]
  · rfl

/-- Taking the bytes from `i` to `k`, then from `k` to `j`, is taking them from `i` to `j`. -/
theorem take_take (r : ArrayReader) (X : ByteArray) {i k j : Nat} (p : Phase) (hik : i ≤ k) (hkj : k ≤ j) :
    ({ r.take X i k with phase := p }).take X k j = { r.take X i j with phase := p } := by
  rw [take_eq, take_eq, take_eq]
  simp only [ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left hik, Nat.max_eq_right hkj,
    show r.pos + (k - i) + (j - k) = r.pos + (j - i) by omega]

theorem bufAt_withPhase (r : ArrayReader) (X Y : ByteArray) (i k base : Nat) (p : Phase) :
    ({ r.take X i k with phase := p }).bufAt Y base = r.bufAt Y base := rfl

theorem take_options (r : ArrayReader) (X : ByteArray) (i j : Nat) : (r.take X i j).options = r.options := rfl

theorem take_buf_size (r : ArrayReader) {X : ByteArray} {i j : Nat} (hj : j ≤ X.size) :
    (r.take X i j).buf.size = r.buf.size + (j - i) := by
  rw [take_buf, ByteArray.size_append, ByteArray.size_extract, Nat.min_eq_left hj]

/-! ## A scan that goes on into the second piece -/

section
variable {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))

/-- An element that goes on from `a` into `b`: the run from `i` is the run from the end of `a`, with the bytes of `a` in `buf`
and the scan kept in the phase. -/
theorem resume_elem {a b : ByteArray} {base i : Nat} {r : ArrayReader} {acc : β} {sc : Scan}
    (hs : (a ++ b).size < USize.size) (hi : i < a.size) (hph : r.phase = .elem sc) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size)
    (hm : (scan a (min a.size (i + (r.options.maxElementBytes - r.buf.size) + 1)) sc i).stop = .more)
    (hE : a.size < i + (r.options.maxElementBytes - r.buf.size) + 1) :
    feedFrom f (a ++ b) base i r acc = feedFrom f (a ++ b) base a.size
      { r.take (a ++ b) i a.size with
        phase := .elem (sc.carry (scan a (min a.size (i + (r.options.maxElementBytes - r.buf.size) + 1)) sc i)) } acc := by
  generalize hL : r.options.maxElementBytes - r.buf.size = L at hm hE
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA at hm
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have ha : a.size < USize.size := by omega
  have hb : b.size < USize.size := by omega
  have hva : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hd h; omega
  have hAi : sA.i = a.size := by rw [← hA]; exact scan_append_end hs (Nat.le_of_lt hi) (by omega) hv hd (hA ▸ hm) hE
  have hsplit := scan_append hs (E := i + L + 1) (Nat.le_of_lt hi) (by omega) hv hd
  rw [hA, ite_eq_left ⟨hm, hE⟩] at hsplit
  have hv' : (sc.carry sA).Valid := by
    rw [← hA]; exact scan_carry_valid ha (Nat.min_le_left _ _) (by omega) hv hva (hA ▸ hm)
  have hn' : (sc.carry sA).norm = sc.carry sA := by
    rw [← hA]; exact scan_carry_norm ha (Nat.min_le_left _ _) (by omega) hv hva (hA ▸ hm)
  have hdep : sA.depth ≤ sc.depth + (a.size - i) := by
    rw [← hA]; exact scan_depth ha (Nat.min_le_left _ _) (by omega) hv hva
  have hd' : (sc.carry sA).scalar = false → (sc.carry sA).depth + (b.size - 0) < USize.size := fun h => by
    have := hd h; simp only [Scan.carry] at h ⊢; omega
  have hrd := fun J => readsNext_carry ha (e := min a.size (i + L + 1)) (J := J) (Nat.min_le_left _ _)
    (by omega) (hA ▸ hm)
  rw [hA, hAi] at hrd
  have hE' : i + L + 1 - a.size = (L - (a.size - i)) + 1 := by omega
  rw [hE'] at hsplit
  generalize hB : scan b (min b.size (L - (a.size - i) + 1)) (sc.carry sA) 0 = sB at hsplit
  have hBle : sB.i ≤ b.size := by
    rw [← hB]; exact Nat.le_trans (scan_le hb (Nat.min_le_left _ _) (Nat.zero_le _) hv' hd') (Nat.min_le_left _ _)
  have hbuf1 : ({ r.take (a ++ b) i a.size with phase := Phase.elem (sc.carry sA) }).buf.size =
      r.buf.size + (a.size - i) := take_buf_size r (by omega)
  rw [feedFrom_elem f (i := i) (s := sB.shift a.size) (by omega) hph (by rw [hL]; exact hsplit) (j := a.size + sB.i)
    (by simp only [ScanOut.shift]; omega)]
  by_cases hbz : b.size = 0
  · -- the second piece is empty: the run stops at the end of `a` in both
    have hsB : sB = (sc.carry sA).out 0 .more := by
      rw [← hB, scan_eq hb (Nat.min_le_left _ _) (Nat.zero_le _) hv' hd', hn', scanRef_end (by omega)]
    subst hsB
    rw [feedFrom_end f (show ¬ a.size < (a ++ b).size by omega)]
    simp only [ScanOut.shift, Scan.out, hab, hbz, hL, Nat.add_zero, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.or_false, show ¬ (a.size - i > L) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  -- the second piece is not empty: both runs scan `b` from its start
  have hsR : scan (a ++ b) (min (a ++ b).size (a.size + ((L - (a.size - i)) + 1))) (sc.carry sA) (a.size + 0) =
      sB.shift a.size := by
    rw [scan_shift hs (by omega) (Nat.zero_le _) hv' hd', hB]
  simp only [Nat.add_zero] at hsR
  rw [feedFrom_elem f (i := a.size) (by omega) rfl (s := sB.shift a.size) (j := a.size + sB.i)
    (by
      have e : ({ r.take (a ++ b) i a.size with phase := Phase.elem (sc.carry sA) }).options = r.options := rfl
      rw [hbuf1, e, ← Nat.sub_sub, hL, show a.size + (L - (a.size - i)) + 1 = a.size + (L - (a.size - i) + 1) by omega]
      exact hsR)
    (by simp only [ScanOut.shift]; omega)]
  have hc1 : (a.size + sB.i - i > r.options.maxElementBytes - r.buf.size) ↔
      (a.size + sB.i - a.size > r.options.maxElementBytes - (r.buf.size + (a.size - i))) := by omega
  rw [take_take r (a ++ b) _ (show i ≤ a.size by omega) (show a.size ≤ a.size + sB.i by omega)]
  simp only [hbuf1, take_options]
  rw [peek_congr _ (hrd _)]
  by_cases h1 : a.size + sB.i - i > r.options.maxElementBytes - r.buf.size
  · simp only [h1, hc1.1 h1, decide_true, Bool.true_or, ↓reduceIte]
    rfl
  · simp only [h1, mt hc1.2 h1, decide_false, Bool.false_or]
    rfl


/-- Another member that goes on from `a` into `b`: as `resume_elem`. -/
theorem resume_other {a b : ByteArray} {base i : Nat} {r : ArrayReader} {acc : β} {sc : Scan}
    (hs : (a ++ b).size < USize.size) (hi : i < a.size) (hph : r.phase = .other sc) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size)
    (hm : (scan a (min a.size (i + r.otherRoom + 1)) sc i).stop = .more) (hE : a.size < i + r.otherRoom + 1) :
    feedFrom f (a ++ b) base i r acc = feedFrom f (a ++ b) base a.size
      { r.take (a ++ b) i a.size with phase := .other (sc.carry (scan a (min a.size (i + r.otherRoom + 1)) sc i)) } acc := by
  generalize hL : r.otherRoom = L at hm hE
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA at hm
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have ha : a.size < USize.size := by omega
  have hb : b.size < USize.size := by omega
  have hva : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hd h; omega
  have hAi : sA.i = a.size := by rw [← hA]; exact scan_append_end hs (Nat.le_of_lt hi) (by omega) hv hd (hA ▸ hm) hE
  have hsplit := scan_append hs (E := i + L + 1) (Nat.le_of_lt hi) (by omega) hv hd
  rw [hA, ite_eq_left ⟨hm, hE⟩] at hsplit
  have hv' : (sc.carry sA).Valid := by
    rw [← hA]; exact scan_carry_valid ha (Nat.min_le_left _ _) (by omega) hv hva (hA ▸ hm)
  have hn' : (sc.carry sA).norm = sc.carry sA := by
    rw [← hA]; exact scan_carry_norm ha (Nat.min_le_left _ _) (by omega) hv hva (hA ▸ hm)
  have hdep : sA.depth ≤ sc.depth + (a.size - i) := by
    rw [← hA]; exact scan_depth ha (Nat.min_le_left _ _) (by omega) hv hva
  have hd' : (sc.carry sA).scalar = false → (sc.carry sA).depth + (b.size - 0) < USize.size := fun h => by
    have := hd h; simp only [Scan.carry] at h ⊢; omega
  have hrd := fun J => readsNext_carry ha (e := min a.size (i + L + 1)) (J := J) (Nat.min_le_left _ _)
    (by omega) (hA ▸ hm)
  rw [hA, hAi] at hrd
  have hE' : i + L + 1 - a.size = (L - (a.size - i)) + 1 := by omega
  rw [hE'] at hsplit
  generalize hB : scan b (min b.size (L - (a.size - i) + 1)) (sc.carry sA) 0 = sB at hsplit
  have hBle : sB.i ≤ b.size := by
    rw [← hB]; exact Nat.le_trans (scan_le hb (Nat.min_le_left _ _) (Nat.zero_le _) hv' hd') (Nat.min_le_left _ _)
  have hbuf1 : ({ r.take (a ++ b) i a.size with phase := Phase.other (sc.carry sA) }).buf.size =
      r.buf.size + (a.size - i) := take_buf_size r (by omega)
  have hR1 : ({ r.take (a ++ b) i a.size with phase := Phase.other (sc.carry sA) }).otherRoom = L - (a.size - i) := by
    rw [otherRoom_eq, hbuf1, ← hL, otherRoom_eq]
    show r.options.maxOtherBytes - (r.otherBytes + (r.buf.size + (a.size - i))) = _
    omega
  rw [feedFrom_other f (i := i) (s := sB.shift a.size) (by omega) hph (by rw [hL]; exact hsplit) (j := a.size + sB.i)
    (by simp only [ScanOut.shift]; omega)]
  have hp1 : r.pos + (a.size - i) + (L - (a.size - i)) = r.pos + L := by omega
  by_cases hbz : b.size = 0
  · have hsB : sB = (sc.carry sA).out 0 .more := by
      rw [← hB, scan_eq hb (Nat.min_le_left _ _) (Nat.zero_le _) hv' hd', hn', scanRef_end (by omega)]
    subst hsB
    rw [feedFrom_end f (show ¬ a.size < (a ++ b).size by omega)]
    simp only [ScanOut.shift, Scan.out, hab, hbz, hL, Nat.add_zero, Nat.lt_irrefl, decide_false, Bool.and_false,
      Bool.or_false, show ¬ (a.size - i > L) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hsR : scan (a ++ b) (min (a ++ b).size (a.size + ((L - (a.size - i)) + 1))) (sc.carry sA) (a.size + 0) =
      sB.shift a.size := by
    rw [scan_shift hs (by omega) (Nat.zero_le _) hv' hd', hB]
  simp only [Nat.add_zero] at hsR
  rw [feedFrom_other f (i := a.size) (by omega) rfl (s := sB.shift a.size) (j := a.size + sB.i)
    (by rw [hR1, show a.size + (L - (a.size - i)) + 1 = a.size + (L - (a.size - i) + 1) by omega]; exact hsR)
    (by simp only [ScanOut.shift]; omega)]
  have hc1 : (a.size + sB.i - i > L) ↔ (a.size + sB.i - a.size > L - (a.size - i)) := by omega
  rw [take_take r (a ++ b) _ (show i ≤ a.size by omega) (show a.size ≤ a.size + sB.i by omega), hR1, hL]
  rw [peek_congr _ (hrd _)]
  by_cases h1 : a.size + sB.i - i > L
  · simp only [h1, hc1.1 h1, decide_true, Bool.true_or, ↓reduceIte]
    show _ = pure (Except.error (StreamError.otherTooLarge
      (r.posIn (a ++ b) base (r.pos + (a.size - i) + (L - (a.size - i)))) r.options.maxOtherBytes))
    rw [hp1]
  · simp only [h1, mt hc1.2 h1, decide_false, Bool.false_or]
    have hcond : (decide ((sB.shift a.size).stop = Stop.more) && decide (a.size + sB.i < (a ++ b).size)) = false := by
      by_cases hst : sB.stop = .more
      · have := scan_more hb (Nat.min_le_left _ _) (Nat.zero_le _) hv' hd' (hB ▸ hst)
        rw [hB] at this
        have hlt : ¬ a.size + sB.i < (a ++ b).size := by omega
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact .inr hlt
      · simp [ScanOut.shift, hst]
    rw [hcond]
    rfl

/-- `posAt` reads `buf` only before the mark, where taking more bytes changes nothing. -/
theorem posAt_withTake (r : ArrayReader) (X Y : ByteArray) (i k base q : Nat) (p : Phase)
    (hmk : r.mark ≤ r.bufStart + r.buf.size) : ({ r.take X i k with phase := p }).posAt Y base q = r.posAt Y base q := by
  have hm : ({ r.take X i k with phase := p }).mark = r.mark := rfl
  have hbs : ({ r.take X i k with phase := p }).bufStart = r.bufStart := rfl
  have e : ({ r.take X i k with phase := p }).buf = r.buf ++ X.extract i k := take_buf r X i k
  unfold posAt
  rw [hm, hbs, e, bufAt_withPhase]
  split
  · rfl
  · next h => exact congrArg (Lines.at · q) (advance_append_left _ _ (by omega) _)

/-- A name that goes on from `a` into `b`: as `resume_elem`. -/
theorem resume_name {a b : ByteArray} {base i : Nat} {r : ArrayReader} {acc : β} {esc : Bool}
    (hs : (a ++ b).size < USize.size) (hi : i < a.size) (hph : r.phase = .name esc)
    (hmk : r.mark ≤ r.bufStart + r.buf.size)
    (hc : (strScan a (min a.size (i + r.nameRoom + 1)).toUSize i.toUSize esc).2.2 = false)
    (hE : a.size < i + r.nameRoom + 1) :
    feedFrom f (a ++ b) base i r acc = feedFrom f (a ++ b) base a.size
      { r.take (a ++ b) i a.size with phase := .name (strScan a (min a.size (i + r.nameRoom + 1)).toUSize i.toUSize esc).2.1 }
      acc := by
  generalize hL : r.nameRoom = L at hc hE
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have ha : a.size < USize.size := by omega
  have hb : b.size < USize.size := by omega
  rcases hA : strScan a (min a.size (i + L + 1)).toUSize i.toUSize esc with ⟨uA, escA, closedA⟩
  rw [hA] at hc
  simp only at hc
  subst hc
  simp only
  have hsplit := strScan_append hs (E := i + L + 1) (Nat.le_of_lt hi) esc
  rw [hA] at hsplit
  simp only [hE, and_self, ↓reduceIte] at hsplit
  have hE' : i + L + 1 - a.size = (L - (a.size - i)) + 1 := by omega
  rw [hE'] at hsplit
  have hbd := strScan_le hb (e := min b.size (L - (a.size - i) + 1)) (k := 0) (Nat.min_le_left _ _) (Nat.zero_le _) escA
  rcases hB : strScan b (min b.size (L - (a.size - i) + 1)).toUSize (0 : Nat).toUSize escA with ⟨uB, escB, closedB⟩
  rw [hB] at hsplit hbd
  simp only at hbd
  have hub : uB.toNat ≤ b.size := Nat.le_trans hbd.1 (Nat.min_le_left _ _)
  have hbuf1 : ({ r.take (a ++ b) i a.size with phase := Phase.name escA }).buf.size = r.buf.size + (a.size - i) :=
    take_buf_size r (by omega)
  have hR1 : ({ r.take (a ++ b) i a.size with phase := Phase.name escA }).nameRoom = L - (a.size - i) := by
    rw [← hL]; unfold nameRoom; rw [hbuf1]
    show r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - (r.buf.size + (a.size - i)) =
      r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - r.buf.size - (a.size - i)
    omega
  rw [feedFrom_name f (i := i) (u := (uB.toNat + a.size).toUSize) (esc' := escB) (closed := closedB)
    (j := a.size + uB.toNat) (by omega) hph (by rw [hL]; exact hsplit) (by rw [toNat_toUSize (by omega)]; omega)]
  by_cases hbz : b.size = 0
  · have h0 := strScan_ref hb (min b.size (L - (a.size - i) + 1)).toUSize (0 : Nat).toUSize escA
    rw [scanRef_end (by omega), hB] at h0
    simp only [Scan.out, Prod.mk.injEq] at h0
    obtain ⟨h1, rfl, rfl⟩ := h0
    have hu : uB.toNat = 0 := by rw [h1]; simp only [toNat_toUSize (show (0 : Nat) < USize.size by omega)]
    rw [feedFrom_end f (show ¬ a.size < (a ++ b).size by omega)]
    simp only [hu, hL, hab, hbz, Nat.add_zero, show ¬ (a.size - i > L) by omega, Nat.lt_irrefl, Bool.false_eq_true,
      reduceCtorEq, decide_false, ↓reduceIte]
  have hu1 : 1 ≤ uB.toNat := by
    cases closedB
    · have := hbd.2 rfl; omega
    · have := strScan_ge (a := b) (min b.size (L - (a.size - i) + 1)).toUSize (0 : Nat).toUSize escA
      rw [hB] at this
      simp only at this
      have := this trivial
      rw [toNat_toUSize (by omega)] at this
      omega
  have hsR := strScan_shift (a := a) (b := b) hs (E := L - (a.size - i) + 1) (k := 0) (Nat.zero_le _) escA
  rw [hB] at hsR
  simp only [Nat.add_zero] at hsR
  rw [feedFrom_name f (i := a.size) (u := (uB.toNat + a.size).toUSize) (esc' := escB) (closed := closedB)
    (j := a.size + uB.toNat) (by omega) rfl
    (by rw [hR1, show a.size + (L - (a.size - i)) + 1 = a.size + (L - (a.size - i) + 1) by omega]; exact hsR)
    (by rw [toNat_toUSize (by omega)]; omega)]
  have hc1 : (a.size + uB.toNat - i > L) ↔ (a.size + uB.toNat - a.size > L - (a.size - i)) := by omega
  rw [take_take r (a ++ b) _ (show i ≤ a.size by omega) (show a.size ≤ a.size + uB.toNat by omega), hR1, hL,
    posAt_withTake r _ _ _ _ _ _ _ hmk]
  by_cases h1 : a.size + uB.toNat - i > L
  · simp only [h1, hc1.1 h1, ↓reduceIte]
    rfl
  · simp only [h1, mt hc1.2 h1, ↓reduceIte]
    rfl


end

/-! ## The invariant at the end of the first piece -/

theorem Inside.restrict {U R : ByteArray} {base : Nat} {r : ArrayReader} (h : Inside (U ++ R) base r) (hp : r.pos ≤ U.size) :
    Inside U base r where
  mark_ge := h.mark_ge
  mark_le := h.mark_le
  pos_le := hp
  bom_le := h.bom_le
  lines := by rw [h.lines, advance_append_left R 0 (by have := h.mark_le; omega)]
  buf := fun hk => by
    obtain ⟨h1, h2, h3, h4⟩ := h.buf hk
    refine ⟨by rw [h1, extract_append_within hp], h2, h3, fun h5 => ?_⟩
    rw [h4 h5, posOf_append_within (by have := h.mark_le; omega)]
  bom := h.bom
  scan := h.scan

/-- At the end of the first piece, `leave` gives a reader that has read the text up to there. -/
theorem leave_ready {T a b : ByteArray} {r : ArrayReader} (hr : Inside (T ++ a ++ b) T.size r)
    (hp : r.pos = T.size + a.size) :
    Ready (T ++ a) (r.leave a T.size) ∧ (r.leave a T.size).phase = r.phase ∧ (r.leave a T.size).options = r.options ∧
      (r.leave a T.size).bomBytes = r.bomBytes := by
  have hm : r.mark ≤ T.size + a.size := hp ▸ hr.mark_le
  have hW : T ++ a ++ ByteArray.empty = T ++ a := ByteArray.append_empty
  have hi := leave_inside hW (hr.restrict (by rw [hp, ByteArray.size_append]; exact Nat.le_refl _)) hp
  rw [leave_eq_moved hm] at hi ⊢
  exact ⟨⟨hi, fun hk => by rw [← leave_eq_moved hm]; exact leave_bufPos_zero hk⟩, rfl, rfl, rfl⟩

/-- What `stepByte` keeps. -/
theorem stepByte_fields {r r' : ArrayReader} {B : UInt8} {p : Position} (h : stepByte r B p = .ok r') :
    r'.options = r.options ∧ (r.phase.isBom = false → r'.bomBytes = r.bomBytes) ∧
      (r'.phase.isBom = true → r.phase.isBom = true ∨
        (r.phase = .start ∧ r.pos = 0 ∧ B = 0xEF ∧ r.options.read.skipBom = true)) := by
  unfold stepByte at h
  dsimp only at h
  split at h
  all_goals (repeat' split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq] at h; subst h)
  all_goals (rename_i hq; simp_all [Phase.isBom, skip, openValue])
  all_goals exact afterArray_isBom _

/-! ## A piece in two -/

/-- What follows a piece: `g` on the reader and the accumulator that the piece leaves, else the result as it is. -/
@[expose] def andThen {m : Type → Type} [Monad m] {β : Type} (g : ArrayReader → β → m (Except StreamError (Fed β))) :
    Except StreamError (Fed β) → m (Except StreamError (Fed β))
  | .ok (.more r acc) => g r acc
  | x => pure x

/-- No byte order mark is read from the byte `i` of `a` on: the reader is not in one, and does not start one. -/
@[expose] def NoBom (r : ArrayReader) (a : ByteArray) (i : Nat) : Prop :=
  r.phase.isBom = false ∧ (r.options.read.skipBom = true → r.phase = .start → r.pos = 0 → ∀ h : i < a.size, a[i] ≠ 0xEF)

theorem noBom_of_rank0 {r : ArrayReader} {a : ByteArray} {i : Nat} (hb : r.phase.isBom = false) (hs : r.phase ≠ .start) :
    NoBom r a i := ⟨hb, fun _ h => absurd h hs⟩

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))
  {T a b : ByteArray} {o : StreamOptions} {B : Nat} {K : Except StreamError (Fed β) → m (Except StreamError (Fed β))}
  {g : ArrayReader → β → m (Except StreamError (Fed β))}

/-- `feedFrom_append` for runs shorter than `n`. -/
def AppendUpTo (f : β → α → m (ForInStep β)) (T a b : ByteArray) (o : StreamOptions) (B : Nat)
    (K : Except StreamError (Fed β) → m (Except StreamError (Fed β))) (g : ArrayReader → β → m (Except StreamError (Fed β)))
    (n : Nat) : Prop :=
  ∀ (i : Nat) (r : ArrayReader) (acc : β), 2 * (a.size - i) + r.phase.rank < n → i ≤ a.size →
    Inside (T ++ a ++ b) T.size r → r.pos = T.size + i → r.options = o → r.bomBytes = B → NoBom r a i →
    feedFrom f (a ++ b) T.size i r acc >>= K = feedFrom f a T.size i r acc >>= andThen g

/-- The conditions on `K` and `g`: `K` keeps the results other than `.more`, and `g` goes on with `b`, then `K`. -/
structure AppendHyps (f : β → α → m (ForInStep β)) (T a b : ByteArray) (o : StreamOptions) (B : Nat)
    (K : Except StreamError (Fed β) → m (Except StreamError (Fed β))) (g : ArrayReader → β → m (Except StreamError (Fed β))) :
    Prop where
  size : (T ++ a ++ b).size < USize.size
  error : ∀ e, K (.error e) = pure (.error e)
  stopped : ∀ acc n, K (.ok (.stopped acc n)) = pure (.ok (.stopped acc n))
  next : ∀ r acc, Ready (T ++ a) r → r.phase.isBom = false → r.options = o → r.bomBytes = B →
    g r acc = feedFrom f b (T ++ a).size 0 r acc >>= K

omit [LawfulMonad m] in
theorem append_end (H : AppendHyps f T a b o B K g) {r : ArrayReader} {acc : β} (hr : Inside (T ++ a ++ b) T.size r)
    (hp : r.pos = T.size + a.size) (ho : r.options = o) (hB : r.bomBytes = B) (hb : r.phase.isBom = false) :
    feedFrom f (a ++ b) T.size a.size r acc >>= K = g (r.leave a T.size) acc := by
  obtain ⟨h1, h2, h3, h4⟩ := leave_ready hr hp
  rw [H.next _ _ h1 (h2 ▸ hb) (h3 ▸ ho) (h4 ▸ hB)]
  have hm : r.mark ≤ T.size + a.size := hp ▸ hr.mark_le
  have hc : (r.leave a T.size).core = r.core := by rw [leave_eq_moved hm]; exact moved_core _ _ _ _
  have hr' : Inside (T ++ a ++ b) (T ++ a).size (r.leave a T.size) := leave_inside rfl hr hp
  have := feedFrom_shift f H.size (k := 0) acc (Nat.zero_le _) hc hr hr' (by rw [hp, ByteArray.size_append, Nat.add_zero])
  simp only [Nat.add_zero] at this
  rw [this]

theorem bind_K (H : AppendHyps f T a b o B K g) (x : Except StreamError (Fed β)) (hx : ∀ r acc, x ≠ .ok (.more r acc)) :
    pure x >>= K = pure x >>= andThen g := by
  rw [pure_bind, pure_bind]
  rcases x with e | ⟨r, acc⟩ | ⟨acc, n⟩
  · exact H.error e
  · exact absurd rfl (hx r acc)
  · exact H.stopped acc n

theorem append_elem (H : AppendHyps f T a b o B K g) {n i : Nat} {r : ArrayReader} {acc : β} {sc : Scan}
    (ih : AppendUpTo f T a b o B K g n) (hn : 2 * (a.size - i) + 1 < n + 1) (hi : i < a.size)
    (hr : Inside (T ++ a ++ b) T.size r) (hp : r.pos = T.size + i) (ho : r.options = o) (hB : r.bomBytes = B)
    (hph : r.phase = .elem sc) :
    feedFrom f (a ++ b) T.size i r acc >>= K = feedFrom f a T.size i r acc >>= andThen g := by
  have hs := H.size
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = T.size + a.size + b.size := by simp only [ByteArray.size_append]
  have hs' : (a ++ b).size < USize.size := by omega
  have ha : a.size < USize.size := by omega
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hval := hr.scan sc (.inl hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size := fun h => by have := hval.2 h; omega
  have hda : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hval.2 h; omega
  have hb0 : r.phase.isBom = false := by rw [hph]; rfl
  generalize hL : r.options.maxElementBytes - r.buf.size = L
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA
  have hAle : sA.i ≤ min a.size (i + L + 1) := by
    rw [← hA]; exact scan_le ha (Nat.min_le_left _ _) (by omega) hval.1 hda
  by_cases hx : sA.stop = .more ∧ a.size < i + L + 1
  · -- the element goes on into `b`
    have hAi : sA.i = a.size := by
      rw [← hA]; exact scan_append_end hs' (Nat.le_of_lt hi) (by omega) hval.1 hd (hA ▸ hx.1) hx.2
    rw [resume_elem f hs' hi hph hval.1 hd (by rw [hL, hA]; exact hx.1) (by rw [hL]; exact hx.2), hL, hA]
    have hext : (a ++ b).extract i a.size = (T ++ a ++ b).extract r.pos (r.pos + (a.size - i)) := by
      rw [extract_append_within (Nat.le_refl _), hp, show T.size + i + (a.size - i) = T.size + a.size by omega,
        ByteArray.append_assoc, ByteArray.extract_append_size_add, extract_append_within (Nat.le_refl _)]
    have hsc : ∀ sc', (Phase.elem (sc.carry sA) = .elem sc' ∨ Phase.elem (sc.carry sA) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (a.size - i)) := by
      intro sc' h'
      simp only [Phase.elem.injEq, reduceCtorEq, or_false] at h'
      subst h'
      have hv := scan_carry_valid ha (Nat.min_le_left _ _) (by omega) hval.1 hda (hA ▸ hx.1)
      have hdep := scan_depth (e := min a.size (i + L + 1)) (i := i) ha (Nat.min_le_left _ _) (by omega) hval.1 hda
      rw [hA] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hi1 := hr.take (P := a ++ b) (i := i) (j := a.size) (p := .elem (sc.carry sA)) hk1 (by omega) hext rfl hsc
    rw [append_end f H hi1 (by simp only [take]; omega) ho hB rfl]
    rw [feedFrom_elem f (s := sA) (j := a.size) hi hph (by rw [hL]; exact hA) (by omega), hL]
    simp only [show ¬ (a.size - i > L) by omega, decide_false, hx.1, Nat.lt_irrefl, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind, andThen, take_append_left r b (Nat.le_refl a.size)]
  -- the element ends in `a`, or passes the limit there
  have hsplit := scan_append hs' (E := i + L + 1) (Nat.le_of_lt hi) (by omega) hval.1 hd
  rw [hA, ite_eq_right hx] at hsplit
  generalize hj : max sA.i i = j
  have hja : j ≤ a.size := by omega
  rw [feedFrom_elem f (a := a ++ b) (s := sA) (j := j) (by omega) hph (by rw [hL]; exact hsplit) hj,
    feedFrom_elem f (a := a) (s := sA) (j := j) hi hph (by rw [hL]; exact hA) hj, hL,
    take_append_left r b hja, bufAt_append_left b (by omega : r.bufStart ≤ T.size + a.size),
    peek_append_left (b := b) sc i j sA (fun hc hrn => by
      have := scan_reads_lt ha (Nat.min_le_left _ _) (by omega) (hA ▸ hc) (by rw [hA, hj]; exact hrn)
      rw [hA, hj] at this; omega)]
  by_cases h1 : j - i > L
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
    exact bind_K f H _ (fun _ _ h => by cases h)
  have hnm : sA.stop ≠ .more := fun hm => by
    have hE : i + L + 1 ≤ a.size := by
      rcases Nat.lt_or_ge a.size (i + L + 1) with h | h
      · exact absurd ⟨hm, h⟩ hx
      · exact h
    have := scan_more ha (Nat.min_le_left _ _) (by omega) hval.1 hda (hA ▸ hm)
    rw [hA] at this; omega
  simp only [h1, hnm, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcases : sA.stop = .closed ∨ sA.stop = .cut := by cases h : sA.stop <;> simp_all
  have hext : a.extract i j = (T ++ a ++ b).extract r.pos (r.pos + (j - i)) := by
    rw [hp, show T.size + i + (j - i) = T.size + j by omega, ByteArray.append_assoc, ByteArray.extract_append_size_add,
      extract_append_within hja]
  rcases hcases with hst | hst
  all_goals (try simp only [hst])
  all_goals
    split
    · exact bind_K f H _ (fun _ _ h => by cases h)
    rw [bind_assoc, bind_assoc]
    congr 1
    funext y
    cases y
    · exact bind_K f H _ (fun _ _ h => by cases h)
    next acc' =>
    exact ih j (closeElem (r.take a i j)) acc' (show 2 * (a.size - j) + 0 < n by omega) hja
      (hr.rank0 rfl rfl rfl (by simp only [take, closeElem]; omega) (by simp only [take, closeElem]; omega) rfl rfl)
      (by simp only [take, closeElem]; omega) ho hB (noBom_of_rank0 rfl (by simp [closeElem]))


theorem append_other (H : AppendHyps f T a b o B K g) {n i : Nat} {r : ArrayReader} {acc : β} {sc : Scan}
    (ih : AppendUpTo f T a b o B K g n) (hn : 2 * (a.size - i) + 1 < n + 1) (hi : i < a.size)
    (hr : Inside (T ++ a ++ b) T.size r) (hp : r.pos = T.size + i) (ho : r.options = o) (hB : r.bomBytes = B)
    (hph : r.phase = .other sc) :
    feedFrom f (a ++ b) T.size i r acc >>= K = feedFrom f a T.size i r acc >>= andThen g := by
  have hs := H.size
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = T.size + a.size + b.size := by simp only [ByteArray.size_append]
  have hs' : (a ++ b).size < USize.size := by omega
  have ha : a.size < USize.size := by omega
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hval := hr.scan sc (.inr hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size := fun h => by have := hval.2 h; omega
  have hda : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hval.2 h; omega
  generalize hL : r.otherRoom = L
  generalize hA : scan a (min a.size (i + L + 1)) sc i = sA
  have hAle : sA.i ≤ min a.size (i + L + 1) := by
    rw [← hA]; exact scan_le ha (Nat.min_le_left _ _) (by omega) hval.1 hda
  by_cases hx : sA.stop = .more ∧ a.size < i + L + 1
  · have hAi : sA.i = a.size := by
      rw [← hA]; exact scan_append_end hs' (Nat.le_of_lt hi) (by omega) hval.1 hd (hA ▸ hx.1) hx.2
    rw [resume_other f hs' hi hph hval.1 hd (by rw [hL, hA]; exact hx.1) (by rw [hL]; exact hx.2), hL, hA]
    have hext : (a ++ b).extract i a.size = (T ++ a ++ b).extract r.pos (r.pos + (a.size - i)) := by
      rw [extract_append_within (Nat.le_refl _), hp, show T.size + i + (a.size - i) = T.size + a.size by omega,
        ByteArray.append_assoc, ByteArray.extract_append_size_add, extract_append_within (Nat.le_refl _)]
    have hsc : ∀ sc', (Phase.other (sc.carry sA) = .elem sc' ∨ Phase.other (sc.carry sA) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (a.size - i)) := by
      intro sc' h'
      simp only [Phase.other.injEq, reduceCtorEq, false_or] at h'
      subst h'
      have hv := scan_carry_valid ha (Nat.min_le_left _ _) (by omega) hval.1 hda (hA ▸ hx.1)
      have hdep := scan_depth (e := min a.size (i + L + 1)) (i := i) ha (Nat.min_le_left _ _) (by omega) hval.1 hda
      rw [hA] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hi1 := hr.take (P := a ++ b) (i := i) (j := a.size) (p := .other (sc.carry sA)) hk1 (by omega) hext rfl hsc
    rw [append_end f H hi1 (by simp only [take]; omega) ho hB rfl]
    rw [feedFrom_other f (s := sA) (j := a.size) hi hph (by rw [hL]; exact hA) (by omega), hL]
    simp only [show ¬ (a.size - i > L) by omega, decide_false, hx.1, Nat.lt_irrefl, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind, andThen, take_append_left r b (Nat.le_refl a.size)]
  have hsplit := scan_append hs' (E := i + L + 1) (Nat.le_of_lt hi) (by omega) hval.1 hd
  rw [hA, ite_eq_right hx] at hsplit
  generalize hj : max sA.i i = j
  have hja : j ≤ a.size := by omega
  rw [feedFrom_other f (a := a ++ b) (s := sA) (j := j) (by omega) hph (by rw [hL]; exact hsplit) hj,
    feedFrom_other f (a := a) (s := sA) (j := j) hi hph (by rw [hL]; exact hA) hj, hL,
    take_append_left r b hja, bufAt_append_left b (by omega : r.bufStart ≤ T.size + a.size),
    peek_append_left (b := b) sc i j sA (fun hc hrn => by
      have := scan_reads_lt ha (Nat.min_le_left _ _) (by omega) (hA ▸ hc) (by rw [hA, hj]; exact hrn)
      rw [hA, hj] at this; omega)]
  by_cases h1 : j - i > L
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
    rw [posIn_append_left b (by omega)]
    exact bind_K f H _ (fun _ _ h => by cases h)
  have hnm : sA.stop ≠ .more := fun hm => by
    have hE : i + L + 1 ≤ a.size := by
      rcases Nat.lt_or_ge a.size (i + L + 1) with h | h
      · exact absurd ⟨hm, h⟩ hx
      · exact h
    have := scan_more ha (Nat.min_le_left _ _) (by omega) hval.1 hda (hA ▸ hm)
    rw [hA] at this; omega
  simp only [h1, hnm, decide_false, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hcases : sA.stop = .closed ∨ sA.stop = .cut := by cases h : sA.stop <;> simp_all
  rcases hcases with hst | hst
  all_goals (try simp only [hst])
  all_goals
    split
    · exact bind_K f H _ (fun _ _ h => by cases h)
    next v _ =>
    exact ih j (closeOther (r.take a i j) v) acc (show 2 * (a.size - j) + 0 < n by omega) hja
      (hr.rank0 rfl rfl rfl (by simp only [take, closeOther, addOther]; omega)
        (by simp only [take, closeOther, addOther]; omega) rfl rfl)
      (by simp only [take, closeOther, addOther]; omega) ho hB (noBom_of_rank0 rfl (by simp [closeOther, addOther]))

theorem named_options {r r'' : ArrayReader} {at' : Unit → Position} {n : String} (h : r.named at' n = .ok r'') :
    r''.options = r.options := by
  have e : (r.named at' n).map (·.options) = (r.named at' n).map (fun _ => r.options) := by
    simp only [named]
    rw [apply_ite (Except.map _), apply_ite (Except.map _), apply_ite (Except.map _), apply_ite (Except.map _)]
    rfl
  rw [h] at e
  simp only [Except.map, Except.ok.injEq] at e
  exact e

theorem closeName_options (r' r'' : ArrayReader) : (closeName r' r'').options = r''.options := by
  unfold closeName; split <;> rfl

theorem append_name (H : AppendHyps f T a b o B K g) {n i : Nat} {r : ArrayReader} {acc : β} {esc : Bool}
    (ih : AppendUpTo f T a b o B K g n) (hn : 2 * (a.size - i) + 1 < n + 1) (hi : i < a.size)
    (hr : Inside (T ++ a ++ b) T.size r) (hp : r.pos = T.size + i) (ho : r.options = o) (hB : r.bomBytes = B)
    (hph : r.phase = .name esc) :
    feedFrom f (a ++ b) T.size i r acc >>= K = feedFrom f a T.size i r acc >>= andThen g := by
  have hs := H.size
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = T.size + a.size + b.size := by simp only [ByteArray.size_append]
  have hs' : (a ++ b).size < USize.size := by omega
  have ha : a.size < USize.size := by omega
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hmk := hr.mark_le
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hbe : r.beyond = r.bufStart + (r.options.maxOtherBytes - r.otherBytes) := rfl
  have hnr : r.nameRoom = r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - r.buf.size := rfl
  generalize hL : r.nameRoom = L at hnr
  have hbd := strScan_le ha (e := min a.size (i + L + 1)) (k := i) (Nat.min_le_left _ _) (by omega) esc
  rcases hA : strScan a (min a.size (i + L + 1)).toUSize i.toUSize esc with ⟨uA, escA, closedA⟩
  rw [hA] at hbd
  simp only at hbd
  by_cases hx : closedA = false ∧ a.size < i + L + 1
  · obtain ⟨rfl, hE⟩ := hx
    have huA : uA.toNat = a.size := by have := hbd.2 rfl; omega
    have hc : (strScan a (min a.size (i + r.nameRoom + 1)).toUSize i.toUSize esc).2.2 = false := by rw [hL, hA]
    rw [resume_name f hs' hi hph (by omega) hc (by rw [hL]; exact hE), hL, hA]
    simp only
    have hext : (a ++ b).extract i a.size = (T ++ a ++ b).extract r.pos (r.pos + (a.size - i)) := by
      rw [extract_append_within (Nat.le_refl _), hp, show T.size + i + (a.size - i) = T.size + a.size by omega,
        ByteArray.append_assoc, ByteArray.extract_append_size_add, extract_append_within (Nat.le_refl _)]
    have hi1 := hr.take (P := a ++ b) (i := i) (j := a.size) (p := .name escA) hk1 (by omega) hext rfl
      (fun sc' h' => by rcases h' with h' | h' <;> cases h')
    rw [append_end f H hi1 (by simp only [take]; omega) ho hB rfl]
    rw [feedFrom_name f (u := uA) (esc' := escA) (closed := false) (j := a.size) hi hph (by rw [hL]; exact hA)
      (by omega), hL]
    simp only [show ¬ (a.size - i > L) by omega, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceIte, pure_bind, andThen,
      take_append_left r b (Nat.le_refl a.size)]
  have hsplit := strScan_append hs' (E := i + L + 1) (Nat.le_of_lt hi) esc
  rw [hA] at hsplit
  simp only at hsplit
  rw [ite_eq_right hx] at hsplit
  generalize hj : max uA.toNat (i + 1) = j
  have hja : j ≤ a.size := by omega
  rw [feedFrom_name f (a := a ++ b) (u := uA) (esc' := escA) (closed := closedA) (j := j) (by omega) hph
      (by rw [hL]; exact hsplit) hj,
    feedFrom_name f (a := a) (u := uA) (esc' := escA) (closed := closedA) (j := j) hi hph (by rw [hL]; exact hA) hj, hL,
    take_append_left r b hja, bufAt_append_left b (by omega : r.bufStart ≤ T.size + a.size)]
  have hpA : r.beyond ≤ T.size + a.size → r.posAt (a ++ b) T.size r.beyond = r.posAt a T.size r.beyond :=
    fun h0 => posAt_append_left b (by omega) h0
  generalize r.posAt (a ++ b) T.size r.beyond = PL at hpA
  have htb : (r.take a i j).buf.size = r.buf.size + (j - i) := take_buf_size r hja
  have hob : (r.take a i j).otherBytes = r.otherBytes := rfl
  by_cases h1 : j - i > L
  · simp only [h1, ↓reduceIte]
    rw [hpA (by omega)]
    exact bind_K f H _ (fun _ _ h => by cases h)
  simp only [h1, ↓reduceIte]
  have hcl : closedA = true := by
    cases hcA : closedA
    · have hE : i + L + 1 ≤ a.size := by
        rcases Nat.lt_or_ge a.size (i + L + 1) with h | h
        · exact absurd ⟨hcA, h⟩ hx
        · exact h
      have := hbd.2 hcA; omega
    · rfl
  subst hcl
  simp only [↓reduceIte]
  split
  · next e _ =>
    by_cases h3 : (r.take a i j).otherBytes + (r.take a i j).buf.size > r.options.maxOtherBytes
    · by_cases h4 : r.beyond ≤ errOffset e
      · simp only [h3, h4, decide_true, Bool.and_self, ↓reduceIte]
        rw [hpA (by omega)]
        exact bind_K f H _ (fun _ _ h => by cases h)
      · simp only [h3, h4, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact bind_K f H _ (fun _ _ h => by cases h)
    · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact bind_K f H _ (fun _ _ h => by cases h)
  next nm _ =>
  cases hnm : (r.take a i j).named (fun _ => r.bufAt a T.size) nm with
  | error e => exact bind_K f H _ (fun _ _ h => by cases h)
  | ok r'' =>
    simp only
    have hclose : feedFrom f (a ++ b) T.size j (closeName (r.take a i j) r'') acc >>= K =
        feedFrom f a T.size j (closeName (r.take a i j) r'') acc >>= andThen g := by
      obtain ⟨n1, n2, n3, n4⟩ := named_ok hnm
      obtain ⟨c1, c2, c3, c4, c5⟩ := closeName_fields (r.take a i j) r''
      have hpos' : (closeName (r.take a i j) r'').pos = r.pos + (j - i) := by rw [c4, n4]; rfl
      have hbb : (closeName (r.take a i j) r'').bomBytes = r.bomBytes := by rw [c3, n3]; rfl
      have hrk : (closeName (r.take a i j) r'').phase.rank = 0 := by rw [c5]; rfl
      have hib : (closeName (r.take a i j) r'').phase.isBom = false := by rw [c5]; rfl
      exact ih j _ acc (by rw [hrk]; omega) hja
        (hr.rank0 (by rw [c1, n1]; rfl) (by rw [c2, n2]; rfl) hbb (by rw [hpos']; omega) (by rw [hpos']; omega) hrk hib)
        (by rw [hpos']; omega) (by rw [closeName_options, named_options hnm]; exact ho) (hbb ▸ hB)
        (noBom_of_rank0 hib (by rw [c5]; simp))
    by_cases h3 : (r.take a i j).otherBytes + (r.take a i j).buf.size > r.options.maxOtherBytes
    · cases hit : r''.isTarget
      · simp only [h3, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [hpA (by omega)]
        exact bind_K f H _ (fun _ _ h => by cases h)
      · simp only [h3, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hclose
    · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hclose

theorem append_upTo (H : AppendHyps f T a b o B K g) (n : Nat) : AppendUpTo f T a b o B K g n := by
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ n ih =>
  intro i r acc hn hi hr hp ho hB hnb
  have hs := H.size
  have hW : (T ++ a ++ b).size = T.size + a.size + b.size := by simp only [ByteArray.size_append]
  by_cases hia : i < a.size
  case neg =>
    obtain rfl : i = a.size := by omega
    rw [append_end f H hr hp ho hB hnb.1, feedFrom_end f (Nat.lt_irrefl _), pure_bind]
    rfl
  have hrk := Phase.rank_le r.phase
  by_cases hk0 : r.phase.rank = 0
  · have hpU : r.pos < (T ++ a ++ b).size := by omega
    have hByte : (T ++ a ++ b)[r.pos]'hpU = a[i] := by
      rw [ByteArray.getElem_append_left (by rw [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (by omega)]
      simp only [hp, Nat.add_sub_cancel_left]
    rw [feedFrom_byte f (by rw [ByteArray.size_append]; omega) hk0, feedFrom_byte f hia hk0,
      ByteArray.getElem_append_left hia, posIn_append_left b (by omega : r.pos ≤ T.size + a.size)]
    cases h1 : stepByte r a[i] (r.posIn a T.size r.pos) with
    | error e => exact bind_K f H _ (fun _ _ h => by cases h)
    | ok r' =>
      obtain ⟨hi1, hp1⟩ := stepByte_inside hr hk0 hpU hByte h1
      obtain ⟨fo, fb, fbom⟩ := stepByte_fields h1
      have hb' : r'.phase.isBom = false := by
        cases hb' : r'.phase.isBom
        · rfl
        · rcases fbom hb' with h2 | ⟨h2, h3, h4, h5⟩
          · rw [hnb.1] at h2; cases h2
          · exact absurd h4 (hnb.2 h5 h2 h3 hia)
      exact ih (i + 1) r' acc (by have := Phase.rank_le r'.phase; omega) (by omega) hi1 (by omega) (fo ▸ ho)
        (fb hnb.1 ▸ hB) ⟨hb', fun _ _ h0 => by omega⟩
  · have hk1 : r.phase.rank = 1 := by omega
    have hn' : 2 * (a.size - i) + 1 < n + 1 := by rw [hk1] at hn; exact hn
    rcases Phase.rank_cases hk1 with ⟨esc, h⟩ | ⟨sc, h⟩ | ⟨sc, h⟩
    · exact append_name f H ih hn' hia hr hp ho hB h
    · exact append_other f H ih hn' hia hr hp ho hB h
    · exact append_elem f H ih hn' hia hr hp ho hB h

/-- Reading the piece `a ++ b` after the text `T` is reading `a`, then going on with `g` from where `a` ends, when `g` reads `b`
from there and `K` follows. With `K := pure`, this is `feedFrom f (a ++ b) = feedFrom f a; feedFrom f b`. The reader starts
outside a byte order mark (`feed` reads those byte by byte), and the text is shorter than `USize.size`. -/
theorem feedFrom_append (H : AppendHyps f T a b o B K g) {r : ArrayReader} (acc : β) (hr : Inside (T ++ a ++ b) T.size r)
    (hp : r.pos = T.size) (ho : r.options = o) (hB : r.bomBytes = B) (hnb : NoBom r a 0) :
    feedFrom f (a ++ b) T.size 0 r acc >>= K = feedFrom f a T.size 0 r acc >>= andThen g :=
  append_upTo f H _ 0 r acc (Nat.lt_succ_self _) (Nat.zero_le _) hr (by omega) ho hB hnb

end

end JsonLib.ArrayReader
