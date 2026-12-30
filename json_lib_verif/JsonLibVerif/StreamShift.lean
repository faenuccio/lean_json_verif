/-
# One array, element by element: the second of two pieces

Reading the piece `a ++ b` from a byte of `b` is reading the piece `b` from that byte, after `a` has been left: the readers differ
only in the fields that `leave` changes, which hold the same positions (`feedFrom_shift`).
-/
module

public import JsonLibVerif.StreamInvariant

public section

namespace JsonLib.ArrayReader

open Internal Internal.Stream

section
variable {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β)) {T a b : ByteArray}

/-- `feedFrom_shift` for runs shorter than `n`. -/
def ShiftUpTo (f : β → α → m (ForInStep β)) (T a b : ByteArray) (n : Nat) : Prop :=
  ∀ (i k : Nat) (r r' : ArrayReader) (acc : β), 2 * (b.size - k) + r.phase.rank < n → i = a.size + k → k ≤ b.size →
    r'.core = r.core → Inside (T ++ a ++ b) T.size r → Inside (T ++ a ++ b) (T ++ a).size r' →
    r.pos = (T ++ a).size + k → feedFrom f (a ++ b) T.size i r acc = feedFrom f b (T ++ a).size k r' acc

theorem append_assoc_empty : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := by
  rw [ByteArray.append_empty, ByteArray.append_assoc]

theorem peek_shift (sc : Scan) (k j : Nat) (s : ScanOut) :
    peek (a ++ b) sc (a.size + k) (a.size + j) (s.shift a.size) = peek b sc k j s := by
  have hn : (if h : a.size + j < (a ++ b).size then some (a ++ b)[a.size + j] else none) =
      (if h : j < b.size then some b[j] else none) := by
    by_cases h : j < b.size
    · have h' : a.size + j < (a ++ b).size := by rw [ByteArray.size_append]; omega
      rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h'), ByteArray.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · have h' : ¬ a.size + j < (a ++ b).size := by rw [ByteArray.size_append]; omega
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
  unfold peek readsNext
  rw [hn]
  simp only [ScanOut.shift, Nat.add_assoc, Nat.add_lt_add_iff_left]
  congr

theorem shift_stop (s : ScanOut) (k : Nat) : (s.shift k).stop = s.stop := rfl
theorem shift_i (s : ScanOut) (k : Nat) : (s.shift k).i = s.i + k := rfl
theorem carry_shift (sc : Scan) (s : ScanOut) (k : Nat) : sc.carry (s.shift k) = sc.carry s := rfl

theorem shift_elem (hs : (T ++ a ++ b).size < USize.size) {n k : Nat} {r r' : ArrayReader} {acc : β} {sc : Scan}
    (ih : ShiftUpTo f T a b n) (hn : 2 * (b.size - k) + 1 < n + 1) (hkb : k < b.size) (hc : r'.core = r.core)
    (hr : Inside (T ++ a ++ b) T.size r) (hr' : Inside (T ++ a ++ b) (T ++ a).size r') (hp : r.pos = (T ++ a).size + k)
    (hph : r.phase = .elem sc) :
    feedFrom f (a ++ b) T.size (a.size + k) r acc = feedFrom f b (T ++ a).size k r' acc := by
  have e := core_moved hc
  generalize r'.mark = M, r'.lines = L, r'.bufPos = Q at e
  subst e
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hTa : (T ++ a).size = T.size + a.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = (T ++ a).size + b.size := ByteArray.size_append
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hM : M ≤ r.pos := hr'.mark_le
  have hmk := hr.mark_le
  have hval := hr.scan sc (.inl hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hb : b.size < USize.size := by omega
  have hd : sc.scalar = false → sc.depth + (b.size - k) < USize.size := fun h => by have := hval.2 h; omega
  generalize hsB : scan b (min b.size (k + (r.options.maxElementBytes - r.buf.size) + 1)) sc k = sB
  generalize hjB : max sB.i k = jB
  have hle : sB.i ≤ min b.size (k + (r.options.maxElementBytes - r.buf.size) + 1) := by
    rw [← hsB]; exact scan_le hb (Nat.min_le_left _ _) (by omega) hval.1 hd
  have hsL : scan (a ++ b) (min (a ++ b).size (a.size + k + (r.options.maxElementBytes - r.buf.size) + 1)) sc (a.size + k) =
      sB.shift a.size := by
    rw [show a.size + k + (r.options.maxElementBytes - r.buf.size) + 1 =
      a.size + (k + (r.options.maxElementBytes - r.buf.size) + 1) by omega,
      scan_shift (by omega) (Nat.le_of_lt hkb) (by omega) hval.1 hd, hsB]
  rw [feedFrom_elem f (i := a.size + k) (by omega) hph hsL (j := a.size + jB) (by simp only [ScanOut.shift]; omega),
    feedFrom_elem f (r := r.moved M L Q) hkb hph hsB hjB]
  have hWL : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := append_assoc_empty
  have hWR : T ++ a ++ b ++ ByteArray.empty = T ++ a ++ b := ByteArray.append_empty
  have hbA : (r.moved M L Q).bufAt b (T ++ a).size = r.bufAt (a ++ b) T.size := by
    rw [bufAt_inside hWR hr' hk1 (show r.pos ≤ _ from by omega), bufAt_inside hWL hr hk1 (by omega)]
  simp only [Nat.add_sub_add_left, shift_stop, carry_shift, hab, Nat.add_lt_add_iff_left, take_shift, peek_shift, hbA,
    take_moved, element_moved, closeElem_moved, moved_options, moved_buf, moved_count]
  by_cases h1 : jB - k > r.options.maxElementBytes - r.buf.size
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
  simp only [h1, decide_false, Bool.false_or]
  have hjb : jB ≤ b.size := by omega
  have hext : b.extract k jB = (T ++ a ++ b).extract r.pos (r.pos + (jB - k)) := by
    rw [hp, show (T ++ a).size + k + (jB - k) = (T ++ a).size + jB by omega, ByteArray.extract_append_size_add]
  have hcases : sB.stop = .more ∨ sB.stop = .closed ∨ sB.stop = .cut := by cases sB.stop <;> simp
  rcases hcases with hst | hst | hst
  · have hm := scan_more hb (Nat.min_le_left _ _) (by omega) hval.1 hd (hsB ▸ hst)
    rw [hsB] at hm
    have hlt : ¬ jB < b.size := by omega
    simp only [hst, hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hsc : ∀ sc', (Phase.elem (sc.carry sB) = .elem sc' ∨ Phase.elem (sc.carry sB) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (jB - k)) := by
      intro sc' h'
      simp only [Phase.elem.injEq, reduceCtorEq, or_false] at h'
      subst h'
      have hv := scan_carry_valid hb (Nat.min_le_left _ _) (by omega) hval.1 hd (hsB ▸ hst)
      have hdep := scan_depth (e := min b.size (k + (r.options.maxElementBytes - r.buf.size) + 1)) (i := k) hb
        (Nat.min_le_left _ _) (by omega) hval.1 hd
      rw [hsB] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hiL := hr.take (P := b) (i := k) (j := jB) (p := .elem (sc.carry sB)) hk1 (by omega) hext rfl hsc
    have hiR := hr'.take (P := b) (i := k) (j := jB) (p := .elem (sc.carry sB)) hk1
      (show r.pos + (jB - k) ≤ _ from by omega) hext rfl hsc
    exact congrArg pure (congrArg Except.ok (congrArg (Fed.more · acc)
      (leave_shift rfl hiL hiR (show r.pos + (jB - k) = _ from by omega))))
  all_goals simp only [hst, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    split
    · rfl
    congr 1
    funext y
    cases y
    · rfl
    next acc' =>
    exact ih (a.size + jB) jB (closeElem (r.take b k jB)) ((closeElem (r.take b k jB)).moved M L Q) acc'
      (show 2 * (b.size - jB) + 0 < n from by omega) rfl hjb rfl
      (hr.rank0 rfl rfl rfl (show r.mark ≤ r.pos + (jB - k) from by omega) (show r.pos + (jB - k) ≤ _ from by omega) rfl rfl)
      (hr'.rank0 rfl rfl rfl (show M ≤ r.pos + (jB - k) from by omega)
        (show r.pos + (jB - k) ≤ _ from by omega) rfl rfl)
      (show r.pos + (jB - k) = _ from by omega)

theorem shift_other (hs : (T ++ a ++ b).size < USize.size) {n k : Nat} {r r' : ArrayReader} {acc : β} {sc : Scan}
    (ih : ShiftUpTo f T a b n) (hn : 2 * (b.size - k) + 1 < n + 1) (hkb : k < b.size) (hc : r'.core = r.core)
    (hr : Inside (T ++ a ++ b) T.size r) (hr' : Inside (T ++ a ++ b) (T ++ a).size r') (hp : r.pos = (T ++ a).size + k)
    (hph : r.phase = .other sc) :
    feedFrom f (a ++ b) T.size (a.size + k) r acc = feedFrom f b (T ++ a).size k r' acc := by
  have e := core_moved hc
  generalize r'.mark = M, r'.lines = L, r'.bufPos = Q at e
  subst e
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hTa : (T ++ a).size = T.size + a.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = (T ++ a).size + b.size := ByteArray.size_append
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hM : M ≤ r.pos := hr'.mark_le
  have hmk := hr.mark_le
  have hval := hr.scan sc (.inr hph)
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hb : b.size < USize.size := by omega
  have hd : sc.scalar = false → sc.depth + (b.size - k) < USize.size := fun h => by have := hval.2 h; omega
  generalize hsB : scan b (min b.size (k + r.otherRoom + 1)) sc k = sB
  generalize hjB : max sB.i k = jB
  have hle : sB.i ≤ min b.size (k + r.otherRoom + 1) := by
    rw [← hsB]; exact scan_le hb (Nat.min_le_left _ _) (by omega) hval.1 hd
  have hsL : scan (a ++ b) (min (a ++ b).size (a.size + k + r.otherRoom + 1)) sc (a.size + k) =
      sB.shift a.size := by
    rw [show a.size + k + r.otherRoom + 1 =
      a.size + (k + r.otherRoom + 1) by omega,
      scan_shift (by omega) (Nat.le_of_lt hkb) (by omega) hval.1 hd, hsB]
  rw [feedFrom_other f (i := a.size + k) (by omega) hph hsL (j := a.size + jB) (by simp only [ScanOut.shift]; omega),
    feedFrom_other f (r := r.moved M L Q) hkb hph hsB hjB]
  have hWL : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := append_assoc_empty
  have hWR : T ++ a ++ b ++ ByteArray.empty = T ++ a ++ b := ByteArray.append_empty
  have hbA : (r.moved M L Q).bufAt b (T ++ a).size = r.bufAt (a ++ b) T.size := by
    rw [bufAt_inside hWR hr' hk1 (show r.pos ≤ _ from by omega), bufAt_inside hWL hr hk1 (by omega)]
  simp only [Nat.add_sub_add_left, shift_stop, carry_shift, hab, Nat.add_lt_add_iff_left, take_shift, peek_shift, hbA,
    take_moved, otherValue_moved, closeOther_moved, moved_options, moved_buf, moved_count, moved_otherRoom,
    moved_pos]
  have hpI : jB - k > r.otherRoom ∨ (sB.stop = .more ∧ jB < b.size) →
      (r.moved M L Q).posIn b (T ++ a).size (r.pos + r.otherRoom) = r.posIn (a ++ b) T.size (r.pos + r.otherRoom) := by
    intro h0
    have h0' : jB - k > r.otherRoom := by
      rcases h0 with h0 | h0
      · exact h0
      · have hm := scan_more hb (Nat.min_le_left _ _) (by omega) hval.1 hd (hsB ▸ h0.1)
        rw [hsB] at hm
        omega
    rw [posIn_inside hWR hr' (show M ≤ _ from by omega) (by omega), posIn_inside hWL hr (by omega) (by omega)]
  by_cases h1 : jB - k > r.otherRoom
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte]
    rw [hpI (.inl h1)]
  simp only [h1, decide_false, Bool.false_or]
  have hjb : jB ≤ b.size := by omega
  have hext : b.extract k jB = (T ++ a ++ b).extract r.pos (r.pos + (jB - k)) := by
    rw [hp, show (T ++ a).size + k + (jB - k) = (T ++ a).size + jB by omega, ByteArray.extract_append_size_add]
  have hcases : sB.stop = .more ∨ sB.stop = .closed ∨ sB.stop = .cut := by cases sB.stop <;> simp
  rcases hcases with hst | hst | hst
  · have hm := scan_more hb (Nat.min_le_left _ _) (by omega) hval.1 hd (hsB ▸ hst)
    rw [hsB] at hm
    have hlt : ¬ jB < b.size := by omega
    simp only [hst, hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hsc : ∀ sc', (Phase.other (sc.carry sB) = .elem sc' ∨ Phase.other (sc.carry sB) = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (jB - k)) := by
      intro sc' h'
      simp only [Phase.other.injEq, reduceCtorEq, false_or] at h'
      subst h'
      have hv := scan_carry_valid hb (Nat.min_le_left _ _) (by omega) hval.1 hd (hsB ▸ hst)
      have hdep := scan_depth (e := min b.size (k + r.otherRoom + 1)) (i := k) hb
        (Nat.min_le_left _ _) (by omega) hval.1 hd
      rw [hsB] at hv hdep
      refine ⟨hv, fun h3 => ?_⟩
      have := hval.2 h3
      simp only [Scan.carry]
      omega
    have hiL := hr.take (P := b) (i := k) (j := jB) (p := .other (sc.carry sB)) hk1 (by omega) hext rfl hsc
    have hiR := hr'.take (P := b) (i := k) (j := jB) (p := .other (sc.carry sB)) hk1
      (show r.pos + (jB - k) ≤ _ from by omega) hext rfl hsc
    exact congrArg pure (congrArg Except.ok (congrArg (Fed.more · acc)
      (leave_shift rfl hiL hiR (show r.pos + (jB - k) = _ from by omega))))
  all_goals simp only [hst, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  all_goals
    split
    · rfl
    next v _ =>
    exact ih (a.size + jB) jB (closeOther (r.take b k jB) v) ((closeOther (r.take b k jB) v).moved M L Q) acc
      (show 2 * (b.size - jB) + 0 < n from by omega) rfl hjb rfl
      (hr.rank0 rfl rfl rfl (show r.mark ≤ r.pos + (jB - k) from by omega) (show r.pos + (jB - k) ≤ _ from by omega) rfl rfl)
      (hr'.rank0 rfl rfl rfl (show M ≤ r.pos + (jB - k) from by omega)
        (show r.pos + (jB - k) ≤ _ from by omega) rfl rfl)
      (show r.pos + (jB - k) = _ from by omega)


theorem strScan_le {b : ByteArray} (hb : b.size < USize.size) {e k : Nat} (he : e ≤ b.size) (hk : k ≤ e) (esc : Bool) :
    (strScan b e.toUSize k.toUSize esc).1.toNat ≤ e ∧
      ((strScan b e.toUSize k.toUSize esc).2.2 = false → (strScan b e.toUSize k.toUSize esc).1.toNat = e) := by
  have hc := strRef_cases hb e.toUSize k.toUSize esc
  have h1 : e.toUSize.toNat = e := toNat_toUSize (by omega)
  have h2 : k.toUSize.toNat = k := toNat_toUSize (by omega)
  rw [strScan_ref hb]
  rw [h1, h2] at hc ⊢
  have h3 := scanRef_le_end (b := b) e ⟨0, 0, true, esc, false⟩ hk
  simp only [toNat_toUSize (show (scanRef b e ⟨0, 0, true, esc, false⟩ k).i < USize.size by omega)]
  refine ⟨h3, fun h => ?_⟩
  rcases hc with hc | ⟨_, hm⟩
  · simp [hc] at h
  · rw [scanRef_more hk (by omega) hm]; omega

theorem named_ok {r r'' : ArrayReader} {at' : Unit → Position} {n : String} (h : r.named at' n = .ok r'') :
    r''.mark = r.mark ∧ r''.lines = r.lines ∧ r''.bomBytes = r.bomBytes ∧ r''.pos = r.pos := by
  have e : (r.named at' n).map (fun x => (x.mark, x.lines, x.bomBytes, x.pos)) =
      (r.named at' n).map (fun _ => (r.mark, r.lines, r.bomBytes, r.pos)) := by
    simp only [named]
    rw [apply_ite (Except.map _), apply_ite (Except.map _), apply_ite (Except.map _), apply_ite (Except.map _)]
    rfl
  rw [h] at e
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at e
  exact e

theorem closeName_fields (r' r'' : ArrayReader) :
    (closeName r' r'').mark = r''.mark ∧ (closeName r' r'').lines = r''.lines ∧
      (closeName r' r'').bomBytes = r''.bomBytes ∧ (closeName r' r'').pos = r''.pos ∧ (closeName r' r'').phase = .colon := by
  unfold closeName; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem moved_isTarget (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).isTarget = r.isTarget := rfl

theorem shift_name (hs : (T ++ a ++ b).size < USize.size) {n k : Nat} {r r' : ArrayReader} {acc : β} {esc : Bool}
    (ih : ShiftUpTo f T a b n) (hn : 2 * (b.size - k) + 1 < n + 1) (hkb : k < b.size) (hc : r'.core = r.core)
    (hr : Inside (T ++ a ++ b) T.size r) (hr' : Inside (T ++ a ++ b) (T ++ a).size r') (hp : r.pos = (T ++ a).size + k)
    (hph : r.phase = .name esc) :
    feedFrom f (a ++ b) T.size (a.size + k) r acc = feedFrom f b (T ++ a).size k r' acc := by
  have e := core_moved hc
  generalize r'.mark = M, r'.lines = L, r'.bufPos = Q at e
  subst e
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hTa : (T ++ a).size = T.size + a.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = (T ++ a).size + b.size := ByteArray.size_append
  have hk1 : r.phase.rank = 1 := by rw [hph]; rfl
  have hM : M ≤ r.pos := hr'.mark_le
  have hmk := hr.mark_le
  obtain ⟨hbuf, hbs, hsp, _⟩ := hr.buf hk1
  have hbsz : r.buf.size = r.pos - r.bufStart := by rw [hbuf, ByteArray.size_extract]; have := hr.pos_le; omega
  have hb : b.size < USize.size := by omega
  have hbe : r.beyond = r.bufStart + (r.options.maxOtherBytes - r.otherBytes) := rfl
  have hnr : r.nameRoom = r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - r.buf.size := rfl
  have hbd := strScan_le hb (e := min b.size (k + r.nameRoom + 1)) (k := k) (Nat.min_le_left _ _) (by omega) esc
  rcases hsB : strScan b (min b.size (k + r.nameRoom + 1)).toUSize k.toUSize esc with ⟨uB, escB, closedB⟩
  rw [hsB] at hbd
  simp only at hbd
  generalize hjB : max uB.toNat (k + 1) = jB
  have hsL : strScan (a ++ b) (min (a ++ b).size (a.size + k + r.nameRoom + 1)).toUSize (a.size + k).toUSize esc =
      ((uB.toNat + a.size).toUSize, escB, closedB) := by
    rw [show a.size + k + r.nameRoom + 1 = a.size + (k + r.nameRoom + 1) by omega,
      strScan_shift (by omega) (Nat.le_of_lt hkb), hsB]
  have hjL : max ((uB.toNat + a.size).toUSize).toNat (a.size + k + 1) = a.size + jB := by
    rw [toNat_toUSize (by omega)]; omega
  rw [feedFrom_name f (i := a.size + k) (by omega) hph hsL hjL, feedFrom_name f (r := r.moved M L Q) hkb hph hsB hjB]
  have hWL : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := append_assoc_empty
  have hWR : T ++ a ++ b ++ ByteArray.empty = T ++ a ++ b := ByteArray.append_empty
  have hbA : (r.moved M L Q).bufAt b (T ++ a).size = r.bufAt (a ++ b) T.size := by
    rw [bufAt_inside hWR hr' hk1 (show r.pos ≤ _ from by omega), bufAt_inside hWL hr hk1 (by omega)]
  have hpA : r.beyond ≤ (T ++ a ++ b).size →
      (r.moved M L Q).posAt b (T ++ a).size r.beyond = r.posAt (a ++ b) T.size r.beyond := by
    intro h0
    rw [posAt_inside hWR hr' hk1 (show r.pos ≤ _ from by omega) (show r.bufStart ≤ r.beyond from by omega) (by omega),
      posAt_inside hWL hr hk1 (by omega) (by omega) (by omega)]
  have hjb : jB ≤ b.size := by omega
  have htb : (r.take b k jB).buf.size = r.buf.size + (jB - k) := by
    rw [take_buf, ByteArray.size_append, ByteArray.size_extract]; omega
  have hext : b.extract k jB = (T ++ a ++ b).extract r.pos (r.pos + (jB - k)) := by
    rw [hp, show (T ++ a).size + k + (jB - k) = (T ++ a).size + jB by omega, ByteArray.extract_append_size_add]
  simp only [Nat.add_sub_add_left, hab, Nat.add_lt_add_iff_left, take_shift, hbA, take_moved, nameValue_moved,
    named_moved, moved_options, moved_buf, moved_otherBytes, moved_nameRoom, moved_beyond, moved_pos]
  by_cases h1 : jB - k > r.nameRoom
  · simp only [h1, ↓reduceIte]
    rw [hpA (by omega)]
  simp only [h1, ↓reduceIte]
  cases closedB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : ¬ jB < b.size := by have := hbd.2 rfl; omega
    simp only [hlt, ↓reduceIte]
    have hsc : ∀ sc', (Phase.name escB = .elem sc' ∨ Phase.name escB = .other sc') →
        sc'.Valid ∧ (sc'.scalar = false → sc'.depth ≤ r.buf.size + (jB - k)) := by
      intro sc' h'; rcases h' with h' | h' <;> cases h'
    have hiL := hr.take (P := b) (i := k) (j := jB) (p := .name escB) hk1 (by omega) hext rfl hsc
    have hiR := hr'.take (P := b) (i := k) (j := jB) (p := .name escB) hk1
      (show r.pos + (jB - k) ≤ _ from by omega) hext rfl hsc
    exact congrArg pure (congrArg Except.ok (congrArg (Fed.more · acc)
      (leave_shift rfl hiL hiR (show r.pos + (jB - k) = _ from by omega))))
  simp only [↓reduceIte]
  have hob : (r.take b k jB).otherBytes = r.otherBytes := rfl
  split
  · next e _ =>
    by_cases h3 : (r.take b k jB).otherBytes + (r.take b k jB).buf.size > r.options.maxOtherBytes
    · by_cases h4 : r.beyond ≤ errOffset e
      · simp only [h3, h4, decide_true, Bool.and_self, ↓reduceIte]
        rw [hpA (by omega)]
      · simp only [h3, h4, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  next nm _ =>
  cases hnm : (r.take b k jB).named (fun _ => r.bufAt (a ++ b) T.size) nm with
  | error e => simp only [Except.map]
  | ok r'' =>
    simp only [Except.map]
    have hclose : feedFrom f (a ++ b) T.size (a.size + jB) (closeName (r.take b k jB) r'') acc =
        feedFrom f b (T ++ a).size jB (closeName ((r.take b k jB).moved M L Q) (r''.moved M L Q)) acc := by
      rw [closeName_moved]
      obtain ⟨n1, n2, n3, n4⟩ := named_ok hnm
      obtain ⟨c1, c2, c3, c4, c5⟩ := closeName_fields (r.take b k jB) r''
      have hpos' : (closeName (r.take b k jB) r'').pos = r.pos + (jB - k) := by rw [c4, n4]; rfl
      have hbb : (closeName (r.take b k jB) r'').bomBytes = r.bomBytes := by rw [c3, n3]; rfl
      have hrk : (closeName (r.take b k jB) r'').phase.rank = 0 := by rw [c5]; rfl
      have hib : (closeName (r.take b k jB) r'').phase.isBom = false := by rw [c5]; rfl
      exact ih (a.size + jB) jB _ _ acc (by rw [hrk]; omega) rfl hjb rfl
        (hr.rank0 (by rw [c1, n1]; rfl) (by rw [c2, n2]; rfl) hbb (by rw [hpos']; omega) (by rw [hpos']; omega) hrk hib)
        (hr'.rank0 (s := (closeName (r.take b k jB) r'').moved M L Q) rfl rfl hbb
          (show M ≤ (closeName (r.take b k jB) r'').pos by rw [hpos']; omega)
          (show (closeName (r.take b k jB) r'').pos ≤ _ by rw [hpos']; omega) hrk hib)
        (by rw [hpos']; omega)
    by_cases h3 : (r.take b k jB).otherBytes + (r.take b k jB).buf.size > r.options.maxOtherBytes
    · cases hit : r''.isTarget
      · simp only [h3, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
        rw [hpA (by omega)]
      · simp only [h3, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hclose
    · simp only [h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hclose

theorem shift_upTo (hs : (T ++ a ++ b).size < USize.size) (n : Nat) : ShiftUpTo f T a b n := by
  induction n with
  | zero => intro _ _ _ _ _ hn; omega
  | succ n ih =>
  intro i k r r' acc hn hi hk hc hr hr' hp
  subst hi
  have hab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hW : (T ++ a ++ b).size = (T ++ a).size + b.size := ByteArray.size_append
  have hTa : (T ++ a).size = T.size + a.size := ByteArray.size_append
  have hph := phase_of_core hc
  have hp' := pos_of_core hc
  by_cases hkb : k < b.size
  case neg => rw [feedFrom_end f (by omega), feedFrom_end f hkb, leave_shift hc hr hr' (by omega)]
  have hrk := Phase.rank_le r.phase
  by_cases hk0 : r.phase.rank = 0
  · have hWL : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := append_assoc_empty
    have hWR : T ++ a ++ b ++ ByteArray.empty = T ++ a ++ b := ByteArray.append_empty
    have hpU : r.pos < (T ++ a ++ b).size := by omega
    have hB : (a ++ b)[a.size + k]'(by omega) = (T ++ a ++ b)[r.pos] := by
      rw [ByteArray.getElem_append_right (by omega), ByteArray.getElem_append_right (by omega)]
      simp only [hp, Nat.add_sub_cancel_left]
    have hB' : b[k] = (T ++ a ++ b)[r.pos] := by
      rw [ByteArray.getElem_append_right (by omega)]; simp only [hp, Nat.add_sub_cancel_left]
    have hP : r'.posIn b (T ++ a).size r'.pos = r.posIn (a ++ b) T.size r.pos := by
      rw [posIn_inside hWR hr' hr'.mark_le (by omega), posIn_inside hWL hr hr.mark_le (by omega), hp',
        bomBytes_of_core hc]
    rw [feedFrom_byte f (by omega) hk0, feedFrom_byte f hkb (hph ▸ hk0), hB, hB', hP]
    generalize r.posIn (a ++ b) T.size r.pos = P
    have hsc := stepByte_core hc ((T ++ a ++ b)[r.pos]) P
    cases h1 : stepByte r (T ++ a ++ b)[r.pos] P with
    | error e =>
      cases h2 : stepByte r' (T ++ a ++ b)[r.pos] P with
      | error e' => rw [h1, h2] at hsc; simp only [Except.map, Except.error.injEq] at hsc; rw [hsc]
      | ok _ => rw [h1, h2] at hsc; simp [Except.map] at hsc
    | ok r1 =>
      cases h2 : stepByte r' (T ++ a ++ b)[r.pos] P with
      | error _ => rw [h1, h2] at hsc; simp [Except.map] at hsc
      | ok r2 =>
        rw [h1, h2] at hsc
        simp only [Except.map, Except.ok.injEq] at hsc
        obtain ⟨hi1, hp1⟩ := stepByte_inside hr hk0 hpU rfl h1
        obtain ⟨hi2, hp2⟩ := stepByte_inside hr' (hph ▸ hk0) (by omega) (by simp only [hp']) h2
        simp only
        exact ih (a.size + k + 1) (k + 1) r1 r2 acc (by have := Phase.rank_le r1.phase; omega) (by omega) (by omega)
          hsc hi1 hi2 (by omega)
  · have hk1 : r.phase.rank = 1 := by omega
    have hn' : 2 * (b.size - k) + 1 < n + 1 := by rw [hk1] at hn; exact hn
    rcases Phase.rank_cases hk1 with ⟨esc, h⟩ | ⟨sc, h⟩ | ⟨sc, h⟩
    · exact shift_name f hs ih hn' hkb hc hr hr' hp h
    · exact shift_other f hs ih hn' hkb hc hr hr' hp h
    · exact shift_elem f hs ih hn' hkb hc hr hr' hp h

/-- Reading the piece `a ++ b`, after the text `T`, from the byte `k` of `b`, is reading the piece `b`, after the text `T ++ a`,
from the byte `k`: the reader `r` in the first piece and `r'` in the second differ only in the fields that `leave` changes, and
keep the invariant for their pieces. -/
theorem feedFrom_shift (hs : (T ++ a ++ b).size < USize.size) {k : Nat} {r r' : ArrayReader} (acc : β) (hk : k ≤ b.size)
    (hc : r'.core = r.core) (hr : Inside (T ++ a ++ b) T.size r) (hr' : Inside (T ++ a ++ b) (T ++ a).size r')
    (hp : r.pos = (T ++ a).size + k) :
    feedFrom f (a ++ b) T.size (a.size + k) r acc = feedFrom f b (T ++ a).size k r' acc :=
  shift_upTo f hs _ _ k r r' acc (Nat.lt_succ_self _) rfl hk hc hr hr' hp

end

end JsonLib.ArrayReader
