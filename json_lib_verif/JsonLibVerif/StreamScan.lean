/-
# One array, element by element: the scan of an element

`ArrayReader` finds where an element, or the value of another member, ends with `scan`, which works on the bytes of one piece, up
to the end of a window. It passes over a whole string at once with `stringEnd`, which may read beyond the window, to the end of
the piece. Here `scan` is shown to be `scanRef`, which takes the bytes one at a time with `scanStep` and reads nothing beyond the
window (`scan_eq`); that covers the fast path (`stringEnd_strScan`). So the scan does not depend on where the text is cut into
pieces: scanning `a ++ b` is scanning `a`, then going on in `b` from the state kept in the phase (`scan_append`). `strScan_append`
is the same for names.

The lemmas about `scan` assume that the bytes are fewer than `USize.size`, and, inside an array or object, that the depth plus the
bytes still to scan is too, since `scanW` counts the depth in a `USize`. They also assume that the scan is one that `feedFrom`
can be in (`Scan.Valid`): `scan_append` is false for others.
-/
module

public import JsonLib.Stream
public import JsonLib.Internal.Entries
public import JsonLib.Internal.Valid

public section

namespace JsonLib.Internal.Stream

/-- The scan `s`, stopped at `i` by `st`, in the form that `scan` gives. -/
@[expose] def Scan.out (s : Scan) (i : Nat) (st : Stop) : ScanOut := ⟨i, s.depth, s.kinds, s.str, s.esc, st⟩

/-- What one byte does to the scan: it goes on in the state `s`, or it stops, after the byte if `n = 1`, before it if `n = 0`. -/
inductive Step where
  | go (s : Scan)
  | stop (n : Nat) (st : Stop) (s : Scan)

/-- The scan after the byte `b`, one byte at a time. -/
@[expose] def scanStep (s : Scan) (b : UInt8) : Step :=
  if s.scalar then
    if !isScalarByte b then .stop 0 .closed s
    else if s.depth = 0 then .go s
    else if s.depth = 1 then .stop 1 .closed { s with depth := 0 }
    else .go { s with depth := s.depth - 1 }
  else if s.str then
    if s.esc then .go { s with esc := false }
    else if b = 0x5C then .go { s with esc := true }
    else if b = 0x22 then (if s.depth = 0 then .stop 1 .closed { s with str := false } else .go { s with str := false })
    else .go s
  else if b = 0x22 then .go { s with str := true }
  else if b = 0x5B || b = 0x7B then
    .go { s with depth := s.depth + 1,
                 kinds := if s.depth < 64 && b = 0x7B then s.kinds ||| ((1 : UInt64) <<< s.depth.toUInt64) else s.kinds }
  else if b = 0x5D || b = 0x7D then
    let d := s.depth - 1
    let isObj := d < 64 && (s.kinds >>> d.toUInt64) &&& 1 = 1
    if s.depth = 0 || (d < 64 && isObj != (b = 0x7D)) then .stop 1 .cut s
    else
      let kinds := if isObj then s.kinds ^^^ ((1 : UInt64) <<< d.toUInt64) else s.kinds
      if d = 0 then .stop 1 .closed { s with depth := 0, kinds } else .go { s with depth := d, kinds }
  else .go s

/-- The reference scan: `scanStep` on the bytes of `a` from `i`, one at a time, up to `e` or the end of `a`. -/
@[expose] def scanRef (a : ByteArray) (e : Nat) (s : Scan) (i : Nat) : ScanOut :=
  if h : i < e ∧ i < a.size then
    match scanStep s a[i] with
    | .go s' => scanRef a e s' (i + 1)
    | .stop n st s' => s'.out (i + n) st
  else s.out i .more
termination_by a.size - i

/-- The fields of `s` that `scan` reads: a number or literal has no kinds and is not in a string, and outside a string `esc` is
not read. -/
@[expose] def Scan.norm (s : Scan) : Scan :=
  if s.scalar then { s with kinds := 0, str := false, esc := false } else if s.str then s else { s with esc := false }

/-- A scan that `feedFrom` can be in: a number, a literal, a string, or inside an array or object. -/
@[expose] def Scan.Valid (s : Scan) : Prop := s.scalar = true ∨ s.str = true ∨ s.depth ≠ 0

/-- The scan `sc` that goes on after `s`, as `feedFrom` builds it. -/
@[expose] def Scan.carry (sc : Scan) (s : ScanOut) : Scan :=
  { sc with depth := s.depth, kinds := s.kinds, str := s.str, esc := s.esc }

/-- `s` with its position moved by `k`. -/
@[expose] def ScanOut.shift (s : ScanOut) (k : Nat) : ScanOut := { s with i := s.i + k }

/-! ## The reference -/

section
variable {a : ByteArray}

theorem scanRef_end {e i : Nat} {s : Scan} (h : ¬ (i < e ∧ i < a.size)) : scanRef a e s i = s.out i .more := by
  rw [scanRef, dite_eq_right h]

theorem scanRef_go {e i : Nat} {s s' : Scan} (h : i < e) (h' : i < a.size) (hs : scanStep s a[i] = .go s') :
    scanRef a e s i = scanRef a e s' (i + 1) := by
  rw [scanRef, dite_eq_left ⟨h, h'⟩]; simp only [hs]

theorem scanRef_stop {e i n : Nat} {st : Stop} {s s' : Scan} (h : i < e) (h' : i < a.size)
    (hs : scanStep s a[i] = .stop n st s') :
    scanRef a e s i = s'.out (i + n) st := by
  rw [scanRef, dite_eq_left ⟨h, h'⟩]; simp only [hs]

theorem scanStep_stop {s s' : Scan} {b : UInt8} {n : Nat} {st : Stop} (h : scanStep s b = .stop n st s') : st ≠ .more := by
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h; try decide)

theorem scanStep_scalar {s s' : Scan} {b : UInt8} (h : scanStep s b = .go s') : s'.scalar = s.scalar := by
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h; try rfl)

theorem scanStep_depth {s s' : Scan} {b : UInt8} (h : scanStep s b = .go s') : s'.depth ≤ s.depth + 1 := by
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h <;> first | omega | (dsimp only; omega))

theorem scanStep_depth_stop {s s' : Scan} {b : UInt8} {n : Nat} {st : Stop} (h : scanStep s b = .stop n st s') :
    s'.depth ≤ s.depth := by
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h <;> first | omega | (dsimp only; omega))

theorem scanStep_norm {s s' : Scan} {b : UInt8} (hn : s.norm = s) (h : scanStep s b = .go s') : s'.norm = s' := by
  obtain ⟨d, k, st, es, sc⟩ := s
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h <;> simp_all [Scan.norm])

theorem scanStep_valid {s s' : Scan} {b : UInt8} (hv : s.Valid) (h : scanStep s b = .go s') : s'.Valid := by
  obtain ⟨d, k, st, es, sc⟩ := s
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h <;> first | (simp_all [Scan.Valid]; done) | (simp_all [Scan.Valid]; omega))

theorem carry_out (s : Scan) (i : Nat) (st : Stop) : s.carry (s.out i st) = s := rfl

theorem scanRef_depth (e : Nat) (s : Scan) (i : Nat) : (scanRef a e s i).depth ≤ s.depth + (a.size - i) := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih => have := scanStep_depth hs; omega
  | case2 s i h n st s' hs => have := scanStep_depth_stop hs; simp only [Scan.out]; omega
  | case3 s i h => simp only [Scan.out]; omega

/-- After a `.more` stop, the scan that goes on is again in the form that `scan` reads and that `feedFrom` can be in. -/
theorem scanRef_carry {e : Nat} {s : Scan} {i : Nat} (hn : s.norm = s) (hv : s.Valid) (hm : (scanRef a e s i).stop = .more) :
    (s.carry (scanRef a e s i)).norm = s.carry (scanRef a e s i) ∧ (s.carry (scanRef a e s i)).Valid := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    have e : s.carry (scanRef a e s' (i + 1)) = s'.carry (scanRef a e s' (i + 1)) := by
      simp only [Scan.carry, scanStep_scalar hs]
    rw [e]; exact ih (scanStep_norm hn hs) (scanStep_valid hv hs) hm
  | case2 s i h n st s' hs => exact absurd hm (scanStep_stop hs)
  | case3 s i h => exact ⟨hn, hv⟩

theorem scanStep_stop_le {s s' : Scan} {b : UInt8} {n : Nat} {st : Stop} (h : scanStep s b = .stop n st s') : n ≤ 1 := by
  unfold scanStep at h; dsimp only at h
  repeat' split at h
  all_goals (cases h <;> omega)

theorem scanRef_le (e : Nat) (s : Scan) {i : Nat} (hi : i ≤ a.size) : (scanRef a e s i).i ≤ a.size := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih => exact ih (by omega)
  | case2 s i h n st s' hs => have := scanStep_stop_le hs; simp only [Scan.out]; omega
  | case3 s i h => exact hi

theorem scanRef_more {e : Nat} {s : Scan} {i : Nat} (he : i ≤ e) (hi : i ≤ a.size) (hm : (scanRef a e s i).stop = .more) :
    (scanRef a e s i).i = min e a.size := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    by_cases h' : i + 1 ≤ e ∧ i + 1 ≤ a.size
    · exact ih h'.1 h'.2 hm
    · rw [scanRef_end (by omega)]; simp only [Scan.out]; omega
  | case2 s i h n st s' hs => exact absurd hm (scanStep_stop hs)
  | case3 s i h => simp only [Scan.out]; omega

/-- The scan reads no byte at or beyond the end of `a`, so the window may as well end there. -/
theorem scanRef_min (e : Nat) (s : Scan) (i : Nat) : scanRef a (min a.size e) s i = scanRef a e s i := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih => rw [scanRef_go (by omega) h.2 hs, ih]
  | case2 s i h n st s' hs => rw [scanRef_stop (by omega) h.2 hs]
  | case3 s i h => rw [scanRef_end (by omega)]

/-! ## The text in two pieces -/

theorem scanRef_append_right (b : ByteArray) (e : Nat) (s : Scan) (k : Nat) :
    scanRef (a ++ b) (a.size + e) s (a.size + k) = (scanRef b e s k).shift a.size := by
  fun_induction scanRef b e s k with
  | case1 s k h s' hs ih =>
    have hc : (a ++ b)[a.size + k]'(by rw [ByteArray.size_append]; omega) = b[k] := by
      rw [ByteArray.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]
    rw [scanRef_go (by omega) (by rw [ByteArray.size_append]; omega) (by rw [hc]; exact hs), Nat.add_assoc, ih]
  | case2 s k h n st s' hs =>
    have hc : (a ++ b)[a.size + k]'(by rw [ByteArray.size_append]; omega) = b[k] := by
      rw [ByteArray.getElem_append_right (by omega)]; simp only [Nat.add_sub_cancel_left]
    rw [scanRef_stop (by omega) (by rw [ByteArray.size_append]; omega) (by rw [hc]; exact hs)]
    simp only [Scan.out, ScanOut.shift]; congr 1; omega
  | case3 s k h =>
    rw [scanRef_end (by rw [ByteArray.size_append]; omega)]
    simp only [Scan.out, ScanOut.shift]; congr 1; omega

/-- The scan of `a ++ b` from `i` in `a`: that of `a`, unless it reaches the end of `a` before the end of the window; then the
scan goes on in `b`, from the state where it stopped. -/
theorem scanRef_append (b : ByteArray) (e : Nat) (s : Scan) {i : Nat} (hi : i ≤ a.size) :
    scanRef (a ++ b) e s i =
      if (scanRef a e s i).stop = .more ∧ a.size < e then
        (scanRef b (e - a.size) (s.carry (scanRef a e s i)) 0).shift a.size
      else scanRef a e s i := by
  fun_induction scanRef a e s i with
  | case1 s i h s' hs ih =>
    have hc : (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := ByteArray.getElem_append_left h.2
    rw [scanRef_go h.1 (by rw [ByteArray.size_append]; omega) (by rw [hc]; exact hs), ih (by omega)]
    simp only [Scan.carry, scanStep_scalar hs]
  | case2 s i h n st s' hs =>
    have hc : (a ++ b)[i]'(by rw [ByteArray.size_append]; omega) = a[i] := ByteArray.getElem_append_left h.2
    rw [scanRef_stop h.1 (by rw [ByteArray.size_append]; omega) (by rw [hc]; exact hs)]
    simp only [Scan.out, scanStep_stop hs, false_and, ite_false]
  | case3 s i h =>
    simp only [Scan.out, true_and]
    split
    · next he =>
      have : i = a.size := by omega
      subst this
      have := scanRef_append_right (a := a) b (e - a.size) s 0
      rw [Nat.add_zero, Nat.add_sub_cancel' (by omega)] at this
      exact this
    · rw [scanRef_end (by rw [ByteArray.size_append]; omega)]; rfl

end

/-! ## Numbers and literals -/

section
variable {a : ByteArray} (ha : a.size < USize.size)

omit ha in
theorem uget_eq_getElem {i : USize} (h : i.toNat < a.size) : a.uget i h = a[i.toNat] := rfl

include ha in
theorem toNat_usize : a.usize.toNat = a.size := by
  simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt ha

theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem toUSize_eq {n : Nat} {u : USize} (h : u.toNat = n) : n.toUSize = u := by subst h; exact USize.ofNat_toNat

include ha in
theorem lt_usize {i : USize} : i < a.usize ↔ i.toNat < a.size := by rw [USize.lt_iff_toNat_lt, toNat_usize ha]

omit ha in
theorem scalarEnd_ge {e i : USize} (h : ¬ i < e) : scalarEnd a e i = i := by
  rw [scalarEnd, dite_eq_right (fun h' => h h'.1)]

include ha in
/-- `scalarEnd` follows a number as the reference does. -/
theorem scanRef_number {s : Scan} (hs : s.scalar = true) (h0 : s.depth = 0) {e : USize} (he : e.toNat ≤ a.size) (i : USize) :
    scanRef a e.toNat s i.toNat =
      s.out (scalarEnd a e i).toNat (if (scalarEnd a e i).toNat < e.toNat then .closed else .more) := by
  fun_induction scalarEnd a e i with
  | case1 i h hb ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    rw [scanRef_go h1 (lt_size h.2) (s' := s) (by simp only [scanStep, hs, h0, ← uget_eq_getElem (lt_size h.2), hb]; rfl),
      ← toNat_succ h.2]
    exact ih
  | case2 i h hb =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    rw [scanRef_stop h1 (lt_size h.2) (n := 0) (st := .closed) (s' := s)
      (by simp only [scanStep, hs, ← uget_eq_getElem (lt_size h.2), hb]; rfl), ite_eq_left h1]; rfl
  | case3 i h =>
    have : ¬ i.toNat < e.toNat := fun h1 => h ⟨USize.lt_iff_toNat_lt.2 h1, (lt_usize ha).2 (by omega)⟩
    rw [scanRef_end (by omega), ite_eq_right this]

include ha in
/-- `scalarEnd` up to `w`, the end of a literal at `L` or of the window `E` if that comes first, follows a literal as the
reference does. -/
theorem scanRef_literal {L E : Nat} {w : USize} (hw : w.toNat = min E L) (hE : E ≤ a.size) (i : USize) (s : Scan)
    (hs : s.scalar = true) (hd : s.depth ≠ 0) (hL : i.toNat + s.depth = L) :
    scanRef a E s i.toNat =
      if (scalarEnd a w i).toNat = L then { s with depth := 0 }.out (scalarEnd a w i).toNat .closed
      else { s with depth := L - (scalarEnd a w i).toNat }.out (scalarEnd a w i).toNat
        (if (scalarEnd a w i).toNat < E then .closed else .more) := by
  fun_induction scalarEnd a w i generalizing s with
  | case1 i h hb ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    by_cases d1 : s.depth = 1
    · rw [scanRef_stop (by omega) h2 (n := 1) (st := .closed) (s' := { s with depth := 0 })
        (by simp only [scanStep, hs, d1, ← uget_eq_getElem h2, hb]; rfl), scalarEnd_ge (by rw [USize.lt_iff_toNat_lt]; omega),
        h3, ite_eq_left (by omega)]
    · rw [scanRef_go (by omega) h2 (s' := { s with depth := s.depth - 1 })
        (by simp only [scanStep, hs, d1, hd, ← uget_eq_getElem h2, hb]; rfl), ← h3,
        ih { s with depth := s.depth - 1 } hs (by dsimp only; omega) (by dsimp only; omega)]
  | case2 i h hb =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    rw [scanRef_stop (by omega) h2 (n := 0) (st := .closed) (s' := s)
      (by simp only [scanStep, hs, ← uget_eq_getElem h2, hb]; rfl), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [Scan.out, Nat.add_zero]; congr 1; omega
  | case3 i h =>
    have : ¬ (i.toNat < E ∧ i.toNat < a.size) := fun h1 =>
      h ⟨USize.lt_iff_toNat_lt.2 (by omega), (lt_usize ha).2 h1.2⟩
    rw [scanRef_end this, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Scan.out]; congr 1; omega

/-! ## Strings -/

include ha in
/-- `strScan` follows a string as the reference does; after the quote, the scan goes on in the array or object around it. -/
theorem scanRef_str {e : USize} (i : USize) (esc : Bool) (s : Scan) (hs : s.scalar = false)
    (hst : s.str = true) (hes : s.esc = esc) :
    scanRef a e.toNat s i.toNat =
      match strScan a e i esc with
      | (j, esc', closed) =>
        if closed then
          if s.depth = 0 then { s with str := false, esc := false }.out j.toNat .closed
          else scanRef a e.toNat { s with str := false, esc := false } j.toNat
        else { s with esc := esc' }.out j.toNat .more := by
  obtain ⟨d, k, st, es, sc⟩ := s
  dsimp only at hs hst hes ⊢
  subst hs hst hes
  fun_induction strScan a e i es generalizing d k with
  | case1 i h ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    rw [scanRef_go h1 h2 (s' := ⟨d, k, true, false, false⟩) (by simp only [scanStep]; rfl), ← toNat_succ h.2]
    exact ih d k
  | case2 i esc h b hesc hb ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hb' : a[i.toNat] = 0x5C := hb
    rw [scanRef_go h1 h2 (s' := ⟨d, k, true, true, false⟩) (by simp only [scanStep, hesc, hb']; rfl), ← toNat_succ h.2]
    exact ih d k
  | case3 i esc h b hesc hb hq =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hb' : a[i.toNat] ≠ 0x5C := hb
    have hq' : a[i.toNat] = 0x22 := hq
    simp only [ite_true, Bool.eq_false_of_ne_true hesc]
    by_cases d0 : d = 0
    · rw [scanRef_stop h1 h2 (n := 1) (st := .closed) (s' := ⟨d, k, false, false, false⟩)
        (by simp only [scanStep, hq', d0]; rfl), ite_eq_left d0, toNat_succ h.2]
    · rw [scanRef_go h1 h2 (s' := ⟨d, k, false, false, false⟩) (by simp only [scanStep, hq', d0]; rfl),
        ite_eq_right d0, toNat_succ h.2]
  | case4 i esc h b hesc hb hq ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hb' : a[i.toNat] ≠ 0x5C := hb
    have hq' : a[i.toNat] ≠ 0x22 := hq
    rw [scanRef_go h1 h2 (s' := ⟨d, k, true, false, false⟩) (by simp only [scanStep, hesc, hb', hq']; rfl),
      ← toNat_succ h.2, Bool.eq_false_of_ne_true hesc]
    exact ih d k
  | case5 i esc h =>
    have : ¬ (i.toNat < e.toNat ∧ i.toNat < a.size) := fun h1 => h ⟨USize.lt_iff_toNat_lt.2 h1.1, (lt_usize ha).2 h1.2⟩
    rw [scanRef_end this]; rfl

omit ha in
theorem strScan_ge (e i : USize) (esc : Bool) (h : (strScan a e i esc).2.2 = true) : i.toNat < (strScan a e i esc).1.toNat := by
  fun_induction strScan a e i esc with
  | case1 i h' ih => have := toNat_succ h'.2; have := ih h; omega
  | case2 i esc h' _ _ _ ih => have := toNat_succ h'.2; have := ih h; omega
  | case3 i esc h' _ _ _ _ => have := toNat_succ h'.2; dsimp only; omega
  | case4 i esc h' _ _ _ _ ih => have := toNat_succ h'.2; have := ih h; omega
  | case5 i esc h' => simp at h

/-- No byte from `p` to `q` is `"` or `\`. -/
def StrSafe (a : ByteArray) (p q : Nat) : Prop := ∀ m, p ≤ m → m < q → ∀ hm : m < a.size, a[m] ≠ 0x22 ∧ a[m] ≠ 0x5C

include ha in
theorem strScan_safe {e : USize} : ∀ (n : Nat) {p q : USize}, q.toNat = p.toNat + n → q.toNat ≤ e.toNat → q.toNat ≤ a.size →
    StrSafe a p.toNat q.toNat → strScan a e p false = strScan a e q false
  | 0, p, q, hq, _, _, _ => by rw [show q = p from USize.toNat_inj.1 (by omega)]
  | n + 1, p, q, hq, he, hs, hsafe => by
    have h1 : p < e := USize.lt_iff_toNat_lt.2 (by omega)
    have h2 : p < a.usize := (lt_usize ha).2 (by omega)
    have h3 := toNat_succ h2
    have hb := hsafe p.toNat (Nat.le_refl _) (by omega) (lt_size h2)
    rw [strScan, dite_eq_left ⟨h1, h2⟩]
    simp only [Bool.false_eq_true, ite_false, uget_eq_getElem (lt_size h2), hb.1, hb.2]
    exact strScan_safe n (by omega) he hs (fun m hm hm' => hsafe m (by omega) hm')

omit ha in
theorem plainEnd_plain (i : USize) : ∀ m, i.toNat ≤ m → m < (plainEnd a i).toNat → ∀ hm : m < a.size, isPlain a[m] = true := by
  fun_induction plainEnd a i with
  | case1 i h hb ih =>
    intro m h1 h2 hm
    have := toNat_succ h
    by_cases e : m = i.toNat
    · subst e; exact hb
    · exact ih m (by omega) h2 hm
  | case2 i h hb => intro m h1 h2; omega
  | case3 i h => intro m h1 h2; omega

theorem plain_safe {b : UInt8} (h : isPlain b = true) : b ≠ 0x22 ∧ b ≠ 0x5C := by
  simp only [isPlain, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; exact ⟨h.1.2, h.2⟩

theorem hex_safe (b : UInt8) (h : isHex b = true) : b ≠ 0x22 ∧ b ≠ 0x5C := by
  constructor <;> (rintro rfl; revert h; decide)

theorem high_safe {b : UInt8} (h : 0x80 ≤ b) : b ≠ 0x22 ∧ b ≠ 0x5C := by
  constructor <;> (rintro rfl; exact absurd h (by decide))

omit ha in
theorem hexEnd_spec : ∀ (n : Nat) {p : USize}, hexEnd a p n ≠ 0 →
    (hexEnd a p n).toNat = p.toNat + n ∧ ∀ m, p.toNat ≤ m → m < p.toNat + n → ∃ hm : m < a.size, isHex a[m] = true
  | 0, p, _ => ⟨rfl, fun m h1 h2 => by omega⟩
  | n + 1, p, h => by
    rw [hexEnd] at h ⊢
    split at h
    · next h' =>
      rw [dite_eq_left h']
      split at h
      · next hb =>
        rw [ite_eq_left hb]
        obtain ⟨e1, e2⟩ := hexEnd_spec n h
        have := toNat_succ h'
        refine ⟨by omega, fun m h1 h2 => ?_⟩
        by_cases e : m = p.toNat
        · subst e; exact ⟨lt_size h', hb⟩
        · exact e2 m (by omega) (by omega)
      · exact absurd rfl h
    · exact absurd rfl h

omit ha in
theorem escapeEnd_safe {p : USize} (h : escapeEnd a p ≠ 0) : p < a.usize ∧ StrSafe a (p.toNat + 1) (escapeEnd a p).toNat := by
  unfold escapeEnd at h ⊢
  split at h
  · next h' =>
    refine ⟨h', ?_⟩
    rw [dite_eq_left h']; dsimp only at h ⊢
    have := toNat_succ h'
    split at h
    · next hb => rw [ite_eq_left hb, this]; intro m h1 h2; omega
    · next hb =>
      rw [ite_eq_right hb]
      split at h
      · next hu =>
        rw [ite_eq_left hu]
        obtain ⟨e1, e2⟩ := hexEnd_spec 4 h
        intro m h1 h2 hm
        obtain ⟨_, hx⟩ := e2 m (by omega) (by omega)
        exact hex_safe _ hx
      · exact absurd rfl h
  · exact absurd rfl h

theorem utf8Lead_lo {b : UInt8} {n : Nat} {lo hi : UInt8} (h : utf8Lead b = some (.utf8 n lo hi)) : 0x80 ≤ lo := by
  unfold utf8Lead at h
  repeat' split at h
  all_goals (cases h; try decide)

omit ha in
theorem utf8End_safe {p : USize} {b : UInt8} (h : utf8End a p b ≠ 0) : StrSafe a p.toNat (utf8End a p b).toNat := by
  unfold utf8End at h ⊢
  split at h
  · next n lo hi hl =>
    obtain ⟨_, e1, e2, _, e3⟩ := utf8Rest_spec n h
    have hlo := utf8Lead_lo hl
    intro m h1 h2 hm
    rw [e1] at h2
    by_cases e : m = p.toNat
    · subst e; exact high_safe (UInt8.le_trans hlo e2)
    · exact high_safe (e3 (m - p.toNat) (by omega)).1 |> fun h => by
        simpa [show p.toNat + (m - p.toNat) = m by omega] using h
  · exact absurd rfl h

include ha in
/-- Where `stringEnd` finds the end of a string, at most at `e`, `strScan` finds it too. So the fast path of `scanW` passes over a
string exactly as the reference does, and does not depend on the bytes after `e`, which it may have read. -/
theorem stringEnd_strScan {e i : USize} {x : Bool} (h0 : stringEnd a i x ≠ 0) (he : stringEnd a i x / 2 ≤ e.toNat) :
    strScan a e i false = ((stringEnd a i x / 2).toUSize, false, true) := by
  fun_induction stringEnd a i x with
  | case1 i esc j h b hb =>
    have hj : i.toNat ≤ j.toNat := le_plainEnd a i
    have h1 := toNat_succ h
    have h2 := lt_size h
    have hx := Bool.toNat_lt esc
    have hv : (2 * (j + 1).toNat + esc.toNat) / 2 = (j + 1).toNat := by omega
    rw [hv] at he ⊢
    rw [strScan_safe ha (j.toNat - i.toNat) (q := j) (by omega) (by omega) (by omega)
      (fun m h3 h4 hm => plain_safe (plainEnd_plain i m h3 h4 hm)), strScan,
      dite_eq_left ⟨USize.lt_iff_toNat_lt.2 (by omega), h⟩]
    have hb' : a.uget j (lt_size h) = 0x22 := hb
    simp only [Bool.false_eq_true, ite_false, hb', show (0x22 : UInt8) ≠ 0x5C by decide, ite_true]
    rw [toUSize_eq rfl]
  | case2 i esc j h b hb hb2 k hk ih =>
    have hj : i.toNat ≤ j.toNat := le_plainEnd a i
    have h1 := toNat_succ h
    have h2 := lt_size h
    have hk0 : k ≠ 0 := fun e => by rw [e] at hk; exact USize.not_lt_zero hk
    obtain ⟨hk1, hk2⟩ : j + 1 < a.usize ∧ StrSafe a ((j + 1).toNat + 1) k.toNat := escapeEnd_safe hk0
    have hk3 := toNat_succ hk1
    have hl : Later a (j + 1) k := later_escapeEnd (j + 1)
    have hv := (stringEnd_le (a := a) k true).resolve_left h0
    rcases hl with hl | hl
    · exact absurd hl hk0
    rw [← ih h0 he, strScan_safe ha (j.toNat - i.toNat) (q := j) (by omega) (by omega) (by omega)
      (fun m h3 h4 hm => plain_safe (plainEnd_plain i m h3 h4 hm)), strScan,
      dite_eq_left ⟨USize.lt_iff_toNat_lt.2 (by omega), h⟩]
    have hb' : a.uget j (lt_size h) = 0x5C := hb2
    simp only [Bool.false_eq_true, ite_false, hb', ite_true]
    rw [strScan, dite_eq_left ⟨USize.lt_iff_toNat_lt.2 (by omega), hk1⟩]
    simp only [ite_true]
    exact strScan_safe ha (k.toNat - (j + 1 + 1).toNat) (by omega) (by omega) (by omega)
      (fun m h3 h4 hm => hk2 m (by omega) h4 hm)
  | case5 i esc j h b hb hb2 hb3 k hk ih =>
    have hj : i.toNat ≤ j.toNat := le_plainEnd a i
    have h1 := toNat_succ h
    have h2 := lt_size h
    have hk0 : k ≠ 0 := fun e => by rw [e] at hk; exact USize.not_lt_zero hk
    have hk2 : StrSafe a (j + 1).toNat k.toNat := utf8End_safe hk0
    have hl : Later a (j + 1) k := later_utf8End (j + 1) b
    have hv := (stringEnd_le (a := a) k esc).resolve_left h0
    rcases hl with hl | hl
    · exact absurd hl hk0
    rw [← ih h0 he]
    refine strScan_safe ha (k.toNat - i.toNat) (by omega) (by omega) (by omega) (fun m h3 h4 hm => ?_)
    by_cases e1 : m < j.toNat
    · exact plain_safe (plainEnd_plain i m h3 e1 hm)
    by_cases e2 : m = j.toNat
    · subst e2; exact ⟨hb, hb2⟩
    · exact hk2 m (by omega) h4 hm
  | _ => exact absurd rfl h0

/-! ## Arrays and objects -/

theorem usize_lt_64 (u : USize) : (u < 64) = (u.toNat < 64) := by
  have : (64 : USize).toNat = 64 := by
    show (USize.ofNat 64).toNat = 64
    rw [USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  rw [USize.lt_iff_toNat_lt, this]

theorem decide_usize_lt_64 (u : USize) : decide (u < 64) = decide (u.toNat < 64) :=
  decide_eq_decide.2 (by rw [usize_lt_64])

theorem decide_usize_eq_zero (u : USize) : decide (u = 0) = decide (u.toNat = 0) :=
  decide_eq_decide.2 (by rw [← USize.toNat_inj, USize.toNat_zero])

theorem usize_toUInt64 (u : USize) : u.toUInt64 = u.toNat.toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [USize.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le u.toNat_lt_size USize.size_le)).symm

theorem usize_pred {u : USize} (h : u.toNat ≠ 0) : (u - 1).toNat = u.toNat - 1 := by
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [USize.toNat_one]; omega)), USize.toNat_one]

theorem usize_succ {u : USize} (h : u.toNat + 1 < USize.size) : (u + 1).toNat = u.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt h

include ha in
/-- `scanW`, with its fast path for strings, is the reference scan inside an array or object. -/
theorem scanW_eq {e : USize} (i depth : USize) (kinds : UInt64) (hd : depth.toNat ≠ 0)
    (hb : depth.toNat + (a.size - i.toNat) < USize.size) :
    scanW a e i depth kinds = scanRef a e.toNat ⟨depth.toNat, kinds, false, false, false⟩ i.toNat := by
  fun_induction scanW a e i depth kinds with
  | case1 i depth kinds h b hq hj ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hq' : a[i.toNat] = 0x22 := hq
    rw [ih hd (by have := USize.lt_iff_toNat_lt.1 hj.2.2; omega),
      scanRef_go h1 h2 (s' := ⟨depth.toNat, kinds, true, false, false⟩) (by simp only [scanStep, hq']; rfl),
      ← toNat_succ h.2, scanRef_str ha (i + 1) false _ rfl rfl rfl, stringEnd_strScan ha hj.1 hj.2.1]
    simp only [ite_true, hd, ite_false]
  | case2 i depth kinds h b hq j esc closed x hc hj ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hq' : a[i.toNat] = 0x22 := hq
    rw [ih hd (by have := USize.lt_iff_toNat_lt.1 hc.2; omega),
      scanRef_go h1 h2 (s' := ⟨depth.toNat, kinds, true, false, false⟩) (by simp only [scanStep, hq']; rfl),
      ← toNat_succ h.2, scanRef_str ha (i + 1) false _ rfl rfl rfl, x]
    simp only [hc.1, ite_true, hd, ite_false]
  | case3 i depth kinds h b hq j esc closed x hc hj =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have hq' : a[i.toNat] = 0x22 := hq
    have hg := strScan_ge (a := a) e (i + 1) false
    rw [x] at hg
    have hc' : closed = false := by
      cases closed
      · rfl
      · have h5 : (i + 1).toNat < j.toNat := hg rfl
        have := toNat_succ h.2
        exact absurd ⟨rfl, USize.lt_iff_toNat_lt.2 (by omega)⟩ hc
    rw [scanRef_go h1 h2 (s' := ⟨depth.toNat, kinds, true, false, false⟩) (by simp only [scanStep, hq']; rfl),
      ← toNat_succ h.2, scanRef_str ha (i + 1) false _ rfl rfl rfl, x]
    simp only [hc', Bool.false_eq_true, ite_false]; rfl
  | case4 i depth kinds h b hq hbr kinds' ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    have hq' : a[i.toNat] ≠ 0x22 := hq
    have hbr' : (decide (a[i.toNat] = 0x5B) || decide (a[i.toNat] = 0x7B)) = true := hbr
    have hD : (depth + 1).toNat = depth.toNat + 1 := usize_succ (by omega)
    have hk : kinds' = if depth.toNat < 64 && a[i.toNat] = 0x7B then kinds ||| ((1 : UInt64) <<< depth.toNat.toUInt64)
        else kinds := by
      have hk0 : kinds' = if depth < 64 && a[i.toNat] = 0x7B then kinds ||| ((1 : UInt64) <<< depth.toUInt64) else kinds := rfl
      rw [hk0, decide_usize_lt_64, usize_toUInt64]
    rw [ih (by omega) (by omega), scanRef_go h1 h2 (s' := ⟨depth.toNat + 1, kinds', false, false, false⟩) ?_, h3, hD]
    rw [hk]
    generalize a[i.toNat] = c at hq' hbr' ⊢
    simp only [scanStep, hq', hbr', Bool.false_eq_true, ite_false, ite_true]
  | case5 i depth kinds h b hq hbr hcl d isObj hcut =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    have hq' : a[i.toNat] ≠ 0x22 := hq
    have hbr' : ¬ (decide (a[i.toNat] = 0x5B) || decide (a[i.toNat] = 0x7B)) = true := hbr
    have hcl' : (decide (a[i.toNat] = 0x5D) || decide (a[i.toNat] = 0x7D)) = true := hcl
    have hcut' : (decide (depth.toNat = 0) || decide (depth.toNat - 1 < 64) &&
        (decide (depth.toNat - 1 < 64) && decide (kinds >>> (depth.toNat - 1).toUInt64 &&& 1 = 1)) !=
          decide (a[i.toNat] = 0x7D)) = true := by
      have hcut0 : (decide (depth = 0) || decide (depth - 1 < 64) &&
          (decide (depth - 1 < 64) && decide (kinds >>> (depth - 1).toUInt64 &&& 1 = 1)) !=
            decide (a[i.toNat] = 0x7D)) = true := hcut
      simpa only [decide_usize_lt_64, usize_toUInt64, usize_pred hd, decide_usize_eq_zero] using hcut0
    rw [scanRef_stop h1 h2 (n := 1) (st := .cut) (s' := ⟨depth.toNat, kinds, false, false, false⟩) ?_, h3]
    · rfl
    generalize a[i.toNat] = c at hq' hbr' hcl' hcut' ⊢
    simp only [scanStep, hq', hbr', hcl', hcut', Bool.false_eq_true, ite_false, ite_true]
  | case6 i depth kinds h b hq hbr hcl d isObj hcut kinds' hd0 =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    have hq' : a[i.toNat] ≠ 0x22 := hq
    have hbr' : ¬ (decide (a[i.toNat] = 0x5B) || decide (a[i.toNat] = 0x7B)) = true := hbr
    have hcl' : (decide (a[i.toNat] = 0x5D) || decide (a[i.toNat] = 0x7D)) = true := hcl
    have hcut' : ¬ (decide (depth.toNat = 0) || decide (depth.toNat - 1 < 64) &&
        (decide (depth.toNat - 1 < 64) && decide (kinds >>> (depth.toNat - 1).toUInt64 &&& 1 = 1)) !=
          decide (a[i.toNat] = 0x7D)) = true := by
      have hcut0 : ¬ (decide (depth = 0) || decide (depth - 1 < 64) &&
          (decide (depth - 1 < 64) && decide (kinds >>> (depth - 1).toUInt64 &&& 1 = 1)) !=
            decide (a[i.toNat] = 0x7D)) = true := hcut
      simpa only [decide_usize_lt_64, usize_toUInt64, usize_pred hd, decide_usize_eq_zero] using hcut0
    have hk : kinds' = if (decide (depth.toNat - 1 < 64) && decide (kinds >>> (depth.toNat - 1).toUInt64 &&& 1 = 1)) = true
        then kinds ^^^ ((1 : UInt64) <<< (depth.toNat - 1).toUInt64) else kinds := by
      have hk0 : kinds' = if (decide (depth - 1 < 64) && decide (kinds >>> (depth - 1).toUInt64 &&& 1 = 1)) = true
          then kinds ^^^ ((1 : UInt64) <<< (depth - 1).toUInt64) else kinds := rfl
      rw [hk0, decide_usize_lt_64, usize_toUInt64, usize_pred hd]
    have hd0' : (depth - 1).toNat = depth.toNat - 1 := usize_pred hd
    have hz : depth.toNat - 1 = 0 := by
      rw [← hd0']; exact (USize.toNat_inj.2 hd0).trans USize.toNat_zero
    rw [scanRef_stop h1 h2 (n := 1) (st := .closed) (s' := ⟨0, kinds', false, false, false⟩) ?_, h3]
    · rfl
    rw [hk]
    generalize a[i.toNat] = c at hq' hbr' hcl' hcut' ⊢
    simp only [scanStep, hq', hbr', hcl', hcut', Bool.false_eq_true, ite_false, ite_true]
    simp only [hz, ite_true]
  | case7 i depth kinds h b hq hbr hcl d isObj hcut kinds' hd0 ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    have hq' : a[i.toNat] ≠ 0x22 := hq
    have hbr' : ¬ (decide (a[i.toNat] = 0x5B) || decide (a[i.toNat] = 0x7B)) = true := hbr
    have hcl' : (decide (a[i.toNat] = 0x5D) || decide (a[i.toNat] = 0x7D)) = true := hcl
    have hcut' : ¬ (decide (depth.toNat = 0) || decide (depth.toNat - 1 < 64) &&
        (decide (depth.toNat - 1 < 64) && decide (kinds >>> (depth.toNat - 1).toUInt64 &&& 1 = 1)) !=
          decide (a[i.toNat] = 0x7D)) = true := by
      have hcut0 : ¬ (decide (depth = 0) || decide (depth - 1 < 64) &&
          (decide (depth - 1 < 64) && decide (kinds >>> (depth - 1).toUInt64 &&& 1 = 1)) !=
            decide (a[i.toNat] = 0x7D)) = true := hcut
      simpa only [decide_usize_lt_64, usize_toUInt64, usize_pred hd, decide_usize_eq_zero] using hcut0
    have hk : kinds' = if (decide (depth.toNat - 1 < 64) && decide (kinds >>> (depth.toNat - 1).toUInt64 &&& 1 = 1)) = true
        then kinds ^^^ ((1 : UInt64) <<< (depth.toNat - 1).toUInt64) else kinds := by
      have hk0 : kinds' = if (decide (depth - 1 < 64) && decide (kinds >>> (depth - 1).toUInt64 &&& 1 = 1)) = true
          then kinds ^^^ ((1 : UInt64) <<< (depth - 1).toUInt64) else kinds := rfl
      rw [hk0, decide_usize_lt_64, usize_toUInt64, usize_pred hd]
    have hd0' : (depth - 1).toNat = depth.toNat - 1 := usize_pred hd
    have hz : depth.toNat - 1 ≠ 0 := by
      rw [← hd0']; exact fun e => hd0 (USize.toNat_inj.1 (e.trans USize.toNat_zero.symm))
    rw [ih (by rw [hd0']; exact hz) (by rw [hd0']; omega),
      scanRef_go h1 h2 (s' := ⟨(depth - 1).toNat, kinds', false, false, false⟩) ?_, h3]
    rw [hk, hd0']
    generalize a[i.toNat] = c at hq' hbr' hcl' hcut' ⊢
    simp only [scanStep, hq', hbr', hcl', hcut', Bool.false_eq_true, ite_false, ite_true]
    simp only [hz, ite_false]
  | case8 i depth kinds h b hq hbr hcl ih =>
    have h1 := USize.lt_iff_toNat_lt.1 h.1
    have h2 := lt_size h.2
    have h3 := toNat_succ h.2
    have hq' : a[i.toNat] ≠ 0x22 := hq
    have hbr' : ¬ (decide (a[i.toNat] = 0x5B) || decide (a[i.toNat] = 0x7B)) = true := hbr
    have hcl' : ¬ (decide (a[i.toNat] = 0x5D) || decide (a[i.toNat] = 0x7D)) = true := hcl
    rw [ih hd (by omega), scanRef_go h1 h2 (s' := ⟨depth.toNat, kinds, false, false, false⟩) ?_, h3]
    generalize a[i.toNat] = c at hq' hbr' hcl' ⊢
    simp only [scanStep, hq', hbr', hcl', Bool.false_eq_true, ite_false]
  | case9 i depth kinds h =>
    have : ¬ (i.toNat < e.toNat ∧ i.toNat < a.size) := fun h1 => h ⟨USize.lt_iff_toNat_lt.2 h1.1, (lt_usize ha).2 h1.2⟩
    rw [scanRef_end this]; rfl

/-! ## The scan -/

omit ha in
theorem le_scalarEnd (e i : USize) : i.toNat ≤ (scalarEnd a e i).toNat := by
  fun_induction scalarEnd a e i with
  | case1 i h _ ih => have := toNat_succ h.2; omega
  | _ => exact Nat.le_refl _

include ha in
/-- `scan` is the reference scan, from the fields that it reads. -/
theorem scan_eq {e : Nat} {sc : Scan} {i : Nat} (he : e ≤ a.size) (hi : i ≤ e) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) : scan a e sc i = scanRef a e sc.norm i := by
  have hE : e.toUSize.toNat = e := toNat_toUSize (by omega)
  have hI : i.toUSize.toNat = i := toNat_toUSize (by omega)
  obtain ⟨d, k, st, es, scl⟩ := sc
  cases scl
  · simp only [forall_const] at hd
    cases st
    · have hv' : d ≠ 0 := by simpa [Scan.Valid] using hv
      simp only [scan, Scan.norm, Bool.false_eq_true, ite_false]
      have := scanW_eq ha (e := e.toUSize) i.toUSize d.toUSize k (by rw [toNat_toUSize (by omega)]; exact hv')
        (by rw [toNat_toUSize (by omega)]; omega)
      rw [hE, hI, toNat_toUSize (by omega)] at this
      exact this
    · have := scanRef_str ha (e := e.toUSize) i.toUSize es ⟨d, k, true, es, false⟩ rfl rfl rfl
      rw [hE, hI] at this
      simp only [scan, Scan.norm, Bool.false_eq_true, ite_false, ite_true, this]
      rcases hs : strScan a e.toUSize i.toUSize es with ⟨j, esc', closed⟩
      cases closed
      · rfl
      · have hg := strScan_ge (a := a) e.toUSize i.toUSize es
        rw [hs] at hg
        have hg' : i.toUSize.toNat < j.toNat := hg rfl
        rw [hI] at hg'
        simp only [ite_true]
        by_cases d0 : d = 0
        · simp only [d0, ite_true]; rfl
        · simp only [d0, ite_false]
          have := scanW_eq ha (e := e.toUSize) j d.toUSize k (by rw [toNat_toUSize (by omega)]; omega)
            (by rw [toNat_toUSize (by omega)]; omega)
          rw [hE, toNat_toUSize (by omega)] at this
          exact this
  · simp only [scan, Scan.norm, ite_true]
    by_cases d0 : d = 0
    · subst d0
      have := scanRef_number ha (s := ⟨0, 0, false, false, true⟩) rfl rfl (e := e.toUSize) (by omega) i.toUSize
      rw [hE, hI] at this
      rw [this]; rfl
    · have hw : (min e (i + d)).toUSize.toNat = min e (i + d) := toNat_toUSize (by omega)
      have := scanRef_literal ha (L := i + d) hw he i.toUSize ⟨d, 0, false, false, true⟩ rfl d0 (by rw [hI])
      have hj := le_scalarEnd (a := a) (min e (i + d)).toUSize i.toUSize
      rw [hI] at this hj
      simp only [ite_eq_right d0, this]
      split
      · rfl
      · simp only [Scan.out]; congr 1; omega

end

/-! ## What the reader needs -/

theorem norm_norm (s : Scan) : s.norm.norm = s.norm := by
  obtain ⟨d, k, st, es, sc⟩ := s; cases sc <;> cases st <;> rfl

theorem norm_valid {s : Scan} (h : s.Valid) : s.norm.Valid := by
  obtain ⟨d, k, st, es, sc⟩ := s; cases sc <;> cases st <;> simp_all [Scan.norm, Scan.Valid]

theorem norm_depth (s : Scan) : s.norm.depth = s.depth := by
  obtain ⟨d, k, st, es, sc⟩ := s; cases sc <;> cases st <;> rfl

theorem norm_scalar (s : Scan) : s.norm.scalar = s.scalar := by
  obtain ⟨d, k, st, es, sc⟩ := s; cases sc <;> cases st <;> rfl

theorem carry_norm (s : Scan) (r : ScanOut) : s.norm.carry r = s.carry r := by
  obtain ⟨d, k, st, es, sc⟩ := s; cases sc <;> cases st <;> rfl

theorem firstScan_valid (b : UInt8) : (firstScan b).Valid := by
  unfold firstScan; repeat' split
  all_goals simp [Scan.Valid]

theorem firstScan_depth (b : UInt8) : (firstScan b).depth ≤ 4 ∧ ((firstScan b).scalar = false → (firstScan b).depth ≤ 1) := by
  unfold firstScan; repeat' split
  all_goals simp

section
variable {a : ByteArray} (ha : a.size < USize.size)

include ha in
theorem scan_eq_min {E : Nat} {sc : Scan} {i : Nat} (hi : i ≤ E) (hia : i ≤ a.size) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) : scan a (min a.size E) sc i = scanRef a E sc.norm i := by
  rw [scan_eq ha (Nat.min_le_left _ _) (Nat.le_min.2 ⟨hia, hi⟩) hv hd, scanRef_min]

include ha in
/-- The scan stops with `.more` only at the end of the window. So in `feedFrom`, `s.stop = .more && j < a.size` holds only when
the window ends before the piece, that is, when the limit has been passed. -/
theorem scan_more {e : Nat} {sc : Scan} {i : Nat} (he : e ≤ a.size) (hi : i ≤ e) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) (hm : (scan a e sc i).stop = .more) :
    (scan a e sc i).i = e := by
  rw [scan_eq ha he hi hv hd] at hm ⊢
  rw [scanRef_more hi (by omega) hm]; omega

include ha in
/-- The scan goes no deeper than one level for each byte. -/
theorem scan_depth {e : Nat} {sc : Scan} {i : Nat} (he : e ≤ a.size) (hi : i ≤ e) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) : (scan a e sc i).depth ≤ sc.depth + (a.size - i) := by
  rw [scan_eq ha he hi hv hd, ← norm_depth sc]; exact scanRef_depth e sc.norm i

include ha in
/-- After a `.more` stop, the scan that `feedFrom` keeps in the phase is again one it can be in. -/
theorem scan_carry_valid {e : Nat} {sc : Scan} {i : Nat} (he : e ≤ a.size) (hi : i ≤ e) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (a.size - i) < USize.size) (hm : (scan a e sc i).stop = .more) :
    (sc.carry (scan a e sc i)).Valid := by
  rw [scan_eq ha he hi hv hd] at hm ⊢
  rw [← carry_norm]; exact (scanRef_carry (norm_norm sc) (norm_valid hv) hm).2

end

section
variable {a b : ByteArray} (hs : (a ++ b).size < USize.size)
include hs

/-- The scan of `a ++ b` from `i` in `a`, in a window that ends at `E` or at the end of the bytes, as `feedFrom` takes it: that of
`a`, unless that stops with `.more` before `E`, at the end of `a`; then the scan goes on in `b` from where it stopped, with the
scan that `feedFrom` keeps in the phase (`sc.carry`, which is `{ sc with depth := s.depth, kinds := s.kinds, str := s.str,
esc := s.esc }`), and in the window that is left. So the scan does not depend on where the text is cut. The scan `sc` has to be
one that `feedFrom` can be in (`sc.Valid`; the statement is false for others), and the depth plus the bytes still to scan below
`USize.size`. -/
theorem scan_append {E : Nat} {sc : Scan} {i : Nat} (hi : i ≤ a.size) (hiE : i ≤ E) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size) :
    scan (a ++ b) (min (a ++ b).size E) sc i =
      if (scan a (min a.size E) sc i).stop = .more ∧ a.size < E then
        (scan b (min b.size (E - a.size)) (sc.carry (scan a (min a.size E) sc i)) 0).shift a.size
      else scan a (min a.size E) sc i := by
  have hab := ByteArray.size_append (a := a) (b := b)
  have ha : a.size < USize.size := by omega
  have hb : b.size < USize.size := by omega
  have hda : sc.scalar = false → sc.depth + (a.size - i) < USize.size := fun h => by have := hd h; omega
  rw [scan_eq_min hs hiE (by omega) hv hd, scan_eq_min ha hiE hi hv hda, scanRef_append b E sc.norm hi]
  split
  · next hm =>
    obtain ⟨hn, hv'⟩ := scanRef_carry (norm_norm sc) (norm_valid hv) hm.1
    rw [carry_norm] at hn hv'
    have hdep := scanRef_depth (a := a) E sc.norm i
    rw [norm_depth] at hdep
    rw [scan_eq_min hb (by omega) (Nat.zero_le _) hv' (fun h => by
      have := hd (by simpa [Scan.carry] using h); simp only [Scan.carry]; omega), hn, carry_norm]
  · rfl

/-- The end that `scan_append` finds when the scan goes on in `b`: the end of `a`. -/
theorem scan_append_end {E : Nat} {sc : Scan} {i : Nat} (hi : i ≤ a.size) (hiE : i ≤ E) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + ((a ++ b).size - i) < USize.size)
    (hm : (scan a (min a.size E) sc i).stop = .more) (hE : a.size < E) : (scan a (min a.size E) sc i).i = a.size := by
  have hab := ByteArray.size_append (a := a) (b := b)
  have ha : a.size < USize.size := by omega
  rw [scan_more ha (Nat.min_le_left _ _) (Nat.le_min.2 ⟨hi, hiE⟩) hv (fun h => by have := hd h; omega) hm]; omega

end

/-! ## Names -/

theorem strScan_closed {a : ByteArray} (e i : USize) (esc : Bool) (h : (strScan a e i esc).2.2 = true) :
    (strScan a e i esc).2.1 = false := by
  fun_induction strScan a e i esc with
  | case1 i h' ih => exact ih h
  | case2 i esc h' _ _ _ ih => exact ih h
  | case3 => rfl
  | case4 i esc h' _ _ _ _ ih => exact ih h
  | case5 i esc h' => simp at h

section
variable {a : ByteArray} (ha : a.size < USize.size)
include ha

/-- `strScan` is the reference scan of a string that is not inside an array or object. -/
theorem strScan_ref (e i : USize) (esc : Bool) :
    strScan a e i esc =
      ((scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).i.toUSize, (scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).esc,
        decide ((scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).stop = .closed)) := by
  have hc := strScan_closed (a := a) e i esc
  rw [scanRef_str ha i esc _ rfl rfl rfl]
  rcases hs : strScan a e i esc with ⟨j, esc', closed⟩
  rw [hs] at hc
  cases closed
  · simp only [Bool.false_eq_true, ite_false, Scan.out, USize.ofNat_toNat]; rfl
  · have : esc' = false := hc rfl
    subst this
    simp only [ite_true, Scan.out, USize.ofNat_toNat]; rfl

theorem strRef_cases (e i : USize) (esc : Bool) :
    (scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).stop = .closed ∨
      Scan.carry ⟨0, 0, true, esc, false⟩ (scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat) =
        ⟨0, 0, true, (scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).esc, false⟩ ∧
      (scanRef a e.toNat ⟨0, 0, true, esc, false⟩ i.toNat).stop = .more := by
  rw [scanRef_str ha i esc _ rfl rfl rfl]
  rcases strScan a e i esc with ⟨j, esc', closed⟩
  cases closed
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl rfl

end

/-- `scan_append` for a name, which `feedFrom` follows with `strScan` alone. -/
theorem strScan_append {a b : ByteArray} (hs : (a ++ b).size < USize.size) {E p : Nat} (hp : p ≤ a.size) (esc : Bool) :
    strScan (a ++ b) (min (a ++ b).size E).toUSize p.toUSize esc =
      if (strScan a (min a.size E).toUSize p.toUSize esc).2.2 = false ∧ a.size < E then
        (((strScan b (min b.size (E - a.size)).toUSize (0 : Nat).toUSize
            (strScan a (min a.size E).toUSize p.toUSize esc).2.1).1.toNat + a.size).toUSize,
          (strScan b (min b.size (E - a.size)).toUSize (0 : Nat).toUSize (strScan a (min a.size E).toUSize p.toUSize esc).2.1).2)
      else strScan a (min a.size E).toUSize p.toUSize esc := by
  have hab := ByteArray.size_append (a := a) (b := b)
  have ha : a.size < USize.size := by omega
  have hb : b.size < USize.size := by omega
  have h1 : (min (a ++ b).size E).toUSize.toNat = min (a ++ b).size E := toNat_toUSize (by omega)
  have h2 : (min a.size E).toUSize.toNat = min a.size E := toNat_toUSize (by omega)
  have h3 : (min b.size (E - a.size)).toUSize.toNat = min b.size (E - a.size) := toNat_toUSize (by omega)
  have hP : p.toUSize.toNat = p := toNat_toUSize (by omega)
  have h0 : (0 : Nat).toUSize.toNat = 0 := toNat_toUSize (by omega)
  have hc := strRef_cases ha (min a.size E).toUSize p.toUSize esc
  rw [strScan_ref hs, strScan_ref ha, h1, h2, hP, scanRef_min, scanRef_min] at *
  rw [scanRef_append b E _ hp]
  rcases hc with hc | ⟨hc, hm⟩
  · simp only [hc, reduceCtorEq, decide_true, Bool.true_eq_false, false_and, ite_false]
  · simp only [hm, reduceCtorEq, decide_false, true_and]
    by_cases hE : a.size < E
    · simp only [hE, ite_true]
      rw [hc, strScan_ref hb, h3, h0, scanRef_min]
      have := scanRef_le (a := b) (E - a.size) ⟨0, 0, true,
        (scanRef a E { depth := 0, kinds := 0, str := true, esc := esc, scalar := false } p).esc, false⟩ (Nat.zero_le _)
      generalize scanRef b (E - a.size) _ 0 = x at this ⊢
      simp only [ScanOut.shift, toNat_toUSize (show x.i < USize.size by omega)]; rfl
    · simp only [hE, ite_false, hm, reduceCtorEq, decide_false]

end JsonLib.Internal.Stream
