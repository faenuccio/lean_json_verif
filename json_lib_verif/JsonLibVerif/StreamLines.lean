/-
# One array, element by element: lines and columns

`ArrayReader` counts lines only lazily: it keeps a `Lines` for the start of the piece, and moves it with `advance` over a range of
bytes when a position is needed, and once at the end of each piece. Here `advance` is shown to be a fold over the bytes, one at a
time (`advance_eq`), so that it composes exactly (`advance_trans`) and does not depend on how the text is cut into pieces
(`advance_append`). `posOf` is the position of a byte in the whole text, and `posIn`, `bufAt` and `posAt`, which work from the
state that the reader keeps, give it (`posIn_eq`, `bufAt_eq`, `posAt_eq`).
-/
module

public import JsonLibVerif.Lines
public import JsonLib.Stream

public section

namespace JsonLib.Internal.Stream

/-- `l` after the byte `b`, which is at `p`. -/
@[expose] def Lines.step (l : Lines) (p : Nat) (b : UInt8) : Lines :=
  if b = 0x0A then ⟨l.line + 1, p + 1, 0⟩ else if b &&& 0xC0 = 0x80 then { l with cont := l.cont + 1 } else l

/-- `l` after the bytes `bs`, one at a time, the first of them at `p`. -/
@[expose] def linesOf : List UInt8 → Nat → Lines → Lines
  | [], _, l => l
  | b :: bs, p, l => linesOf bs (p + 1) (l.step p b)

/-- The position of the byte at `p` in the text `a`, after a byte order mark of `bom` bytes (0 or 3). -/
@[expose] def posOf (a : ByteArray) (bom p : Nat) : Position := (advance a 0 bom p ⟨1, bom, 0⟩).at p

theorem linesOf_append (xs ys : List UInt8) (p : Nat) (l : Lines) :
    linesOf (xs ++ ys) p l = linesOf ys (p + xs.length) (linesOf xs p l) := by
  induction xs generalizing p l with
  | nil => rfl
  | cons b xs ih => rw [List.cons_append, linesOf, linesOf, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Without a byte 0x0A, only the bytes that continue a character are counted. -/
theorem linesOf_plain {xs : List UInt8} (h : 0x0A ∉ xs) (p : Nat) (l : Lines) :
    linesOf xs p l = { l with cont := l.cont + xs.countP (fun b => b &&& 0xC0 = 0x80) } := by
  induction xs generalizing p l with
  | nil => rfl
  | cons b xs ih =>
    rw [List.mem_cons, not_or] at h
    rw [linesOf, ih h.2, Lines.step, ite_eq_right (Ne.symm h.1), List.countP_cons]
    split <;> simp_all <;> omega

theorem linesOf_le (xs : List UInt8) {p : Nat} {l : Lines} (h : l.start + l.cont ≤ p) :
    (linesOf xs p l).start + (linesOf xs p l).cont ≤ p + xs.length := by
  induction xs generalizing p l with
  | nil => exact h
  | cons b xs ih =>
    rw [linesOf, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm p]
    refine ih ?_
    unfold Lines.step
    split
    · simp
    · split
      · simp only; omega
      · omega

/-- Where a line starts and how many of its bytes continue a character matter only by their sum. -/
theorem linesOf_congr (xs : List UInt8) {p : Nat} {l l' : Lines} (h1 : l.line = l'.line)
    (h2 : l.start + l.cont = l'.start + l'.cont) :
    (linesOf xs p l).line = (linesOf xs p l').line ∧
      (linesOf xs p l).start + (linesOf xs p l).cont = (linesOf xs p l').start + (linesOf xs p l').cont := by
  induction xs generalizing p l l' with
  | nil => exact ⟨h1, h2⟩
  | cons b xs ih =>
    refine ih ?_ ?_ <;> by_cases hb : b = 0x0A <;> by_cases hc : b &&& 0xC0 = 0x80 <;> simp [Lines.step, hb, hc, h1] <;> omega

theorem Lines.at_congr {l l' : Lines} (h1 : l.line = l'.line) (h2 : l.start + l.cont = l'.start + l'.cont) (p : Nat) :
    l.at p = l'.at p := by
  simp only [Lines.at, h1, Nat.sub_sub, h2]

theorem conts_eq (a : ByteArray) (i e n : Nat) :
    conts a i e n = n + ((a.data.toList.drop i).take (e - i)).countP (fun b => b &&& 0xC0 = 0x80) := by
  fun_induction conts a i e n with
  | case1 i n h ih =>
    have hd : a.data.toList.drop i = a[i] :: a.data.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons (show i < a.data.toList.length from h.2)
    rw [dite_eq_ite] at ih
    rw [ih, hd, show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons, List.countP_cons]
    by_cases hc : a[i] &&& 0xC0 = 0x80 <;> simp [hc] <;> omega
  | case2 i n h =>
    by_cases hie : i < e
    · rw [List.drop_eq_nil_of_le (show a.data.toList.length ≤ i by simp; omega)]; simp
    · rw [show e - i = 0 by omega]; simp

theorem advance_eq_take {a : ByteArray} (base : Nat) {i e : Nat} (he : e ≤ a.size) (l : Lines) :
    advance a base i e l = linesOf ((a.data.toList.drop i).take (e - i)) (base + i) l := by
  fun_induction advance a base i e l with
  | case1 i l hi j hj ih =>
    have := le_lineEnd a i
    have hT : ((a.data.toList.drop i).take (lineEnd a i - i)).length = lineEnd a i - i := by simp; omega
    rw [ih, take_drop_split (by omega) hj he, linesOf_append, linesOf_plain (lineEnd_spec (by omega)).1, linesOf, Lines.step,
      ite_eq_left rfl, hT, show base + i + (lineEnd a i - i) = base + lineEnd a i by omega, Nat.add_assoc base (lineEnd a i) 1]
  | case2 i l hi j hj =>
    rw [linesOf_plain (take_drop_none (by omega) (by omega)), conts_eq]
  | case3 i l hi => rw [show e - i = 0 by omega]; rfl

/-- `advance` is the fold `linesOf` over the bytes from `i` to `e`. -/
theorem advance_eq {a : ByteArray} (base : Nat) {i e : Nat} (he : e ≤ a.size) (l : Lines) :
    advance a base i e l = linesOf (a.extract i e).data.toList (base + i) l := by
  rw [advance_eq_take base he, extract_toList]

theorem take_drop_trans (L : List UInt8) {i k e : Nat} (hi : i ≤ k) (hk : k ≤ e) :
    (L.drop i).take (e - i) = (L.drop i).take (k - i) ++ (L.drop k).take (e - k) := by
  rw [show e - i = (k - i) + (e - k) by omega, List.take_add, List.drop_drop, Nat.add_sub_cancel' hi]

/-- Moving the lines over `[i, k)` and then over `[k, e)` is moving them over `[i, e)`. -/
theorem advance_trans {a : ByteArray} (base : Nat) {i k e : Nat} (hi : i ≤ k) (hk : k ≤ e) (he : e ≤ a.size) (l : Lines) :
    advance a base k e (advance a base i k l) = advance a base i e l := by
  rw [advance_eq_take base he, advance_eq_take base (Nat.le_trans hk he), advance_eq_take base he, take_drop_trans _ hi hk,
    linesOf_append, List.length_take, List.length_drop]
  simp only [Array.length_toList, ByteArray.size_data]
  congr 1; omega

theorem data_append (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

/-- Bytes after `e` play no part. -/
theorem advance_append_left {a : ByteArray} (b : ByteArray) (base : Nat) {i e : Nat} (he : e ≤ a.size) (l : Lines) :
    advance (a ++ b) base i e l = advance a base i e l := by
  rw [advance_eq_take base (by rw [ByteArray.size_append]; omega), advance_eq_take base he, data_append]
  congr 1
  by_cases hi : i ≤ a.size
  · rw [List.drop_append_of_le_length (by simpa using hi), List.take_append_of_le_length (by simp; omega)]
  · rw [show e - i = 0 by omega]; simp

/-- In the second of two pieces, only the base offset changes. -/
theorem advance_append_right (a : ByteArray) {b : ByteArray} (base : Nat) {i e : Nat} (he : e ≤ b.size) (l : Lines) :
    advance (a ++ b) base (a.size + i) (a.size + e) l = advance b (base + a.size) i e l := by
  have hA : a.data.toList.length = a.size := by simp
  rw [advance_eq_take base (by rw [ByteArray.size_append]; omega), advance_eq_take _ he, data_append, ← hA, List.drop_append,
    List.drop_eq_nil_of_le (as := a.data.toList) (show a.data.toList.length ≤ a.data.toList.length + i by omega),
    List.nil_append, Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.add_assoc]

/-- Over two pieces, the lines are moved over the first up to its end, and then over the second, with its base offset. -/
theorem advance_append {a b : ByteArray} (base : Nat) {i e : Nat} (hi : i ≤ a.size) (ha : a.size ≤ e)
    (he : e ≤ a.size + b.size) (l : Lines) :
    advance (a ++ b) base i e l = advance b (base + a.size) 0 (e - a.size) (advance a base i a.size l) := by
  have h := advance_append_right a (b := b) base (i := 0) (e := e - a.size) (by omega) (advance a base i a.size l)
  rw [Nat.add_zero, Nat.add_sub_cancel' ha] at h
  rw [← h, ← advance_append_left b base (Nat.le_refl a.size),
    advance_trans base hi ha (by rw [ByteArray.size_append]; exact he)]

/-- Within a slice of `a` from `s`, whose byte 0 is at `base + s`, the lines move as in `a`. -/
theorem advance_extract {a : ByteArray} {s q : Nat} (base : Nat) {i e : Nat} (hq : s + e ≤ q) (ha : s + e ≤ a.size)
    (l : Lines) : advance (a.extract s q) (base + s) i e l = advance a base (s + i) (s + e) l := by
  rw [advance_eq_take _ (by rw [ByteArray.size_extract]; omega), advance_eq_take base ha, extract_toList, List.drop_take,
    List.drop_drop, List.take_take, Nat.add_sub_add_left, Nat.add_assoc]
  congr 2; omega

/-- The lines never start after the end of the range, the bytes that continue a character counted. -/
theorem advance_le {a : ByteArray} {base i e : Nat} {l : Lines} (hl : l.start + l.cont ≤ base + i) (hi : i ≤ e)
    (he : e ≤ a.size) : (advance a base i e l).start + (advance a base i e l).cont ≤ base + e := by
  rw [advance_eq_take base he]
  have := linesOf_le ((a.data.toList.drop i).take (e - i)) hl
  rw [List.length_take, List.length_drop] at this
  simp only [Array.length_toList, ByteArray.size_data] at this
  omega

/-- The position does not depend on how the start of the line and the bytes that continue a character before it are split:
`posAt` rebuilds the lines with no such bytes. -/
theorem at_shift {a : ByteArray} (base : Nat) {i e : Nat} (he : e ≤ a.size) (n s c p : Nat) :
    (advance a base i e ⟨n, s, c⟩).at p = (advance a base i e ⟨n, s + c, 0⟩).at p := by
  rw [advance_eq_take base he, advance_eq_take base he]
  have := linesOf_congr ((a.data.toList.drop i).take (e - i)) (p := base + i) (l := ⟨n, s, c⟩) (l' := ⟨n, s + c, 0⟩) rfl
    (by simp)
  exact Lines.at_congr this.1 this.2 p

theorem posOf_append_left {a : ByteArray} (b : ByteArray) (bom : Nat) {p : Nat} (hp : p ≤ a.size) :
    posOf (a ++ b) bom p = posOf a bom p := by
  rw [posOf, posOf, advance_append_left b 0 hp]

end JsonLib.Internal.Stream

namespace JsonLib.ArrayReader

open Internal Internal.Stream

/-- In the piece `a`, whose byte 0 is at `base` after the text `T`: if the reader keeps the lines of the text up to its mark,
`posIn` gives the position of a byte from the mark to the end of the piece in the whole text. -/
theorem posIn_eq {r : ArrayReader} {T a : ByteArray} {base bom p : Nat} (hb : T.size = base) (hm : base ≤ r.mark)
    (hbm : bom ≤ r.mark) (hl : r.lines = advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩) (hp : r.mark ≤ p)
    (hpa : p ≤ base + a.size) : r.posIn a base p = posOf (T ++ a) bom p := by
  subst hb
  rw [posIn, ite_eq_left hp, posOf, hl]
  have h := advance_append_right T (b := a) 0 (i := r.mark - T.size) (e := p - T.size) (by omega)
    (advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩)
  rw [Nat.zero_add, Nat.add_sub_cancel' hm, Nat.add_sub_cancel' (Nat.le_trans hm hp)] at h
  rw [← h, advance_trans 0 hbm hp (by rw [ByteArray.size_append]; omega)]

/-- `bufAt` gives the position of the start of `buf` in the whole text, if the reader keeps it when it is before the mark. -/
theorem bufAt_eq {r : ArrayReader} {T a : ByteArray} {base bom : Nat} (hb : T.size = base) (hm : base ≤ r.mark)
    (hbm : bom ≤ r.mark) (hl : r.lines = advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩) (hsa : r.bufStart ≤ base + a.size)
    (hs : r.bufStart < r.mark → r.bufPos = posOf (T ++ a) bom r.bufStart) :
    r.bufAt a base = posOf (T ++ a) bom r.bufStart := by
  rw [bufAt]
  split
  · next h => exact posIn_eq hb hm hbm hl h hsa
  · next h => exact hs (by omega)

/-- `posAt` gives the position of a byte in `buf` or in the piece in the whole text: before the mark it counts the lines in
`buf` again, from the position of its start. -/
theorem posAt_eq {r : ArrayReader} {T a : ByteArray} {base bom p q : Nat} (hb : T.size = base) (hm : base ≤ r.mark)
    (hbm : bom ≤ r.mark) (hl : r.lines = advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩) (hpa : p ≤ base + a.size)
    (hs : bom ≤ r.bufStart) (hsp : r.bufStart ≤ p) (hq : p ≤ q) (hbuf : r.buf = (T ++ a).extract r.bufStart q)
    (hat : r.bufAt a base = posOf (T ++ a) bom r.bufStart) : r.posAt a base p = posOf (T ++ a) bom p := by
  rw [posAt]
  split
  · next h => exact posIn_eq hb hm hbm hl h hpa
  · have hU : (T ++ a).size = base + a.size := by rw [ByteArray.size_append, hb]
    simp only [hat, hbuf, posOf]
    generalize hL : advance (T ++ a) 0 bom r.bufStart ⟨1, bom, 0⟩ = L
    have hle : L.start + L.cont ≤ r.bufStart := by
      have := advance_le (a := T ++ a) (base := 0) (l := ⟨1, bom, 0⟩) (by simp) hs (by omega)
      rw [hL, Nat.zero_add] at this
      exact this
    have e1 : (⟨(L.at r.bufStart).line, (L.at r.bufStart).offset + 1 - (L.at r.bufStart).column, 0⟩ : Lines) =
        ⟨L.line, L.start + L.cont, 0⟩ := by
      simp only [Lines.at, Lines.mk.injEq, true_and, and_true]; omega
    have h := advance_extract (a := T ++ a) (s := r.bufStart) (q := q) 0 (i := 0) (e := p - r.bufStart) (by omega) (by omega)
      ⟨L.line, L.start + L.cont, 0⟩
    rw [Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel' hsp] at h
    rw [e1, h, ← advance_trans 0 hs hsp (by omega), hL]
    cases L
    exact (at_shift 0 (by omega) _ _ _ p).symm

/-- After a piece, the reader keeps the lines of the whole text up to its end. -/
theorem leave_lines {r : ArrayReader} {T a : ByteArray} {base bom : Nat} (hb : T.size = base) (hm : base ≤ r.mark)
    (hbm : bom ≤ r.mark) (hma : r.mark ≤ base + a.size) (hl : r.lines = advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩) :
    (r.leave a base).lines = advance (T ++ a) 0 bom (base + a.size) ⟨1, bom, 0⟩ := by
  subst hb
  simp only [leave, hma, ↓reduceIte]
  have h := advance_append_right T (b := a) 0 (i := r.mark - T.size) (e := a.size) (Nat.le_refl _)
    (advance (T ++ a) 0 bom r.mark ⟨1, bom, 0⟩)
  rw [Nat.zero_add, Nat.add_sub_cancel' hm] at h
  rw [hl, ← h, advance_trans 0 hbm hma (by simp [ByteArray.size_append])]

theorem leave_mark {r : ArrayReader} {a : ByteArray} {base : Nat} (hma : r.mark ≤ base + a.size) :
    (r.leave a base).mark = base + a.size := by
  simp only [leave, hma, ↓reduceIte]

/-- In a name, an element or another member, the reader keeps the position of the start of `buf` after a piece. -/
theorem leave_bufPos {r : ArrayReader} {a : ByteArray} {base : Nat} (h : r.phase.rank = 1) :
    (r.leave a base).bufPos = r.bufAt a base := by
  simp only [leave, h, ↓reduceIte, bufAt]
  split <;> rfl

theorem leave_bufPos_zero {r : ArrayReader} {a : ByteArray} {base : Nat} (h : r.phase.rank ≠ 1) :
    (r.leave a base).bufPos = ⟨0, 1, 1⟩ := by
  simp only [leave, h, ↓reduceIte]
  split <;> rfl

end JsonLib.ArrayReader
