/-
# One array, element by element: the reader inside a piece

`Inside U base r` says what holds of the reader `r` while it reads a piece whose byte 0 is at `base`, in the text `U` (all bytes
up to the end of the piece, or beyond): its position, the lines it keeps, the bytes in `buf`, the scan in the phase. `Ready T r`
is the same at the end of the text `T`, where the reader is a function of `T` and of the fields that do not depend on the cuts
(`ready_ext`).
-/
module

public import JsonLibVerif.StreamLines
public import JsonLibVerif.StreamScan

public section

namespace JsonLib.ArrayReader

open Internal Internal.Stream

/-- `r` with the mark, the lines and the position of the start of `buf` changed: what `leave` changes. -/
@[expose, reducible] def moved (r : ArrayReader) (mark : Nat) (lines : Lines) (bufPos : Position) : ArrayReader :=
  { r with mark, lines, bufPos }

/-- `r` without the fields that `leave` changes: readers with the same core differ only in where the pieces were cut. -/
@[expose] def core (r : ArrayReader) : ArrayReader := r.moved 0 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩

theorem core_moved {r r' : ArrayReader} (h : r'.core = r.core) : r' = r.moved r'.mark r'.lines r'.bufPos := by
  cases r; cases r'; simp only [core, moved, ArrayReader.mk.injEq] at h ⊢; simp_all

theorem moved_core (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).core = r.core := rfl

/-- The reader `r` reads a piece whose byte 0 is at `base`, in the text `U`: it is at most at the end of `U`, it keeps the lines
of `U` up to its mark, which is in the piece, and in a name, an element or another member, `buf` holds the bytes of `U` from
`bufStart`, whose position it keeps if that is before the mark. In a byte order mark the position counts its bytes, and the scan
of an element or another member is one that `scan` can go on with. -/
structure Inside (U : ByteArray) (base : Nat) (r : ArrayReader) : Prop where
  mark_ge : base ≤ r.mark
  mark_le : r.mark ≤ r.pos
  pos_le : r.pos ≤ U.size
  bom_le : r.bomBytes ≤ r.mark
  lines : r.lines = advance U 0 r.bomBytes r.mark ⟨1, r.bomBytes, 0⟩
  buf : r.phase.rank = 1 → r.buf = U.extract r.bufStart r.pos ∧ r.bomBytes ≤ r.bufStart ∧ r.bufStart < r.pos ∧
    (r.bufStart < r.mark → r.bufPos = posOf U r.bomBytes r.bufStart)
  bom : ∀ rest, r.phase = .bom rest → r.pos + rest = 3 ∧ (rest = 1 ∨ rest = 2)
  scan : ∀ sc, (r.phase = .elem sc ∨ r.phase = .other sc) → sc.Valid ∧ (sc.scalar = false → sc.depth ≤ r.buf.size)

/-- The reader `r` has read the text `T`, up to a piece boundary. -/
structure Ready (T : ByteArray) (r : ArrayReader) : Prop where
  inside : Inside T T.size r
  bufPos : r.phase.rank ≠ 1 → r.bufPos = ⟨0, 1, 1⟩

/-! ## Readers that keep the invariant -/

theorem Inside.mark_eq {U : ByteArray} {r : ArrayReader} (h : Inside U U.size r) : r.mark = U.size :=
  Nat.le_antisymm (Nat.le_trans h.mark_le h.pos_le) h.mark_ge

theorem Inside.pos_eq {U : ByteArray} {r : ArrayReader} (h : Inside U U.size r) : r.pos = U.size :=
  Nat.le_antisymm h.pos_le (h.mark_eq ▸ h.mark_le)

/-- A step that keeps the mark and the lines, to a phase other than a name, an element, another member or a byte order mark. -/
theorem Inside.rank0 {U : ByteArray} {base : Nat} {r s : ArrayReader} (h : Inside U base r) (hm : s.mark = r.mark)
    (hl : s.lines = r.lines) (hb : s.bomBytes = r.bomBytes) (hp : r.mark ≤ s.pos) (hpU : s.pos ≤ U.size)
    (hr : s.phase.rank = 0) (hbom : s.phase.isBom = false) : Inside U base s where
  mark_ge := hm ▸ h.mark_ge
  mark_le := hm ▸ hp
  pos_le := hpU
  bom_le := hm ▸ hb ▸ h.bom_le
  lines := by rw [hm, hl, hb]; exact h.lines
  buf := fun h1 => by rw [hr] at h1; exact absurd h1 Nat.zero_ne_one
  bom := fun rest h1 => by rw [h1] at hbom; simp [Phase.isBom] at hbom
  scan := fun sc h1 => by rcases h1 with h1 | h1 <;> rw [h1] at hr <;> simp [Phase.rank] at hr

/-- A step that keeps the mark and the lines, to a name, an element or another member. -/
theorem Inside.rank1 {U : ByteArray} {base : Nat} {r s : ArrayReader} (h : Inside U base r) (hm : s.mark = r.mark)
    (hl : s.lines = r.lines) (hb : s.bomBytes = r.bomBytes) (hp : r.mark ≤ s.pos) (hpU : s.pos ≤ U.size)
    (hr : s.phase.rank = 1) (hbuf : s.buf = U.extract s.bufStart s.pos) (hbs : r.bomBytes ≤ s.bufStart)
    (hsp : s.bufStart < s.pos) (hbp : s.bufStart < r.mark → s.bufPos = posOf U r.bomBytes s.bufStart)
    (hsc : ∀ sc, (s.phase = .elem sc ∨ s.phase = .other sc) →
      sc.Valid ∧ (sc.scalar = false → sc.depth ≤ s.buf.size)) :
    Inside U base s where
  mark_ge := hm ▸ h.mark_ge
  mark_le := hm ▸ hp
  pos_le := hpU
  bom_le := hm ▸ hb ▸ h.bom_le
  lines := by rw [hm, hl, hb]; exact h.lines
  buf := fun _ => ⟨hbuf, hb ▸ hbs, hsp, fun h1 => hb ▸ hbp (hm ▸ h1)⟩
  bom := fun rest h1 => by rw [h1] at hr; simp [Phase.rank] at hr
  scan := hsc

theorem Inside.moved_eq {U : ByteArray} {base : Nat} {r : ArrayReader} {m : Nat} {l : Lines} {q : Position} :
    Inside U base (r.moved m l q) ↔ Inside U base { r with mark := m, lines := l, bufPos := q } := Iff.rfl

/-! ## Positions -/

theorem extract_append_within {X R : ByteArray} {i j : Nat} (hj : j ≤ X.size) : (X ++ R).extract i j = X.extract i j := by
  rw [ByteArray.extract_append, show j - X.size = 0 by omega]
  have : R.extract (i - X.size) 0 = ByteArray.empty := ByteArray.extract_eq_empty_iff.2 (by omega)
  rw [this, ByteArray.append_empty]

theorem posOf_append_within {X R : ByteArray} {bom p : Nat} (hp : p ≤ X.size) : posOf (X ++ R) bom p = posOf X bom p :=
  posOf_append_left R bom hp

theorem Inside.lines_in {T P R U : ByteArray} {r : ArrayReader} (hW : T ++ P ++ R = U) (hr : Inside U T.size r)
    (hm : r.mark ≤ T.size + P.size) : r.lines = advance (T ++ P) 0 r.bomBytes r.mark ⟨1, r.bomBytes, 0⟩ := by
  rw [hr.lines, ← hW, advance_append_left R 0 (by rw [ByteArray.size_append]; exact hm)]

/-- In a piece `P` after `T`, `posIn` gives the position of a byte from the mark to the end of the piece in the whole text. -/
theorem posIn_inside {T P R U : ByteArray} {r : ArrayReader} {p : Nat} (hW : T ++ P ++ R = U) (hr : Inside U T.size r)
    (hp : r.mark ≤ p) (hpP : p ≤ T.size + P.size) : r.posIn P T.size p = posOf U r.bomBytes p := by
  rw [posIn_eq rfl hr.mark_ge hr.bom_le (hr.lines_in hW (Nat.le_trans hp hpP)) hp hpP, ← hW,
    posOf_append_within (X := T ++ P) (by rw [ByteArray.size_append]; exact hpP)]

/-- In a name, an element or another member, `bufAt` gives the position of the start of `buf` in the whole text. -/
theorem bufAt_inside {T P R U : ByteArray} {r : ArrayReader} (hW : T ++ P ++ R = U) (hr : Inside U T.size r)
    (hk : r.phase.rank = 1) (hpos : r.pos ≤ T.size + P.size) :
    r.bufAt P T.size = posOf U r.bomBytes r.bufStart := by
  obtain ⟨_, _, h1, h2⟩ := hr.buf hk
  have hU : (T ++ P).size = T.size + P.size := ByteArray.size_append
  rw [bufAt_eq rfl hr.mark_ge hr.bom_le (hr.lines_in hW (Nat.le_trans hr.mark_le hpos)) (by omega), ← hW,
    posOf_append_within (X := T ++ P) (by omega)]
  intro h3
  rw [h2 h3, ← hW, posOf_append_within (X := T ++ P) (by omega)]

/-- In a name, `posAt` gives the position of a byte from the start of `buf` to the end of the piece in the whole text. -/
theorem posAt_inside {T P R U : ByteArray} {r : ArrayReader} {p : Nat} (hW : T ++ P ++ R = U) (hr : Inside U T.size r)
    (hk : r.phase.rank = 1) (hpos : r.pos ≤ T.size + P.size) (hsp : r.bufStart ≤ p) (hpP : p ≤ T.size + P.size) :
    r.posAt P T.size p = posOf U r.bomBytes p := by
  obtain ⟨hb, hbs, h1, h2⟩ := hr.buf hk
  have hU : (T ++ P).size = T.size + P.size := ByteArray.size_append
  by_cases hmp : r.mark ≤ p
  · simp only [posAt, hmp, ↓reduceIte]; rw [posIn_inside hW hr hmp hpP]
  · have hb' : r.buf = (T ++ P).extract r.bufStart r.pos := by rw [hb, ← hW, extract_append_within (by omega)]
    have hat : r.bufAt P T.size = posOf (T ++ P) r.bomBytes r.bufStart := by
      rw [bufAt_inside hW hr hk hpos, ← hW, posOf_append_within (X := T ++ P) (by omega)]
    rw [posAt_eq rfl hr.mark_ge hr.bom_le (hr.lines_in hW (Nat.le_trans hr.mark_le hpos)) hpP hbs hsp
      (show p ≤ r.pos by have := hr.mark_le; omega) hb' hat, ← hW, posOf_append_within (X := T ++ P) (by omega)]

/-- Bytes after the end of the first piece play no part. -/
theorem posIn_append_left {r : ArrayReader} {a : ByteArray} (b : ByteArray) {base p : Nat} (hp : p ≤ base + a.size) :
    r.posIn (a ++ b) base p = r.posIn a base p := by
  unfold posIn
  split
  · rw [advance_append_left b base (by omega)]
  · rfl

theorem bufAt_append_left {r : ArrayReader} {a : ByteArray} (b : ByteArray) {base : Nat} (hs : r.bufStart ≤ base + a.size) :
    r.bufAt (a ++ b) base = r.bufAt a base := by
  unfold bufAt
  split
  · exact posIn_append_left b hs
  · rfl

theorem posAt_append_left {r : ArrayReader} {a : ByteArray} (b : ByteArray) {base p : Nat} (hs : r.bufStart ≤ base + a.size)
    (hp : p ≤ base + a.size) : r.posAt (a ++ b) base p = r.posAt a base p := by
  unfold posAt
  split
  · exact posIn_append_left b hp
  · rw [bufAt_append_left b hs]

theorem err_append_left {β : Type} {r : ArrayReader} {a : ByteArray} (b : ByteArray) {base : Nat} (hp : r.pos ≤ base + a.size)
    (k : ParseError.Kind) : (r.err (a ++ b) base k : Except StreamError β) = r.err a base k := by
  unfold err; rw [posIn_append_left b hp]

/-! ## Scans in the second piece -/

section
variable {a b : ByteArray} (hs : (a ++ b).size < USize.size)
include hs

/-- In the second of two pieces, the scan is that of the second piece, moved. -/
theorem scan_shift {E k : Nat} {sc : Scan} (hk : k ≤ b.size) (hkE : k ≤ E) (hv : sc.Valid)
    (hd : sc.scalar = false → sc.depth + (b.size - k) < USize.size) :
    scan (a ++ b) (min (a ++ b).size (a.size + E)) sc (a.size + k) = (scan b (min b.size E) sc k).shift a.size := by
  have hab := ByteArray.size_append (a := a) (b := b)
  have hb : b.size < USize.size := by omega
  rw [scan_eq_min hs (by omega) (by omega) hv (fun h => by have := hd h; omega), scan_eq_min hb hkE hk hv hd,
    scanRef_append_right]

/-- `scan_shift` for a name. -/
theorem strScan_shift {E k : Nat} (hk : k ≤ b.size) (esc : Bool) :
    strScan (a ++ b) (min (a ++ b).size (a.size + E)).toUSize (a.size + k).toUSize esc =
      (((strScan b (min b.size E).toUSize k.toUSize esc).1.toNat + a.size).toUSize,
        (strScan b (min b.size E).toUSize k.toUSize esc).2) := by
  have hab := ByteArray.size_append (a := a) (b := b)
  have hb : b.size < USize.size := by omega
  have h1 : (min (a ++ b).size (a.size + E)).toUSize.toNat = min (a ++ b).size (a.size + E) := toNat_toUSize (by omega)
  have h2 : (a.size + k).toUSize.toNat = a.size + k := toNat_toUSize (by omega)
  have h3 : (min b.size E).toUSize.toNat = min b.size E := toNat_toUSize (by omega)
  have h4 : k.toUSize.toNat = k := toNat_toUSize (by omega)
  rw [strScan_ref hs, strScan_ref hb, h1, h2, h3, h4, scanRef_min, scanRef_min, scanRef_append_right]
  have := scanRef_le (a := b) E ⟨0, 0, true, esc, false⟩ hk
  generalize scanRef b E _ k = x at this ⊢
  simp only [ScanOut.shift, toNat_toUSize (show x.i < USize.size by omega)]
  congr

end

/-! ## The start, and the end of a piece -/

/-- Nothing has been read. -/
theorem ready_start (o : StreamOptions) : Ready ByteArray.empty (start o) where
  inside :=
    { mark_ge := Nat.le_refl _
      mark_le := Nat.le_refl _
      pos_le := Nat.le_refl _
      bom_le := Nat.le_refl _
      lines := by simp only [start]; rw [Stream.advance]; simp
      buf := fun h => by simp [start, Phase.rank] at h
      bom := fun _ h => by cases h
      scan := fun _ h => by rcases h with h | h <;> cases h }
  bufPos := fun _ => rfl

/-- What `feedFrom` does with the byte `b` outside a name, an element or another member, with `at'` the position of `b`: the
reader after it, or the error. -/
@[expose] def stepByte (r : ArrayReader) (b : UInt8) (at' : Position) : Except StreamError ArrayReader :=
  let o := r.options
  let e (k : ParseError.Kind) : Except StreamError ArrayReader := .error (.parse ⟨at', k⟩)
  match r.phase with
  | .start =>
    if isWs b then .ok r.skip
    else if o.read.skipBom && r.pos = 0 && b = 0xEF then .ok { r with phase := .bom 2, pos := 1 }
    else match o.target with
      | .root =>
        if b = 0x5B then
          if tooDeep o 1 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
          else .ok { r.skip with phase := .arrOpen }
        else if b = 0x7B && tooDeep o 1 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
        else if isStart b then .error (.notArray at')
        else e (.unexpected .value (some b))
      | .member _ =>
        if b = 0x7B then
          if tooDeep o 1 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
          else .ok { r.skip with phase := .objOpen }
        else if b = 0x5B && tooDeep o 1 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
        else if isStart b then .error (.notObject at')
        else e (.unexpected .value (some b))
  | .bom rest =>
    if b = (if rest = 2 then 0xBB else 0xBF) then
      if rest = 2 then .ok { r with phase := .bom 1, pos := r.pos + 1 }
      else .ok { r with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ }
    else .error (.parse ⟨⟨0, 1, 1⟩, .unexpected .value (some 0xEF)⟩)
  | .objOpen | .objNext =>
    if isWs b then .ok r.skip
    else if b = 0x7D && r.phase = .objOpen then
      if let .member n := o.target then .error (.missingMember n)
      else .ok { r.skip with phase := .after }
    else if b = 0x22 then .ok (r.openValue b (.name false))
    else e (.unexpected (if r.phase = .objOpen then .nameOrBrace else .name) (some b))
  | .colon =>
    if isWs b then .ok r.skip
    else if b = 0x3A then .ok { r.skip with phase := .value }
    else e (.unexpected .colon (some b))
  | .value =>
    if isWs b then .ok r.skip
    else if r.isTarget then
      if b = 0x5B then
        if tooDeep o 2 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
        else .ok { r.skip with phase := .arrOpen }
      else if b = 0x7B && tooDeep o 2 then e (.overLimit .depth (o.read.limits.maxDepth.getD 0))
      else if isStart b then .error (.notArray at')
      else e (.unexpected .value (some b))
    else if isStart b then
      if r.otherRoom = 0 then .error (.otherTooLarge at' o.maxOtherBytes)
      else .ok (r.openValue b (.other (firstScan b)))
    else e (.unexpected .value (some b))
  | .objAfter =>
    if isWs b then .ok r.skip
    else if b = 0x2C then .ok { r.skip with phase := .objNext }
    else if b = 0x7D then
      match o.target with
      | .member n => if r.found then .ok { r.skip with phase := .after } else .error (.missingMember n)
      | .root => .ok { r.skip with phase := .after }
    else e (.unexpected .commaOrBrace (some b))
  | .arrOpen | .arrNext =>
    if isWs b then .ok r.skip
    else if b = 0x5D && r.phase = .arrOpen then .ok { r.skip with phase := afterArray o }
    else if isStart b then
      if o.maxElementBytes = 0 then .error (.elementTooLarge r.count at' 0)
      else .ok (r.openValue b (.elem (firstScan b)))
    else e (.unexpected (if r.phase = .arrOpen then .valueOrBracket else .value) (some b))
  | .arrAfter =>
    if isWs b then .ok r.skip
    else if b = 0x2C then .ok { r.skip with phase := .arrNext }
    else if b = 0x5D then .ok { r.skip with phase := afterArray o }
    else e (.unexpected .commaOrBracket (some b))
  | .after =>
    if isWs b then .ok r.skip
    else e (.unexpected .endOfInput (some b))
  | _ => .ok r

/-- The byte after a value that a scan from `i` in the state `sc` stopped at `j`, if `feedFrom` passes it on. -/
@[expose] def peek (a : ByteArray) (sc : Scan) (i j : Nat) (s : ScanOut) : Option UInt8 :=
  if s.stop = .closed && readsNext sc i j then (if h : j < a.size then some a[j] else none) else none

/-- How many more bytes a name may have. -/
@[expose] def nameRoom (r : ArrayReader) : Nat :=
  r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - r.buf.size

/-- The first byte beyond the limit on other members, in a name. -/
@[expose] def beyond (r : ArrayReader) : Nat := r.bufStart + (r.options.maxOtherBytes - r.otherBytes)

/-- The reader after the name in `r'`, read as `r''` by `named`. -/
@[expose] def closeName (r' r'' : ArrayReader) : ArrayReader :=
  { (if r''.isTarget then r'' else { r'' with otherBytes := r''.otherBytes + r'.buf.size }) with phase := .colon }

/-- The reader after the other member in `r'`, with the value `v`. -/
@[expose] def closeOther (r' : ArrayReader) (v : Json) : ArrayReader :=
  { r' with phase := .objAfter, otherBytes := r'.otherBytes + r'.buf.size, buf := .empty }.addOther v

/-- The reader after the element in `r'`. -/
@[expose] def closeElem (r' : ArrayReader) : ArrayReader :=
  { r' with phase := .arrAfter, count := r'.count + 1, buf := .empty }

section
variable {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β)) {a : ByteArray}
  {base i : Nat} {r : ArrayReader} {acc : β}

theorem feedFrom_end (h : ¬ i < a.size) : feedFrom f a base i r acc = pure (.ok (.more (r.leave a base) acc)) := by
  rw [feedFrom.eq_def]; simp only [h, dite_false]

/-- Outside a name, an element or another member, `feedFrom` takes one byte with `stepByte`. -/
theorem feedFrom_byte (h : i < a.size) (hp : r.phase.rank = 0) :
    feedFrom f a base i r acc =
      match stepByte r a[i] (r.posIn a base r.pos) with
      | .error e => pure (.error e)
      | .ok r' => feedFrom f a base (i + 1) r' acc := by
  rw [feedFrom.eq_def]; simp only [h, dite_true]
  split
  all_goals (try (rename_i hq; rw [hq] at hp; simp [Phase.rank] at hp; done))
  all_goals (rename_i hq; simp only [stepByte, hq, err])
  all_goals (repeat' split) <;> simp_all

/-- In a name, `feedFrom` with the result of `strScan` given. -/
theorem feedFrom_name {esc esc' closed : Bool} {u : USize} {j : Nat} (h : i < a.size) (hp : r.phase = .name esc)
    (hs : strScan a (min a.size (i + r.nameRoom + 1)).toUSize i.toUSize esc = (u, esc', closed))
    (hj : max u.toNat (i + 1) = j) :
    feedFrom f a base i r acc =
      if j - i > r.nameRoom then pure (.error (.otherTooLarge (r.posAt a base r.beyond) r.options.maxOtherBytes))
      else if closed then
        match (r.take a i j).nameValue (fun _ => r.bufAt a base) with
        | .error e =>
          if (r.take a i j).otherBytes + (r.take a i j).buf.size > r.options.maxOtherBytes && r.beyond ≤ errOffset e then
            pure (.error (.otherTooLarge (r.posAt a base r.beyond) r.options.maxOtherBytes))
          else pure (.error e)
        | .ok n =>
          match (r.take a i j).named (fun _ => r.bufAt a base) n with
          | .error e => pure (.error e)
          | .ok r'' =>
            if (r.take a i j).otherBytes + (r.take a i j).buf.size > r.options.maxOtherBytes && !r''.isTarget then
              pure (.error (.otherTooLarge (r.posAt a base r.beyond) r.options.maxOtherBytes))
            else feedFrom f a base j (closeName (r.take a i j) r'') acc
      else if j < a.size then pure (.error (.otherTooLarge (r.posAt a base r.beyond) r.options.maxOtherBytes))
      else pure (.ok (.more ({ r.take a i j with phase := .name esc' }.leave a base) acc)) := by
  rw [feedFrom.eq_def]; simp only [h, dite_true]
  split
  all_goals (rename_i heq; rw [hp] at heq; cases heq)
  simp only [nameRoom] at hs hj ⊢
  rw [hs]; dsimp only; rw [hj]; rfl

/-- In another member, `feedFrom` with the result of `scan` given. -/
theorem feedFrom_other {sc : Scan} {s : ScanOut} {j : Nat} (h : i < a.size) (hp : r.phase = .other sc)
    (hs : scan a (min a.size (i + r.otherRoom + 1)) sc i = s) (hj : max s.i i = j) :
    feedFrom f a base i r acc =
      (if j - i > r.otherRoom || (s.stop = .more && j < a.size) then
        pure (.error (.otherTooLarge (r.posIn a base (r.pos + r.otherRoom)) r.options.maxOtherBytes))
      else match s.stop with
      | .more => pure (.ok (.more ({ r.take a i j with phase := .other (sc.carry s) }.leave a base) acc))
      | _ =>
        match (r.take a i j).otherValue (fun _ => r.bufAt a base) (peek a sc i j s) with
        | .error e => pure (.error e)
        | .ok v => feedFrom f a base j (closeOther (r.take a i j) v) acc) := by
  rw [feedFrom.eq_def]; simp only [h, dite_true]
  split
  all_goals (rename_i heq; rw [hp] at heq; cases heq)
  subst hs hj; rfl

/-- In an element, `feedFrom` with the result of `scan` given. -/
theorem feedFrom_elem {sc : Scan} {s : ScanOut} {j : Nat} (h : i < a.size) (hp : r.phase = .elem sc)
    (hs : scan a (min a.size (i + (r.options.maxElementBytes - r.buf.size) + 1)) sc i = s) (hj : max s.i i = j) :
    feedFrom f a base i r acc =
      (if j - i > r.options.maxElementBytes - r.buf.size || (s.stop = .more && j < a.size) then
        pure (.error (.elementTooLarge r.count (r.bufAt a base) r.options.maxElementBytes))
      else match s.stop with
      | .more => pure (.ok (.more ({ r.take a i j with phase := .elem (sc.carry s) }.leave a base) acc))
      | _ =>
        match (r.take a i j).element (α := α) (fun _ => r.bufAt a base) (peek a sc i j s) with
        | .error e => pure (.error e)
        | .ok x => do
          match ← f acc x with
          | .done acc => pure (.ok (.stopped acc (r.count + 1)))
          | .yield acc => feedFrom f a base j (closeElem (r.take a i j)) acc) := by
  rw [feedFrom.eq_def]; simp only [h, dite_true]
  split
  all_goals (rename_i heq; rw [hp] at heq; cases heq)
  subst hs hj; rfl

end

theorem otherRoom_eq (r : ArrayReader) : r.otherRoom = r.options.maxOtherBytes - (r.otherBytes + r.buf.size) := rfl

/-- Readers with the same core take a byte to readers with the same core, or to the same error. -/
theorem stepByte_core {r r' : ArrayReader} (h : r'.core = r.core) (b : UInt8) (p : Position) :
    (stepByte r' b p).map core = (stepByte r b p).map core := by
  rw [core_moved h]
  generalize r'.mark = m, r'.lines = l, r'.bufPos = q
  obtain ⟨o, ph, buf, bs, bp, pos, mk, ls, bb, c, fd, it, cur, oth, sn, ob⟩ := r
  unfold stepByte
  simp only [moved, otherRoom_eq]
  (repeat' split) <;>
    first
    | rfl
    | contradiction
    | (by_cases hc : o.maxOtherBytes - (ob + buf.size) = 0 <;> simp only [hc, ↓reduceIte] <;> rfl)
    | simp_all [core, moved, skip, openValue, Except.map]

theorem afterArray_rank (o : StreamOptions) : (afterArray o).rank = 0 := by
  unfold afterArray; split <;> rfl

theorem afterArray_isBom (o : StreamOptions) : (afterArray o).isBom = false := by
  unfold afterArray; split <;> rfl

theorem extract_one {U : ByteArray} {p : Nat} (h : p < U.size) : U.extract p (p + 1) = ByteArray.empty.push U[p] := by
  rw [ByteArray.extract_add_one (by omega)]; rfl

theorem inside_skip {U : ByteArray} {base : Nat} {r : ArrayReader} {p : Phase} (hr : Inside U base r) (hpU : r.pos < U.size)
    (hp : p.rank = 0) (hb : p.isBom = false) : Inside U base { r.skip with phase := p } :=
  hr.rank0 rfl rfl rfl (by simp only [skip]; have := hr.mark_le; omega) (by simp only [skip]; omega) hp hb

theorem inside_openValue {U : ByteArray} {base : Nat} {r : ArrayReader} {p : Phase} (hr : Inside U base r)
    (hpU : r.pos < U.size) (hp : p.rank = 1) (hsc : ∀ sc, (p = .elem sc ∨ p = .other sc) → sc = firstScan U[r.pos]) :
    Inside U base (r.openValue U[r.pos] p) := by
  have h0 := hr.mark_le
  have h1 := hr.bom_le
  refine hr.rank1 rfl rfl rfl (by simp only [openValue]; omega) (by simp only [openValue]; omega) hp
    (by simp only [openValue]; rw [extract_one hpU]) (by simp only [openValue]; omega) (by simp only [openValue]; omega)
    (by simp only [openValue]; omega) ?_
  intro sc h
  rw [hsc sc h]
  refine ⟨firstScan_valid _, fun h2 => ?_⟩
  have := (firstScan_depth U[r.pos]).2 h2
  simp only [openValue, ByteArray.size_push, ByteArray.size_empty]; omega

theorem inside_bom {U : ByteArray} {base : Nat} {r s : ArrayReader} {rest : Nat} (h : Inside U base r)
    (hm : s.mark = r.mark) (hl : s.lines = r.lines) (hb : s.bomBytes = r.bomBytes) (hp : r.mark ≤ s.pos)
    (hpU : s.pos ≤ U.size) (hph : s.phase = .bom rest) (h3 : s.pos + rest = 3) (hr : rest = 1 ∨ rest = 2) :
    Inside U base s where
  mark_ge := hm ▸ h.mark_ge
  mark_le := hm ▸ hp
  pos_le := hpU
  bom_le := hm ▸ hb ▸ h.bom_le
  lines := by rw [hm, hl, hb]; exact h.lines
  buf := fun h1 => by rw [hph] at h1; simp [Phase.rank] at h1
  bom := fun rest' h1 => by rw [hph] at h1; cases h1; exact ⟨h3, hr⟩
  scan := fun sc h1 => by rcases h1 with h1 | h1 <;> rw [hph] at h1 <;> cases h1

/-- The end of a byte order mark. -/
theorem inside_bomEnd {U : ByteArray} {base : Nat} {r : ArrayReader} (h : Inside U base r) (hp : r.pos = 2)
    (hpU : 3 ≤ U.size) :
    Inside U base { r with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ } where
  mark_ge := by have := h.mark_ge; have := h.mark_le; simp only; omega
  mark_le := Nat.le_refl _
  pos_le := hpU
  bom_le := Nat.le_refl _
  lines := by simp only; rw [Stream.advance]; simp
  buf := fun h1 => by simp [Phase.rank] at h1
  bom := fun _ h1 => by cases h1
  scan := fun sc h1 => by rcases h1 with h1 | h1 <;> cases h1

/-- The steps outside a name, an element or another member keep the invariant, and take one byte. -/
theorem stepByte_inside {U : ByteArray} {base : Nat} {r r' : ArrayReader} {p : Position} {B : UInt8} (hr : Inside U base r)
    (hk : r.phase.rank = 0) (hpU : r.pos < U.size) (hB : U[r.pos] = B) (h : stepByte r B p = .ok r') :
    Inside U base r' ∧ r'.pos = r.pos + 1 := by
  subst hB
  have h0 := hr.mark_le
  have hb := hr.bom
  have h1 := hr.bom_le
  have h2 := hr.mark_ge
  unfold stepByte at h
  dsimp only at h
  split at h
  all_goals (rename_i hq; try simp only [hq] at hk hb)
  all_goals (repeat' split at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq] at h; subst h)
  all_goals first
    | exact ⟨inside_skip hr hpU (afterArray_rank _) (afterArray_isBom _), rfl⟩
    | exact ⟨inside_skip hr hpU rfl rfl, rfl⟩
    | (refine ⟨hr.rank0 rfl rfl rfl ?_ ?_ ?_ ?_, rfl⟩ <;> simp_all [Phase.isBom, Phase.rank, skip] <;> omega)
    | exact ⟨inside_openValue hr hpU rfl (by simp), rfl⟩
    | (refine ⟨inside_bom hr rfl rfl rfl ?_ ?_ rfl ?_ ?_, rfl⟩ <;> simp_all <;> omega)
    | (refine ⟨inside_bom hr rfl rfl rfl ?_ ?_ rfl ?_ ?_, ?_⟩ <;> simp_all <;> omega)
    | (refine ⟨inside_bomEnd hr ?_ ?_, ?_⟩ <;> simp_all <;> omega)
    | (exfalso; cases hph : r.phase <;> simp_all [Phase.rank])

/-! ## `take`, `leave` and readers with the same core -/

theorem moved_moved (r : ArrayReader) (m m' : Nat) (l l' : Lines) (q q' : Position) :
    (r.moved m l q).moved m' l' q' = r.moved m' l' q' := rfl

theorem take_buf (r : ArrayReader) (a : ByteArray) (i j : Nat) : (r.take a i j).buf = r.buf ++ a.extract i j := by
  simp only [take]; split
  · next h => rw [ByteArray.size_eq_zero_iff.1 h, ByteArray.empty_append]
  · rfl

theorem take_moved (r : ArrayReader) (a : ByteArray) (i j m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).take a i j = (r.take a i j).moved m l q := rfl

theorem take_shift (r : ArrayReader) (a b : ByteArray) (i j : Nat) :
    r.take (a ++ b) (a.size + i) (a.size + j) = r.take b i j := by
  simp only [take, ByteArray.extract_append_size_add, Nat.add_sub_add_left]

theorem take_append_left (r : ArrayReader) {a : ByteArray} (b : ByteArray) {i j : Nat} (hj : j ≤ a.size) :
    r.take (a ++ b) i j = r.take a i j := by
  simp only [take, extract_append_within hj]

/-- `leave` changes only the mark, the lines and the position of the start of `buf`. -/
theorem leave_eq_moved {r : ArrayReader} {a : ByteArray} {base : Nat} (h : r.mark ≤ base + a.size) :
    r.leave a base = r.moved (base + a.size) (r.leave a base).lines (r.leave a base).bufPos := by
  simp only [leave, h, ↓reduceIte, moved]

theorem phase_of_core {r r' : ArrayReader} (h : r'.core = r.core) : r'.phase = r.phase := by
  have := congrArg ArrayReader.phase h; exact this

theorem pos_of_core {r r' : ArrayReader} (h : r'.core = r.core) : r'.pos = r.pos := by
  have := congrArg ArrayReader.pos h; exact this

theorem bomBytes_of_core {r r' : ArrayReader} (h : r'.core = r.core) : r'.bomBytes = r.bomBytes := by
  have := congrArg ArrayReader.bomBytes h; exact this

theorem bufStart_of_core {r r' : ArrayReader} (h : r'.core = r.core) : r'.bufStart = r.bufStart := by
  have := congrArg ArrayReader.bufStart h; exact this

theorem buf_of_core {r r' : ArrayReader} (h : r'.core = r.core) : r'.buf = r.buf := by
  have := congrArg ArrayReader.buf h; exact this

/-- Taking bytes of the text into `buf`, in a name, an element or another member, keeps the invariant. -/
theorem Inside.take {U P : ByteArray} {base i j : Nat} {r : ArrayReader} {p : Phase} (hr : Inside U base r)
    (hk : r.phase.rank = 1) (hjU : r.pos + (j - i) ≤ U.size)
    (hext : P.extract i j = U.extract r.pos (r.pos + (j - i))) (hp : p.rank = 1)
    (hsc : ∀ sc, (p = .elem sc ∨ p = .other sc) → sc.Valid ∧ (sc.scalar = false → sc.depth ≤ r.buf.size + (j - i))) :
    Inside U base { r.take P i j with phase := p } := by
  obtain ⟨hb, hbs, hsp, hbp⟩ := hr.buf hk
  have h0 := hr.mark_le
  have hsz : (P.extract i j).size = j - i := by
    rw [hext, ByteArray.size_extract]; omega
  refine hr.rank1 rfl rfl rfl (show r.mark ≤ r.pos + (j - i) by omega) (show r.pos + (j - i) ≤ U.size by omega) hp ?_ hbs
    (show r.bufStart < r.pos + (j - i) by omega) hbp ?_
  · simp only
    rw [take_buf, hb, hext, ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    rfl
  · intro sc h
    obtain ⟨h1, h2⟩ := hsc sc h
    refine ⟨h1, fun h3 => ?_⟩
    have := h2 h3
    simp only [take_buf, ByteArray.size_append, hsz]
    omega

/-- After the end of a piece, in the text `T ++ P` and beyond, the reader keeps the invariant for the next piece. -/
theorem leave_inside {T P R U : ByteArray} {r : ArrayReader} (hW : T ++ P ++ R = U) (hr : Inside U T.size r)
    (hp : r.pos = T.size + P.size) : Inside U (T ++ P).size (r.leave P T.size) := by
  have hsz : (T ++ P).size = T.size + P.size := ByteArray.size_append
  have h0 := hr.mark_le
  have h1 := hr.bom_le
  have hm : r.mark ≤ T.size + P.size := by omega
  have hl := leave_lines rfl hr.mark_ge hr.bom_le hm (hr.lines_in hW hm)
  have hb : r.phase.rank = 1 → (r.leave P T.size).bufPos = posOf U r.bomBytes r.bufStart := fun hk => by
    rw [leave_bufPos hk, bufAt_inside hW hr hk (by omega)]
  obtain ⟨Ls, Bp, hL⟩ : ∃ Ls Bp, r.leave P T.size = r.moved (T.size + P.size) Ls Bp := ⟨_, _, leave_eq_moved hm⟩
  rw [hL] at hl hb ⊢
  simp only [moved] at hl hb ⊢
  refine ⟨by rw [hsz]; exact Nat.le_refl _, by simp only; omega, hr.pos_le, by simp only; omega, ?_, ?_, hr.bom, hr.scan⟩
  · simp only
    rw [hl, ← hW, advance_append_left R 0 (e := T.size + P.size) (by omega)]
  · intro hk
    obtain ⟨hb', hbs, hsp, _⟩ := hr.buf hk
    exact ⟨hb', hbs, hsp, fun _ => hb hk⟩

/-- At the end of the second of two pieces, leaving the piece `a ++ b` or the piece `b` gives the same reader. -/
theorem leave_shift {T a b : ByteArray} {r r' : ArrayReader} (hc : r'.core = r.core) (hr : Inside (T ++ a ++ b) T.size r)
    (hr' : Inside (T ++ a ++ b) (T ++ a).size r') (hp : r.pos = (T ++ a ++ b).size) :
    r.leave (a ++ b) T.size = r'.leave b (T ++ a).size := by
  have hW : T ++ (a ++ b) ++ ByteArray.empty = T ++ a ++ b := by rw [ByteArray.append_empty, ByteArray.append_assoc]
  have hW' : T ++ a ++ b ++ ByteArray.empty = T ++ a ++ b := ByteArray.append_empty
  have hs1 : (T ++ a ++ b).size = T.size + (a ++ b).size := by simp only [ByteArray.size_append]; omega
  have hs2 : (T ++ a ++ b).size = (T ++ a).size + b.size := ByteArray.size_append
  have hp' := pos_of_core hc
  have hph := phase_of_core hc
  have hbb := bomBytes_of_core hc
  have hbs := bufStart_of_core hc
  have hm1 : r.mark ≤ T.size + (a ++ b).size := by have := hr.mark_le; omega
  have hm2 : r'.mark ≤ (T ++ a).size + b.size := by have := hr'.mark_le; omega
  have e1 := leave_lines rfl hr.mark_ge hr.bom_le hm1 (hr.lines_in hW hm1)
  have e2 := leave_lines rfl hr'.mark_ge hr'.bom_le hm2 (hr'.lines_in hW' hm2)
  have hb : (r.leave (a ++ b) T.size).bufPos = (r'.leave b (T ++ a).size).bufPos := by
    by_cases hk : r.phase.rank = 1
    · rw [leave_bufPos hk, leave_bufPos (hph ▸ hk), bufAt_inside hW hr hk (by omega),
        bufAt_inside hW' hr' (hph ▸ hk) (by omega), hbb, hbs]
    · rw [leave_bufPos_zero hk, leave_bufPos_zero (hph ▸ hk)]
  rw [leave_eq_moved hm1, leave_eq_moved hm2, e1, e2, hb]
  have e := core_moved hc
  calc _ = (r.moved r'.mark r'.lines r'.bufPos).moved ((T ++ a).size + b.size)
        (Stream.advance (T ++ a ++ b) 0 r'.bomBytes ((T ++ a).size + b.size) ⟨1, r'.bomBytes, 0⟩)
        (r'.leave b (T ++ a).size).bufPos := by
        rw [moved_moved, hbb, ← hs1, ← hs2, ByteArray.append_assoc]
    _ = _ := by rw [← e]

theorem Phase.rank_le (p : Phase) : p.rank ≤ 1 := by cases p <;> simp [Phase.rank]

theorem Phase.rank_cases {p : Phase} (h : p.rank = 1) :
    (∃ esc, p = .name esc) ∨ (∃ sc, p = .other sc) ∨ (∃ sc, p = .elem sc) := by
  cases p <;> simp_all [Phase.rank]

theorem moved_options (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).options = r.options := rfl
theorem moved_buf (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).buf = r.buf := rfl
theorem moved_count (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).count = r.count := rfl
theorem moved_pos (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).pos = r.pos := rfl
theorem moved_otherBytes (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).otherBytes = r.otherBytes := rfl
theorem moved_bufStart (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).bufStart = r.bufStart := rfl
theorem moved_otherRoom (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).otherRoom = r.otherRoom := rfl
theorem moved_nameRoom (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).nameRoom = r.nameRoom := rfl
theorem moved_beyond (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) : (r.moved m l q).beyond = r.beyond := rfl

theorem element_moved {α : Type} [FromJson α] (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).element (α := α) = r.element (α := α) := rfl

theorem otherValue_moved (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).otherValue = r.otherValue := rfl

theorem nameValue_moved (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    (r.moved m l q).nameValue = r.nameValue := rfl

theorem named_moved (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) (at' : Unit → Position) (n : String) :
    (r.moved m l q).named at' n = (r.named at' n).map (·.moved m l q) := by
  simp only [named, moved]
  rw [apply_ite (Except.map _), apply_ite (Except.map _)]
  rfl

theorem closeElem_moved (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    closeElem (r.moved m l q) = (closeElem r).moved m l q := rfl

theorem closeOther_moved (r : ArrayReader) (m : Nat) (l : Lines) (q : Position) (v : Json) :
    closeOther (r.moved m l q) v = (closeOther r v).moved m l q := rfl

theorem closeName_moved (r r'' : ArrayReader) (m : Nat) (l : Lines) (q : Position) :
    closeName (r.moved m l q) (r''.moved m l q) = (closeName r r'').moved m l q := by
  simp only [closeName, moved]
  by_cases h : r''.isTarget = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem scanRef_le_end {b : ByteArray} (e : Nat) (s : Scan) {i : Nat} (hi : i ≤ e) : (scanRef b e s i).i ≤ e := by
  fun_induction scanRef b e s i with
  | case1 s i h s' hs ih => exact ih (by omega)
  | case2 s i h n st s' hs => have := scanStep_stop_le hs; simp only [Scan.out]; omega
  | case3 s i h => exact hi

theorem scan_le {b : ByteArray} (hb : b.size < USize.size) {e k : Nat} {sc : Scan} (he : e ≤ b.size) (hk : k ≤ e)
    (hv : sc.Valid) (hd : sc.scalar = false → sc.depth + (b.size - k) < USize.size) : (scan b e sc k).i ≤ e := by
  rw [scan_eq hb he hk hv hd]; exact scanRef_le_end e _ hk

/-- Readers that have read the same text, with the same fields that do not depend on the cuts, are equal. -/
theorem ready_ext {T : ByteArray} {r r' : ArrayReader} (h : Ready T r) (h' : Ready T r') (hc : r'.core = r.core) :
    r' = r := by
  have hm := h.inside.mark_eq
  have hm' := h'.inside.mark_eq
  have hl := h.inside.lines
  have hl' := h'.inside.lines
  have hph := phase_of_core hc
  have hbb := bomBytes_of_core hc
  have hbp : r'.bufPos = r.bufPos := by
    by_cases hr : r.phase.rank = 1
    · have hp := h.inside.pos_eq
      have hp' := h'.inside.pos_eq
      obtain ⟨_, _, h1, h2⟩ := h.inside.buf hr
      obtain ⟨_, _, h1', h2'⟩ := h'.inside.buf (hph ▸ hr)
      rw [h2 (by omega), h2' (by omega), bufStart_of_core hc, hbb]
    · rw [h.bufPos hr, h'.bufPos (hph ▸ hr)]
  calc r' = r.moved r'.mark r'.lines r'.bufPos := core_moved hc
    _ = r.moved r.mark r.lines r.bufPos := by rw [hl', hbp, hbb, hm', hl, hm]
    _ = r := rfl

end JsonLib.ArrayReader
