/-
# Texts that arrive in pieces

`Reader.read_ok`: reading the pieces of a text gives a document exactly if `Doc.parseBytes` does for the whole text, and the same.
`Reader.read_eq`: the errors are the same too, wherever the text is cut. The only exception is a text longer than the limit:
`Doc.parseBytes` sees its length first and reports this alone, a reader may have found an error of syntax before.
-/
module

public import JsonLibVerif.Conforms
public import JsonLibVerif.Position
public import JsonLibVerif.Pieces
public import JsonLib.Reader

public section

namespace JsonLib

open Internal

/-- The pieces, one after the other. -/
@[expose] def join : List ByteArray → ByteArray
  | [] => .empty
  | p :: ps => p ++ join ps

theorem join_data (ps : List ByteArray) : (join ps).data.toList = ps.flatMap (·.data.toList) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [join, List.flatMap_cons, ← ih]; simp [ByteArray.data_append]

namespace Internal

theorem take_append {a b : ByteArray} {i : Nat} (h : i ≤ a.size) :
    (a ++ b).data.toList.take i = a.data.toList.take i := by
  rw [ByteArray.data_append, Array.toList_append, List.take_append_of_le_length (by simpa using h)]

/-- A position depends only on what stands before it. -/
theorem position_append {a b : ByteArray} {offset i : Nat} (h : i ≤ a.size) :
    position (a ++ b) offset i = position a offset i := by
  rw [position_bytes, position_bytes, take_append h]

theorem convertKind_append {a b : ByteArray} {i : Nat} (h : i < a.size) (k : Kind) :
    convertKind (a ++ b) i k = convertKind a i k := by
  have e : (a ++ b)[i]? = a[i]? := by
    rw [getElem?_pos (a ++ b) i (by rw [ByteArray.size_append]; omega), getElem?_pos a i h, ByteArray.getElem_append_left h]
  cases k <;> simp only [convertKind, e]

theorem runPiece_eq (bytes piece rest : ByteArray) (j : Nat) (s : State) (hj : j ≤ piece.size) :
    run (bytes ++ piece ++ rest) (bytes.size + j) s = match runPiece piece bytes.size j s with
      | .ok s' => run (bytes ++ piece ++ rest) (bytes ++ piece).size s'
      | .error e => .error e := by
  fun_induction runPiece piece bytes.size j s with
  | case1 j s h s' hs ih =>
    have hi : bytes.size + j < (bytes ++ piece ++ rest).size := by simp only [ByteArray.size_append]; omega
    have e : (bytes ++ piece ++ rest)[bytes.size + j] = piece[j] := by
      rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    rw [run, dite_eq_left hi, e, hs]
    exact ih h
  | case2 j s h k hs =>
    have hi : bytes.size + j < (bytes ++ piece ++ rest).size := by simp only [ByteArray.size_append]; omega
    have e : (bytes ++ piece ++ rest)[bytes.size + j] = piece[j] := by
      rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
        ByteArray.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
    rw [run, dite_eq_left hi, e, hs]
  | case3 j s h =>
    rw [ByteArray.size_append, show j = piece.size by omega]

/-- The machine has read `bytes` and expects `c` next, with the arrays and objects in `st` open: whatever follows, it finds
the same error from there as from the beginning, or none. -/
@[expose] def Reached (bytes : ByteArray) (c : Control) (st : Stack) : Prop :=
  ∀ rest : ByteArray, (bytes ++ rest).size < USize.size →
    SameRun (run (bytes ++ rest) 0 .init) (run (bytes ++ rest) bytes.size ⟨c, #[], st⟩)

theorem reached_empty : Reached .empty .value .nil := fun _ _ => .refl _

/-- No error stands in the bytes that have been read. -/
theorem Reached.no_error {bytes rest : ByteArray} {c : Control} {st : Stack} (h : Reached bytes c st)
    (hs : (bytes ++ rest).size < USize.size) {i : Nat} {k : Kind} (he : run (bytes ++ rest) 0 .init = .error (i, k)) :
    bytes.size ≤ i := by
  have h := h rest hs
  rw [he] at h
  cases hr : run (bytes ++ rest) bytes.size ⟨c, #[], st⟩ with
  | ok _ => rw [hr] at h; exact h.elim
  | error e => rw [hr] at h; cases (show (i, k) = e from h); exact run_error_ge hr

theorem Reached.append {bytes piece : ByteArray} {c : Control} {st : Stack} {s : State} (h : Reached bytes c st)
    (hs : runPiece piece bytes.size 0 ⟨c, #[], st⟩ = .ok s) : Reached (bytes ++ piece) s.control s.stack := fun rest hf => by
  have h1 := h (piece ++ rest) (by rwa [← ByteArray.append_assoc])
  have h2 := runPiece_eq bytes piece rest 0 ⟨c, #[], st⟩ (Nat.zero_le _)
  rw [hs] at h2
  rw [← ByteArray.append_assoc, show bytes.size = bytes.size + 0 from rfl, h2] at h1
  exact h1.trans (same_run _ _ _ _ _ (Alike.refl s.stack))

/-- The fast way comes to a place from where the machine may go on. -/
theorem Reached.pass {bytes piece : ByteArray} {c c' : Control} {st st' : Stack} (h : Reached bytes c st)
    (hs : pass (bytes ++ piece) bytes.size.toUSize c st = some (c', st')) : Reached (bytes ++ piece) c' st' := fun rest hf => by
  have h1 := h (piece ++ rest) (by rwa [← ByteArray.append_assoc])
  have hn : bytes.size.toUSize.toNat = bytes.size := by
    have : bytes.size < USize.size := by simp only [ByteArray.size_append] at hf; omega
    simp only [Nat.toUSize, USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt this
  have h2 := pass_spec hf (n := bytes.size.toUSize) (by rw [hn, ByteArray.size_append]; omega) hs
  rw [hn] at h2
  rw [← ByteArray.append_assoc] at h1
  exact h1.trans h2

theorem Reached.error {bytes piece : ByteArray} {c : Control} {st : Stack} {e : Nat × Kind} (h : Reached bytes c st)
    (hs : runPiece piece bytes.size 0 ⟨c, #[], st⟩ = .error e) (rest : ByteArray) (hf : (bytes ++ piece ++ rest).size < USize.size) :
    run (bytes ++ piece ++ rest) 0 .init = .error e := by
  have h1 := h (piece ++ rest) (by rwa [← ByteArray.append_assoc])
  have h2 := runPiece_eq bytes piece rest 0 ⟨c, #[], st⟩ (Nat.zero_le _)
  rw [hs] at h2
  rw [← ByteArray.append_assoc, show bytes.size = bytes.size + 0 from rfl, h2] at h1
  revert h1
  cases run (bytes ++ piece ++ rest) 0 .init <;> intro h1
  · exact congrArg _ h1
  · exact h1.elim

theorem runPiece_error {piece : ByteArray} {n j : Nat} {s : State} {i : Nat} {k : Kind}
    (h : runPiece piece n j s = .error (i, k)) : i < n + piece.size := by
  fun_induction runPiece piece n j s with
  | case1 j s hj s' hs ih => exact ih h
  | case2 j s hj k' hs => cases h; omega
  | case3 => cases h

/-- The text is short enough for an index and for the limit. -/
@[expose] def Fits (o : ReadOptions) (a : ByteArray) : Prop := a.size < USize.size ∧ Reading.tooLong? o a.size = none

theorem tooLong?_le {o : ReadOptions} {m n : Nat} (h : m ≤ n) (hn : Reading.tooLong? o n = none) :
    Reading.tooLong? o m = none := by
  unfold Reading.tooLong? at hn ⊢
  split
  · next k e =>
    rw [e] at hn
    simp only at hn
    split at hn
    · cases hn
    · exact ite_eq_right (by omega)
  · rfl

/-- The error that the machine finds is that of `parseFrom`. -/
theorem parseFrom_error {a : ByteArray} {o : ReadOptions} {offset : Nat} (h : Fits o a) {i : Nat} {k : Kind}
    (hr : run a 0 .init = .error (i, k)) : Doc.parseFrom a o offset = .error ⟨position a offset i, convertKind a i k⟩ := by
  have go : Doc.parseFrom a o offset = Doc.parseFrom.go a o offset := by
    have := h.2
    unfold Reading.tooLong? at this
    unfold Doc.parseFrom
    split
    · next m e =>
      rw [e] at this
      simp only at this
      split at this
      · cases this
      · next h => exact ite_eq_right h
    · rfl
  rw [go, Doc.parseFrom.go, dite_eq_left h.1]
  split
  · next hn =>
    obtain ⟨j, k, hr', hj⟩ := parseError_eq h.1 hn offset
    rw [hj]
    rw [hr] at hr'; cases hr'; rfl
  · next t ht =>
    have hi := index_eq h.1
    rw [index_complete ht, hr] at hi; cases hi

theorem parseFrom_fits {a : ByteArray} {o : ReadOptions} {offset : Nat} {d : Doc} (h : Doc.parseFrom a o offset = .ok d) :
    Fits o a := by
  have := Doc.parseFrom_cases a o offset
  rw [h] at this
  cases this with
  | ok h =>
    refine ⟨h.1, ?_⟩
    unfold Reading.tooLong?
    split
    · next m e => exact ite_eq_right (Nat.not_lt.2 (h.2 m e))
    · rfl

namespace Reading

/-- The machine is where the pieces so far have brought it. -/
@[expose] def Sound (r : Reading) : Prop := Reached r.bytes r.control r.stack

theorem feed_ok {r r' : Reading} {p : ByteArray} (hr : r.Sound) (h : r.feed p = .ok r') : r'.bytes = r.bytes ++ p ∧
    r'.options = r.options ∧ r'.offset = r.offset ∧ tooLong? r'.options r'.bytes.size = none ∧ r'.Sound := by
  obtain ⟨bytes, c, st, o, offset⟩ := r
  simp only [feed] at h
  split at h
  · cases h
  · next ht =>
    rw [← ByteArray.size_append] at ht
    split at h
    · next hs =>
      cases h
      split at hs
      · exact ⟨rfl, rfl, rfl, ht, hr.pass hs⟩
      · cases hs
    · split at h
      · next hs => cases h; exact ⟨rfl, rfl, rfl, ht, hr.append hs⟩
      · cases h

theorem feed_error {r : Reading} {p : ByteArray} {e : ParseError} (hr : r.Sound) (h : r.feed p = .error e) (rest : ByteArray)
    (hf : Fits r.options (r.bytes ++ p ++ rest)) : Doc.parseFrom (r.bytes ++ p ++ rest) r.options r.offset = .error e := by
  obtain ⟨bytes, c, st, o, offset⟩ := r
  simp only [feed] at h
  have ht := tooLong?_le (m := bytes.size + p.size) (by simp only [ByteArray.size_append]; omega) hf.2
  rw [ht] at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · next i k hk =>
      cases h
      have e := Reached.error hr hk rest hf.1
      have hi : i < (bytes ++ p).size := by rw [ByteArray.size_append]; exact runPiece_error hk
      rw [parseFrom_error hf e, position_append (Nat.le_of_lt hi), convertKind_append hi]

/-- **An error is found with the piece in which it stands**: if a piece is accepted, then whatever follows, the machine finds no error
before the end of this piece. -/
theorem feed_early {r r' : Reading} {p : ByteArray} (hr : r.Sound) (h : r.feed p = .ok r') {rest : ByteArray}
    (hs : (r.bytes ++ p ++ rest).size < USize.size) {i : Nat} {k : Kind}
    (he : run (r.bytes ++ p ++ rest) 0 .init = .error (i, k)) : (r.bytes ++ p).size ≤ i := by
  obtain ⟨e, _, _, _, h⟩ := feed_ok hr h
  rw [← e] at hs he ⊢
  exact h.no_error hs he

/-- Feed the pieces, then finish. -/
def read (r : Reading) (ps : List ByteArray) : Except ParseError Doc :=
  match ps.foldlM feed r with | .ok r => r.finish | .error e => .error e

theorem read_cons {r : Reading} {p : ByteArray} {ps : List ByteArray} : r.read (p :: ps) =
    match r.feed p with | .ok r => r.read ps | .error e => .error e := by
  unfold read
  rw [List.foldlM_cons]
  cases r.feed p <;> rfl

theorem read_spec : ∀ {ps : List ByteArray} {r : Reading}, tooLong? r.options r.bytes.size = none → r.Sound →
    (Fits r.options (r.bytes ++ join ps) → r.read ps = Doc.parseFrom (r.bytes ++ join ps) r.options r.offset) ∧
    ∀ d, r.read ps = .ok d → Fits r.options (r.bytes ++ join ps)
  | [], r, _, _ => by
    rw [join, ByteArray.append_empty]
    have e : r.read [] = Doc.parseFrom r.bytes r.options r.offset := rfl
    rw [e]
    exact ⟨fun _ => rfl, fun d hd => parseFrom_fits hd⟩
  | p :: ps, r, _, hr => by
    rw [join, ← ByteArray.append_assoc, read_cons]
    cases hp : r.feed p with
    | ok r' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := feed_ok hr hp
      have := read_spec (ps := ps) h4 h5
      rw [h1, h2, h3] at this
      exact this
    | error e => exact ⟨fun hf => (feed_error hr hp _ hf).symm, fun d hd => by cases hd⟩

end Reading

end Internal

namespace Reader

/-- Feed the pieces, then finish. -/
theorem read_reading {r : Reading} {ps : List ByteArray} :
    (match ps.foldlM feed (.reading r) with | .ok r => r.finish | .error e => .error e) = r.read ps := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    rw [Reading.read_cons, List.foldlM_cons, feed]
    cases r.feed p with
    | ok r => exact ih
    | error e => rfl

theorem tooLong?_zero {o : ReadOptions} : Reading.tooLong? o 0 = none := by
  unfold Reading.tooLong?
  split
  · exact ite_eq_right (Nat.not_lt_zero _)
  · rfl

/-- From the beginning of the text proper. -/
theorem start_spec (o : ReadOptions) (offset : Nat) (ps : List ByteArray) :
    (Fits o (join ps) → (Reading.start o offset).read ps = Doc.parseFrom (join ps) o offset) ∧
    ∀ d, (Reading.start o offset).read ps = .ok d → Fits o (join ps) := by
  have := Reading.read_spec (ps := ps) (r := Reading.start o offset) tooLong?_zero reached_empty
  rw [show (Reading.start o offset).bytes = .empty from rfl, ByteArray.empty_append] at this
  exact this

theorem extract_append {a b : ByteArray} (h : 3 ≤ a.size) : (a ++ b).extract 0 3 = a.extract 0 3 ∧
    (a ++ b).extract 3 (a ++ b).size = a.extract 3 a.size ++ b := by
  have h' : 3 ≤ a.data.toList.length := h
  have key : ∀ (a : ByteArray) (i j : Nat), (a.extract i j).data.toList = (a.data.toList.drop i).take (j - i) := by
    intro a i j
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  constructor
  · apply ByteArray.ext; apply Array.toList_inj.1
    rw [key, key, ByteArray.data_append, Array.toList_append, List.drop_zero, List.drop_zero, List.take_append_of_le_length h']
  · apply ByteArray.ext; apply Array.toList_inj.1
    rw [key, ByteArray.data_append, ByteArray.data_append, Array.toList_append, Array.toList_append, key,
      List.drop_append_of_le_length h', List.take_of_length_le, List.take_of_length_le]
    · rw [List.length_drop]; exact Nat.le_refl _
    · rw [List.length_append, List.length_drop, ByteArray.size_append]
      show a.size - 3 + b.size ≤ _; omega

/-- The first three bytes, from `held` and the start of `p` only. -/
theorem head_eq {held p : ByteArray} :
    (held ++ p.extract 0 (3 - held.size)).extract 0 3 = (held ++ p).extract 0 3 := by
  apply ByteArray.ext; apply Array.toList_inj.1
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.data_append,
    Array.toList_append, List.drop_zero, List.take_append, List.take_take]
  have hl : held.data.toList.length = held.size := rfl
  congr 2
  rw [hl]; congr 1; omega

theorem waiting_spec {o : ReadOptions} (ho : o.skipBom = true) : ∀ {ps : List ByteArray} {held : ByteArray},
    (Fits o (Doc.body (held ++ join ps) o) →
      (match ps.foldlM feed (.waiting o held) with | .ok r => r.finish | .error e => .error e) =
        Doc.parseBytes (held ++ join ps) o) ∧
    ∀ d, (match ps.foldlM feed (.waiting o held) with | .ok r => r.finish | .error e => .error e) = .ok d →
      Fits o (Doc.body (held ++ join ps) o)
  | [], held => by
    rw [join, ByteArray.append_empty]
    exact ⟨fun _ => rfl, fun d hd => parseFrom_fits ((Doc.parse_eq held o).symm.trans hd)⟩
  | p :: ps, held => by
    rw [join, ← ByteArray.append_assoc, List.foldlM_cons, feed]
    by_cases hs : held.size + p.size < 3
    · simp only [ite_eq_left hs]
      exact waiting_spec ho (ps := ps) (held := held ++ p)
    · simp only [ite_eq_right hs]
      have hs' : 3 ≤ (held ++ p).size := by rw [ByteArray.size_append]; omega
      obtain ⟨e1, e2⟩ := extract_append (b := join ps) hs'
      rw [head_eq]
      cases hm : Reading.tooLong? o (held.size + p.size - if (held ++ p).extract 0 3 == bom then 3 else 0) with
      | some m =>
        simp only
        refine ⟨fun hf => ?_, fun d hd => by cases hd⟩
        have hle : held.size + p.size - (if (held ++ p).extract 0 3 == bom then 3 else 0) ≤
            (Doc.body (held ++ p ++ join ps) o).size := by
          unfold Doc.body
          rw [ho, e1]
          split
          · next hb =>
            simp only [hb, Bool.and_self, ↓reduceIte, ByteArray.size_extract, ByteArray.size_append]; omega
          · next hb =>
            simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]; omega
        rw [tooLong?_le hle hf.2] at hm
        cases hm
      | none =>
        simp only
        rw [Doc.parse_eq]
        unfold Doc.body Doc.bodyStart
        rw [ho, e1, e2]
        have key : ∀ offset x, (match (match (Reading.start o offset).feed x with
            | .ok r => Except.ok (Reader.reading r) | .error e => .error e) >>= (ps.foldlM feed ·) with
            | .ok r => r.finish | .error e => .error e) = (Reading.start o offset).read (x :: ps) := by
          intro offset x
          rw [Reading.read_cons]
          cases (Reading.start o offset).feed x with
          | ok r => exact read_reading
          | error e => rfl
        by_cases hb : ((held ++ p).extract 0 3 == bom) = true
        · simp only [hb, Bool.true_and, ite_true]
          have := start_spec o 3 (((held ++ p).extract 3 (held ++ p).size) :: ps)
          rw [← key, join] at this
          exact this
        · simp only [Bool.not_eq_true _ ▸ hb, Bool.true_and, Bool.false_eq_true, ite_false]
          have := start_spec o 0 ((held ++ p) :: ps)
          rw [← key, join] at this
          exact this

theorem read_spec (ps : List ByteArray) (o : ReadOptions) :
    (Fits o (Doc.body (join ps) o) → read ps o = Doc.parseBytes (join ps) o) ∧
      ∀ d, read ps o = .ok d → Fits o (Doc.body (join ps) o) := by
  unfold read start
  cases ho : o.skipBom with
  | true =>
    have := waiting_spec ho (ps := ps) (held := .empty)
    rw [ByteArray.empty_append] at this
    exact this
  | false =>
    have := start_spec o 0 ps
    rw [← read_reading] at this
    rw [Doc.parse_eq]
    unfold Doc.body Doc.bodyStart
    simp only [ho, Bool.false_and, Bool.false_eq_true, ite_false]
    exact this

/-- **Wherever the text is cut**, the pieces give the same document, or the same error, as the whole text, if this is not
longer than `maxBytes` (and than a machine can address). -/
theorem read_eq {ps : List ByteArray} {o : ReadOptions} (hs : (Doc.body (join ps) o).size < USize.size)
    (hm : ∀ m, o.limits.maxBytes = some m → (Doc.body (join ps) o).size ≤ m) : read ps o = Doc.parseBytes (join ps) o := by
  refine (read_spec ps o).1 ⟨hs, ?_⟩
  unfold Reading.tooLong?
  split
  · next m e => exact ite_eq_right (Nat.not_lt.2 (hm m e))
  · rfl

/-- **The pieces give a document exactly if the whole text does**, and the same. This holds for a text of any length. -/
theorem read_ok {ps : List ByteArray} {o : ReadOptions} {d : Doc} :
    read ps o = .ok d ↔ Doc.parseBytes (join ps) o = .ok d := by
  obtain ⟨h1, h2⟩ := read_spec ps o
  constructor
  · intro h; rw [← h1 (h2 d h)]; exact h
  · intro h; rw [h1 (parseFrom_fits ((Doc.parse_eq _ o).symm.trans h))]; exact h

end Reader

end JsonLib
