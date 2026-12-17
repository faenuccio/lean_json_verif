/-
# Texts that arrive in pieces

`Reader.read_ok`: reading the pieces of a text gives a document exactly if `Doc.parse` does for the whole text, and the same.
`Reader.read_eq`: the errors are the same too, wherever the text is cut. The only exception is a text longer than the limit:
`Doc.parse` sees its length first and reports this alone, a reader may have found an error of syntax before.
-/
module

public import JsonLibVerif.Conforms
public import JsonLibVerif.Position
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

/-- `parseFrom` by the machine alone. -/
theorem parseFrom_run {a : ByteArray} {o : ReadOptions} {offset : Nat} (h : Fits o a) : Doc.parseFrom a o offset =
    match hr : run a 0 .init with
    | .error (i, k) => .error ⟨position a offset i, convertKind a i k⟩
    | .ok t => match objection? a o t with
      | some (i, k) => .error ⟨position a offset i, k⟩
      | none => .ok ⟨a, t, o, offset, 0, h.1, .inr hr⟩ := by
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
  have hi := index_eq h.1
  split
  · next hn =>
    obtain ⟨j, k, hr, hj⟩ := parseError_eq h.1 hn offset
    rw [hj]
    split
    · next e => rw [hr] at e; cases e; rfl
    · next e => rw [hr] at e; cases e
  · next t ht =>
    rw [index_complete ht] at hi
    split
    · next i k e =>
      split
      · next e' => rw [e'] at hi; cases hi
      · next t' e' => rw [e'] at hi; cases hi; simp only [e]
    · next e =>
      split
      · next e' => rw [e'] at hi; cases hi
      · next t' e' => rw [e'] at hi; cases hi; simp only [e]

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

theorem finish_eq {r : Reading} (h : tooLong? r.options r.bytes.size = none) :
    r.finish = Doc.parseFrom r.bytes r.options r.offset := by
  obtain ⟨bytes, s, o, offset, hr⟩ := r
  by_cases hs : bytes.size < USize.size
  · rw [parseFrom_run ⟨hs, h⟩]
    have e := hr.finish
    simp only [finish]
    rw [dite_eq_left hs]
    split
    · next k hk =>
      rw [hk] at e
      split
      · next e' => rw [e] at e'; cases e'; rfl
      · next e' => rw [e] at e'; cases e'
    · next t ht =>
      rw [ht] at e
      split
      · next e' =>
        split
        · next hr => rw [e] at hr; cases hr
        · next hr => rw [e] at hr; cases hr; simp only [e']
      · next e' =>
        split
        · next hr => rw [e] at hr; cases hr
        · next hr => rw [e] at hr; cases hr; simp only [e']
  · simp only [finish, Doc.parseFrom]
    rw [dite_eq_right hs]
    have hg : Doc.parseFrom.go bytes o offset = .error ⟨⟨0, 1, 1⟩, .overLimit .bytes (USize.size - 1)⟩ := by
      rw [Doc.parseFrom.go, dite_eq_right hs]
    unfold tooLong? at h
    split
    · next m e =>
      simp only [e] at h
      by_cases hn : m < bytes.size
      · rw [ite_eq_left hn] at h; cases h
      · rw [ite_eq_right hn, hg]
    · exact hg.symm

theorem feed_ok {r r' : Reading} {p : ByteArray} (h : r.feed p = .ok r') : r'.bytes = r.bytes ++ p ∧
    r'.options = r.options ∧ r'.offset = r.offset ∧ tooLong? r'.options r'.bytes.size = none := by
  obtain ⟨bytes, s, o, offset, hr⟩ := r
  simp only [feed] at h
  split at h
  · cases h
  · next ht =>
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, ht⟩
    · cases h

theorem feed_error {r : Reading} {p : ByteArray} {e : ParseError} (h : r.feed p = .error e) (rest : ByteArray)
    (hf : Fits r.options (r.bytes ++ p ++ rest)) : Doc.parseFrom (r.bytes ++ p ++ rest) r.options r.offset = .error e := by
  obtain ⟨bytes, s, o, offset, hr⟩ := r
  simp only [feed] at h
  have ht := tooLong?_le (m := (bytes ++ p).size) (by simp only [ByteArray.size_append]; omega) hf.2
  rw [ht] at h
  simp only at h
  split at h
  · cases h
  · next i k hk =>
    cases h
    have e := hr.run_append (piece := p) rest
    rw [hk] at e
    have hi : i < (bytes ++ p).size := by rw [ByteArray.size_append]; exact runPiece_error hk
    rw [parseFrom_run hf]
    split
    · next e' => rw [e] at e'; cases e'; rw [position_append (Nat.le_of_lt hi), convertKind_append hi]
    · next e' => rw [e] at e'; cases e'

/-- Feed the pieces, then finish. -/
def read (r : Reading) (ps : List ByteArray) : Except ParseError Doc :=
  match ps.foldlM feed r with | .ok r => r.finish | .error e => .error e

theorem read_cons {r : Reading} {p : ByteArray} {ps : List ByteArray} : r.read (p :: ps) =
    match r.feed p with | .ok r => r.read ps | .error e => .error e := by
  unfold read
  rw [List.foldlM_cons]
  cases r.feed p <;> rfl

theorem read_spec : ∀ {ps : List ByteArray} {r : Reading}, tooLong? r.options r.bytes.size = none →
    (Fits r.options (r.bytes ++ join ps) → r.read ps = Doc.parseFrom (r.bytes ++ join ps) r.options r.offset) ∧
    ∀ d, r.read ps = .ok d → Fits r.options (r.bytes ++ join ps)
  | [], r, h => by
    rw [join, ByteArray.append_empty]
    have e : r.read [] = r.finish := rfl
    rw [e, finish_eq h]
    exact ⟨fun _ => rfl, fun d hd => parseFrom_fits hd⟩
  | p :: ps, r, h => by
    rw [join, ← ByteArray.append_assoc, read_cons]
    cases hp : r.feed p with
    | ok r' =>
      obtain ⟨h1, h2, h3, h4⟩ := feed_ok hp
      have := read_spec (ps := ps) h4
      rw [h1, h2, h3] at this
      exact this
    | error e => exact ⟨fun hf => (feed_error hp _ hf).symm, fun d hd => by cases hd⟩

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
  have := Reading.read_spec (ps := ps) (r := Reading.start o offset) tooLong?_zero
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

theorem waiting_spec {o : ReadOptions} (ho : o.skipBom = true) : ∀ {ps : List ByteArray} {held : ByteArray},
    (Fits o (Doc.body (held ++ join ps) o) →
      (match ps.foldlM feed (.waiting o held) with | .ok r => r.finish | .error e => .error e) =
        Doc.parse (held ++ join ps) o) ∧
    ∀ d, (match ps.foldlM feed (.waiting o held) with | .ok r => r.finish | .error e => .error e) = .ok d →
      Fits o (Doc.body (held ++ join ps) o)
  | [], held => by
    rw [join, ByteArray.append_empty]
    exact ⟨fun _ => rfl, fun d hd => parseFrom_fits ((Doc.parse_eq held o).symm.trans hd)⟩
  | p :: ps, held => by
    rw [join, ← ByteArray.append_assoc, List.foldlM_cons, feed]
    by_cases hs : (held ++ p).size < 3
    · simp only [ite_eq_left hs]
      exact waiting_spec ho (ps := ps) (held := held ++ p)
    · simp only [ite_eq_right hs]
      obtain ⟨e1, e2⟩ := extract_append (b := join ps) (Nat.le_of_not_lt hs)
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
    (Fits o (Doc.body (join ps) o) → read ps o = Doc.parse (join ps) o) ∧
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
    (hm : ∀ m, o.limits.maxBytes = some m → (Doc.body (join ps) o).size ≤ m) : read ps o = Doc.parse (join ps) o := by
  refine (read_spec ps o).1 ⟨hs, ?_⟩
  unfold Reading.tooLong?
  split
  · next m e => exact ite_eq_right (Nat.not_lt.2 (hm m e))
  · rfl

/-- **The pieces give a document exactly if the whole text does**, and the same. This holds for a text of any length. -/
theorem read_ok {ps : List ByteArray} {o : ReadOptions} {d : Doc} :
    read ps o = .ok d ↔ Doc.parse (join ps) o = .ok d := by
  obtain ⟨h1, h2⟩ := read_spec ps o
  constructor
  · intro h; rw [← h1 (h2 d h)]; exact h
  · intro h; rw [h1 (parseFrom_fits ((Doc.parse_eq _ o).symm.trans h))]; exact h

end Reader

end JsonLib
