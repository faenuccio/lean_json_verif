/-
# Texts that arrive in pieces

`Reader` takes a text in pieces, cut anywhere, and gives the same document or the same error as `Doc.parse` for the whole
text (`Reader.read_eq` in `JsonLibNewVerif`). It finds an error of syntax, and a text longer than `maxBytes`, with the
piece in which it stands; the other limits and the options that refuse a text are applied at the end.

The machine (`JsonLibNew.Internal.Machine`) runs along with the pieces, byte by byte, so this is slower than `Doc.parse`.
-/
module

public import JsonLibNew.Doc

@[expose] public section

namespace JsonLib

namespace Internal

/-- The machine has read `bytes` and is in the state `s`: whatever follows, it can go on from there. -/
def Reached (bytes : ByteArray) (s : State) : Prop :=
  ∀ rest : ByteArray, run (bytes ++ rest) 0 .init = run (bytes ++ rest) bytes.size s

theorem reached_empty : Reached .empty .init := fun _ => rfl

theorem Reached.finish {bytes : ByteArray} {s : State} (h : Reached bytes s) :
    run bytes 0 .init = match finish bytes.size s with | .ok t => .ok t | .error k => .error (bytes.size, k) := by
  have := h .empty
  rw [ByteArray.append_empty] at this
  rw [this, run, dite_eq_right (Nat.lt_irrefl _)]
  cases Internal.finish bytes.size s <;> rfl

/-- The machine reads `piece` from its byte `j` on; before `piece` there are `n` bytes. -/
def runPiece (piece : @& ByteArray) (n j : Nat) (s : State) : Except (Nat × Kind) State :=
  if h : j < piece.size then
    match step (n + j) piece[j] s with
    | .ok s => runPiece piece n (j + 1) s
    | .error k => .error (n + j, k)
  else .ok s
termination_by piece.size - j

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

theorem Reached.run_append {bytes piece : ByteArray} {s : State} (h : Reached bytes s) (rest : ByteArray) :
    run (bytes ++ piece ++ rest) 0 .init = match runPiece piece bytes.size 0 s with
      | .ok s' => run (bytes ++ piece ++ rest) (bytes ++ piece).size s'
      | .error e => .error e := by
  rw [← runPiece_eq bytes piece rest 0 s (Nat.zero_le _), ByteArray.append_assoc, h]; rfl

theorem Reached.append {bytes piece : ByteArray} {s s' : State} (h : Reached bytes s)
    (hs : runPiece piece bytes.size 0 s = .ok s') : Reached (bytes ++ piece) s' := fun rest => by
  rw [h.run_append, hs]

/-- What has been read: the bytes without a byte order mark that is skipped, and the state of the machine after them. -/
structure Reading where
  bytes : ByteArray
  state : State
  options : ReadOptions
  /-- 3 if a byte order mark was skipped, or 0 -/
  offset : Nat
  reached : Reached bytes state

namespace Reading

def start (o : ReadOptions) (offset : Nat) : Reading := ⟨.empty, .init, o, offset, reached_empty⟩

/-- The limit on the size, if `size` is over it. -/
def tooLong? (o : ReadOptions) (size : Nat) : Option Nat :=
  match o.limits.maxBytes with
  | some m => if m < size then some m else none
  | none => none

/-- The number of bytes is taken before the piece is appended, so that the bytes are not copied each time. -/
def feed : Reading → ByteArray → Except ParseError Reading
  | ⟨bytes, s, o, offset, h⟩, piece =>
    let n := bytes.size
    let all := bytes ++ piece
    match tooLong? o all.size with
    | some m => .error ⟨position all offset m, .overLimit .bytes m⟩
    | none =>
      match hs : runPiece piece n 0 s with
      | .ok s' => .ok ⟨all, s', o, offset, h.append hs⟩
      | .error (i, k) => .error ⟨position all offset i, convertKind all i k⟩

def finish : Reading → Except ParseError Doc
  | ⟨bytes, s, o, offset, h⟩ =>
    if small : bytes.size < USize.size then
      match hs : Internal.finish bytes.size s with
      | .error k => .error ⟨position bytes offset bytes.size, convertKind bytes bytes.size k⟩
      | .ok t =>
        match objection? bytes o t with
        | some (i, k) => .error ⟨position bytes offset i, k⟩
        | none => .ok ⟨bytes, t, o, offset, 0, small, .inr (by rw [h.finish, hs])⟩
    else .error ⟨⟨0, 1, 1⟩, .overLimit .bytes (USize.size - 1)⟩

end Reading

end Internal

open Internal

/-- A text of which the pieces so far have been read. -/
inductive Reader where
  /-- Fewer than three bytes, so that it is not known whether there is a byte order mark to skip. -/
  | waiting (options : ReadOptions) (held : ByteArray)
  /-- The machine has begun. -/
  | reading (r : Reading)

namespace Reader

/-- Nothing has been read yet. -/
def start (o : ReadOptions := {}) : Reader := if o.skipBom then .waiting o .empty else .reading (.start o 0)

/-- Read the next piece. An error is that of the whole text, whatever would follow. Do not use a reader again after it has
been fed: the bytes so far would be copied. -/
def feed (r : Reader) (piece : ByteArray) : Except ParseError Reader :=
  match r with
  | .reading r => match r.feed piece with | .ok r => .ok (.reading r) | .error e => .error e
  | .waiting o held =>
    let held := held ++ piece
    if held.size < 3 then .ok (.waiting o held)
    else
      let r := if held.extract 0 3 == bom then (Reading.start o 3).feed (held.extract 3 held.size)
        else (Reading.start o 0).feed held
      match r with | .ok r => .ok (.reading r) | .error e => .error e

/-- The text is complete. -/
def finish : Reader → Except ParseError Doc
  | .reading r => r.finish
  | .waiting o held => Doc.parse held o

/-- Read a text from its pieces. -/
def read (pieces : List ByteArray) (o : ReadOptions := {}) : Except ParseError Doc :=
  match pieces.foldlM feed (start o) with
  | .ok r => r.finish
  | .error e => .error e

end Reader

/-- Read a text from a stream to its end. If there is an error of syntax, the stream is not read further than the piece of 64 KB in
which it stands.

This waits for the end of the stream, also after a value that is complete, since more could follow; and an error is found only when
64 KB have arrived, or the stream ends. Where the other side keeps the stream open and waits for an answer, use one line for each text, and
`Doc.foldLines`. -/
partial def Doc.parseStream (h : IO.FS.Stream) (o : ReadOptions := {}) : IO (Except ParseError Doc) :=
  go (.start o)
where
  /-- The rest of the stream. -/
  go (r : Reader) : IO (Except ParseError Doc) := do
    let piece ← h.read 65536
    if piece.isEmpty then return r.finish
    match r.feed piece with
    | .ok r => go r
    | .error e => return .error e

end JsonLib
