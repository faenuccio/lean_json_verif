/-
# Texts that arrive in pieces

`Reader` takes a text in pieces, cut anywhere, and gives the same document or the same error as `Doc.parseBytes` for the whole
text (`Reader.read_eq` in `JsonLibVerif`). It finds an error of syntax, and a text longer than `maxBytes`, with the
piece in which it stands; the other limits and the options that refuse a text are applied at the end.

Each piece is read by the fast indexer when it arrives (`JsonLib.Internal.Pieces`), only to find an error early; its index is not
kept, since an index that grows with the text would need more memory. When the text is complete, the indexer reads it once more and
writes the index. So this takes two to three times as long as `Doc.parseBytes`. The machine (`JsonLib.Internal.Machine`)
reads a piece byte by byte only if something is wrong in it, to say what it is, or if the piece has fewer than 16 bytes.
-/
module

public import JsonLib.Doc
public import JsonLib.Internal.Pieces
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- The machine reads `piece` from its byte `j` on; before `piece` there are `n` bytes. -/
def runPiece (piece : @& ByteArray) (n j : Nat) (s : State) : Except (Nat × Kind) State :=
  if h : j < piece.size then
    match step (n + j) piece[j] s with
    | .ok s => runPiece piece n (j + 1) s
    | .error k => .error (n + j, k)
  else .ok s
termination_by piece.size - j

/-- What has been read: the bytes without a byte order mark that is skipped, and what the machine expects after
them. Its index is not kept: an error does not depend on it. -/
structure Reading where
  bytes : ByteArray
  control : Control
  /-- The arrays and objects that are open. The numbers in it mean nothing. -/
  stack : Stack
  options : ReadOptions
  /-- 3 if a byte order mark was skipped, or 0 -/
  offset : Nat

namespace Reading

def start (o : ReadOptions) (offset : Nat) : Reading := ⟨.empty, .value, .nil, o, offset⟩

/-- The limit on the size, if `size` is over it. -/
def tooLong? (o : ReadOptions) (size : Nat) : Option Nat :=
  match o.limits.maxBytes with
  | some m => if m < size then some m else none
  | none => none

/-- If `pass` finds something wrong, the machine says what it is. For a few bytes the machine alone is faster.

The number of bytes is taken before the piece is appended, so that the bytes are not copied each time. The limit on the
size is tested before the piece is appended: a piece that goes beyond it is not appended, and what is copied for the line
and column of the error is bounded by the limit. -/
def feed : Reading → ByteArray → Except ParseError Reading
  | ⟨bytes, c, st, o, offset⟩, piece =>
    let n := bytes.size
    match tooLong? o (n + piece.size) with
    | some m => .error ⟨position (bytes ++ piece.extract 0 (m - n)) offset m, .overLimit .bytes m⟩
    | none =>
      let all := bytes ++ piece
      match if 16 ≤ piece.size ∧ all.size < USize.size then pass all n.toUSize c st else none with
      | some (c', st') => .ok ⟨all, c', st', o, offset⟩
      | none =>
        match runPiece piece n 0 ⟨c, #[], st⟩ with
        | .ok s' => .ok ⟨all, s'.control, s'.stack, o, offset⟩
        | .error (i, k) => .error ⟨position all offset i, convertKind all i k⟩

/-- The text is complete. The fast indexer reads it once more and writes the index. -/
def finish (r : Reading) : Except ParseError Doc := Doc.parseFrom r.bytes r.options r.offset

end Reading

end Internal

open Internal

/-- A text of which the pieces so far have been read. -/
inductive Reader where
  /-- Fewer than three bytes, so that it is not known whether there is a byte order mark to skip. -/
  | waiting (options : ReadOptions) (held : ByteArray)
  /-- The machine has begun. -/
  | reading (r : Reading)
attribute [json_internal] JsonLib.Reader.reading JsonLib.Reader.waiting

namespace Reader

/-- Nothing has been read yet. -/
def start (o : ReadOptions := {}) : Reader := if o.skipBom then .waiting o .empty else .reading (.start o 0)

/-- Read the next piece. An error is that of the whole text, whatever would follow. Do not use a reader again after it has
been fed: the bytes so far would be copied. -/
def feed (r : Reader) (piece : ByteArray) : Except ParseError Reader :=
  match r with
  | .reading r => match r.feed piece with | .ok r => .ok (.reading r) | .error e => .error e
  | .waiting o held =>
    if held.size + piece.size < 3 then .ok (.waiting o (held ++ piece))
    else
      -- whether there is a byte order mark, and the limit, before anything as long as the piece is made
      let skip := if (held ++ piece.extract 0 (3 - held.size)).extract 0 3 == bom then 3 else 0
      match Reading.tooLong? o (held.size + piece.size - skip) with
      | some m =>
        let text := (held ++ piece.extract 0 (m + skip - held.size)).extract skip (m + skip)
        .error ⟨position text skip m, .overLimit .bytes m⟩
      | none =>
        let held := held ++ piece
        let r := if held.extract 0 3 == bom then (Reading.start o 3).feed (held.extract 3 held.size)
          else (Reading.start o 0).feed held
        match r with | .ok r => .ok (.reading r) | .error e => .error e

/-- The text is complete. -/
def finish : Reader → Except ParseError Doc
  | .reading r => r.finish
  | .waiting o held => Doc.parseBytes held o

/-- Read a text from its pieces. -/
def read (pieces : List ByteArray) (o : ReadOptions := {}) : Except ParseError Doc :=
  match pieces.foldlM feed (start o) with
  | .ok r => r.finish
  | .error e => .error e

/-- `read` over the pieces that `next` gives, one after the other, until it gives an empty piece, which ends the text. This is the
loop of `Doc.parseStream`, for any monad: with the pieces of a list, if no piece in it is empty, it gives what `read` gives for
this list. After an error, `next` is not asked for more. If `next` never gives an empty piece, and no error is found, the loop
does not end. -/
@[specialize] def readSource {m : Type → Type} [Monad m] (next : m ByteArray) (r : Reader) : m (Except ParseError Doc) :=
  haveI : Nonempty (Except ParseError Doc) := ⟨r.finish⟩
  repeatM (a := r) fun r => do
    let piece ← next
    if piece.isEmpty then return .inr r.finish
    match r.feed piece with
    | .ok r => return .inl r
    | .error e => return .inr (.error e)

end Reader

/-- Read a text from a stream to its end. If there is an error of syntax, the stream is not read further than the piece of 64 KB in
which it stands.

This keeps the whole document in memory and indexes it after reaching the end of the stream. It waits for the end
even after a value is complete, since more could follow. A syntax error is detected when its block arrives.
For messages on a stream that stays open, use one line per text and `Doc.foldLines`. -/
def Doc.parseStream (h : IO.FS.Stream) (o : ReadOptions := {}) : IO (Except ParseError Doc) :=
  Reader.readSource (h.read 65536) (.start o)

end JsonLib
