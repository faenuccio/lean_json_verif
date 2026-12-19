/-
# JSON Lines

A text with one JSON text in each line. It is read in pieces, cut anywhere, and only the line that is not complete yet is
kept. That the result does not depend on where the text is cut, and is that of `Doc.parseBytes` for each line, with the number of the
line in its positions, is `LineReader.read_eq` in `JsonLibVerif`.

A line ends at the byte 0x0A, which occurs neither inside another character nor, in JSON, inside a string. (Between
two tokens JSON allows it; here it ends the line also there.) A byte 0x0D before it is whitespace. The last line needs no
end. Lines of whitespace only are skipped, but counted.
-/
module

public import JsonLib.Reader
public import JsonLib.FromJson
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- The next byte 0x0A from `i` on, or the end. -/
def lineEnd (a : @& ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then if a[i] = 0x0A then i else lineEnd a (i + 1) else i
termination_by a.size - i

theorem le_lineEnd (a : ByteArray) (i : Nat) : i ≤ lineEnd a i := by
  fun_induction lineEnd a i with
  | case1 => exact Nat.le_refl _
  | case2 i h hn ih => omega
  | case3 => exact Nat.le_refl _

/-- `lineEnd` with positions in machine words. -/
def lineEndWord (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if a.uget i (lt_size h) = 0x0A then i else lineEndWord a (i + 1) else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

theorem lineEndWord_eq {a : ByteArray} (ha : a.usize.toNat = a.size) (i : USize) :
    (lineEndWord a i).toNat = lineEnd a i.toNat := by
  fun_induction lineEndWord a i with
  | case1 i h e => rw [lineEnd, dite_eq_left (lt_size h), ite_eq_left (show a[i.toNat]'(lt_size h) = 0x0A from e)]
  | case2 i h e ih =>
    rw [lineEnd, dite_eq_left (lt_size h), ite_eq_right (show ¬ a[i.toNat]'(lt_size h) = 0x0A from e), ih, toNat_succ h]
  | case3 i h =>
    rw [lineEnd, dite_eq_right]
    rw [USize.lt_iff_toNat_lt, ha] at h
    exact h

/-- 1 for the byte 0x0A. -/
@[inline] def isNewline (b : UInt8) : UInt8 := flag (b = 0x0A)

/-- `lineEndWord`, 16 bytes at a time, as in S4 (`Internal.blocks`, after the first stage of simdjson,
https://github.com/simdjson/simdjson). -/
def lineBlocks (a : @& ByteArray) (i : USize) : USize := blocks isNewline lineEndWord a i

theorem lineBlocks_eq (a : ByteArray) (i : USize) : lineBlocks a i = lineEndWord a i :=
  blocks_eq (p := fun b => b != 0x0A) (fun a i => by
      rw [lineEndWord]; split
      · split <;> simp_all
      · rfl)
    (forall_byte (by decide +kernel)) a i

/-- `lineEnd` in the compiled program. -/
def lineEndFast (a : @& ByteArray) (i : Nat) : Nat :=
  if i ≤ a.size ∧ a.usize.toNat = a.size then (lineBlocks a i.toUSize).toNat else lineEnd a i

@[csimp] theorem lineEnd_fast : @lineEnd = @lineEndFast := by
  funext a i
  unfold lineEndFast
  split
  · next h =>
    have hi : i.toUSize.toNat = i := by
      have := a.usize.toNat_lt_size
      simp only [Nat.toUSize, USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)
    rw [lineBlocks_eq, lineEndWord_eq h.2, hi]
  · rfl

/-- Whether there is only whitespace from `i` on. -/
def blankFrom (a : @& ByteArray) (i : Nat) : Bool :=
  if h : i < a.size then if isWs a[i] then blankFrom a (i + 1) else false else true
termination_by a.size - i

namespace Line

/-- A byte order mark is skipped at the beginning of the first line only. -/
def options (o : ReadOptions) (number : Nat) : ReadOptions := if number = 1 then o else { o with skipBom := false }

/-- Whether a line is skipped: it has only whitespace and is not over the limit. -/
def skipped (o : ReadOptions) (line : ByteArray) : Bool :=
  let i := if o.skipBom && line.extract 0 3 == bom then 3 else 0
  (Reading.tooLong? o (line.size - i)).isNone && blankFrom line i

/-- What `Doc.parseBytes` gives for the line `number`, with this number in the positions. -/
def place (number : Nat) : Except ParseError Doc → Except ParseError Doc
  | .ok d => .ok { d with above := number - 1 }
  | .error e => .error { e with pos.line := number - 1 + e.pos.line }

/-- What a line gives. -/
def result? (o : ReadOptions) (number : Nat) (line : ByteArray) : Option (Nat × Except ParseError Doc) :=
  let o := options o number
  if skipped o line then none else some (number, place number (Doc.parseBytes line o))

def put (out : Array (Nat × Except ParseError Doc)) : Option (Nat × Except ParseError Doc) → Array (Nat × Except ParseError Doc)
  | some r => out.push r
  | none => out

/-- `a ++ b`. If `a` is empty this is `b` itself, so a line that lies inside one piece takes no more space than it needs. A line from
several pieces is appended, which reserves more. -/
@[inline] def join (a b : ByteArray) : ByteArray := if a.size = 0 then b else a ++ b

/-- `line` and the bytes of `piece` from `i` to `j`. Of a line over the limit only the first bytes are kept: as many as decide
the error, also if there is a byte order mark. -/
def extend (o : ReadOptions) (line piece : ByteArray) (i j : Nat) : ByteArray :=
  match o.limits.maxBytes with
  | none => join line (piece.extract i j)
  | some n =>
    let room := n + 4 - line.size
    join line (piece.extract i (min j (i + room)))

end Line

end Internal

open Internal

/-- A text in lines of which the pieces so far have been read. -/
structure LineReader where
  /-- the options for each line -/
  options : ReadOptions
  /-- of the line that is being read, from 1 -/
  number : Nat
  /-- what has been read of it -/
  line : ByteArray
attribute [json_internal] JsonLib.LineReader.line JsonLib.LineReader.mk JsonLib.LineReader.number JsonLib.LineReader.options

namespace LineReader

/-- Nothing has been read yet. The limits are for each line. -/
def start (o : ReadOptions := {}) : LineReader := ⟨o, 1, .empty⟩

/-- `piece` from `i` on; the results are put after `out`. -/
@[json_internal] def feedFrom (o : ReadOptions) (piece : ByteArray) (i number : Nat) (line : ByteArray)
    (out : Array (Nat × Except ParseError Doc)) : Array (Nat × Except ParseError Doc) × LineReader :=
  let j := lineEnd piece i
  let line := Line.extend o line piece i j
  if h : j < piece.size then
    have : piece.size - (j + 1) < piece.size - i := by have := le_lineEnd piece i; omega
    feedFrom o piece (j + 1) (number + 1) .empty (Line.put out (Line.result? o number line))
  else (out, ⟨o, number, line⟩)
termination_by piece.size - i

/-- Read the next piece. This gives the lines that end in it, each with its number, from 1, and its document or its error. An
error ends only its line. The positions, also those of errors of decoding, have this number as their line; `offset` is counted from
the beginning of the line.

A line that is longer than `maxBytes` is reported at its end, but no more than `maxBytes + 4` bytes of it are kept. Do not
use a reader again after it has been fed: the bytes of the line would be copied. -/
def feed : LineReader → ByteArray → Array (Nat × Except ParseError Doc) × LineReader
  | ⟨o, number, line⟩, piece => feedFrom o piece 0 number line #[]

/-- `feedFrom`, but each result goes to `f` as soon as its line has ended, and is not kept (`foldFrom_eq` in `JsonLibVerif`). -/
@[json_internal, specialize] def foldFrom {m : Type → Type} [Monad m] {β : Type} (f : β → Nat → Except ParseError Doc → m β) (o : ReadOptions)
    (piece : ByteArray) (i number : Nat) (line : ByteArray) (acc : β) : m (β × LineReader) :=
  let j := lineEnd piece i
  let line := Line.extend o line piece i j
  if h : j < piece.size then
    have : piece.size - (j + 1) < piece.size - i := by have := le_lineEnd piece i; omega
    match Line.result? o number line with
    | some (n, r) => do foldFrom f o piece (j + 1) (number + 1) .empty (← f acc n r)
    | none => foldFrom f o piece (j + 1) (number + 1) .empty acc
  else pure (acc, ⟨o, number, line⟩)
termination_by piece.size - i

/-- `feed`, with each result given to `f`. -/
@[json_internal, inline] def foldPiece {m : Type → Type} [Monad m] {β : Type} (f : β → Nat → Except ParseError Doc → m β) :
    LineReader → ByteArray → β → m (β × LineReader)
  | ⟨o, number, line⟩, piece, acc => foldFrom f o piece 0 number line acc

/-- The text is complete. This gives the last line, if it did not end in 0x0A and is not only whitespace. -/
def finish (r : LineReader) : Option (Nat × Except ParseError Doc) := Line.result? r.options r.number r.line

/-- Feed the pieces, then finish; the results are put after `out`. -/
@[json_internal] def readFrom (r : LineReader) (out : Array (Nat × Except ParseError Doc)) : List ByteArray → Array (Nat × Except ParseError Doc)
  | [] => out ++ r.finish.toArray
  | p :: ps => let (rs, r) := r.feed p; readFrom r (out ++ rs) ps

/-- Read all lines of a text from its pieces. -/
def read (pieces : List ByteArray) (o : ReadOptions := {}) : Array (Nat × Except ParseError Doc) :=
  readFrom (start o) #[] pieces

end LineReader

/-- The next piece of a stream: up to the end of the line, or 64 KB. `read` with a larger number would wait until as many bytes have
arrived; `getLine` would replace bytes that are not UTF-8. -/
partial def Internal.readLinePiece (h : IO.FS.Stream) (piece : ByteArray := .empty) : IO ByteArray := do
  let b ← h.read 1
  if b.isEmpty then return piece
  let piece := piece.push b[0]!
  if b[0]! = 0x0A || 65536 ≤ piece.size then return piece
  readLinePiece h piece

/-- Read JSON Lines from a stream to its end, and go through them with `f`, which gets the number of each line, from 1, and its
document or its error. Each line is given to `f` as soon as its end has arrived, so that a program at the other end of the stream
can wait for an answer before it goes on. Only one line is in memory, and of a line over the limit `maxBytes` no more than this limit and
64 KB.

By default every byte is asked for alone, which is slow. `blocks := true` reads 64 KB at a time, at 8 to 10 times the speed for
lines of 100 bytes or more; but from a stream that stays open a line may then come only when 64 KB have arrived. For a file there is
`Doc.foldLinesOfFile`.

To stop early, `f` can throw an error. `f` should not read from `h` itself: the lines it takes are not counted, and with `blocks := true`
it gets what stands behind the block. -/
partial def Doc.foldLines {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) (blocks : Bool := false) : IO β :=
  go (.start o) init
where
  /-- The rest of the stream. -/
  go (r : LineReader) (acc : β) : IO β := do
    let piece ← if blocks then h.read 65536 else readLinePiece h
    if piece.isEmpty then
      match r.finish with
      | some (n, l) => f acc n l
      | none => return acc
    else
      let (acc, r) ← r.foldPiece f piece acc
      go r acc
attribute [json_internal] JsonLib.Doc.foldLines.go

/-- Read JSON Lines from the ordinary file `path`, and go through them with `f`, as `Doc.foldLines` does, in blocks of 64 KB. One
block and one line are in memory, and the document of this line. If the file cannot be opened, or an error occurs while it is read, this is an error in `IO`;
`f` has then had the lines that ended before. -/
def Doc.foldLinesOfFile {β : Type} (path : System.FilePath) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) : IO β :=
  IO.FS.withFile path .read fun h => foldLines (.ofHandle h) f init o (blocks := true)

end JsonLib
