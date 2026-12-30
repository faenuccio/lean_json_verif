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

/-! ### Several tasks

The text is cut after a byte 0x0A into pieces of about the same size; each piece is read by a task of its own, and the results are
put one after the other. First a task for each piece counts its lines, so that each piece knows the number of its first line.

Each task has a thread of its own (`.dedicated`). In the pool of Lean v4.37.0 a worker that has become idle is counted as idle until it
takes the next task, so that tasks spawned one after the other may all go to the same worker, if the program has run a task before. -/

/-- What `f` makes of the lines from `i` to `e`, the first with the number `number`, after `out`. A line ends at 0x0A or at `e`.
The last line of a piece is empty if `e` follows 0x0A, and an empty line gives nothing. -/
def readRange {β : Type} (f : Nat → Except ParseError Doc → β) (o : ReadOptions) (a : @& ByteArray) (e i number : Nat)
    (out : Array β) : Array β :=
  if h : i < e then
    let j := min (lineEnd a i) e
    have : e - (j + 1) < e - i := by have := le_lineEnd a i; omega
    let out := match Line.result? o number (Line.extend o .empty a i j) with
      | some (n, r) => out.push (f n r)
      | none => out
    readRange f o a e (j + 1) (number + 1) out
  else out
termination_by e - i

/-- The number of bytes 0x0A from `i` to `e`, after `n`, if `e` is the end of the text or follows 0x0A. -/
def newlines (a : @& ByteArray) (e i n : Nat) : Nat :=
  if i < e then
    let j := lineEnd a i
    if h : j < e then
      have : e - (j + 1) < e - i := by have := le_lineEnd a i; omega
      newlines a e (j + 1) (n + 1)
    else n
  else n
termination_by e - i

/-- The pieces from `i` on, as pairs of their beginning and end: each but the last has at least `step` bytes (one if `step` is 0),
and ends after the 0x0A at or after byte `i + step - 1`. A piece whose last bytes end a line thus takes no further line. -/
def cuts (a : @& ByteArray) (step i : Nat) : List (Nat × Nat) :=
  if i + step < a.size then
    if h : lineEnd a (i + (step - 1)) + 1 < a.size then
      have : a.size - (lineEnd a (i + (step - 1)) + 1) < a.size - i := by have := le_lineEnd a (i + (step - 1)); omega
      (i, lineEnd a (i + (step - 1)) + 1) :: cuts a step (lineEnd a (i + (step - 1)) + 1)
    else [(i, a.size)]
  else [(i, a.size)]
termination_by a.size - i

/-- A copy of `o` that shares no object with it. A task reads with a copy of its own: the reference counts of objects that several
threads share are changed by atomic instructions, and threads that change the same one wait for each other, on every line.
(`n + 1 - 1`: a new value, which the compiler does not replace by the old one.) A field added to `ReadOptions` that is an object
would be shared again without notice; `copyOptions_eq` in `JsonLibVerif` then no longer builds, so this function has to be changed
with it. -/
def copyOptions (o : ReadOptions) : ReadOptions :=
  let copy : Option Nat → Option Nat := fun | some n => some (n + 1 - 1) | none => none
  { o with
    limits := { maxBytes := copy o.limits.maxBytes, maxDepth := copy o.limits.maxDepth, maxDigits := copy o.limits.maxDigits,
                maxStringLength := copy o.limits.maxStringLength }
    maxZeros := copy o.maxZeros }

/-- A task for each piece, which reads it; `counts` are the numbers of lines that end in the pieces. -/
def readTasks {β : Type} (f : Nat → Except ParseError Doc → β) (o : ReadOptions) (a : ByteArray) :
    List (Nat × Nat) → List Nat → Nat → List (Task (Array β))
  | (i, e) :: ps, c :: cs, number =>
    Task.spawn (prio := .dedicated) (fun _ => readRange f (copyOptions o) a e i number #[]) :: readTasks f o a ps cs (number + c)
  | (i, e) :: _, [], number => [Task.spawn (prio := .dedicated) fun _ => readRange f (copyOptions o) a e i number #[]]
  | [], _, _ => []

/-- Texts shorter than this, in bytes for each task, are read by one task. -/
def minPiece : Nat := 1 <<< 18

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

/-- Read all lines of a text with up to `tasks` tasks at once, which run on several cores, and apply `f` to the number and the
result of each line. This gives the same as `(read [a] o).map fun (n, r) => f n r` (`readParallel_eq` in `JsonLibVerif`): the text
is cut only after a byte 0x0A, the lines keep their numbers, and the results their order. `f` runs in the tasks, so work done there,
such as decoding the documents, is shared out too. `Prod.mk` keeps the pairs, but what tasks give is shared by threads, so going
through many documents afterwards is slower than through those of `read`: let `f` keep only what is needed. For the same reason,
objects that `f` captures, such as an array made at run time, are shared by all tasks, and changing their reference counts in each
line makes the tasks wait for each other: from captured objects read only numbers and other scalars, or copy them inside `f`.

Each piece but the last has at least 256 KB, so a text shorter than 512 KB is read without a task. Each piece has an operating
system thread of its own while it is read, and so does the count of its lines; the number of pieces is limited by `tasks` and by
the size, not by the number of cores, and calls at the same time each start their own. Memory grows with the number of tasks, as
the lines being read at the same time each need theirs (100 MB of short lines: 239 MB with 8 tasks, 349 MB with 64). -/
def readParallel {β : Type} (a : ByteArray) (f : Nat → Except ParseError Doc → β) (o : ReadOptions := {}) (tasks : Nat := 8) :
    Array β :=
  let tasks := min tasks (a.size / minPiece)
  if tasks ≤ 1 then readRange f o a a.size 0 1 #[]
  else
    let ps := cuts a (a.size / tasks) 0
    let counts := ps.dropLast.map fun (i, e) => Task.spawn (prio := .dedicated) fun _ => newlines a e i 0
    let rs := readTasks f o a ps (counts.map Task.get) 1
    rs.foldl (fun out t => out ++ t.get) #[]

/-- The lines of the pieces that `next` gives, one after the other, until it gives an empty piece, which ends the text; each line
goes to `f` as soon as its end has arrived. This is the loop of `Doc.foldLines`, for any monad `m`; `f` runs in a monad `n` that
`m` lifts, such as `m` itself. With the pieces of a list, if no piece in it is empty, `f` gets what `read` gives for this list, in
order. If `next` never gives an empty piece, the loop does not end. -/
@[specialize] def foldSource {m n : Type → Type} [Monad m] [Monad n] [MonadLiftT n m] {β : Type} (next : m ByteArray)
    (f : β → Nat → Except ParseError Doc → n β) (r : LineReader) (acc : β) : m β :=
  haveI : Nonempty β := ⟨acc⟩
  repeatM (a := (r, acc)) fun (r, acc) => do
    let piece ← next
    if piece.isEmpty then
      match r.finish with
      | some (k, l) => return .inr (← liftM (f acc k l))
      | none => return .inr acc
    else
      let (acc, r) ← liftM (r.foldPiece f piece acc)
      return .inl (r, acc)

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
def Doc.foldLines {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) (blocks : Bool := false) : IO β :=
  LineReader.foldSource (if blocks then h.read 65536 else readLinePiece h) f (.start o) init

/-- Read JSON Lines from the ordinary file `path`, and go through them with `f`, as `Doc.foldLines` does, in blocks of 64 KB. One
block and one line are in memory, and the document of this line. If the file cannot be opened, or an error occurs while it is read, this is an error in `IO`;
`f` has then had the lines that ended before. -/
def Doc.foldLinesOfFile {β : Type} (path : System.FilePath) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) : IO β :=
  IO.FS.withFile path .read fun h => foldLines (.ofHandle h) f init o (blocks := true)

end JsonLib
