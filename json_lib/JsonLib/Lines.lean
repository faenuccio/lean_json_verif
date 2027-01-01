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

/-! ### Typed lines

Each line is decoded as `Line.decode` decodes its document. Where the line lies inside one piece and the options allow it, the
reader from the text of the instance reads the line in place, with no copy and no index (`Line.decodeIn?_fast`). -/

namespace Line

/-- What decoding makes of the result of a line: its parse error, or the value of its document, or the error of decoding, with
the line of the whole text in its position, as `Doc.decode?` gives it. -/
def decode (α : Type) [FromJson α] : Except ParseError Doc → Except ReadError α
  | .error e => .error (.parse e)
  | .ok d => match d.decode? α with
    | .ok x => .ok x
    | .error e => .error (.decode e)

/-- What the line `number` gives, decoded, of which `line` has been read and the bytes of `piece` from `i` to `j` follow. -/
def decodeIn? (α : Type) [FromJson α] (o : ReadOptions) (number : Nat) (line piece : ByteArray) (i j : Nat) :
    Option (Nat × Except ReadError α) :=
  (result? o number (extend o line piece i j)).map fun r => (r.1, decode α r.2)

/-- `decodeIn?`, as it is compiled: if the line lies inside `piece` and is not blank, and the options allow it (`sliceFits`),
the reader from the text reads it in place; where it does not read the whole line, the line is copied and read by way of the
index. `sliceFits` asks for no byte order mark to skip, so that the options of the line are `o` (`options_of_fits`), and no copy
of them is made for each line. -/
def decodeInFast? (α : Type) [inst : FromJson α] (o : ReadOptions) (number : Nat) (line piece : ByteArray) (i j : Nat) :
    Option (Nat × Except ReadError α) :=
  if line.size == 0 && sliceFits piece i j o && decide ((skipWs piece i.toUSize).toNat < j) then
    match inst.fromText.text o piece i.toUSize with
    | .ok x e => if e.toNat ≤ j && j ≤ (skipWs piece e).toNat then some (number, .ok x) else decodeIn? α o number line piece i j
    | .fail => decodeIn? α o number line piece i j
  else decodeIn? α o number line piece i j

theorem options_limits_tl (o : ReadOptions) (k : Nat) : (options o k).limits = o.limits := by
  unfold options; split <;> rfl

theorem options_of_fits {piece : ByteArray} {i j : Nat} {o : ReadOptions} (h : sliceFits piece i j o = true) (k : Nat) :
    options o k = o := by
  simp only [sliceFits, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hb : o.skipBom = false := h.1.1.1.2
  unfold options; split
  · rfl
  · rcases o with ⟨_, _, _, _, _⟩; simp only at hb; subst hb; rfl

theorem skipWs_end_tl (a : ByteArray) (i : USize) (h : skipWs a i < a.usize) :
    isWs (a.uget (skipWs a i) (lt_size h)) = false := by
  fun_induction skipWs a i with
  | case1 i h' hb ih => exact ih h
  | case2 i h' hb => simpa using hb
  | case3 i h' => exact absurd h h'

theorem blankFrom_ws {a : ByteArray} {m : Nat} : blankFrom a m = true → ∀ t, m ≤ t → (h : t < a.size) → isWs a[t] = true := by
  fun_induction blankFrom a m with
  | case1 m h1 hw ih =>
    intro hb t ht h
    by_cases e : t = m
    · subst e; exact hw
    · exact ih hb t (by omega) h
  | case2 m h1 hw => intro hb; cases hb
  | case3 m h1 => intro _ t ht h; omega

/-- Where the reader from the text reads the line in place, `decodeIn?` gives its value. -/
theorem decodeIn?_of_text {α : Type} [inst : FromJson α] {o : ReadOptions} {number : Nat} {line piece : ByteArray} {i j : Nat}
    {x : α} {e : USize} (hl : line.size = 0) (hf : sliceFits piece i j (options o number) = true)
    (hk : (skipWs piece i.toUSize).toNat < j) (h : inst.fromText.text (options o number) piece i.toUSize = .ok x e)
    (he : e.toNat ≤ j) (hw : j ≤ (skipWs piece e).toNat) :
    decodeIn? α o number line piece i j = some (number, .ok x) := by
  obtain ⟨h', hend⟩ := text_of_slice hf h he hw
  obtain ⟨d, hp, hr⟩ := parseBytes_of_text_above inst.fromText.law (directFits_of_sliceFits hf) h' hend
  have hsf := hf
  simp only [sliceFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', options_limits_tl,
    Option.isNone_iff_eq_none] at hsf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, -⟩, -⟩, -⟩, -⟩, -⟩, hbom⟩, hs⟩, h1⟩, h2⟩ := hsf
  have hx : extend o line piece i j = piece.extract i j := by
    simp only [extend, hm, join, hl, ite_true]
  have hi : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
  have hblank : blankFrom (piece.extract i j) 0 = false := by
    rcases hbl : blankFrom (piece.extract i j) 0 with _ | _
    · rfl
    · exfalso
      have hle := le_skipWs piece i.toUSize
      rw [hi] at hle
      have hus : piece.usize.toNat = piece.size := by simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs]
      have hkl : skipWs piece i.toUSize < piece.usize := by
        rw [USize.lt_iff_toNat_lt, hus]; omega
      have := blankFrom_ws hbl ((skipWs piece i.toUSize).toNat - i) (Nat.zero_le _)
        (by simp only [ByteArray.size_extract]; omega)
      rw [ByteArray.getElem_extract] at this
      have hend2 := skipWs_end_tl piece i.toUSize hkl
      rw [uget_eq_tw hkl] at hend2
      simp only [show i + ((skipWs piece i.toUSize).toNat - i) = (skipWs piece i.toUSize).toNat by omega] at this
      rw [this] at hend2; cases hend2
  have hsk : skipped (options o number) (piece.extract i j) = false := by
    simp only [skipped, hbom, Bool.false_and, Bool.false_eq_true, ite_false, hblank, Bool.and_false]
  have hr' := hr (number - 1)
  simp only [decodeIn?, hx, result?, hsk, Bool.false_eq_true, ite_false, hp, place, Option.map_some, decode, Doc.decode?,
    Doc.Node.decode?]
  rw [hr']

@[csimp] theorem decodeIn?_fast : @decodeIn? = @decodeInFast? := by
  funext α inst o number line piece i j
  simp only [decodeInFast?]
  split
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hl, hf⟩, hk⟩ := hc
    have ho := options_of_fits hf number
    split
    · next x e h =>
      split
      · next hc2 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
        rw [← ho] at hf h
        exact decodeIn?_of_text hl hf hk h hc2.1 hc2.2
      · rfl
    · rfl
  · rfl

end Line

/-- `readRange`, with each line decoded (`Line.decode`). -/
def readRangeAs (α : Type) [FromJson α] {β : Type} (f : Nat → Except ReadError α → β) (o : ReadOptions) (a : @& ByteArray)
    (e i number : Nat) (out : Array β) : Array β :=
  if h : i < e then
    let j := min (lineEnd a i) e
    have : e - (j + 1) < e - i := by have := le_lineEnd a i; omega
    let out := match Line.decodeIn? α o number .empty a i j with
      | some (n, r) => out.push (f n r)
      | none => out
    readRangeAs α f o a e (j + 1) (number + 1) out
  else out
termination_by e - i

theorem readRangeAs_eq (α : Type) [FromJson α] {β : Type} (f : Nat → Except ReadError α → β) (o : ReadOptions) (a : ByteArray)
    (e i number : Nat) (out : Array β) :
    readRangeAs α f o a e i number out = readRange (fun n r => f n (Line.decode α r)) o a e i number out := by
  fun_induction readRangeAs α f o a e i number out with
  | case1 i number out h j _ out' ih =>
    rw [ih, readRange.eq_1 _ _ _ e i, dite_eq_left h]
    simp only [out', j, Line.decodeIn?]
    cases Line.result? o number (Line.extend o .empty a i (min (lineEnd a i) e)) <;> rfl
  | case2 i number out h => rw [readRange.eq_1 _ _ _ e i, dite_eq_right h]

/-- `readTasks`, with each line decoded. -/
def readTasksAs (α : Type) [FromJson α] {β : Type} (f : Nat → Except ReadError α → β) (o : ReadOptions) (a : ByteArray) :
    List (Nat × Nat) → List Nat → Nat → List (Task (Array β))
  | (i, e) :: ps, c :: cs, number =>
    Task.spawn (prio := .dedicated) (fun _ => readRangeAs α f (copyOptions o) a e i number #[]) ::
      readTasksAs α f o a ps cs (number + c)
  | (i, e) :: _, [], number => [Task.spawn (prio := .dedicated) fun _ => readRangeAs α f (copyOptions o) a e i number #[]]
  | [], _, _ => []

theorem readTasksAs_eq (α : Type) [FromJson α] {β : Type} (f : Nat → Except ReadError α → β) (o : ReadOptions) (a : ByteArray) :
    ∀ ps cs number, readTasksAs α f o a ps cs number = readTasks (fun n r => f n (Line.decode α r)) o a ps cs number
  | (i, e) :: ps, c :: cs, number => by
    rw [readTasksAs, readTasks, readRangeAs_eq, readTasksAs_eq α f o a ps cs (number + c)]
  | (i, e) :: _, [], number => by rw [readTasksAs, readTasks, readRangeAs_eq]
  | [], _, _ => by rw [readTasksAs, readTasks]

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

/-- Return the result for the final unterminated line, if any. Whitespace-only lines within `maxBytes` are skipped. -/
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

/-! ### Typed lines -/

/-- `foldFrom`, with each line decoded (`Line.decode`); a line that lies inside `piece` is read in place where it can be
(`Line.decodeIn?`). It gives what `foldFrom` gives for `f` after `Line.decode` (`foldFromAs_eq`). -/
@[json_internal, specialize] def foldFromAs (α : Type) [FromJson α] {m : Type → Type} [Monad m] {β : Type}
    (f : β → Nat → Except ReadError α → m β) (o : ReadOptions) (piece : ByteArray) (i number : Nat) (line : ByteArray)
    (acc : β) : m (β × LineReader) :=
  let j := lineEnd piece i
  if h : j < piece.size then
    have : piece.size - (j + 1) < piece.size - i := by have := le_lineEnd piece i; omega
    match Line.decodeIn? α o number line piece i j with
    | some (n, r) => do foldFromAs α f o piece (j + 1) (number + 1) .empty (← f acc n r)
    | none => foldFromAs α f o piece (j + 1) (number + 1) .empty acc
  else pure (acc, ⟨o, number, Line.extend o line piece i j⟩)
termination_by piece.size - i

@[json_internal] theorem foldFromAs_eq (α : Type) [FromJson α] {m : Type → Type} [Monad m] {β : Type}
    (f : β → Nat → Except ReadError α → m β) (o : ReadOptions) (piece : ByteArray) (i number : Nat) (line : ByteArray)
    (acc : β) :
    foldFromAs α f o piece i number line acc = foldFrom (fun acc n r => f acc n (Line.decode α r)) o piece i number line
        acc := by
  fun_induction foldFromAs α f o piece i number line acc with
  | case1 i number line acc j h _ n r hr ih =>
    rw [foldFrom.eq_1 _ _ _ i, dite_eq_left h]
    simp only [Line.decodeIn?, Option.map_eq_some_iff] at hr
    obtain ⟨⟨n', r'⟩, hr', he⟩ := hr
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [j] at ih ⊢
    rw [hr']
    simp only [ih]
  | case2 i number line acc j h _ hr ih =>
    rw [foldFrom.eq_1 _ _ _ i, dite_eq_left h]
    simp only [Line.decodeIn?, Option.map_eq_none_iff] at hr
    simp only [j] at ih ⊢
    rw [hr]
    exact ih
  | case3 i number line acc j h => rw [foldFrom.eq_1 _ _ _ i, dite_eq_right h]

/-- `foldPiece`, with each line decoded. -/
@[json_internal, inline] def foldPieceAs (α : Type) [FromJson α] {m : Type → Type} [Monad m] {β : Type}
    (f : β → Nat → Except ReadError α → m β) : LineReader → ByteArray → β → m (β × LineReader)
  | ⟨o, number, line⟩, piece, acc => foldFromAs α f o piece 0 number line acc

/-- `foldSource`, with each line decoded (`foldSourceAs_eq`). -/
@[json_internal, specialize] def foldSourceAs (α : Type) [FromJson α] {m n : Type → Type} [Monad m] [Monad n] [MonadLiftT n m]
    {β : Type}
    (next : m ByteArray) (f : β → Nat → Except ReadError α → n β) (r : LineReader) (acc : β) : m β :=
  haveI : Nonempty β := ⟨acc⟩
  repeatM (a := (r, acc)) fun (r, acc) => do
    let piece ← next
    if piece.isEmpty then
      match r.finish with
      | some (k, l) => return .inr (← liftM (f acc k (Line.decode α l)))
      | none => return .inr acc
    else
      let (acc, r) ← liftM (r.foldPieceAs α f piece acc)
      return .inl (r, acc)

@[json_internal] theorem foldSourceAs_eq (α : Type) [FromJson α] {m n : Type → Type} [Monad m] [Monad n] [MonadLiftT n m]
    {β : Type}
    (next : m ByteArray) (f : β → Nat → Except ReadError α → n β) (r : LineReader) (acc : β) :
    foldSourceAs α next f r acc = foldSource next (fun acc k l => f acc k (Line.decode α l)) r acc := by
  have e : ∀ (r : LineReader) piece (acc : β), r.foldPieceAs α f piece acc =
      r.foldPiece (fun acc k l => f acc k (Line.decode α l)) piece acc := by
    intro r piece acc; rcases r with ⟨o, number, line⟩; exact foldFromAs_eq α f o piece 0 number line acc
  unfold foldSourceAs foldSource
  simp only [e]

end LineReader

/-- The next piece of a stream: up to the end of the line, or 64 KB. `read` with a larger number would wait until as many bytes have
arrived; `getLine` would replace bytes that are not UTF-8. -/
partial def Internal.readLinePiece (h : IO.FS.Stream) (piece : ByteArray := .empty) : IO ByteArray := do
  let b ← h.read 1
  if b.isEmpty then return piece
  let piece := piece.push b[0]!
  if b[0]! = 0x0A || 65536 ≤ piece.size then return piece
  readLinePiece h piece

/-- Fold over JSON Lines. `f` receives the line number, starting at 1, and either a document or a parse error.
`maxBytes` applies to each line. Errors affect only that line, and their byte offsets are relative to its start.
Whitespace-only lines within the limit are skipped. The reader keeps the current line and input chunk: of a line over
`maxBytes`, no more than this limit and 64 KB are held. The callback can retain additional data.

By default the reader delivers a line as soon as its end arrives. Use `blocks := true` for higher throughput when
delivery can wait for a 64 KiB read. Use `Doc.foldLinesOfFile` for files. The callback can stop by throwing an error.
It should leave reads from `h` to the fold. -/
def Doc.foldLines {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) (blocks : Bool := false) : IO β :=
  LineReader.foldSource (if blocks then h.read 65536 else readLinePiece h) f (.start o) init

/-- Read JSON Lines from the ordinary file `path`, and go through them with `f`, as `Doc.foldLines` does, in blocks of 64 KB. One
block and one line are in memory, and the document of this line. If the file cannot be opened, or an error occurs while it is read, this is an error in `IO`;
`f` has then had the lines that ended before. -/
def Doc.foldLinesOfFile {β : Type} (path : System.FilePath) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions := {}) : IO β :=
  IO.FS.withFile path .read fun h => foldLines (.ofHandle h) f init o (blocks := true)

/-! ## Typed JSON Lines -/

/-- Fold over JSON Lines, with the value of type `α` of each line: `f` receives the line number, from 1, and the value or the
error of the line, as `Doc.foldLines` and then `Doc.decode?` give them (`Internal.Line.decode`): a parse error, or an error of
decoding, has this number as the line of its position, and its offset is counted from the beginning of the line. A line that
lies inside one read is read in place, with no copy and no index, where the options allow it and the reader from the text of the
instance reads the whole line; otherwise it is read as `Doc.foldLines` reads it. The other remarks of `Doc.foldLines` hold. -/
def foldLines (α : Type) [FromJson α] {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ReadError α → IO β) (init : β)
    (o : ReadOptions := {}) (blocks : Bool := false) : IO β :=
  Doc.foldLines h (fun acc k r => f acc k (Line.decode α r)) init o blocks

/-- Internal, not part of the interface, and may change: `foldLines`, as it is compiled. -/
def Internal.foldLinesFast (α : Type) [FromJson α] {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ReadError α → IO β)
    (init : β) (o : ReadOptions := {}) (blocks : Bool := false) : IO β :=
  LineReader.foldSourceAs α (if blocks then h.read 65536 else readLinePiece h) f (.start o) init

@[csimp] theorem Internal.foldLines_fast : @foldLines = @Internal.foldLinesFast := by
  funext α inst β h f init o blocks
  rw [foldLines, Internal.foldLinesFast, LineReader.foldSourceAs_eq]
  rfl

/-- Read JSON Lines from the ordinary file `path`, with the value of type `α` of each line, as `foldLines` does, in blocks of 64
KB. It gives what `Doc.foldLinesOfFile` and then `Doc.decode?` give. -/
def foldLinesOfFile (α : Type) [FromJson α] {β : Type} (path : System.FilePath) (f : β → Nat → Except ReadError α → IO β)
    (init : β) (o : ReadOptions := {}) : IO β :=
  IO.FS.withFile path .read fun h => foldLines α (.ofHandle h) f init o (blocks := true)

/-- Read all lines of a text with up to `tasks` tasks at once, as `LineReader.readParallel` does, and apply `f` to the number
and the value of type `α` of each line, or its error, as `Doc.decode?` gives it. `tasks := 1` reads with no task. Each line is
read in place where the options allow it and the reader from the text of the instance reads the whole line; otherwise it is
copied and read by way of the index. The remarks of `LineReader.readParallel` on what `f` keeps and captures hold. -/
def readLinesParallel (α : Type) [FromJson α] {β : Type} (a : ByteArray) (f : Nat → Except ReadError α → β)
    (o : ReadOptions := {}) (tasks : Nat := 8) : Array β :=
  LineReader.readParallel a (fun k r => f k (Line.decode α r)) o tasks

/-- Internal, not part of the interface, and may change: `readLinesParallel`, as it is compiled. -/
def Internal.readLinesParallelFast (α : Type) [FromJson α] {β : Type} (a : ByteArray) (f : Nat → Except ReadError α → β)
    (o : ReadOptions := {}) (tasks : Nat := 8) : Array β :=
  let tasks := min tasks (a.size / minPiece)
  if tasks ≤ 1 then readRangeAs α f o a a.size 0 1 #[]
  else
    let ps := cuts a (a.size / tasks) 0
    let counts := ps.dropLast.map fun (i, e) => Task.spawn (prio := .dedicated) fun _ => newlines a e i 0
    let rs := readTasksAs α f o a ps (counts.map Task.get) 1
    rs.foldl (fun out t => out ++ t.get) #[]

@[csimp] theorem Internal.readLinesParallel_fast : @readLinesParallel = @Internal.readLinesParallelFast := by
  funext α inst β a f o tasks
  simp only [readLinesParallel, LineReader.readParallel, Internal.readLinesParallelFast, readRangeAs_eq, readTasksAs_eq]

end JsonLib
