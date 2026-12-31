/-
# One array, element by element

`ArrayReader` reads a text that is, or holds, one large array, in pieces cut anywhere, and gives each element to a function as soon
as its end has been seen, as a value of a type with `FromJson` (`Json` for trees). Only one element is in memory, with the piece that
is being read, so a text much larger than the memory can be read, as long as each element is small.

The array is either the text itself (`ArrayAt.root`), or the value of one member of the text, which is then an object
(`ArrayAt.member`), such as `features` in a GeoJSON FeatureCollection. The other members of that object are kept, up to a limit, and
given at the end, as `repeatedNames` says.

How it works: the bytes of an element are found first, by a scan that follows only strings and brackets; then the element is read
alone by `fromBytes?`, which checks it completely. What lies between the elements, and around the array, is checked byte by byte.
So the text is checked as completely as by `Doc.parseBytes`, and an error has the position it has there; but an error is found where
it stands, and the elements before it have already been given to the function. The reading is complete only when the end of the
text has been seen (`StreamEnd.complete`). See `docs/proposals/streaming.md` for the contract.

Lines and columns are not counted while the text is read: the reader keeps them for the start of the piece only, and counts them in
the piece when a position is needed, and once at the end of each piece.
-/
module

public import JsonLib.FromJson
public import JsonLib.Json
public import JsonLib.Lines
public import Std.Data.TreeMap

@[expose] public section

namespace JsonLib

/-- Which array of a text is read element by element. -/
inductive ArrayAt where
  /-- the text, which is an array -/
  | root
  /-- the value of the member with this name of the text, which is an object; the name must stand there exactly once -/
  | member (name : String)
  deriving DecidableEq, Repr

/-- How an array is read element by element. -/
structure StreamOptions where
  /-- Which array. -/
  target : ArrayAt := .root
  /-- The options for each element, and for the other members. `maxBytes` and `maxDepth` are for the whole text: the array, and the
  object around it, count in the depth. -/
  read : ReadOptions := {}
  /-- The greatest size of an element, in bytes, from its first byte to its last. -/
  maxElementBytes : Nat := 1 <<< 24
  /-- The greatest size of the other members of the object together, in bytes: their names with the quotes, and their values. -/
  maxOtherBytes : Nat := 1 <<< 20
  deriving DecidableEq, Repr

/-- Why an array could not be read. -/
inductive StreamError where
  /-- The text is not JSON, or it is over a limit of `ReadOptions`, or an option refuses it. -/
  | parse (e : ParseError)
  /-- An element, or another member, is not what was asked for. The path starts at the root of the text. -/
  | decode (e : DecodeError)
  /-- The element with this number, from 0, which starts at `pos`, is longer than `maxElementBytes`. -/
  | elementTooLarge (index : Nat) (pos : Position) (bound : Nat)
  /-- The other members of the object are longer than `maxOtherBytes` together; `pos` is the first byte beyond the limit. -/
  | otherTooLarge (pos : Position) (bound : Nat)
  /-- The value at `pos` should be the array, and is another value. -/
  | notArray (pos : Position)
  /-- The text should be an object, and is another value. -/
  | notObject (pos : Position)
  /-- The object has no member with this name. -/
  | missingMember (name : String)
  /-- The object has the member with this name a second time; `pos` is that of its name. -/
  | repeatedMember (name : String) (pos : Position)
  deriving DecidableEq, Repr

instance : ToString StreamError where
  toString
    | .parse e => toString e
    | .decode e => toString e
    | .elementTooLarge i p n => s!"line {p.line}, column {p.column}: element {i} is longer than {n} bytes"
    | .otherTooLarge p n => s!"line {p.line}, column {p.column}: the other members are longer than {n} bytes"
    | .notArray p => s!"line {p.line}, column {p.column}: expected an array"
    | .notObject p => s!"line {p.line}, column {p.column}: expected an object"
    | .missingMember n => s!"missing member {n.quote}"
    | .repeatedMember n p => s!"line {p.line}, column {p.column}: repeated member {n.quote}"

/-- How the reading of an array ended. -/
inductive StreamEnd (β : Type) where
  /-- The whole text has been read and checked, up to its end, and the function has had each of the `count` elements. `others` are
  the other members of the object, in their order, as `repeatedNames` keeps them; for `ArrayAt.root` there are none. -/
  | complete (acc : β) (count : Nat) (others : Array (String × Json))
  /-- The function asked to stop at the element `count - 1`. Nothing after it has been read, but for the byte that ends a number,
  so the text has not been checked. -/
  | stopped (acc : β) (count : Nat)

namespace Internal.Stream

set_option linter.missingDocs false

/-! ## Where the reader is -/

/-- The scan of a value: the open arrays and objects (bit `k` of `kinds` for the one at depth `k + 1`, set for an object; kept up to
depth 64), whether it is inside a string, and after `\` there, and whether the value is a number or a literal. For a literal,
`depth` counts its bytes still to come, so that it ends at its last byte; a number ends only at the byte after it. -/
structure Scan where
  depth : Nat
  kinds : UInt64
  str : Bool
  esc : Bool
  scalar : Bool
  deriving DecidableEq, Repr

inductive Phase where
  /-- before the text -/
  | start
  /-- inside a byte order mark, with `rest` bytes to come -/
  | bom (rest : Nat)
  /-- after `{`, after `,` -/
  | objOpen | objNext
  /-- inside a name, after `\` if `esc`; its bytes, from the quote, are in `buf` -/
  | name (esc : Bool)
  | colon
  /-- after `:` -/
  | value
  /-- inside the value of another member; its bytes are in `buf` -/
  | other (s : Scan)
  | objAfter
  /-- after `[`, after `,` in the array -/
  | arrOpen | arrNext
  /-- inside an element; its bytes are in `buf` -/
  | elem (s : Scan)
  | arrAfter
  /-- after the whole value -/
  | after
  deriving DecidableEq, Repr

@[inline] def Phase.isBom : Phase → Bool
  | .bom _ => true
  | _ => false

/-- 1 inside a name, an element or another member, else 0: what the reader does at the same byte goes down. -/
def Phase.rank : Phase → Nat
  | .name _ | .other _ | .elem _ => 1
  | _ => 0

/-- Where a line starts, and how many bytes of it before the mark of the reader continue a character: the column of a byte at
`p ≥ start` on this line, with no byte that continues a character between the mark and `p`, is `p - start - cont + 1`. -/
structure Lines where
  line : Nat
  start : Nat
  cont : Nat
  deriving DecidableEq, Repr

@[inline] def Lines.at (l : Lines) (p : Nat) : Position := ⟨p, l.line, p - l.start - l.cont + 1⟩

/-- The bytes from `i` to `e` that continue a character, after `n`. -/
def conts (a : @& ByteArray) (i e n : Nat) : Nat :=
  if h : i < e ∧ i < a.size then conts a (i + 1) e (if a[i] &&& 0xC0 = 0x80 then n + 1 else n) else n
termination_by a.size - i

/-- `l` after the bytes from `i` to `e` of `a`, whose byte 0 is at `base`. -/
def advance (a : @& ByteArray) (base i e : Nat) (l : Lines) : Lines :=
  if i < e then
    let j := lineEnd a i
    if j < e then advance a base (j + 1) e ⟨l.line + 1, base + j + 1, 0⟩
    else { l with cont := conts a i e l.cont }
  else l
termination_by e - i
decreasing_by have := le_lineEnd a i; omega

end Internal.Stream

open Internal Internal.Stream

set_option linter.missingDocs false in
/-- An array that is being read element by element. Do not use a reader again after it has been fed. -/
structure ArrayReader where
  options : StreamOptions
  phase : Phase
  /-- the bytes of the element, name or other value that is being read, and the position of the first -/
  buf : ByteArray
  bufStart : Nat
  /-- the position of `bufStart`, once its piece has been left -/
  bufPos : Position
  /-- the position of the next byte -/
  pos : Nat
  /-- the lines before `mark`, the start of the piece -/
  mark : Nat
  lines : Lines
  /-- 3 if a byte order mark was skipped -/
  bomBytes : Nat
  /-- the number of elements given so far -/
  count : Nat
  /-- whether the member with the array has been seen, and whether the member being read is it -/
  found : Bool
  isTarget : Bool
  /-- the name of the member being read -/
  current : String
  /-- the other members so far; one that `keepLast` has replaced is `none` -/
  others : Array (Option (String × Json))
  /-- for each name of another member, the place of its kept occurrence in `others` -/
  seen : Std.TreeMap String Nat
  otherBytes : Nat
attribute [json_internal] ArrayReader.mk ArrayReader.phase ArrayReader.buf ArrayReader.bufStart ArrayReader.bufPos
  ArrayReader.pos ArrayReader.mark ArrayReader.lines ArrayReader.bomBytes ArrayReader.count ArrayReader.found ArrayReader.isTarget
  ArrayReader.current ArrayReader.seen ArrayReader.others ArrayReader.otherBytes ArrayReader.options

namespace Internal.Stream

set_option linter.missingDocs false

/-- The bytes that may start a value. -/
@[inline] def isStart (b : UInt8) : Bool :=
  b = 0x22 || b = 0x5B || b = 0x7B || b = 0x2D || isDigit b || b = 0x6E || b = 0x74 || b = 0x66

/-- How deep the array stands: 1 in the text, 2 in a member. -/
def outer (o : StreamOptions) : Nat := match o.target with | .root => 1 | .member _ => 2

/-- The options for an element, or for another member, inside `d` arrays and objects. -/
def valueOptions (o : StreamOptions) (d : Nat) : ReadOptions :=
  { o.read with skipBom := false, limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - d) } }

/-- The limit on the depth leaves no room for `d` arrays and objects. -/
def tooDeep (o : StreamOptions) (d : Nat) : Bool := match o.read.limits.maxDepth with | some m => m < d | none => false

/-- The scan stops: the piece has ended, the value has ended before the byte at `i`, or the byte at `i - 1` cannot stand there. -/
inductive Stop where
  | more | closed | cut
  deriving DecidableEq, Repr, Inhabited

structure ScanOut where
  i : Nat
  depth : Nat
  kinds : UInt64
  str : Bool
  esc : Bool
  stop : Stop
  deriving Inhabited

/-- The bytes that may stand in a number or a literal, and a few more: what ends a number is whitespace or punctuation; a literal
ends at its last byte (see `Scan`). -/
@[inline] def isScalarByte (b : UInt8) : Bool :=
  isDigit b || (0x61 ≤ b && b ≤ 0x7A) || b = 0x2D || b = 0x2B || b = 0x2E || (0x41 ≤ b && b ≤ 0x5A)

/-- From `i` up to `e`: the end of the bytes that may stand in a number or a literal. -/
def scalarEnd (a : @& ByteArray) (e i : USize) : USize :=
  if h : i < e ∧ i < a.usize then
    if isScalarByte (a.uget i (lt_size h.2)) then scalarEnd a e (i + 1) else i
  else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h.2; have := toNat_succ h.2; omega

/-- Inside a string, from `i` up to `e`, after `\` if `esc`: where it ends, after the quote, and `true`; or `e` and whether it is
after `\` there, and `false`. -/
def strScan (a : @& ByteArray) (e i : USize) (esc : Bool) : USize × Bool × Bool :=
  if h : i < e ∧ i < a.usize then
    let b := a.uget i (lt_size h.2)
    if esc then strScan a e (i + 1) false
    else if b = 0x5C then strScan a e (i + 1) true
    else if b = 0x22 then (i + 1, false, true)
    else strScan a e (i + 1) false
  else (i, esc, false)
termination_by a.size - i.toNat
decreasing_by all_goals (have := lt_size h.2; have := toNat_succ h.2; omega)

set_option linter.unusedVariables false in
/-- Scan an array or object from `i` up to `e`, at `depth`, at least 1, not inside a string. A string that ends in the piece is
passed over with `stringEnd`, which checks it as it goes; where it gives up, the string is followed byte by byte. -/
def scanW (a : @& ByteArray) (e : USize) (i depth : USize) (kinds : UInt64) : ScanOut :=
  if h : i < e ∧ i < a.usize then
    let b := a.uget i (lt_size h.2)
    if b = 0x22 then
      match hk : (stringEnd a (i + 1) false / 2).toUSize with
      | j =>
      if hj : stringEnd a (i + 1) false ≠ 0 ∧ stringEnd a (i + 1) false / 2 ≤ e.toNat ∧ i < j then scanW a e j depth kinds
      else
        match strScan a e (i + 1) false with
        | (j, esc, closed) =>
          if hc : closed ∧ i < j then scanW a e j depth kinds
          else ⟨j.toNat, depth.toNat, kinds, true, esc, .more⟩
    else if b = 0x5B || b = 0x7B then
      let kinds := if depth < 64 && b = 0x7B then kinds ||| ((1 : UInt64) <<< depth.toUInt64) else kinds
      scanW a e (i + 1) (depth + 1) kinds
    else if b = 0x5D || b = 0x7D then
      let d := depth - 1
      let isObj := d < 64 && (kinds >>> d.toUInt64) &&& 1 = 1
      if depth = 0 || (d < 64 && isObj != (b = 0x7D)) then ⟨(i + 1).toNat, depth.toNat, kinds, false, false, .cut⟩
      else
        let kinds := if isObj then kinds ^^^ ((1 : UInt64) <<< d.toUInt64) else kinds
        if d = 0 then ⟨(i + 1).toNat, 0, kinds, false, false, .closed⟩
        else scanW a e (i + 1) d kinds
    else scanW a e (i + 1) depth kinds
  else ⟨i.toNat, depth.toNat, kinds, false, false, .more⟩
termination_by a.size - i.toNat
decreasing_by
  all_goals have := lt_size h.2
  · have := USize.lt_iff_toNat_lt.1 hj.2.2; omega
  · have := USize.lt_iff_toNat_lt.1 hc.2; omega
  all_goals (have := toNat_succ h.2; omega)

/-- Go on with the scan `sc` of a value from `i` up to `e`. -/
def scan (a : @& ByteArray) (e : Nat) (sc : Scan) (i : Nat) : ScanOut :=
  let e' := e.toUSize
  if sc.scalar then
    if sc.depth = 0 then
      let j := scalarEnd a e' i.toUSize
      ⟨j.toNat, 0, 0, false, false, if j.toNat < e then .closed else .more⟩
    else
      let j := (scalarEnd a (min e (i + sc.depth)).toUSize i.toUSize).toNat
      if j = i + sc.depth then ⟨j, 0, 0, false, false, .closed⟩
      else ⟨j, sc.depth - (j - i), 0, false, false, if j < e then .closed else .more⟩
  else if sc.str then
    let (j, esc, closed) := strScan a e' i.toUSize sc.esc
    if closed then
      if sc.depth = 0 then ⟨j.toNat, 0, sc.kinds, false, false, .closed⟩
      else scanW a e' j sc.depth.toUSize sc.kinds
    else ⟨j.toNat, sc.depth, sc.kinds, true, esc, .more⟩
  else scanW a e' i.toUSize sc.depth.toUSize sc.kinds

/-- The scan after the first byte `b` of a value. -/
@[inline] def firstScan (b : UInt8) : Scan :=
  if b = 0x5B then ⟨1, 0, false, false, false⟩ else if b = 0x7B then ⟨1, 1, false, false, false⟩
  else if b = 0x22 then ⟨0, 0, true, false, false⟩
  else ⟨if b = 0x74 || b = 0x6E then 3 else if b = 0x66 then 4 else 0, 0, false, false, true⟩

/-- A position inside a value that starts at `at`, moved to the whole text. -/
def rebase (at' : Position) (p : Position) : Position :=
  ⟨at'.offset + p.offset, at'.line + p.line - 1, if p.line = 1 then at'.column + p.column - 1 else p.column⟩

/-- An error of syntax inside a value of `size` bytes that starts at `at`, read alone, moved to the whole text. `next` is the byte
after the value, and `inArray` says what may follow it there; `bump` is the depth around it. -/
def rebaseParse (at' : Position) (size : Nat) (next : Option UInt8) (inArray : Bool) (bump : Nat) (e : ParseError) : ParseError :=
  let kind := match e.kind with
    | .unexpected .endOfInput f => .unexpected (if inArray then .commaOrBracket else .commaOrBrace) f
    | .unexpected x none => if e.pos.offset = size then .unexpected x next else .unexpected x none
    | .overLimit .depth n => .overLimit .depth (n + bump)
    | k => k
  ⟨rebase at' e.pos, kind⟩

/-- The path and position of a decoding error inside the element `index`. -/
def rebaseDecode (o : StreamOptions) (at' : Position) (index : Nat) (e : DecodeError) : DecodeError :=
  let pre : Array PathSegment := match o.target with
    | .root => #[.index index]
    | .member n => #[.name n, .index index]
  { e with path := pre ++ e.path, pos := e.pos.map (rebase at') }

/-- Keep the member `n`, `v` after `others`, as `repeatedNames` says (a repeated name has already been refused with `reject`):
`keepFirst` keeps the first occurrence, `keepLast` the last, each at its own place. -/
def keepOther (rule : RepeatedNames) (others : Array (Option (String × Json))) (seen : Std.TreeMap String Nat) (n : String)
    (v : Json) : Array (Option (String × Json)) × Std.TreeMap String Nat :=
  -- the size is read first, so that `others` is not needed after it is changed, and is changed in place
  let size := others.size
  match rule, seen.get? n with
  | .keepFirst, some _ => (others, seen)
  | .keepLast, some k => ((others.set! k none).push (some (n, v)), seen.insert n size)
  | _, _ => (others.push (some (n, v)), seen.insert n size)

end Internal.Stream

namespace ArrayReader

open Internal.Stream

set_option linter.missingDocs false

/-- Nothing has been read yet. -/
def start (o : StreamOptions := {}) : ArrayReader :=
  ⟨o, .start, .empty, 0, ⟨0, 1, 1⟩, 0, 0, ⟨1, 0, 0⟩, 0, 0, false, false, "", #[], {}, 0⟩

/-- How a piece ended: the reader goes on, or the function asked to stop after `count` elements. -/
inductive Fed (β : Type) where
  /-- Continue with this reader and accumulator. At the end of input, pass them to `finish`. -/
  | more (r : ArrayReader) (acc : β)
  /-- The callback stopped after `count` elements and returned this accumulator. -/
  | stopped (acc : β) (count : Nat)

/-- The position of `p`, in the piece `a` whose byte 0 is at `base`, or at its end. -/
@[json_internal] def posIn (r : ArrayReader) (a : @& ByteArray) (base p : Nat) : Position :=
  if r.mark ≤ p then (advance a base (r.mark - base) (p - base) r.lines).at p else r.lines.at p

/-- Where the bytes in `buf` start. -/
@[json_internal] def bufAt (r : ArrayReader) (a : @& ByteArray) (base : Nat) : Position :=
  if r.mark ≤ r.bufStart then r.posIn a base r.bufStart else r.bufPos

/-- The position of `p`, which is in `buf` or in the piece. -/
@[json_internal] def posAt (r : ArrayReader) (a : @& ByteArray) (base p : Nat) : Position :=
  if r.mark ≤ p then r.posIn a base p
  else
    let s := r.bufAt a base
    (advance r.buf r.bufStart 0 (p - r.bufStart) ⟨s.line, s.offset + 1 - s.column, 0⟩).at p

/-- Where an error is. -/
@[json_internal] def errOffset : StreamError → Nat
  | .parse e => e.pos.offset
  | .decode e => e.pos.map (·.offset) |>.getD 0
  | .elementTooLarge _ p _ | .otherTooLarge p _ | .notArray p | .notObject p | .repeatedMember _ p => p.offset
  | .missingMember _ => 0

@[json_internal] def err {β : Type} (r : ArrayReader) (a : @& ByteArray) (base : Nat) (k : ParseError.Kind) : Except StreamError β :=
  .error (.parse ⟨r.posIn a base r.pos, k⟩)

/-- Whether a scan that started at `i` in the state `sc` and stopped, closed, at `j` read the byte at `j`: it did for a number,
which ends at the byte after it, and for a literal cut short by a byte that cannot stand in it; a string, an array, an object and
a complete literal end at their last byte. Only then is that byte passed on to say what was found after the value. -/
@[json_internal, inline] def readsNext (sc : Scan) (i j : Nat) : Bool := sc.scalar && (sc.depth = 0 || j < i + sc.depth)

/-- The piece `a`, whose byte 0 is at `base`, has been read up to its end. Outside a name, an element or another member the
position of the start of the buffer is not used, and is set back to that of `start`, so that the reader after a piece depends
only on the bytes read so far, not on where the pieces were cut. -/
@[json_internal] def leave (r : ArrayReader) (a : @& ByteArray) (base : Nat) : ArrayReader :=
  let bufPos := if r.phase.rank = 1 then (if r.mark ≤ r.bufStart then r.posIn a base r.bufStart else r.bufPos) else ⟨0, 1, 1⟩
  let e := base + a.size
  if r.mark ≤ e then { r with bufPos, mark := e, lines := advance a base (r.mark - base) a.size r.lines } else { r with bufPos }

@[json_internal, inline] def skip (r : ArrayReader) : ArrayReader := { r with pos := r.pos + 1 }

/-- Read the element in `buf`, which starts at `at` and ends before `next`. -/
@[json_internal] def element {α : Type} [FromJson α] (r : ArrayReader) (at' : Unit → Position) (next : Option UInt8) :
    Except StreamError α :=
  let o := r.options
  let d := outer o
  match fromBytes? α r.buf (valueOptions o d) with
  | .ok x => .ok x
  | .error (.parse e) => .error (.parse (rebaseParse (at' ()) r.buf.size next true d e))
  | .error (.decode e) => .error (.decode (rebaseDecode o (at' ()) r.count e))

/-- Read the other member in `buf`. -/
@[json_internal] def otherValue (r : ArrayReader) (at' : Unit → Position) (next : Option UInt8) : Except StreamError Json :=
  match fromBytes? Json r.buf (valueOptions r.options 1) with
  | .ok x => .ok x
  | .error (.parse e) => .error (.parse (rebaseParse (at' ()) r.buf.size next false 1 e))
  | .error (.decode e) => .error (.decode { e with path := #[.name r.current] ++ e.path, pos := e.pos.map (rebase (at' ())) })

/-- Read the name in `buf`, with its quotes; `at` is the position of the first. -/
@[json_internal] def nameValue (r : ArrayReader) (at' : Unit → Position) : Except StreamError String :=
  match fromBytes? String r.buf (valueOptions r.options 1) with
  | .ok s => .ok s
  | .error (.parse e) => .error (.parse (rebaseParse (at' ()) r.buf.size none false 1 e))
  | .error (.decode e) => .error (.decode { e with pos := e.pos.map (rebase (at' ())) })

/-- A name has been read: is it the one of the array, or another one; is it repeated? -/
@[json_internal] def named (r : ArrayReader) (at' : Unit → Position) (n : String) : Except StreamError ArrayReader :=
  let isT := match r.options.target with | .member t => n == t | .root => false
  if isT && r.found then .error (.repeatedMember n (at' ()))
  else if r.options.read.repeatedNames = .reject && r.seen.contains n then .error (.parse ⟨at' (), .repeatedName n⟩)
  else .ok { r with phase := .colon, isTarget := isT, found := r.found || isT, current := n, buf := .empty }

/-- Keep the value `v` of the member `current`. A function of its own, so that the reader it gets is not shared and the members are
changed in place. -/
@[json_internal, noinline] def addOther (r : ArrayReader) (v : Json) : ArrayReader :=
  let others := r.others
  let seen := r.seen
  let r := { r with others := #[], seen := {} }
  let (others, seen) := keepOther r.options.read.repeatedNames others seen r.current v
  { r with others, seen }

/-- The bytes `i` to `j` of `a` go to `buf`; the reader is at `j`. -/
@[json_internal, inline] def take (r : ArrayReader) (a : ByteArray) (i j : Nat) : ArrayReader :=
  { r with buf := if r.buf.size = 0 then a.extract i j else r.buf ++ a.extract i j, pos := r.pos + (j - i) }

/-- A value starts with `b` at `i`. -/
@[json_internal, inline] def openValue (r : ArrayReader) (b : UInt8) (p : Phase) : ArrayReader :=
  { r with buf := ByteArray.empty.push b, bufStart := r.pos, pos := r.pos + 1, phase := p }

/-- Where the array ends, the reader goes on after it. -/
@[json_internal, inline] def afterArray (o : StreamOptions) : Phase := match o.target with | .root => .after | .member _ => .objAfter

/-- How long, in bytes, the name of the array can be in the text, with its quotes: each byte may be written as `\u00XX`. -/
@[json_internal, inline] def targetSlack (o : StreamOptions) : Nat := match o.target with | .root => 0 | .member n => 6 * n.utf8ByteSize + 2

/-- How many more bytes of other members the limit allows. -/
@[json_internal, inline] def otherRoom (r : ArrayReader) : Nat := r.options.maxOtherBytes - (r.otherBytes + r.buf.size)

/-- Read `a` from the byte `i` on; `base` is the position of its byte 0. Each element goes to `f`. -/
@[json_internal, specialize] def feedFrom {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β))
    (a : ByteArray) (base : Nat) (i : Nat) (r : ArrayReader) (acc : β) : m (Except StreamError (Fed β)) :=
  if h : i < a.size then
    let b := a[i]
    let o := r.options
    match hp : r.phase with
    | .start =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if o.read.skipBom && r.pos = 0 && b = 0xEF then feedFrom f a base (i + 1) { r with phase := .bom 2, pos := 1 } acc
      else match o.target with
        | .root =>
          if b = 0x5B then
            if tooDeep o 1 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
            else feedFrom f a base (i + 1) { r.skip with phase := .arrOpen } acc
          else if b = 0x7B && tooDeep o 1 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
          else if isStart b then pure (.error (.notArray (r.posIn a base r.pos)))
          else pure (r.err a base (.unexpected .value (some b)))
        | .member _ =>
          if b = 0x7B then
            if tooDeep o 1 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
            else feedFrom f a base (i + 1) { r.skip with phase := .objOpen } acc
          else if b = 0x5B && tooDeep o 1 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
          else if isStart b then pure (.error (.notObject (r.posIn a base r.pos)))
          else pure (r.err a base (.unexpected .value (some b)))
    | .bom rest =>
      if b = (if rest = 2 then 0xBB else 0xBF) then
        if rest = 2 then feedFrom f a base (i + 1) { r with phase := .bom 1, pos := r.pos + 1 } acc
        else feedFrom f a base (i + 1) { r with phase := .start, pos := 3, bomBytes := 3, mark := 3, lines := ⟨1, 3, 0⟩ } acc
      else pure (.error (.parse ⟨⟨0, 1, 1⟩, .unexpected .value (some 0xEF)⟩))
    | .objOpen | .objNext =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if b = 0x7D && r.phase = .objOpen then
        if let .member n := o.target then pure (.error (.missingMember n))
        else feedFrom f a base (i + 1) { r.skip with phase := .after } acc
      else if b = 0x22 then feedFrom f a base (i + 1) (r.openValue b (.name false)) acc
      else pure (r.err a base (.unexpected (if r.phase = .objOpen then .nameOrBrace else .name) (some b)))
    | .name esc =>
      -- the name may be that of the array, which does not count
      let room := o.maxOtherBytes - r.otherBytes + targetSlack o - r.buf.size
      let (j, esc', closed) := strScan a (min a.size (i + room + 1)).toUSize i.toUSize esc
      let j := max j.toNat (i + 1)
      let beyond := r.bufStart + (o.maxOtherBytes - r.otherBytes)
      if j - i > room then pure (.error (.otherTooLarge (r.posAt a base beyond) o.maxOtherBytes)) else
      let r' := r.take a i j
      if closed then
        let at' := fun (_ : Unit) => r'.bufAt a base
        let over := r'.otherBytes + r'.buf.size > o.maxOtherBytes
        match r'.nameValue at' with
        | .error e =>
          if over && beyond ≤ errOffset e then pure (.error (.otherTooLarge (r.posAt a base beyond) o.maxOtherBytes))
          else pure (.error e)
        | .ok n =>
          -- a repeated name stands at its start, before the first byte beyond the limit
          match r'.named at' n with
          | .error e => pure (.error e)
          | .ok r'' =>
            if over && !r''.isTarget then pure (.error (.otherTooLarge (r.posAt a base beyond) o.maxOtherBytes)) else
            let r'' := if r''.isTarget then r'' else { r'' with otherBytes := r''.otherBytes + r'.buf.size }
            feedFrom f a base j { r'' with phase := .colon } acc
      else if j < a.size then pure (.error (.otherTooLarge (r.posAt a base beyond) o.maxOtherBytes))
      else pure (.ok (.more ({ r' with phase := .name esc' }.leave a base) acc))
    | .colon =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if b = 0x3A then feedFrom f a base (i + 1) { r.skip with phase := .value } acc
      else pure (r.err a base (.unexpected .colon (some b)))
    | .value =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if r.isTarget then
        if b = 0x5B then
          if tooDeep o 2 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
          else feedFrom f a base (i + 1) { r.skip with phase := .arrOpen } acc
        else if b = 0x7B && tooDeep o 2 then pure (r.err a base (.overLimit .depth (o.read.limits.maxDepth.getD 0)))
        else if isStart b then pure (.error (.notArray (r.posIn a base r.pos)))
        else pure (r.err a base (.unexpected .value (some b)))
      else if isStart b then
        if r.otherRoom = 0 then pure (.error (.otherTooLarge (r.posIn a base r.pos) o.maxOtherBytes))
        else feedFrom f a base (i + 1) (r.openValue b (.other (firstScan b))) acc
      else pure (r.err a base (.unexpected .value (some b)))
    | .other sc =>
      let room := r.otherRoom
      let s := scan a (min a.size (i + room + 1)) sc i
      let j := max s.i i
      if j - i > room || (s.stop = .more && j < a.size) then
        pure (.error (.otherTooLarge (r.posIn a base (r.pos + room)) o.maxOtherBytes))
      else
      let r' := r.take a i j
      match s.stop with
      | .more =>
        let sc' := { sc with depth := s.depth, kinds := s.kinds, str := s.str, esc := s.esc }
        pure (.ok (.more ({ r' with phase := .other sc' }.leave a base) acc))
      | _ =>
        let next := if h : j < a.size then some a[j] else none
        match r'.otherValue (fun _ => r'.bufAt a base) (if s.stop = .closed && readsNext sc i j then next else none) with
        | .error e => pure (.error e)
        | .ok v =>
          let ob := r'.otherBytes + r'.buf.size
          feedFrom f a base j ({ r' with phase := .objAfter, otherBytes := ob, buf := .empty }.addOther v) acc
    | .objAfter =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if b = 0x2C then feedFrom f a base (i + 1) { r.skip with phase := .objNext } acc
      else if b = 0x7D then
        match o.target with
        | .member n => if r.found then feedFrom f a base (i + 1) { r.skip with phase := .after } acc else pure (.error (.missingMember n))
        | .root => feedFrom f a base (i + 1) { r.skip with phase := .after } acc
      else pure (r.err a base (.unexpected .commaOrBrace (some b)))
    | .arrOpen | .arrNext =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if b = 0x5D && r.phase = .arrOpen then feedFrom f a base (i + 1) { r.skip with phase := afterArray o } acc
      else if isStart b then
        if o.maxElementBytes = 0 then pure (.error (.elementTooLarge r.count (r.posIn a base r.pos) 0))
        else feedFrom f a base (i + 1) (r.openValue b (.elem (firstScan b))) acc
      else pure (r.err a base (.unexpected (if r.phase = .arrOpen then .valueOrBracket else .value) (some b)))
    | .elem sc =>
      let limit := o.maxElementBytes - r.buf.size
      let s := scan a (min a.size (i + limit + 1)) sc i
      let j := max s.i i
      if j - i > limit || (s.stop = .more && j < a.size) then
        pure (.error (.elementTooLarge r.count (r.bufAt a base) o.maxElementBytes))
      else
      let r' := r.take a i j
      match s.stop with
      | .more =>
        let sc' := { sc with depth := s.depth, kinds := s.kinds, str := s.str, esc := s.esc }
        pure (.ok (.more ({ r' with phase := .elem sc' }.leave a base) acc))
      | _ =>
        let next := if h : j < a.size then some a[j] else none
        match r'.element (α := α) (fun _ => r'.bufAt a base) (if s.stop = .closed && readsNext sc i j then next else none) with
        | .error e => pure (.error e)
        | .ok x => do
          match ← f acc x with
          | .done acc => pure (.ok (.stopped acc (r'.count + 1)))
          | .yield acc => feedFrom f a base j { r' with phase := .arrAfter, count := r'.count + 1, buf := .empty } acc
    | .arrAfter =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else if b = 0x2C then feedFrom f a base (i + 1) { r.skip with phase := .arrNext } acc
      else if b = 0x5D then feedFrom f a base (i + 1) { r.skip with phase := afterArray o } acc
      else pure (r.err a base (.unexpected .commaOrBracket (some b)))
    | .after =>
      if isWs b then feedFrom f a base (i + 1) r.skip acc
      else pure (r.err a base (.unexpected .endOfInput (some b)))
  else pure (.ok (.more (r.leave a base) acc))
termination_by 2 * (a.size - i) + r.phase.rank
decreasing_by
  all_goals simp only [hp, Phase.rank, skip, openValue, afterArray, addOther] at *
  all_goals (try split) <;> (try simp only [Phase.rank]) <;> omega

set_option linter.unusedVariables false in
/-- Read the next piece; each element whose end it holds goes to `f`. With a limit `maxBytes`, a text that is longer is refused
at this limit, when the piece that passes it arrives. -/
def feed {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β)) (r : ArrayReader)
    (piece : ByteArray) (acc : β) : m (Except StreamError (Fed β)) :=
  -- the bytes of a byte order mark do not count toward the limit: they are read one by one, before it is applied
  if h : 0 < piece.size ∧ r.options.read.skipBom ∧ (r.phase.isBom || (r.phase = .start && r.pos = 0 && piece[0]? = some 0xEF)) then do
    match ← feedFrom f (piece.extract 0 1) r.pos 0 r acc with
    | .ok (.more r acc) => feed f r (piece.extract 1 piece.size) acc
    | x => pure x
  else
  match r.options.read.limits.maxBytes with
  | some n =>
    let room := n + r.bomBytes - r.pos
    if piece.size ≤ room then feedFrom f piece r.pos 0 r acc
    else do
      match ← feedFrom f (piece.extract 0 room) r.pos 0 r acc with
      | .ok (.more r _) => pure (.error (.parse ⟨r.lines.at r.pos, .overLimit .bytes n⟩))
      | x => pure x
  | none => feedFrom f piece r.pos 0 r acc
termination_by piece.size
decreasing_by simp only [ByteArray.size_extract]; omega

/-- The text has ended: is it complete? -/
def finish {β : Type} (r : ArrayReader) (acc : β) : Except StreamError (StreamEnd β) :=
  let e (x : Expected) : Except StreamError (StreamEnd β) := .error (.parse ⟨r.lines.at r.pos, .unexpected x none⟩)
  match r.phase with
  | .start => e .value
  | .bom _ => .error (.parse ⟨⟨0, 1, 1⟩, .unexpected .value (some 0xEF)⟩)
  | .objOpen => e .nameOrBrace
  | .objNext => e .name
  | .name _ => e .stringEnd
  | .colon => e .colon
  | .value => e .value
  | .other _ =>
    match r.otherValue (fun _ => r.bufPos) none with
    | .error x => .error x
    | .ok _ => e .commaOrBrace
  | .objAfter => e .commaOrBrace
  | .arrOpen => e .valueOrBracket
  | .arrNext => e .value
  | .elem _ =>
    match r.element (α := Json) (fun _ => r.bufPos) none with
    | .error (.parse x) => .error (.parse x)
    | _ => e .commaOrBracket
  | .arrAfter => e .commaOrBracket
  | .after =>
    match r.options.target with
    | .member n => if r.found then .ok (.complete acc r.count (r.others.filterMap id)) else .error (.missingMember n)
    | .root => .ok (.complete acc r.count #[])

/-- Feed the pieces, then finish. -/
def foldPieces {m : Type → Type} [Monad m] {α β : Type} [FromJson α] (f : β → α → m (ForInStep β)) (r : ArrayReader)
    (acc : β) : List ByteArray → m (Except StreamError (StreamEnd β))
  | [] => pure (r.finish acc)
  | p :: ps => do
    match ← r.feed f p acc with
    | .error e => pure (.error e)
    | .ok (.stopped acc n) => pure (.ok (.stopped acc n))
    | .ok (.more r acc) => foldPieces f r acc ps

/-- Read all elements of an array in a text given in pieces, as values of `α`, and the other members of the object. -/
def read (α : Type) [FromJson α] (pieces : List ByteArray) (o : StreamOptions := {}) :
    Except StreamError (Array α × Array (String × Json)) :=
  match Id.run (foldPieces (m := Id) (fun (xs : Array α) x => pure (.yield (xs.push x))) (start o) #[] pieces) with
  | .ok (.complete xs _ others) => .ok (xs, others)
  | .ok (.stopped xs _) => .ok (xs, #[])
  | .error e => .error e

/-- `foldPieces` over the pieces that `next` gives, one after the other, until it gives an empty piece, which ends the text. This
is the loop of `foldArray`, for any monad `m`; `f` runs in a monad `n` that `m` lifts, such as `m` itself. With the pieces of a
list, if no piece in it is empty, it gives what `foldPieces` gives for this list. After an error or a stop of `f`, `next` is not
asked for more. If `next` never gives an empty piece, and the fold neither fails nor stops, the loop does not end. -/
@[specialize] def foldSource {m n : Type → Type} [Monad m] [Monad n] [MonadLiftT n m] {α β : Type} [FromJson α]
    (next : m ByteArray) (f : β → α → n (ForInStep β)) (r : ArrayReader) (acc : β) :
    m (Except StreamError (StreamEnd β)) :=
  haveI : Nonempty (Except StreamError (StreamEnd β)) := ⟨.ok (.stopped acc 0)⟩
  repeatM (a := (r, acc)) fun (r, acc) => do
    let piece ← next
    if piece.isEmpty then return .inr (r.finish acc)
    match ← liftM (r.feed f piece acc) with
    | .error e => return .inr (.error e)
    | .ok (.stopped acc n) => return .inr (.ok (.stopped acc n))
    | .ok (.more r acc) => return .inl (r, acc)

end ArrayReader

/-- Read the array of a stream element by element, in blocks of `blockSize` bytes, and pass the decoded elements to `f`.
The reader keeps one block, one element and the other members of the object. The accumulator and any values the
callback retains also use memory.

The callback can stop with `.done`, leaving the suffix unchecked. A later error can arrive after earlier elements
have been delivered. Stage effects until `StreamEnd.complete` if the whole input must pass before you act. -/
def foldArray (α : Type) [FromJson α] {β : Type} (h : IO.FS.Stream) (f : β → α → IO (ForInStep β)) (init : β)
    (o : StreamOptions := {}) (blockSize : Nat := 65536) : IO (Except StreamError (StreamEnd β)) :=
  ArrayReader.foldSource (h.read (max blockSize 1).toUSize) f (.start o) init

/-- `foldArray` on the ordinary file `path`. If the file cannot be opened, or an error occurs while it is read, this is an error in
`IO`; `f` has then had the elements that ended before. -/
def foldArrayOfFile (α : Type) [FromJson α] {β : Type} (path : System.FilePath) (f : β → α → IO (ForInStep β)) (init : β)
    (o : StreamOptions := {}) (blockSize : Nat := 65536) : IO (Except StreamError (StreamEnd β)) :=
  IO.FS.withFile path .read fun h => foldArray α (.ofHandle h) f init o blockSize

end JsonLib
