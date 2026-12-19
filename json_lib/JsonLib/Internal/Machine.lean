/-
# The machine that defines the parser

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

It reads a text byte by byte and writes the index. An entry of the index is two numbers:

* the first is `8 * start + kind`, with the kinds below;
* the second is, for a number or a literal, the position after its last byte; for a string or a name
  `2 * end + 1` if it contains an escape and `2 * end` if not; for an array or an object the position in
  the index after its last entry.

Entries stand in the order of the text; a name stands before its value. The fast indexer
(`JsonLib.Internal.Index`) computes the same index with one number for each entry (`JsonLib.Internal.Packed`), and `unpack` gives the
two numbers back; the machine says in addition where and why a text is refused.

`run` is the definition, for readers and proofs; the library does not execute it. What is executed besides the fast indexer is
`step`, in three other loops: `runFrom` (`JsonLib.Internal.Resume`), which finds the error from where the indexer has stopped, and
for a text that arrives in pieces `advance` (`JsonLib.Internal.Pieces`), which reads the tokens that are cut, and `runPiece`
(`JsonLib.Reader`), which finds the error in a piece. `runFrom` and `runPiece` are proved to find the error that `run` finds, and
`advance` to pass over none. None of them keeps the index, so the numbers of the entries mean nothing there.
-/
module

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Kinds of entries -/

abbrev kNumber : Nat := 0
abbrev kString : Nat := 1
abbrev kArray : Nat := 2
abbrev kObject : Nat := 3
abbrev kNull : Nat := 4
abbrev kTrue : Nat := 5
abbrev kFalse : Nat := 6

/-! ## Classes of bytes -/

@[inline] def isWs (b : UInt8) : Bool := b == 0x20 || b == 0x0A || b == 0x0D || b == 0x09
@[inline] def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39
@[inline] def isHex (b : UInt8) : Bool :=
  isDigit b || (0x61 ≤ b && b ≤ 0x66) || (0x41 ≤ b && b ≤ 0x46)
/-- A byte that stands for itself in a string: neither `"`, `\`, a control byte, nor part of a longer
UTF-8 sequence. -/
@[inline] def isPlain (b : UInt8) : Bool := 0x20 ≤ b && b < 0x80 && b != 0x22 && b != 0x5C
/-- The bytes that follow `\` in the two-character escapes: `"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`. -/
@[inline] def isSimpleEscape (b : UInt8) : Bool :=
  b == 0x22 || b == 0x5C || b == 0x2F || b == 0x62 || b == 0x66 || b == 0x6E || b == 0x72 || b == 0x74

/-! ## States -/

/-- What was expected where something else was found. -/
inductive _root_.JsonLib.Expected where
  /-- a value -/
  | value
  /-- a value or `]`, after `[` -/
  | valueOrBracket
  /-- a name or `}`, after `{` -/
  | nameOrBrace
  /-- a name, after a comma in an object -/
  | name
  /-- `:` -/
  | colon
  /-- `,` or `]` -/
  | commaOrBracket
  /-- `,` or `}` -/
  | commaOrBrace
  /-- a digit in a number -/
  | digit
  /-- one of the four hexadecimal digits after `\u` -/
  | hexDigit
  /-- what may follow `\` in a string -/
  | escape
  /-- the rest of `null`, `true` or `false` -/
  | literal
  /-- the rest of a string: the text ends inside it -/
  | stringEnd
  /-- nothing: the value is complete -/
  | endOfInput
  deriving DecidableEq, Repr

/-- Why a text is not JSON. -/
inductive Kind where
  | unexpected (expected : Expected)
  | controlCharacter
  | invalidUtf8
  deriving DecidableEq, Repr

/-- Inside a string. -/
inductive StringState where
  | plain
  /-- after `\` -/
  | escape
  /-- inside `\uXXXX`, with `more + 1` digits to come -/
  | hex (more : Nat)
  /-- inside a UTF-8 sequence, with `more + 1` bytes to come, the next between `lo` and `hi` -/
  | utf8 (more : Nat) (lo hi : UInt8)
  deriving DecidableEq

/-- Inside a number, by what has been read last. -/
inductive NumberState where
  | minus | zero | int | point | frac | e | sign | exp
  deriving DecidableEq

inductive Control where
  | value | valueOrClose | nameOrClose | name | colon | after
  | string (isName escaped : Bool) (s : StringState)
  | number (s : NumberState)
  /-- the bytes of the literal that are to come -/
  | literal (rest : List UInt8)
  deriving DecidableEq

/-- The open arrays and objects, the innermost first, each with the position of its entry. -/
inductive Stack where
  | nil
  | array (entry : Nat) (rest : Stack)
  | object (entry : Nat) (rest : Stack)

structure State where
  control : Control
  index : Array Nat
  stack : Stack

/-! ## Transitions -/

/-- The number goes on with the byte `b`. -/
def NumberState.step (s : NumberState) (b : UInt8) : Option NumberState :=
  match s with
  | .minus => if b = 0x30 then some .zero else if isDigit b then some .int else none
  | .zero => if b = 0x2E then some .point else if b = 0x65 ∨ b = 0x45 then some .e else none
  | .int => if isDigit b then some .int else if b = 0x2E then some .point
      else if b = 0x65 ∨ b = 0x45 then some .e else none
  | .point => if isDigit b then some .frac else none
  | .frac => if isDigit b then some .frac else if b = 0x65 ∨ b = 0x45 then some .e else none
  | .e => if isDigit b then some .exp else if b = 0x2B ∨ b = 0x2D then some .sign else none
  | .sign => if isDigit b then some .exp else none
  | .exp => if isDigit b then some .exp else none

/-- The number may end here. -/
def NumberState.complete : NumberState → Bool
  | .zero | .int | .frac | .exp => true
  | _ => false

/-- The state after the first byte of a longer UTF-8 sequence (RFC 3629 §4). -/
@[inline] def utf8Lead (b : UInt8) : Option StringState :=
  if 0xC2 ≤ b ∧ b ≤ 0xDF then some (.utf8 0 0x80 0xBF)
  else if b = 0xE0 then some (.utf8 1 0xA0 0xBF)
  else if b = 0xED then some (.utf8 1 0x80 0x9F)
  else if 0xE1 ≤ b ∧ b ≤ 0xEF then some (.utf8 1 0x80 0xBF)
  else if b = 0xF0 then some (.utf8 2 0x90 0xBF)
  else if 0xF1 ≤ b ∧ b ≤ 0xF3 then some (.utf8 2 0x80 0xBF)
  else if b = 0xF4 then some (.utf8 2 0x80 0x8F)
  else none

/-- The innermost array or object ends. If the index was thrown away since it began (`Reader`), there is no entry to complete. -/
def close (o : Nat) (t : Array Nat) (st : Stack) : State := ⟨.after, t.setIfInBounds (o + 1) t.size, st⟩

/-- The byte `b` at position `i`, not whitespace, where a value begins.

For `[` and `{` the size of `t` is taken before the entries are added. If `t` were used again after `push`, there would be
two references to it, and `push` would copy the whole index at each bracket: quadratic time. -/
def stepValue (i : Nat) (b : UInt8) (x : Expected) (t : Array Nat) (st : Stack) : Except Kind State :=
  if b = 0x22 then .ok ⟨.string false false .plain, t.push (8 * i + kString), st⟩
  else if b = 0x5B then
    let o := t.size
    .ok ⟨.valueOrClose, (t.push (8 * i + kArray)).push 0, .array o st⟩
  else if b = 0x7B then
    let o := t.size
    .ok ⟨.nameOrClose, (t.push (8 * i + kObject)).push 0, .object o st⟩
  else if b = 0x2D then .ok ⟨.number .minus, t.push (8 * i + kNumber), st⟩
  else if b = 0x30 then .ok ⟨.number .zero, t.push (8 * i + kNumber), st⟩
  else if isDigit b then .ok ⟨.number .int, t.push (8 * i + kNumber), st⟩
  else if b = 0x6E then .ok ⟨.literal [0x75, 0x6C, 0x6C], t.push (8 * i + kNull), st⟩
  else if b = 0x74 then .ok ⟨.literal [0x72, 0x75, 0x65], t.push (8 * i + kTrue), st⟩
  else if b = 0x66 then .ok ⟨.literal [0x61, 0x6C, 0x73, 0x65], t.push (8 * i + kFalse), st⟩
  else .error (.unexpected x)

/-- The byte `b` after a complete value. -/
def stepAfter (b : UInt8) (t : Array Nat) (st : Stack) : Except Kind State :=
  if isWs b then .ok ⟨.after, t, st⟩ else
  match st with
  | .nil => .error (.unexpected .endOfInput)
  | .array o st' =>
    if b = 0x2C then .ok ⟨.value, t, .array o st'⟩
    else if b = 0x5D then .ok (close o t st')
    else .error (.unexpected .commaOrBracket)
  | .object o st' =>
    if b = 0x2C then .ok ⟨.name, t, .object o st'⟩
    else if b = 0x7D then .ok (close o t st')
    else .error (.unexpected .commaOrBrace)

/-- The byte `b` at position `i` inside a string. -/
def stepString (i : Nat) (b : UInt8) (nm esc : Bool) (s : StringState) (t : Array Nat) (st : Stack) :
    Except Kind State :=
  match s with
  | .plain =>
    if b = 0x22 then
      .ok ⟨if nm then .colon else .after, t.push (2 * (i + 1) + esc.toNat), st⟩
    else if b = 0x5C then .ok ⟨.string nm true .escape, t, st⟩
    else if isPlain b then .ok ⟨.string nm esc .plain, t, st⟩
    else if b < 0x20 then .error .controlCharacter
    else match utf8Lead b with
      | some s' => .ok ⟨.string nm esc s', t, st⟩
      | none => .error .invalidUtf8
  | .escape =>
    if isSimpleEscape b then .ok ⟨.string nm esc .plain, t, st⟩
    else if b = 0x75 then .ok ⟨.string nm esc (.hex 3), t, st⟩
    else .error (.unexpected .escape)
  | .hex n =>
    if isHex b then .ok ⟨.string nm esc (match n with | 0 => .plain | n + 1 => .hex n), t, st⟩
    else .error (.unexpected .hexDigit)
  | .utf8 n lo hi =>
    if lo ≤ b ∧ b ≤ hi then
      .ok ⟨.string nm esc (match n with | 0 => .plain | n + 1 => .utf8 n 0x80 0xBF), t, st⟩
    else .error .invalidUtf8

/-- One step: the byte `b` at position `i`. -/
def step (i : Nat) (b : UInt8) : State → Except Kind State
  | ⟨.value, t, st⟩ => if isWs b then .ok ⟨.value, t, st⟩ else stepValue i b .value t st
  | ⟨.valueOrClose, t, st⟩ =>
    if isWs b then .ok ⟨.valueOrClose, t, st⟩
    else if b = 0x5D then stepAfter b t st
    else stepValue i b .valueOrBracket t st
  | ⟨.nameOrClose, t, st⟩ =>
    if isWs b then .ok ⟨.nameOrClose, t, st⟩
    else if b = 0x7D then stepAfter b t st
    else if b = 0x22 then .ok ⟨.string true false .plain, t.push (8 * i + kString), st⟩
    else .error (.unexpected .nameOrBrace)
  | ⟨.name, t, st⟩ =>
    if isWs b then .ok ⟨.name, t, st⟩
    else if b = 0x22 then .ok ⟨.string true false .plain, t.push (8 * i + kString), st⟩
    else .error (.unexpected .name)
  | ⟨.colon, t, st⟩ =>
    if isWs b then .ok ⟨.colon, t, st⟩
    else if b = 0x3A then .ok ⟨.value, t, st⟩
    else .error (.unexpected .colon)
  | ⟨.after, t, st⟩ => stepAfter b t st
  | ⟨.string nm esc s, t, st⟩ => stepString i b nm esc s t st
  | ⟨.number s, t, st⟩ =>
    match s.step b with
    | some s' => .ok ⟨.number s', t, st⟩
    | none => if s.complete then stepAfter b (t.push i) st else .error (.unexpected .digit)
  | ⟨.literal [], _, _⟩ => .error (.unexpected .literal)
  | ⟨.literal (x :: r), t, st⟩ =>
    if b = x then
      if r = [] then .ok ⟨.after, t.push (i + 1), st⟩ else .ok ⟨.literal r, t, st⟩
    else .error (.unexpected .literal)

/-- The text ends at position `i`. -/
def finish (i : Nat) : State → Except Kind (Array Nat)
  | ⟨.after, t, .nil⟩ => .ok t
  | ⟨.after, _, .array ..⟩ => .error (.unexpected .commaOrBracket)
  | ⟨.after, _, .object ..⟩ => .error (.unexpected .commaOrBrace)
  | ⟨.number s, t, st⟩ =>
    if s.complete then
      match st with
      | .nil => .ok (t.push i)
      | .array .. => .error (.unexpected .commaOrBracket)
      | .object .. => .error (.unexpected .commaOrBrace)
    else .error (.unexpected .digit)
  | ⟨.value, _, _⟩ => .error (.unexpected .value)
  | ⟨.valueOrClose, _, _⟩ => .error (.unexpected .valueOrBracket)
  | ⟨.nameOrClose, _, _⟩ => .error (.unexpected .nameOrBrace)
  | ⟨.name, _, _⟩ => .error (.unexpected .name)
  | ⟨.colon, _, _⟩ => .error (.unexpected .colon)
  | ⟨.string .., _, _⟩ => .error (.unexpected .stringEnd)
  | ⟨.literal _, _, _⟩ => .error (.unexpected .literal)

/-- The machine reads `a` from position `i`. An error comes with its position. This is the definition; what is executed is `runFrom`,
`advance` and `runPiece`. -/
def run (a : ByteArray) (i : Nat) (s : State) : Except (Nat × Kind) (Array Nat) :=
  if h : i < a.size then
    match step i a[i] s with
    | .ok s' => run a (i + 1) s'
    | .error k => .error (i, k)
  else
    match finish i s with
    | .ok t => .ok t
    | .error k => .error (i, k)
termination_by a.size - i

def State.init : State := ⟨.value, #[], .nil⟩

end JsonLib.Internal
