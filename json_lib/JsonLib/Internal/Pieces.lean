/-
# One more piece of a text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`Reader` (`JsonLib.Reader`) wants to know after each piece whether the text can still become JSON. `pass` reads the new bytes
with the fast indexer, whose index is thrown away. Only a token that a piece cuts is read by the machine, with jumps: its
beginning at the end of one piece, and the rest of it at the beginning of the next.

`pass` says only that all is right, and what is expected next. If it finds something wrong, the machine reads the piece once
more, byte by byte (`runPiece`), and says what it is. That both agree is proved in `JsonLibVerif.Pieces`.
-/
module

public import JsonLib.Internal.Resume

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- What the machine expects where the indexer expects `m`. -/
def Mode.control : Mode → Control
  | .value => .value | .name => .name | .after => .after

/-- Between two tokens, where the indexer can go on. -/
def Control.mode? : Control → Option Mode
  | .value => some .value | .name => some .name | .after => some .after | _ => none

/-- The machine reads `a` from position `i` to the end, or with `stop` only to a place where the indexer can go on. The result
is where it stands then, or `none` if something is wrong. -/
def advance (a : @& ByteArray) (i : USize) (s : State) (stop : Bool) : Option (USize × State) :=
  if stop && s.control.mode?.isSome then some (i, s)
  else
    let p := skip a i s
    if h : p.1 < a.usize then
      match step p.1.toNat (a.uget p.1 (lt_size h)) p.2 with
      | .ok s' => advance a (p.1 + 1) s' stop
      | .error _ => none
    else some p
termination_by a.size - i.toNat
decreasing_by
  have : i.toNat ≤ p.1.toNat := le_skip a i s
  have := lt_size h
  have := toNat_succ h
  show a.size - (p.1 + 1).toNat < a.size - i.toNat
  omega

/-- Whether the last byte is a digit. Then a number at the end may go on in the next piece. -/
def endsInDigit (a : @& ByteArray) : Bool :=
  if h : 0 < a.size then isDigit (a[a.size - 1]'(by omega)) else false

/-- Where the machine goes on after the indexer: where this has stopped, or at the beginning of a number that ends with the bytes. That
number is the last entry of the index. -/
def restart (a : @& ByteArray) : Indexed → Control × USize × Stack
  | .complete t =>
    if endsInDigit a then (.value, (startAt t (t.size - 1)).toUSize, .nil) else (.after, a.usize, .nil)
  | .stopped .after i t st =>
    if ¬ i < a.usize ∧ endsInDigit a then (.value, (startAt t (t.size - 1)).toUSize, st) else (.after, i, st)
  | .stopped m i _ st => (m.control, i, st)

/-- What is expected at the end of `a`, if the indexer has come to `o`, or `none` if something is wrong. -/
def follow (a : @& ByteArray) (o : Indexed) : Option (Control × Stack) :=
  let (c, i, st) := restart a o
  match advance a i ⟨c, #[], st⟩ false with
  | none => none
  | some (_, s) => some (s.control, s.stack)

/-- Directly after `[`, where the array may also end, the machine would read on as long as arrays begin, up to the first other value. If
the next byte is not `]`, a value is expected, and the indexer can begin at once. After `{` the machine reads only one name. -/
def afterOpen (a : @& ByteArray) (i : USize) : Control → Control
  | .valueOrClose =>
    let j := skipWs a i
    if h : j < a.usize then if a.uget j (lt_size h) = 0x5D then .valueOrClose else .value else .valueOrClose
  | c => c

/-- The bytes of `a` from `n` on are new; before them the machine expected `c`, with the arrays and objects in `st` open. The result is
what it expects after them, or `none` if something is wrong. The numbers in the stacks mean nothing. -/
def pass (a : @& ByteArray) (n : USize) (c : Control) (st : Stack) : Option (Control × Stack) :=
  match advance a n ⟨afterOpen a n c, #[], st⟩ true with
  | none => none
  | some (i, s) =>
    if i < a.usize then
      match s.control.mode? with
      | none => none     -- does not occur
      | some m => follow a (go a m i (Array.mkEmpty ((a.size - i.toNat) / 8 + 1)) s.stack)
    else some (s.control, s.stack)

end JsonLib.Internal
