/-
# Errors

`ParseError`: the text is not JSON, is over a limit, or is refused by an option. `DecodeError`: a value is
not what was asked for.
-/
module

public import JsonLib.Internal.Machine
public import JsonLib.Types

@[expose] public section

namespace JsonLib

/-- A place in a text. A line ends with the byte 0x0A. -/
structure Position where
  /-- in bytes, from 0 -/
  offset : Nat
  /-- from 1 -/
  line : Nat
  /-- In characters, from 1: one plus the number of bytes after the last line feed before `offset` that start a character,
  that is, that are not `0x80` to `0xBF`. In bytes that are not UTF-8 each such byte counts as one, so a sequence cut short,
  as `E2 82`, counts as one character (`Doc.positionFrom`). -/
  column : Nat
  deriving DecidableEq, Repr


/-- Which of the limits (`Limits`). -/
inductive LimitKind where
  /-- `maxBytes`, or the greatest size that the library can read at all, `USize.size - 1` -/
  | bytes
  /-- `maxDepth` -/
  | depth
  /-- `maxDigits` -/
  | digits
  /-- `maxStringLength` -/
  | stringLength
  deriving DecidableEq, Repr

/-- Why a text was refused. -/
inductive ParseError.Kind where
  /-- Something else should stand at the position; `found` is the byte there, `none` at the end of the text. -/
  | unexpected (expected : Expected) (found : Option UInt8)
  /-- a byte under 0x20 in a string, where it needs an escape, such as `\n` -/
  | controlCharacter (found : UInt8)
  /-- in a string, bytes that are no character in UTF-8 -/
  | invalidUtf8
  /-- more than the limit `bound` allows -/
  | overLimit (which : LimitKind) (bound : Nat)
  /-- The options refuse repeated names, and an object has this name twice; the position is that of the later one. A lone surrogate in the name is shown as U+FFFD. -/
  | repeatedName (name : String)
  /-- The options refuse surrogates that stand alone, and an escape such as `\ud800` denotes one, with this code unit. The
  position is that of the `\` of that escape. -/
  | loneSurrogate (unit : UInt16)
  deriving DecidableEq, Repr

/-- A text was refused: it is not JSON, is over a limit, or has what an option refuses. -/
structure ParseError where
  /-- of the byte at fault, or the end of the text -/
  pos : Position
  /-- why -/
  kind : ParseError.Kind
  deriving DecidableEq, Repr

/-- A step from an object to a member, or from an array to an element. -/
inductive PathSegment where
  /-- to the member with this name -/
  | name (k : String)
  /-- to the element with this number, from 0 -/
  | index (i : Nat)
  deriving DecidableEq, Repr

/-- A name in a path can be written as a string: `#["statuses", 0, "user"]`. -/
instance : Coe String PathSegment := ⟨.name⟩

/-- An index in a path can be written as a number. -/
instance {i : Nat} : OfNat PathSegment i := ⟨.index i⟩

/-- An index in a path can be a variable of type `Nat`: `fun (i : Nat) => #["a", i]`. -/
instance : Coe Nat PathSegment := ⟨.index⟩

/-- Why a value is not what was asked for. For the readers of the library and those that are derived it is proved that what the kind
says of the value is true (`Doc.Error.IsTrue`). It is not proved, for the kinds where this is said below, that the value would be
accepted if that were changed. -/
inductive DecodeError.Kind where
  /-- A value of the kind `found`, which is none of those in `expected`. The message names what is usual, not all that is accepted: a `Float`
  can also be one of three strings, a `UInt64` or `USize` the string of its digits (with `digitStrings := true`), and an `Option` can be `null`. -/
  | wrongType (expected : String) (found : JsonKind)
  /-- An object without a member of this name. That the type needs one is known from the reader, and not part of what is proved of
  the error. -/
  | missingField (name : String)
  /-- A member whose name is of no field, in a derived type without `@[json_allow_unknown]`. That the type has no field of this name is known from the reader, and not part
  of what is proved of the error. -/
  | unknownField (name : String)
  /-- 1.5 as `Nat`, 300 as `UInt8`, the string `"18446744073709551616"` as `UInt64` -/
  | outOfRange (type : String)
  /-- A number where an integer of this type was asked for, not written in plain digits, as `1e3`, `1.0`, `1.5` or `-0`, while the
  options ask for plain digits (`integers := .plain`, the default). -/
  | notPlainInteger (type : String)
  /-- an integer, but with more zeros after its digits than the option `maxZeros` allows, or than `2^32 - 1` -/
  | tooManyZeros (bound : Nat)
  /-- Only from `decodeWithin?` and `fromBytesWithin?`: the numbers of the value, up to and including this one, need more zeros
  after their digits in all than the budget, as integers. Proved for those functions (`node_decode_within`): what
  `Doc.Error.IsTrue` says of this kind, that the node is a number whose `num?` has a positive exponent, and that the zeros of the
  value are more than the budget. -/
  | expansionBudget (bound : Nat)
  /-- no constructor of the inductive type has this name -/
  | unknownConstructor (found : String) (expected : Array String)
  /-- an array with another number of elements than the pair or constructor needs -/
  | wrongLength (expected found : Nat)
  /-- a constructor with arguments is an object with one name, that of the constructor -/
  | notOneName
  /-- The constructor exists, but `needed` says whether it has arguments, and it was given in the other form. Proved of the error is
  that this name stands there in that form; that there is such a constructor is known from the reader. -/
  | constructorForm (name : String) (needed : Bool)
  /-- only after parsing with `keepAll` -/
  | repeatedName (name : String)
  /-- only after parsing with `onAccess` -/
  | loneSurrogate
  /-- only from `writeCanonical` -/
  | notCanonical
  /-- The derived reader of a recursive type was asked for a value that is not inside the one it reads. The readers of the library
  and those that are derived never do this; one written by hand can, if it stands inside a recursive type and reads
  `d.root`, for example. -/
  | impossible
  /-- a message of a reader written by hand -/
  | custom (message : String)
  deriving DecidableEq, Repr

/-- A value is not what was asked for. -/
structure DecodeError where
  /-- from the root -/
  path : Array PathSegment := #[]
  /-- of the value at fault -/
  pos : Option Position := none
  /-- why -/
  kind : DecodeError.Kind
  deriving DecidableEq, Repr

/-- An error of reading typed data from a text: in the text, or in what it says. -/
inductive ReadError where
  /-- The text was refused. -/
  | parse (e : ParseError)
  /-- The text was read, but a value is not what was asked for. -/
  | decode (e : DecodeError)
  deriving DecidableEq, Repr

/-! ## As text -/

/-- For messages. -/
def Internal.JsonKind.describe : JsonKind → String
  | .null => "null" | .bool => "Boolean" | .number => "number" | .string => "string"
  | .array => "array" | .object => "object"

/-- For messages. -/
def Internal.describeExpected : Expected → String
  | .value => "a value"
  | .valueOrBracket => "a value or ']'"
  | .nameOrBrace => "a name or '}'"
  | .name => "a name"
  | .colon => "':'"
  | .commaOrBracket => "',' or ']'"
  | .commaOrBrace => "',' or '}'"
  | .digit => "a digit"
  | .hexDigit => "a hexadecimal digit"
  | .escape => "an escape"
  | .literal => "'null', 'true' or 'false'"
  | .stringEnd => "the rest of a string"
  | .endOfInput => "the end of the text"

/-- For messages. -/
def Internal.LimitKind.describe : LimitKind → String
  | .bytes => "bytes" | .depth => "levels of nesting" | .digits => "digits in a number"
  | .stringLength => "UTF-16 code units in a string"

/-- A byte for a reader: printable ASCII as it is, others by number. -/
def Internal.describeByte (b : UInt8) : String :=
  if 0x20 ≤ b ∧ b < 0x7F then s!"'{Char.ofUInt8 b}'" else s!"byte {b.toNat}"

/-- For messages: the kind without the position. -/
def ParseError.Kind.describe : ParseError.Kind → String
  | .unexpected e (some b) => s!"expected {Internal.describeExpected e}, found {Internal.describeByte b}"
  | .unexpected e none => s!"expected {Internal.describeExpected e}, found the end of the text"
  | .controlCharacter b => s!"control character in a string ({Internal.describeByte b})"
  | .invalidUtf8 => "invalid UTF-8"
  | .overLimit k n => s!"more than {n} {(Internal.LimitKind.describe k)}"
  | .repeatedName k => s!"repeated name {k.quote}"
  | .loneSurrogate u => s!"lone surrogate (code unit {u.toNat})"

instance : ToString ParseError where
  toString e := s!"line {e.pos.line}, column {e.pos.column}: {e.kind.describe}"

/-- For messages: the kind without path and position. -/
def DecodeError.Kind.describe : DecodeError.Kind → String
  | .wrongType e f => s!"expected {e}, found {(Internal.JsonKind.describe f)}"
  | .missingField k => s!"missing field {k.quote}"
  | .unknownField k => s!"unknown field {k.quote}"
  | .outOfRange t => s!"not a value of type {t}"
  | .notPlainInteger t => s!"expected an integer of type {t} in plain digits (option integers)"
  | .tooManyZeros b => s!"the integer would need more than {b} zeros after its digits (maxZeros)"
  | .expansionBudget b => s!"the numbers up to here would need more than {b} zeros after their digits in all (budget)"
  | .unknownConstructor f e => s!"unknown constructor {f.quote}, expected one of {", ".intercalate (e.toList.map String.quote)}"
  | .wrongLength e f => s!"expected {e} elements, found {f}"
  | .notOneName => "expected an object with one name"
  | .constructorForm k true => s!"constructor {k.quote} needs arguments"
  | .constructorForm k false => s!"constructor {k.quote} has no arguments"
  | .repeatedName k => s!"repeated name {k.quote}"
  | .loneSurrogate => "lone surrogate"
  | .notCanonical => "the number is not the shortest form of a floating-point number"
  | .impossible => "a part that is not inside the whole"
  | .custom m => m

/-- A name in a path: in quotation marks if it is empty or could be taken for something else, as `"a.b"`. -/
def Internal.describeName (k : String) : String :=
  if k.isEmpty || k.any (fun (c : Char) => c.isWhitespace || c.val < 0x20 || ".[]:\"".contains c) then k.quote else k

/-- `servers[2].port`, or `"a.b"[2].""` with the names `a.b` and the empty one. -/
def describePath (path : Array PathSegment) : String :=
  path.foldl (init := "") fun s p => match p with
    | .name k => (if s.isEmpty then s else s ++ ".") ++ Internal.describeName k
    | .index i => s ++ "[" ++ toString i ++ "]"

/-- `line 2, column 24, at shape.circle.r: not a value of type Nat`; what is not known, or empty, is left out. -/
instance : ToString DecodeError where
  toString e :=
    let pos := e.pos.map fun p => s!"line {p.line}, column {p.column}"
    let path := if e.path.isEmpty then none else some (describePath e.path)
    match pos, path with
    | some p, some q => s!"{p}, at {q}: {e.kind.describe}"
    | some p, none | none, some p => s!"{p}: {e.kind.describe}"
    | none, none => e.kind.describe

instance : ToString ReadError where
  toString | .parse e => toString e | .decode e => toString e

end JsonLib
