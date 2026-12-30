/-
# Options for reading and writing
-/
module

@[expose] public section

namespace JsonLib

/-- Which member counts if a name is repeated in an object. -/
inductive RepeatedNames where
  /-- none: the text is refused -/
  | reject
  /-- the first -/
  | keepFirst
  /-- the last, as in most software -/
  | keepLast
  /-- The text is accepted, and a repeated name is an error when it is looked up. `allMembers?` gives all its members. For a tree
  this is `reject`. -/
  | keepAll
  deriving DecidableEq, Repr

/-- What is done with a surrogate that stands alone, such as `"\ud800"`. -/
inductive LoneSurrogates where
  /-- The text is accepted, and it is an error when that string is asked for. `units?` gives its code units. For a tree this is
  `reject`. -/
  | onAccess
  /-- The text is refused. -/
  | reject
  /-- Each is read as U+FFFD, the replacement character. -/
  | replace
  deriving DecidableEq, Repr

/-- Limits on a text; `none`: no limit. A text beyond one of them is refused. -/
structure Limits where
  /-- without a byte order mark that is skipped -/
  maxBytes : Option Nat := none
  /-- of nested arrays and objects; `[]` has depth 1 -/
  maxDepth : Option Nat := none
  /-- of one number as it is written, its exponent included -/
  maxDigits : Option Nat := none
  /-- of one string or name, in UTF-16 code units -/
  maxStringLength : Option Nat := none
  deriving DecidableEq, Repr

/-- How a text is read. Every field has a default; with the defaults every JSON text is accepted by `Doc.parseBytes`. -/
structure ReadOptions where
  /-- which of several members with the same name counts -/
  repeatedNames : RepeatedNames := .keepLast
  /-- what is done with half of a surrogate pair, such as `"\ud800"`, which is no character -/
  loneSurrogates : LoneSurrogates := .onAccess
  /-- what is refused as too large; by default nothing -/
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  /-- How many zeros may follow the coefficient of a number that is turned into an `Int` or `Nat`; `none`: no limit. It has an
  effect only on these conversions, never on what is parsed: `1e1000000000` is read whatever is set here, but as an integer
  it needs about 400 MB, and an exponent of 2^32 or more on a coefficient other than 0 makes `Nat.pow` panic, which ends the
  program. So the default is not safe for texts from others. Zeros that stand in the text count as well: `80` is 8 with
  one zero, and is refused with the limit 0. The integers of fixed size and `Float` need no limit. -/
  maxZeros : Option Nat := none
  deriving DecidableEq, Repr

/-- Where whitespace stands. -/
inductive Layout where
  /-- nowhere -/
  | compact
  /-- Each element and member stands on a line of its own, `width` spaces further to the right than what it belongs to. The size
  of the text can grow with the square of the depth. -/
  | indent (width : Nat := 2)
  deriving DecidableEq, Repr

/-- How a tree is written. -/
structure WriteOptions where
  /-- the whitespace between the parts -/
  layout : Layout := .compact
  /-- Write the characters from U+0080 on as `\u` escapes. -/
  asciiOnly : Bool := false
  deriving DecidableEq, Repr

end JsonLib
