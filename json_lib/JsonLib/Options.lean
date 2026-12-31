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
  /-- Without a byte order mark that is skipped. Checked first, before the text is copied or indexed; the index of a text has
  at most one entry for each byte (`index_size`), so this limit also bounds the index. The other limits are checked when the
  index is complete. -/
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
  /-- How many zeros may follow the digits of a number that is turned into an `Int` or `Nat`. A number with more is refused
  with the error `tooManyZeros`; it is never rounded or cut. It has an effect only on these conversions, never on what is
  parsed: `1e1000000000` is read whatever is set here, and stays exact as a `JsonNumber`. Zeros that stand in the text count
  as well: `80` is 8 with one zero. The integers of fixed size and `Float` need no limit.

  By default 5000, more than the 4300 digits to which Python limits the conversion of a text to `int`. With it an integer
  takes at most about 2 KB more than its digits, so an array of numbers such as `1e5000`, decoded as integers, needs about
  450 bytes for each byte of its text (measured: 321 MB for 100000 of them, a text of 700 KB); `fromBytesWithin?` also bounds
  the sum of the zeros of all numbers. `none` is no limit: then
  `1e1000000000` becomes an integer of about 400 MB, and an exponent of 2^32 or more on a coefficient other than 0 makes
  `Nat.pow` panic, which ends the program; so `none` is not safe for texts from others. -/
  maxZeros : Option Nat := some 5000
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
