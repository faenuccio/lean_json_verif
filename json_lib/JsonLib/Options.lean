/-
# Options for reading and writing
-/
module

@[expose] public section

namespace JsonLib

/-- Which member counts if a name is repeated in an object. -/
inductive RepeatedNames where
  /-- none: the text is refused; the default -/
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
  /-- Maximum input bytes, excluding a skipped byte order mark. `Doc.parseBytes` checks this before building the index,
  which has at most one entry per byte. The other text limits are checked after indexing. For input from a connection,
  bound the bytes received separately. -/
  maxBytes : Option Nat := none
  /-- of nested arrays and objects; `[]` has depth 1 -/
  maxDepth : Option Nat := none
  /-- Maximum digits in one number as written, including exponent digits. Signs and punctuation do not count. -/
  maxDigits : Option Nat := none
  /-- of one string or name, in UTF-16 code units -/
  maxStringLength : Option Nat := none
  deriving DecidableEq, Repr

/-- Policies and limits for reading JSON. Document parsing can retain repeated names and unpaired surrogate escapes.
Tree parsing requires distinct names and valid Lean strings. -/
structure ReadOptions where
  /-- which of several members with the same name counts; by default none: a text with a repeated name is refused -/
  repeatedNames : RepeatedNames := .reject
  /-- what is done with half of a surrogate pair, such as `"\ud800"`, which is no character -/
  loneSurrogates : LoneSurrogates := .onAccess
  /-- what is refused as too large; by default nothing -/
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  /-- Maximum zeros appended per conversion to `Int` or `Nat`. This includes zeros present in the input. For example,
  `80` has coefficient 8 and exponent 1. Conversions over the limit return `tooManyZeros`. Parsing still stores the
  number exactly, and fixed-width integer and `Float` conversions are unaffected.

  Defaults to 5000. With `none`, a short number can expand into a very large integer. Keep a limit if you don't control
  the input, and use `fromBytesWithin?` to also bound total expansion across the input. -/
  maxZeros : Option Nat := some 5000
  deriving DecidableEq, Repr

/-- Where whitespace stands. -/
inductive Layout where
  /-- No whitespace between tokens. -/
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
