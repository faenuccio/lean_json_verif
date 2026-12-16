/-
# Options for reading and writing
-/
module

@[expose] public section

namespace JsonLib

/-- Which member counts if a name is repeated. `keepAll`: a repeated name is an error when it is looked
up. -/
inductive RepeatedNames where
  | reject | keepFirst | keepLast | keepAll
  deriving DecidableEq, Repr

/-- What is done with a surrogate that stands alone. `onAccess`: an error when that string is asked for;
`replace`: each by U+FFFD. -/
inductive LoneSurrogates where
  | onAccess | reject | replace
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

/-- How a text is read. Every field has a default; with the defaults every JSON text is accepted by `Doc.parse`. -/
structure ReadOptions where
  /-- which of several members with the same name counts -/
  repeatedNames : RepeatedNames := .keepLast
  /-- what is done with half of a surrogate pair, such as `"\ud800"`, which is no character -/
  loneSurrogates : LoneSurrogates := .onAccess
  /-- what is refused as too large; by default nothing -/
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  deriving DecidableEq, Repr

/-- Where whitespace stands. `compact`: nowhere. `indent`: each element and member on a line of its own, `width`
spaces further to the right than what it belongs to. The size of indented text can grow with the square of the depth. -/
inductive Layout where
  | compact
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
