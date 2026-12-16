/-
# Options for reading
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

structure ReadOptions where
  repeatedNames : RepeatedNames := .keepLast
  loneSurrogates : LoneSurrogates := .onAccess
  limits : Limits := {}
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  deriving DecidableEq, Repr

end JsonLib
