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

structure ReadOptions where
  repeatedNames : RepeatedNames := .keepLast
  loneSurrogates : LoneSurrogates := .onAccess
  /-- Skip a byte order mark at the start (RFC 8259 §8.1 allows it). -/
  skipBom : Bool := false
  deriving DecidableEq, Repr

end JsonLib
