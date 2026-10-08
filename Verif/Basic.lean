/-
Root of the verification library. The theorems are developed in the later stages of the
project; this file fixes the imports shared by all of them.
-/
module

public import Batteries
public import JsonGrammar
public import JsonLib
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace JsonVerif

/-- The parser under verification. -/
abbrev parse := JsonLib.Json.parse

/-- The printer under verification. -/
abbrev compress := JsonLib.Json.compress

end JsonVerif
