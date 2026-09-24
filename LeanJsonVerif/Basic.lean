/-
Root of the verification library. The theorems are developed in the later stages of the
project; this file fixes the imports shared by all of them.
-/
import Batteries
import JsonSpec
import Lean.Data.Json

namespace LeanJsonVerif

/-- The parser under verification. -/
abbrev parse := Lean.Json.parse

/-- The printer under verification. -/
abbrev compress := Lean.Json.compress

end LeanJsonVerif
