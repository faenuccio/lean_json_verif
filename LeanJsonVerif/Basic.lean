/-
Root of the verification library. The theorems are developed in the later stages of the
project; this file fixes the imports shared by all of them.
-/
import Batteries
import JsonSpec
import JsonImpl

namespace LeanJsonVerif

/-- The parser under verification. -/
abbrev parse := JsonImpl.Json.parse

/-- The printer under verification. -/
abbrev compress := JsonImpl.Json.compress

end LeanJsonVerif
