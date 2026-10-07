/-
# The `json%` syntax

`json% …` writes a `Json` value in JSON notation inside Lean code. Object keys may be identifiers
or strings; `$(e)` inserts any Lean term with a `ToJson` instance.
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace JsonExamples.Syntax

def literal : Json := json% {
  name : "Ada",
  "e-mail" : "ada@example.org",
  languages : ["en", "fr"],
  born : 1815,
  height : 1.65,
  offset : -3,
  active : true,
  spouse : null
}

#guard literal.compress ==
  "{\"active\":true,\"born\":1815,\"e-mail\":\"ada@example.org\",\"height\":1.65,\"languages\":[\"en\",\"fr\"],\"name\":\"Ada\",\"offset\":-3,\"spouse\":null}"

/-! ## Antiquotations -/

def greeting (name : String) (count : Nat) (tags : List String) : Json :=
  json% { greeting : $(s!"hello, {name}"), count : $(count + 1), tags : $(tags) }

#guard (greeting "Ada" 1 ["x"]).compress == "{\"count\":2,\"greeting\":\"hello, Ada\",\"tags\":[\"x\"]}"

/-! ## Core's `json%`

Core Lean defines a `json%` of its own, for `Lean.Json`. In a file that imports `JsonLib`, `json%`
is always `JsonLib`'s (its syntax has higher priority), so no type ascription is needed. To build
a `Lean.Json`, convert: `(json% …).toLean`, with `JsonLib.Interop` (see `Interop.lean`). -/

#guard (json% [1, null]).compress == "[1,null]"

end JsonExamples.Syntax
