/-
# Working alongside Lean core's `Lean.Json`

Lean core has its own JSON type, `Lean.Json`, used by Lake, the language server and many
packages. `JsonLib.Interop` (imported separately, it is not part of `import JsonLib`) converts
between the two and lets types with core instances be used with `JsonLib`.

When both `Lean` and `JsonLib` are open, the names `Json`, `ToJson`, `toJson`, `FromJson` and
`fromJson?` are ambiguous. Either qualify them, or hide core's names:

```
open Lean hiding Json ToJson toJson FromJson fromJson?
open JsonLib
```
-/
module

import Lean.Data.Json
import JsonLib
import JsonLib.Interop
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import Lean.Data.Json
meta import JsonLib
meta import JsonLib.Interop

open Lean hiding Json ToJson toJson FromJson fromJson?
open JsonLib

namespace JsonExamples.Interop

/-! ## Converting values -/

/-- A value in core's type, as handed over by some core API. -/
def fromCore : Lean.Json := Lean.Json.mkObj [("id", 1), ("method", "initialize")]

def mine : Json := Json.ofLean fromCore

#guard mine.compress == "{\"id\":1,\"method\":\"initialize\"}"
#guard Json.ofLean mine.toLean == mine

/-! ## Deriving with both libraries in scope

With `Lean` open, write the class names qualified; both libraries' instances can be derived for
the same type. -/

structure Message where
  id : Nat
  method : String
  deriving JsonLib.ToJson, JsonLib.FromJson, Lean.ToJson, Lean.FromJson, BEq

#guard toJson (Message.mk 1 "initialize") == mine
#guard (Lean.toJson (Message.mk 1 "initialize")) == fromCore

/-! ## Types with only core instances

`JsonLib.Interop` provides low-priority instances `[Lean.ToJson α] → JsonLib.ToJson α` and
`[Lean.FromJson α] → JsonLib.FromJson α`, so a type from a package that only knows core's classes
still works with `JsonLib`. -/

structure Legacy where
  x : Nat
  deriving Lean.ToJson, Lean.FromJson, BEq

#guard (toJson (Legacy.mk 3)).compress == "{\"x\":3}"
#guard (fromJson? (Json.mkObj [("x", (3 : Nat))]) : Except String Legacy).toOption == some ⟨3⟩

/-! ## `json%` with both libraries imported

In a file that imports `JsonLib`, `json%` is `JsonLib`'s, whatever else is imported. A core value
is obtained by conversion. -/

def coreValue : Lean.Json := (json% {a : 1}).toLean

#guard coreValue == Lean.Json.mkObj [("a", 1)]

end JsonExamples.Interop
