/-
# Examples: changing over from `Lean.Json`
-/
module

public import JsonLibNew.Interop
public import JsonLibNew
public meta import JsonLibNew.Interop
public meta import JsonLibNew

public meta section

namespace JsonLib.ExampleInterop

def sample : Json := json% {"b": [1, 2.50, -3e3, 1e-7, null], "a": {"y": true, "x": "s"}, "c": [], "d": {}}

-- The members come in the order of their names, the zeros are written out.
#guard sample.toLean.compress = "{\"a\":{\"x\":\"s\",\"y\":true},\"b\":[1,2.5,-3000,0.0000001,null],\"c\":[],\"d\":{}}"
#guard Json.ofLean sample.toLean == sample
#guard (Json.ofLean sample.toLean).write = "{\"a\":{\"x\":\"s\",\"y\":true},\"b\":[1,2.5,-3000,1e-7,null],\"c\":[],\"d\":{}}"
#guard (Lean.Json.parse "{\"b\":[1.0,1],\"a\":0.10}").toOption.map (Json.ofLean · |>.write) = some "{\"a\":0.1,\"b\":[1,1]}"

#guard (json% [1e5]).toLeanUpTo? (some 4) matches .error (.tooManyZeros 4)
#guard (json% [1e5]).toLeanUpTo? (some 5) matches .ok _

/-! ## A type with the instances of Lean's core library -/

structure P where
  x : Nat
  y? : Option String
  deriving Lean.ToJson, Lean.FromJson, BEq

instance : ToJson P := .ofLean
instance : FromJson P := .ofLean

#guard toJsonString #[({ x := 1, y? := none } : P), { x := 2, y? := some "a" }] = "[{\"x\":1},{\"x\":2,\"y\":\"a\"}]"
#guard (fromString? (Array P) "[{\"x\":1},{\"x\":7,\"y\":\"a\"}]").toOption == some #[⟨1, none⟩, ⟨7, some "a"⟩]
#guard match fromString? (Array P) "[{\"x\":1},{\"x\":\"a\"}]" with
  | .ok _ => false
  | .error e => toString e = "line 1, column 10, at [1]: JsonLib.ExampleInterop.P.x: Natural number expected"

end JsonLib.ExampleInterop
