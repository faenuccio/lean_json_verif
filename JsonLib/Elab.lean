/-
Copyright (c) 2022 E.W.Ayers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: E.W.Ayers, Wojciech Nawrocki
-/
module

public import JsonLib.FromToJson
public meta import Lean.Syntax

public section

/-!
# JSON-like syntax for Lean.

Now you can write

```lean
open JsonLib.Json

#eval json% {
  hello : "world",
  cheese : ["edam", "cheddar", {kind : "spicy", rank : 100.2}],
  lemonCount : 100e30,
  isCool : true,
  isBug : null,
  lookACalc: $(23 + 54 * 2)
}
```
-/

namespace JsonLib.Json
open Lean

/-- Json syntactic category -/
declare_syntax_cat jsonLib (behavior := symbol)
/-- Json null value syntax. -/
syntax "null" : jsonLib
/-- Json true value syntax. -/
syntax "true" : jsonLib
/-- Json false value syntax. -/
syntax "false" : jsonLib
/-- Json string syntax. -/
syntax str : jsonLib
/-- Json number negation syntax for ordinary numbers. -/
syntax "-"? num : jsonLib
/-- Json number negation syntax for scientific numbers. -/
syntax "-"? scientific : jsonLib
/-- Json array syntax. -/
syntax "[" jsonLib,* "]" : jsonLib
/-- Json identifier syntax. -/
syntax jsonIdent := ident <|> str
/-- Json key/value syntax. -/
syntax jsonField := jsonIdent ": " jsonLib
/-- Json object syntax. -/
syntax "{" jsonField,* "}" : jsonLib
/-- Allows to use Json syntax in a Lean file. It has higher priority than the `json%` of Lean core,
so that in a file importing `JsonLib` it always builds a `JsonLib.Json`. -/
syntax (priority := high) "json% " jsonLib : term


macro_rules
  | `(json% null)           => `(JsonLib.Json.null)
  | `(json% true)           => `(JsonLib.Json.bool Bool.true)
  | `(json% false)          => `(JsonLib.Json.bool Bool.false)
  | `(json% $n:str)         => `(JsonLib.Json.str $n)
  | `(json% $n:num)         => `(JsonLib.Json.num $n)
  | `(json% $n:scientific)  => `(JsonLib.Json.num $n)
  | `(json% -$n:num)        => `(JsonLib.Json.num (-$n))
  | `(json% -$n:scientific) => `(JsonLib.Json.num (-$n))
  | `(json% [$[$xs],*])     => `(JsonLib.Json.arr #[$[json% $xs],*])
  | `(json% {$[$ks:jsonIdent : $vs:jsonLib],*}) => do
    let ks : Array (TSyntax `term) ← ks.mapM fun
      | `(jsonIdent| $k:ident) => pure (k.getId |> toString |> quote)
      | `(jsonIdent| $k:str)   => pure k
      | _                     => Macro.throwUnsupported
    `(JsonLib.Json.mkObj [$[($ks, json% $vs)],*])
  | `(json% $stx)           =>
    if stx.raw.isAntiquot then
      let stx := ⟨stx.raw.getAntiquotTerm⟩
      `(JsonLib.toJson $stx)
    else
      Macro.throwUnsupported

end JsonLib.Json
