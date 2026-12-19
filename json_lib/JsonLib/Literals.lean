/-
# Literals

Number literals for `JsonNumber` and `Json`, coercions to `Json`, and the syntax `json%` for a tree in the notation of
JSON.
-/
module

public import JsonLib.Edit
public import JsonLib.ToJson
public meta import Lean.Syntax

@[expose] public section

namespace JsonLib

namespace JsonNumber

instance (n : Nat) : OfNat JsonNumber n := ⟨.ofInt n⟩
/-- Exactly the decimal fraction that is written. -/
instance : OfScientific JsonNumber := ⟨fun c neg x => make false c (if neg then -x else x)⟩
/-- `-0` is `0`. -/
instance : Neg JsonNumber := ⟨fun n => make (!n.neg) n.coeff n.exp⟩
/-- As `Json.write` writes it. -/
instance : ToString JsonNumber := ⟨Internal.pushNumber ""⟩
instance : Repr JsonNumber := ⟨fun n _ => toString n⟩

end JsonNumber

namespace Json

instance : Coe Int JsonNumber := ⟨.ofInt⟩
instance : Coe Nat JsonNumber := ⟨.ofNat⟩
instance : Coe String Json := ⟨.str⟩
instance : Coe Bool Json := ⟨.bool⟩
instance : Coe JsonNumber Json := ⟨.num⟩
instance : Coe Int Json := ⟨fun i => .num (.ofInt i)⟩
instance : Coe Nat Json := ⟨fun n => .num (.ofNat n)⟩
instance (n : Nat) : OfNat Json n := ⟨.num (.ofInt n)⟩
instance : OfScientific Json := ⟨fun c neg x => .num (OfScientific.ofScientific c neg x)⟩
/-- The compact text. -/
instance : Repr Json := ⟨fun j _ => j.write⟩

end Json

/-- A tree within `json%`. -/
declare_syntax_cat jsonTree
/-- The name of a member within `json%`. -/
declare_syntax_cat jsonName

/-- `"a"` is the name `"a"`. -/
syntax str : jsonName
/-- `a` is the name `"a"`. -/
syntax ident : jsonName
/-- `(s)` is the name `s`, a term of type `String`. -/
syntax "(" term ")" : jsonName

/-- `null`, `true` or `false`; they do not become keywords. -/
syntax ident : jsonTree
/-- A string. -/
syntax str : jsonTree
/-- An integer, as `1` or `-2`. -/
syntax "-"? num : jsonTree
/-- A number with a fraction or an exponent, as `2.5` or `-1e3`: exactly the decimal fraction that is written. -/
syntax "-"? scientific : jsonTree
/-- An array. -/
syntax "[" jsonTree,* "]" : jsonTree
/-- An object; of repeated names the last counts. -/
syntax "{" (jsonName ": " jsonTree),* "}" : jsonTree
/-- A term of a type with `ToJson`. -/
syntax "(" term (" : " term)? ")" : jsonTree

/-- Refused: an antiquotation for the syntax of Lean core's `json%`. -/
syntax (name := Internal.coreTree) "$" noWs (ident <|> ("(" term ")")) noWs ":" noWs &"json" : jsonTree

/-- A tree in the notation of JSON. A term in parentheses stands for its `toJson`, or for a name, which is then a `String`:
`json% {"name": (s), sizes: [1, 2.5, (n + 1)], (key): null}`. Of repeated names the last counts. As in Lean core, names need no
quotation marks, and values can also be given as `$x` and `$(e)`: what `json%` of Lean core accepts and this one did not would be read
by that of Lean core, as a `Lean.Json`. -/
syntax:max (name := Internal.jsonQuote) (priority := high) "json% " jsonTree : term

macro_rules
  | `(json% $i:ident) => match i.getId.eraseMacroScopes with
    | `null => `(Json.null)
    | `true => `(Json.bool true)
    | `false => `(Json.bool false)
    | _ => Lean.Macro.throwErrorAt i "expected a JSON value; a Lean term is put in parentheses"
  | `(json% $s:str) => `(Json.str $s)
  | `(json% $n:num) => `(Json.num $n)
  | `(json% -$n:num) => `(Json.num (-$n))
  | `(json% $n:scientific) => `(Json.num $n)
  | `(json% -$n:scientific) => `(Json.num (-$n))
  | `(json% [$xs,*]) => do
    let xs ← xs.getElems.mapM fun x => `(json% $x)
    `(Json.arr #[$xs,*])
  | `(json% {$[$ks:jsonName : $vs:jsonTree],*}) => do
    let ms ← (ks.zip vs).mapM fun (k, v) => match k with
      | `(jsonName| $s:str) => `(($s, json% $v))
      | `(jsonName| ($t)) => `(($t, json% $v))
      | `(jsonName| $i:ident) => do
        let n := i.getId.eraseMacroScopes
        let s := n.toString (escape := false)
        if s ≠ n.toString then Lean.Macro.throwErrorAt i "this name has to be put in quotation marks"
        `(($(Lean.quote s), json% $v))
      | _ => Lean.Macro.throwErrorAt k "expected a name; a Lean term is put in parentheses"
    `(Json.mkObj [$ms,*])
  | `(json% ($t:term)) => `(toJson $t)
  | `(json% ($t:term : $α:term)) => `(toJson ($t : $α))
  | `(json% $x) =>
    if x.raw.isOfKind ``Internal.coreTree then
      Lean.Macro.throwErrorAt x "syntax of the `json%` of Lean core cannot stand in that of JsonLib"
    else if x.raw.isAntiquot then `(toJson $(⟨x.raw.getAntiquotTerm⟩)) else Lean.Macro.throwErrorAt x "expected a JSON value"

end JsonLib
