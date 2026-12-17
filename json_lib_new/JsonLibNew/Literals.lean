/-
# Literals

Number literals for `JsonNumber` and `Json`, coercions to `Json`, and the syntax `json%` for a tree in the notation of
JSON.
-/
module

public import JsonLibNew.Edit
public import JsonLibNew.ToJson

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

instance : Coe String Json := ⟨.str⟩
instance : Coe Bool Json := ⟨.bool⟩
instance : Coe JsonNumber Json := ⟨.num⟩
instance : Coe Int Json := ⟨fun i => .num (.ofInt i)⟩
instance : Coe Nat Json := ⟨fun n => .num (.ofInt n)⟩
instance (n : Nat) : OfNat Json n := ⟨.num (.ofInt n)⟩
instance : OfScientific Json := ⟨fun c neg x => .num (OfScientific.ofScientific c neg x)⟩
/-- The compact text. -/
instance : Repr Json := ⟨fun j _ => j.write⟩

end Json

/-- A tree within `json%`. -/
declare_syntax_cat jsonTree
/-- The name of a member within `json%`. -/
declare_syntax_cat jsonName

syntax str : jsonName
syntax "(" term ")" : jsonName

/-- `null`, `true` or `false`; they do not become keywords. -/
syntax ident : jsonTree
syntax str : jsonTree
syntax ("-" noWs)? num : jsonTree
syntax ("-" noWs)? scientific : jsonTree
syntax "[" jsonTree,* "]" : jsonTree
syntax "{" (jsonName ": " jsonTree),* "}" : jsonTree
/-- A term of a type with `ToJson`. -/
syntax "(" term (" : " term)? ")" : jsonTree

/-- A tree in the notation of JSON. A term in parentheses stands for its `toJson`, or for a name, which is then a `String`:
`json% {"name": (s), "sizes": [1, 2.5, (n + 1)], (key): null}`. Of repeated names the last counts. -/
syntax:max (name := jsonQuote) (priority := high) "json% " jsonTree : term

macro_rules
  | `(json% $i:ident) => match i.getId with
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
      | _ => Lean.Macro.throwUnsupported
    `(Json.mkObj [$ms,*])
  | `(json% ($t:term)) => `(toJson $t)
  | `(json% ($t:term : $α:term)) => `(toJson ($t : $α))

end JsonLib
