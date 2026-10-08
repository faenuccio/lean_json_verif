/-
# Hand-written `ToJson` and `FromJson` instances

`JsonLib.ToJson α` says how to turn an `α` into a `Json`; `JsonLib.FromJson α` how to decode one,
with an error message on failure. Write them by hand when the JSON shape should differ from the
Lean structure (renamed fields, a different encoding, validation); otherwise derive them (see
`Deriving.lean`).
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace JsonExamples.Instances

/-- A point in the plane, encoded as a two-element array `[x, y]` rather than as an object. -/
structure Point where
  x : Int
  y : Int
  deriving BEq, Repr

instance : ToJson Point where
  toJson p := Json.arr #[toJson p.x, toJson p.y]

instance : FromJson Point where
  fromJson? j := do
    let #[x, y] ← j.getArr? | throw "expected a point [x, y]"
    return { x := ← fromJson? x, y := ← fromJson? y }

#guard (toJson (Point.mk 3 (-4))).compress == "[3,-4]"
#guard (fromJson? (Json.arr #[1, 2]) : Except String Point).toOption == some ⟨1, 2⟩
#guard (fromJson? (Json.arr #[1]) : Except String Point) matches .error "expected a point [x, y]"

/-- A user, with a JSON field name (`e-mail`) that is not a Lean identifier, an optional field,
and validation on decoding. -/
structure User where
  name : String
  email : String
  age : Option Nat
  deriving BEq, Repr

instance : ToJson User where
  toJson u := Json.mkObj <|
    [("name", toJson u.name), ("e-mail", toJson u.email)] ++ Json.opt "age" u.age

instance : FromJson User where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let email ← j.getObjValAs? String "e-mail"
    unless email.contains '@' do throw s!"invalid e-mail address: {email}"
    -- an absent field and `null` both decode to `none`
    let age ← j.getObjValAs? (Option Nat) "age"
    return { name, email, age }

def ada : User := { name := "Ada", email := "ada@example.org", age := none }

-- `Json.opt` leaves the member out when the value is `none`.
#guard (toJson ada).compress == "{\"e-mail\":\"ada@example.org\",\"name\":\"Ada\"}"

/-- Decode a user from text: parsing and decoding chain in `Except String`. -/
def parseUser (s : String) : Except String User := do
  fromJson? (← Json.parse s)

#guard (parseUser "{\"name\":\"Ada\",\"e-mail\":\"ada@example.org\",\"age\":36}").toOption
  == some { ada with age := some 36 }
#guard parseUser "{\"name\":\"Ada\",\"e-mail\":\"nowhere\"}"
  matches .error "invalid e-mail address: nowhere"
#guard parseUser "{\"name\":\"Ada\"}" matches .error _

-- Round trip through text.
#guard (parseUser (toJson ada).compress).toOption == some ada

/-! ## Instances provided by the library

Instances exist for `Bool`, `Nat`, `Int`, `String`, `Float`, `Unit`, `Option`, `Array`, `List`,
pairs, `Lean.Name`, `System.FilePath`, `UInt64`, `USize`, `Std.TreeMap String α` and `Json`
itself, so they compose. -/

#guard (toJson [(1, "one"), (2, "two")]).compress == "[[1,\"one\"],[2,\"two\"]]"
#guard (fromJson? (Json.arr #[.null, 3]) : Except String (Array (Option Nat))).toOption
  == some #[none, some 3]

end JsonExamples.Instances
