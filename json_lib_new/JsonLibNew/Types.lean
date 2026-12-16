/-
# The tree

`Json` is for building and changing data. An object keeps its members in the order of the text, and its
names are distinct by construction.
-/
module

public import JsonLibNew.Number

@[expose] public section

namespace JsonLib

/-- The names of an object: distinct by construction, in the order of the text. -/
structure Names where
  /-- the names -/
  keys : Array String
  /-- No name occurs twice. `Names.ofKeys?` checks this. -/
  distinct : keys.toList.Nodup
  deriving DecidableEq

/-- A JSON value as a tree, for building and changing data. Every tree can be written. `==` compares values and ignores the order
of members. -/
inductive Json where
  /-- `null` -/
  | null
  /-- `true` or `false` -/
  | bool (b : Bool)
  /-- a number, exactly -/
  | num (n : JsonNumber)
  /-- a string; it has no lone surrogates, since a `String` cannot have any -/
  | str (s : String)
  /-- an array -/
  | arr (elems : Array Json)
  /-- The members are the pairs at equal positions. If the lengths differ, the surplus is ignored
  without a warning. -/
  | obj (names : Names) (values : Array Json)
  deriving Inhabited

/-- The kinds of JSON values. -/
inductive JsonKind where
  /-- `null` -/
  | null
  /-- `true` or `false` -/
  | bool
  /-- a number -/
  | number
  /-- a string -/
  | string
  /-- an array -/
  | array
  /-- an object -/
  | object
  deriving DecidableEq, Repr

end JsonLib
