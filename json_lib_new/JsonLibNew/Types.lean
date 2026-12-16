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
  keys : Array String
  distinct : keys.toList.Nodup
  deriving DecidableEq

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  /-- The members are the pairs at equal positions. If the lengths differ, the surplus is ignored
  without a warning. -/
  | obj (names : Names) (values : Array Json)
  deriving Inhabited

/-- The kinds of JSON values. -/
inductive JsonKind where
  | null | bool | number | string | array | object
  deriving DecidableEq, Repr

end JsonLib
