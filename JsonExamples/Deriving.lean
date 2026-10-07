/-
# Deriving `ToJson` and `FromJson`

`deriving ToJson, FromJson` generates both instances. With `open JsonLib` the class names resolve
to `JsonLib`'s classes; if `Lean` is open as well, write `deriving JsonLib.ToJson,
JsonLib.FromJson` (see `Interop.lean`).

The encoding is the same as that of Lean core:

* a structure becomes an object with one member per field; a field whose name ends in `?` and
  whose type is an `Option` is left out when `none`, and its member name drops the `?`;
* a constructor without arguments becomes its name as a string;
* a constructor with named arguments becomes `{"ctor": {"arg": …}}`, and one with a single
  unnamed argument `{"ctor": …}`.
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace JsonExamples.Deriving

/-! ## Structures -/

structure Config where
  host : String
  port : Nat
  tags : List String
  timeout? : Option Nat := none
  deriving ToJson, FromJson, BEq, Repr

def config : Config := { host := "localhost", port := 8080, tags := ["dev"] }

#guard (toJson config).compress == "{\"host\":\"localhost\",\"port\":8080,\"tags\":[\"dev\"]}"
#guard (toJson { config with timeout? := some 30 }).compress
  == "{\"host\":\"localhost\",\"port\":8080,\"tags\":[\"dev\"],\"timeout\":30}"
#guard (fromJson? (toJson config) : Except String Config).toOption == some config

-- A missing required field is reported with the structure and field name.
#eval (fromJson? (Json.mkObj [("host", "h")]) : Except String Config)

/-! ## Enumerations and inductive types -/

inductive Level where
  | debug | info | warn
  deriving ToJson, FromJson, BEq, Repr

#guard (toJson Level.warn).compress == "\"warn\""
#guard (fromJson? (Json.str "info") : Except String Level).toOption == some .info

inductive Shape where
  | circle (radius : Nat)
  | rect (width height : Nat)
  deriving ToJson, FromJson, BEq, Repr

#guard (toJson (Shape.rect 2 3)).compress == "{\"rect\":{\"height\":3,\"width\":2}}"
#guard (fromJson? (toJson (Shape.circle 5)) : Except String Shape).toOption == some (.circle 5)

/-! ## Nesting and recursion

Derived instances use the instances of the field types, so derived types nest; recursive types
work too. -/

structure Drawing where
  title : String
  shapes : Array Shape
  level : Level
  deriving ToJson, FromJson, BEq, Repr

def drawing : Drawing := { title := "d", shapes := #[.circle 1, .rect 1 2], level := .info }

#guard (fromJson? (toJson drawing) : Except String Drawing).toOption == some drawing
-- the round trip through text, as an application would do it
#guard (Json.parse (toJson drawing).compress >>= fromJson? : Except String Drawing).toOption
  == some drawing

inductive Tree where
  | leaf
  | node (left : Tree) (value : Nat) (right : Tree)
  deriving ToJson, FromJson, BEq, Repr

def tree : Tree := .node (.node .leaf 1 .leaf) 2 .leaf

#guard (toJson tree).compress
  == "{\"node\":{\"left\":{\"node\":{\"left\":\"leaf\",\"right\":\"leaf\",\"value\":1}},\"right\":\"leaf\",\"value\":2}}"
#guard (fromJson? (toJson tree) : Except String Tree).toOption == some tree

end JsonExamples.Deriving
