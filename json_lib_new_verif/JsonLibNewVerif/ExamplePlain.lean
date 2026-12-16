/-
# Examples: deriving in a file without `module`, and what deriving refuses

A module cannot import this file, so it is a root of the library of its own in `lakefile.toml`.
-/
import JsonLibNewVerif

namespace JsonLib.ExamplePlain

structure Point where
  x : Int
  y : Int := x
  deriving FromJson, FromJsonSpec, FromJsonErrors, DecidableEq

inductive Path (α : Type) where
  | stop
  | go (to : α) (next : Path α)
  deriving FromJson, FromJsonSpec, FromJsonErrors

private structure Hidden where
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors

#guard (fromString? Point "{\"x\":-1}").toOption = some ⟨-1, -1⟩
#guard (fromString? (Path Point) "{\"go\":{\"to\":{\"x\":1},\"next\":\"stop\"}}").isOk
#guard (fromString? Hidden "{\"a\":1}").isOk

/-- info: 'JsonLib.ExamplePlain.instFromJsonSpecPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instFromJsonSpecPath
/-- info: 'JsonLib.ExamplePlain.instFromJsonErrorsPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instFromJsonErrorsPath

/-! ## What deriving refuses -/

/--
error: cannot derive a reader: the field `pos` is a proof
-/
#guard_msgs in
structure Proof where
  n : Nat
  pos : 0 < n
  deriving FromJson

/--
error: cannot derive a reader: the type of the field `v` depends on another part
  Fin x.n
-/
#guard_msgs in
structure Dependent where
  n : Nat
  v : Fin n
  deriving FromJson

/--
error: cannot derive a reader: the type of the field `α` is not in `Type`
  Type
-/
#guard_msgs in
structure Large where
  α : Type
  deriving FromJson

/--
error: failed to synthesize
  FromJson (Nat → Nat)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
structure NoReader where
  f : Nat → Nat
  deriving FromJson

/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Twice`: two of its parts have the name "b" in JSON
-/
#guard_msgs in
@[json_names a => "b"] structure Twice where
  a : Nat
  b : Nat
  deriving FromJson

/--
error: `json_names` on `JsonLib.ExamplePlain.Unknown` names `c`, which does not exist
-/
#guard_msgs in
@[json_names c => "b"] structure Unknown where
  a : Nat
  deriving FromJson

@[json_names b => "x"] structure UnknownInBase where
  a : Nat

/--
error: `json_names` on `JsonLib.ExamplePlain.UnknownInBase` names `b`, which does not exist
-/
#guard_msgs in
structure Unknown' extends UnknownInBase where
  b : Nat
  deriving FromJson

/--
error: `json_names` on `JsonLib.ExamplePlain.NamedTwice` names `a` twice
-/
#guard_msgs in
@[json_names a => "b" a => "c"] structure NamedTwice where
  a : Nat
  deriving FromJson

/-! The question mark at the end of a name is left out, also when the fields come from different structures. -/

/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Question`: two of its parts have the name "a" in JSON
-/
#guard_msgs in
structure Question where
  a : Nat
  a? : Option Nat
  deriving FromJson

structure Asked where
  a? : Option Nat

/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Question'`: two of its parts have the name "a" in JSON
-/
#guard_msgs in
structure Question' extends Asked where
  a : Nat
  deriving FromJson

/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Clash`: two of its parts have the name "b" in JSON
-/
#guard_msgs in
@[json_names a => "b"] inductive Clash where
  | a (x y : Nat)
  | b
  deriving FromJson

/--
error: cannot derive a reader: `JsonLib.ExamplePlain.Nothing` has no constructors
-/
#guard_msgs in
inductive Nothing where
  deriving FromJson

structure Base where
  a : Nat := 0
  b : Nat := a

/--
error: cannot derive a reader: the defaults of these fields depend on each other: [a, b]
-/
#guard_msgs in
structure Circle extends Base where
  a := b
  deriving FromJson

/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Vector'`: it is a family of types
-/
#guard_msgs in
inductive Vector' : Nat → Type where
  | nil : Vector' 0
  deriving FromJson

mutual
inductive Even' where
  | zero | succ (n : Odd')
inductive Odd' where
  | succ (n : Even')
end
/--
error: cannot derive a reader for `JsonLib.ExamplePlain.Even'`: it is defined by mutual recursion
-/
#guard_msgs in
deriving instance FromJson for Even'

/-! A reader written by hand needs proofs written by hand. -/

structure ByHand where
  a : Nat

instance : FromJson ByHand where
  read n := do return { a := ← n.field Nat "a" }

/--
error: the reader of `JsonLib.ExamplePlain.ByHand` is not derived: `deriving FromJsonSpec` and `deriving FromJsonErrors` are for types with `deriving FromJson`
-/
#guard_msgs in
deriving instance FromJsonSpec for ByHand

/-! A recursive type inside another recursive type with parameters has a derived reader, but no derived proofs. -/

inductive Around where
  | stop
  | path (p : Path Around)
  deriving FromJson

#guard (fromString? Around "{\"path\":{\"p\":{\"go\":{\"to\":\"stop\",\"next\":\"stop\"}}}}").isOk

/--
error: Could not prove 'JsonLib.ExamplePlain.Around.Right' to be monotone in its recursive calls:
  Cannot eliminate recursive call `JsonLib.ExamplePlain.Around.Right o✝ z✝ c✝ x✝` enclosed in
    Path.Right o✝ z✝ c✝ x✝
-/
#guard_msgs in
deriving instance FromJsonSpec for Around

end JsonLib.ExamplePlain
