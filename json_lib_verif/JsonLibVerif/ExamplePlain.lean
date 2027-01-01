/-
# Examples: deriving and computing in a file without `module`, and what deriving refuses

A module cannot import this file, so it is a root of the library of its own in `lakefile.toml`.
-/
import JsonLibVerif
import Lean.Data.Json

namespace JsonLib.ExamplePlain

structure Point where
  x : Int
  y : Int := x
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson, DecidableEq

inductive Path (α : Type) where
  | stop
  | go (to : α) (next : Path α)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

private structure Hidden where
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

#guard (fromString? Point "{\"x\":-1}").toOption = some ⟨-1, -1⟩
#guard (fromString? (Path Point) "{\"go\":{\"to\":{\"x\":1},\"next\":\"stop\"}}").isOk
#guard (fromString? Hidden "{\"a\":1}").isOk
#guard toJsonString (Path.go (⟨1, 2⟩ : Point) .stop) = "{\"go\":{\"to\":{\"x\":1,\"y\":2},\"next\":\"stop\"}}"
#guard toJsonString (Hidden.mk 1) = "{\"a\":1}"

/-- info: 'JsonLib.ExamplePlain.instToJsonPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instToJsonPath
/-- info: 'JsonLib.ExamplePlain.instLawfulJsonPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instLawfulJsonPath

/-- info: 'JsonLib.ExamplePlain.instFromJsonSpecPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instFromJsonSpecPath
/-- info: 'JsonLib.ExamplePlain.instFromJsonErrorsPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms instFromJsonErrorsPath

/-! ## Objects in proofs by computation

The kernel compares the names one by one; it does not go through the search tree of the compiled program. In a module the second
proof, with a repeated name, fails, since not all functions of Lean's core library that it needs are exposed. -/

set_option maxHeartbeats 200 in
example : (Json.mkObj [("a", .null), ("b", .bool true)]).write = "{\"a\":null,\"b\":true}" := by decide +kernel
set_option maxHeartbeats 200 in
example : (Json.mkObj [("a", .null), ("b", .bool true), ("a", .str "x")]).write = "{\"a\":\"x\",\"b\":true}" := by decide +kernel

/-! ## What deriving refuses

After an error `deriving` leaves a definition that depends on `sorryAx`. So that the axioms of this file can be checked, these
commands are run with `forgetting`. -/

open Lean Elab Command in
/-- Runs a command, keeps its messages and forgets what it declares. -/
elab "forgetting " c:command : command => do
  let env ← getEnv
  try elabCommand c finally setEnv env

open Lean Elab Command in
/-- The same for two commands. -/
elab "forgetting " c:command " then " d:command : command => do
  let env ← getEnv
  try elabCommand c; elabCommand d finally setEnv env

/--
error: cannot derive: the field `pos` is a proof
-/
#guard_msgs in
forgetting structure Proof where
  n : Nat
  pos : 0 < n
  deriving FromJson

/-! Such an error does not stop the other classes and types of the command. -/

/--
error: cannot derive: the field `pos` is a proof
---
info: instReprProof
-/
#guard_msgs in
forgetting structure Proof where
  n : Nat
  pos : 0 < n
  deriving FromJson, Repr
then #synth Repr Proof

/--
error: cannot derive: the field `pos` is a proof
---
info: instReprProof
-/
#guard_msgs in
forgetting structure Proof where
  n : Nat
  pos : 0 < n
  deriving ToJson, Repr
then #synth Repr Proof

structure WithProof where
  n : Nat
  pos : 0 < n

structure Good where
  n : Nat

/--
error: cannot derive: the field `pos` is a proof
---
info: instFromJsonGood
-/
#guard_msgs in
forgetting deriving instance FromJson for WithProof, Good then #synth FromJson Good

/--
error: cannot derive: the field `pos` is a proof
---
info: instToJsonGood
-/
#guard_msgs in
forgetting deriving instance ToJson for WithProof, Good then #synth ToJson Good

/-! In a reader that is cut into parts too, only the first field that has an error is reported. -/

/--
error: failed to synthesize
  FromJson (Nat → Nat)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
forgetting structure NoReaders where
  (a0 a1 : Nat) (f : Nat → Nat) (a3 a4 a5 a6 a7 a8 : Nat) (g : Nat → Bool)
  deriving FromJson

noncomputable def someNat : Nat := Classical.choice ⟨1⟩

/-! An error of the compiler, too, does not name a part of the reader. -/

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'someNat', which is 'noncomputable'
---
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'instFromJsonNotComputed.read', which is 'noncomputable'
-/
#guard_msgs in
forgetting structure NotComputed where
  (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (a8 : Nat := someNat)
  deriving FromJson

/-- The name of a part is taken: the reader is not cut. -/
structure Taken where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)

def instFromJsonTaken.read.ctor0.from8 : Nat := 0

deriving instance FromJson, FromJsonSpec for Taken

/--
error: cannot derive: the type of the field `v` depends on another part
  Fin x.n
-/
#guard_msgs in
forgetting structure Dependent where
  n : Nat
  v : Fin n
  deriving FromJson

/--
error: cannot derive: the type of the field `α` is not in `Type`
  Type
-/
#guard_msgs in
forgetting structure Large where
  α : Type
  deriving FromJson

/--
error: failed to synthesize
  FromJson (Nat → Nat)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
forgetting structure NoReader where
  f : Nat → Nat
  deriving FromJson

/--
error: cannot derive for `JsonLib.ExamplePlain.Twice`: two of its parts have the name "b" in JSON
-/
#guard_msgs in
forgetting @[json_names a => "b"] structure Twice where
  a : Nat
  b : Nat
  deriving FromJson

/--
error: `json_names` on `JsonLib.ExamplePlain.Unknown` names `c`, which does not exist
-/
#guard_msgs in
forgetting @[json_names c => "b"] structure Unknown where
  a : Nat
  deriving FromJson

@[json_names b => "x"] structure UnknownInBase where
  a : Nat

/--
error: `json_names` on `JsonLib.ExamplePlain.UnknownInBase` names `b`, which does not exist
-/
#guard_msgs in
forgetting structure Unknown' extends UnknownInBase where
  b : Nat
  deriving FromJson

/--
error: `json_names` on `JsonLib.ExamplePlain.NamedTwice` names `a` twice
-/
#guard_msgs in
forgetting @[json_names a => "b" a => "c"] structure NamedTwice where
  a : Nat
  deriving FromJson

/-! The question mark at the end of the name of a field is left out, also when the fields come from different structures. -/

/--
error: cannot derive for `JsonLib.ExamplePlain.Question`: two of its parts have the name "a" in JSON
-/
#guard_msgs in
forgetting structure Question where
  a : Nat
  a? : Option Nat
  deriving FromJson

-- for arguments of constructors it counts
inductive AskedCtor where
  | c (a : Nat) (a? : Option Nat)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

#guard toJsonString (AskedCtor.c 1 (some 2)) = "{\"c\":{\"a\":1,\"a?\":2}}"
#guard (fromString? AskedCtor "{\"c\":{\"a?\":2,\"a\":1}}") matches .ok (.c 1 (some 2))

structure Asked where
  a? : Option Nat

/--
error: cannot derive for `JsonLib.ExamplePlain.Question'`: two of its parts have the name "a" in JSON
-/
#guard_msgs in
forgetting structure Question' extends Asked where
  a : Nat
  deriving FromJson

/--
error: cannot derive for `JsonLib.ExamplePlain.Clash`: two of its parts have the name "b" in JSON
-/
#guard_msgs in
forgetting @[json_names a => "b"] inductive Clash where
  | a (x y : Nat)
  | b
  deriving FromJson

/--
error: cannot derive: `JsonLib.ExamplePlain.Nothing` has no constructors
-/
#guard_msgs in
forgetting inductive Nothing where
  deriving FromJson

/-! A default that a tactic finds is refused; one that is a term is not, though it may contain a tactic. -/

/--
error: cannot derive: the default of the field `a` is found by a tactic, `:= by …`; in parentheses, `:= (by …)`, it is a term
-/
#guard_msgs in
forgetting structure ByTactic where
  a : Nat := by exact 4
  deriving FromJson

structure BaseByTactic where
  a : Nat := by exact 4

/--
error: cannot derive: the default of the field `a` is found by a tactic, `:= by …`; in parentheses, `:= (by …)`, it is a term
-/
#guard_msgs in
forgetting structure ByTactic' extends BaseByTactic where
  b : Nat
  deriving ToJson

/--
error: cannot derive: the default of an argument of `JsonLib.ExamplePlain.ByTactic''.a` is found by a tactic, `:= by …`; in parentheses, `:= (by …)`, it is a term
-/
#guard_msgs in
forgetting inductive ByTactic'' where
  | a (x : Nat := by exact 4)
  deriving FromJson

structure ByTerm where
  a : Nat := (by exact 4)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure ByTerm' extends BaseByTactic where
  a := 5
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

#guard (fromString? ByTerm "{}").toOption.map (·.a) = some 4 && (fromString? ByTerm' "{}").toOption.map (·.a) = some 5

/-! A second `json_names` would replace the first, so it is refused, wherever it stands. One on a structure that inherits adds to
those of its parents. A second `json_allow_unknown` changes nothing. -/

/--
error: `json_names` stands twice on `JsonLib.ExamplePlain.NamesTwice`. One has to give all names: `json_names a => "x" b => "y"`
-/
#guard_msgs in
@[json_names a => "x", json_names b => "y"] structure NamesTwice where
  a : Nat
  b : Nat

@[json_names a => "x"] inductive NamesTwice' where
  | a | b

/--
error: `json_names` stands twice on `JsonLib.ExamplePlain.NamesTwice'`. One has to give all names: `json_names a => "x" b => "y"`
-/
#guard_msgs in
attribute [json_names b => "y"] NamesTwice'

deriving instance ToJson for NamesTwice'

#guard toJsonString #[NamesTwice'.a, .b] = "[\"x\",\"b\"]"

@[json_names a => "x"] structure NamesOnce where
  a : Nat

@[json_allow_unknown, json_allow_unknown, json_names b => "y"] structure NamesMore extends NamesOnce where
  b : Nat
  deriving FromJson, ToJson

#guard toJsonString ({ a := 1, b := 2 } : NamesMore) = "{\"x\":1,\"y\":2}"
#guard (fromString? NamesMore "{\"x\":1,\"y\":2}").isOk && (fromString? NamesMore "{\"x\":1,\"y\":2,\"a\":1}").isOk

/-! Two parents may give a field the same name, but not different ones, unless the structure itself names the field. -/

@[json_names a => "x"] structure NamedX where
  a : Nat

@[json_names a => "x"] structure NamedX' where
  a : Nat

@[json_names a => "z"] structure NamedZ where
  a : Nat

/--
error: cannot derive for `JsonLib.ExamplePlain.XAndZ`: its field `a` has the name "x" in JSON from `JsonLib.ExamplePlain.NamedX` and "z" from `JsonLib.ExamplePlain.NamedZ`. A `json_names` on `JsonLib.ExamplePlain.XAndZ` has to say which it is, `json_names a => "x"`
-/
#guard_msgs in
forgetting structure XAndZ extends NamedX, NamedZ where
  deriving FromJson

/--
error: cannot derive for `JsonLib.ExamplePlain.ZAndX`: its field `a` has the name "z" in JSON from `JsonLib.ExamplePlain.NamedZ` and "x" from `JsonLib.ExamplePlain.NamedX`. A `json_names` on `JsonLib.ExamplePlain.ZAndX` has to say which it is, `json_names a => "z"`
-/
#guard_msgs in
forgetting structure ZAndX extends NamedZ, NamedX where
  deriving ToJson

structure Both extends NamedX, NamedX' where
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

@[json_names a => "y"] structure Chosen extends NamedX, NamedZ where
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- The nearest name counts: `Chosen` has settled it. -/
structure Below extends Chosen where
  b : Nat
  deriving FromJson, ToJson

#guard toJsonString ({ a := 1 } : Both) = "{\"x\":1}" && toJsonString ({ a := 1 } : Chosen) = "{\"y\":1}"
#guard toJsonString ({ a := 1, b := 2 } : Below) = "{\"y\":1,\"b\":2}" && (fromString? Below "{\"y\":1,\"b\":2}").isOk
#guard !(fromString? Below "{\"y\":1,\"b\":2,\"a\":1}").isOk

/-! An attribute that comes after a reader or writer is refused. -/

structure Late where
  a : Nat

structure Later extends Late where
  b : Nat
  deriving ToJson

/--
error: `json_names` on `JsonLib.ExamplePlain.Later` comes too late: there is an instance of `JsonLib.ToJson` for `JsonLib.ExamplePlain.Later` already, which does not know of it. The attribute has to stand before `deriving`
-/
#guard_msgs in
attribute [json_names b => "c"] Later

/--
error: `json_allow_unknown` on `JsonLib.ExamplePlain.Late` comes too late: there is an instance of `JsonLib.ToJson` for `JsonLib.ExamplePlain.Later` already, which does not know of it. The attribute has to stand before `deriving`
-/
#guard_msgs in
attribute [json_allow_unknown] Late

/--
error: `json_null_as_none` on `JsonLib.ExamplePlain.Late` comes too late: there is an instance of `JsonLib.ToJson` for `JsonLib.ExamplePlain.Later` already, which does not know of it. The attribute has to stand before `deriving`
-/
#guard_msgs in
attribute [json_null_as_none] Late

/--
error: `json_names` on `JsonLib.ExamplePlain.Late` comes too late: there is an instance of `JsonLib.ToJson` for `JsonLib.ExamplePlain.Later` already, which does not know of it. The attribute has to stand before `deriving`
-/
#guard_msgs in
attribute [json_names a => "c"] Late

inductive LateFor (α : Type) where
  | a (x : α)

instance {α : Type} [FromJson α] : FromJson (LateFor α) := ⟨fun n => (FromJson.read n).map .a, none⟩

/--
error: `json_allow_unknown` on `JsonLib.ExamplePlain.LateFor` comes too late: there is an instance of `JsonLib.FromJson` for `JsonLib.ExamplePlain.LateFor` already, which does not know of it. The attribute has to stand before `deriving`
-/
#guard_msgs in
attribute [json_allow_unknown] LateFor

structure InTime where
  a : Nat
attribute [json_allow_unknown, json_names a => "c"] InTime
deriving instance FromJson, ToJson for InTime

#guard toJsonString (InTime.mk 1) = "{\"c\":1}" && (fromString? InTime "{\"c\":1}").isOk && (fromString? InTime "{\"c\":1,\"a\":1}").isOk

structure Base where
  a : Nat := 0
  b : Nat := a

/--
error: cannot derive: the defaults of these fields depend on each other: [a, b]
-/
#guard_msgs in
forgetting structure Circle extends Base where
  a := b
  deriving FromJson

/--
error: cannot derive for `JsonLib.ExamplePlain.Vector'`: it is a family of types
-/
#guard_msgs in
forgetting inductive Vector' : Nat → Type where
  | nil : Vector' 0
  deriving FromJson

mutual
inductive Even' where
  | zero | succ (n : Odd')
inductive Odd' where
  | succ (n : Even')
end
/--
error: cannot derive for `JsonLib.ExamplePlain.Even'`: it is defined by mutual recursion
-/
#guard_msgs in
forgetting deriving instance FromJson for Even'

/-! A reader written by hand needs proofs written by hand. -/

structure ByHand where
  a : Nat

instance : FromJson ByHand where
  read n := do return { a := ← n.field Nat "a" }

/--
error: the reader of `JsonLib.ExamplePlain.ByHand` is not derived: `deriving FromJsonSpec` and `deriving FromJsonErrors` are for types with `deriving FromJson`
-/
#guard_msgs in
forgetting deriving instance FromJsonSpec for ByHand

/-! A recursive type inside another recursive type with parameters has a derived reader, but no derived proofs. -/

inductive Around where
  | stop
  | path (p : Path Around)
  deriving FromJson

/--
error: cannot derive: `JsonLib.ExamplePlain.Around` occurs inside
  Path Around
which is recursive itself
-/
#guard_msgs in
forgetting deriving instance ToJson for Around

#guard (fromString? Around "{\"path\":{\"p\":{\"go\":{\"to\":\"stop\",\"next\":\"stop\"}}}}").isOk

/--
error: Could not prove 'JsonLib.ExamplePlain.Around.Right' to be monotone in its recursive calls:
  Cannot eliminate recursive call `JsonLib.ExamplePlain.Around.Right o✝ c✝ x✝` enclosed in
    Path.Right o✝ c✝ x✝
-/
#guard_msgs in
forgetting deriving instance FromJsonSpec for Around

/-! ## What may not come back -/

/-- A field of the type `Option (Option Nat)` comes back: absence is `none`, and `null` is `some none`. -/
structure Twofold where
  x : Option (Option Nat)
  deriving ToJson, FromJson, LawfulJson

/-- With `json_null_as_none` it does not. -/
@[json_null_as_none] structure Twofold' where
  x : Option (Option Nat)
  deriving ToJson, FromJson

/--
error: cannot derive: the data of the field `x` may not come back if they are written and read; its type is
  Option (Option Nat)
`none` and a datum of the type inside may both be written as `null`, since there is no instance of `NeverNull` for
  Option Nat
-/
#guard_msgs in
forgetting deriving instance LawfulJson for Twofold'

structure Table (α : Type) where
  rows : Array (Std.TreeMap String α)
  deriving ToJson, FromJson

/--
error: cannot derive: the data of the field `rows` may not come back if they are written and read; its type is
  Array (Std.TreeMap String α compare)
A map comes back with the same members, but maybe as another tree.
-/
#guard_msgs in
forgetting deriving instance LawfulJson for Table

inductive Message where
  | text (s : String)
  | raw : Json → Message
  deriving ToJson, FromJson

/--
error: cannot derive: the data of an argument of `JsonLib.ExamplePlain.Message.raw` may not come back if they are written and read; its type is
  Json
A tree comes back with the same value, but maybe with another order of the members.
-/
#guard_msgs in
forgetting deriving instance LawfulJson for Message

structure OnlyRead where
  a : Nat
  deriving FromJson

/--
error: the writer of `JsonLib.ExamplePlain.OnlyRead` is not derived: `deriving LawfulJson` is for types with `deriving ToJson, FromJson`
-/
#guard_msgs in
forgetting deriving instance LawfulJson for OnlyRead

/-! ## The form of Lean's core library

For types with the instances of both libraries and `@[json_null_as_none]`: what each writes is the same JSON value, and each reads
what the other writes. The exceptions are below. No text of core's is read here as another datum without an error, except for the
first of them. Without `@[json_null_as_none]` a field or named argument of a type `Option` is left out for `none`, which core reads
as `none` in a field but not in an argument, and `null` is an error here, which core writes for `none`. -/

@[json_null_as_none] structure Plain where
  n : Nat
  i : Int
  s : String
  b : Bool
  o : Option Nat
  p : Nat × String
  l : List Nat
  a : Array (Option Bool)
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] structure WithDefaults where
  a? : Option Nat
  b : Option Nat := some 3
  c : Nat := 80
  d? : Option Nat := none
  e : Option Nat := none
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] structure Extended extends WithDefaults where
  z : Plain
  f?? : Option Nat
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] structure Box (α : Type) where
  v : α
  w? : Option α
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] structure Bare where
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] inductive Tree (α : Type) where
  | leaf
  | node (left : Tree α) (value : α) (right : Tree α)
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

@[json_null_as_none] inductive Shape where
  | empty
  | empty?
  | circle (radius : Nat) (label : Option String)
  | asked (x? : Option Nat) (k : Nat)
  | given (x : Option Nat := some 2) (y? : Option Nat := some 3) (z? : Nat)
  | one (x? : Option Nat)
  | square : Nat → Shape
  | option : Option Nat → Shape
  | array : Array Nat → Shape
  | pair : Nat × Nat → Shape
  | box : Nat → Shape → Shape
  | mixed (x : Nat) : Option Nat → Shape
  | group (parts : Array Shape) (next : Option Shape)
  | named (d : WithDefaults)
  | inner : WithDefaults → Shape
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

section
variable {α : Type} [BEq α] [ToJson α] [FromJson α] [Lean.ToJson α] [Lean.FromJson α]

/-- Core's text of `x` has the value of `toJson x`. -/
def sameValue (x : α) : Bool := (Json.parse (Lean.toJson x).compress).toOption == some (toJson x)
/-- What is read here from core's text of `x`. -/
def fromCore (x : α) (o : ReadOptions := {}) : Except ReadError α := fromString? α (Lean.toJson x).compress o
def toCore (x : α) : Except String α := Lean.Json.parse (toJsonString x) >>= Lean.fromJson?

def asCore (x : α) : Bool := sameValue x && (fromCore x).toOption == some x && (toCore x).toOption == some x
end

def plain : Plain := { n := 10 ^ 40, i := -2, s := "x\"é", b := true, o := none, p := (1, "a"), l := [1, 2], a := #[none, some true] }
def nones : WithDefaults := { a? := none, b := none, c := 1 }
def somes : WithDefaults := { a? := some 1, b := some 2, c := 1, d? := some 3, e := some 4 }

#guard asCore #[plain, { plain with o := some 1, l := [], a := #[] }]
#guard asCore #[nones, somes, { a? := none }]
#guard asCore #[({ nones with z := plain, f?? := none } : Extended), { somes with z := plain, f?? := some 1 }]
#guard asCore #[({ v := none, w? := none } : Box (Option Nat)), { v := some 1, w? := some (some 2) }]
#guard asCore ({ v := plain, w? := some plain } : Box Plain)
#guard asCore ({} : Bare)
#guard asCore (Tree.node .leaf (some 1) (.node .leaf none .leaf))
#guard asCore #[Shape.empty, .empty?, .circle 1 none, .circle 2 (some "x"), .asked none 1, .asked (some 1) 2, .given none none 1,
  .given (some 1) (some 2) 3, .one none, .one (some 1), .square 3, .option none, .option (some 1), .array #[], .array #[1],
  .array #[1, 2], .pair (1, 2), .box 1 (.square 2), .mixed 1 none, .mixed 1 (some 2), .group #[.empty, .square 1] none,
  .group #[] (some (.one none)), .named nones, .named somes, .inner nones, .inner somes]

/-! The exceptions. -/

/-- A field `a? : Option α` with a default other than `none`: core leaves it out for `none`, and here an absent field takes the default. -/
@[json_null_as_none] structure Deviating where
  a? : Option Nat := some 7
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

#guard asCore ({ a? := some 1 } : Deviating)
#guard (Lean.toJson ({ a? := none } : Deviating)).compress = "{}"
#guard fromCore ({ a? := none } : Deviating) matches .ok { a? := some 7 }
#guard toJsonString ({ a? := none } : Deviating) = "{\"a\":null}" && toCore ({ a? := none } : Deviating) matches .ok { a? := none }

-- `UInt64` and `USize` are strings in core: they are read here with `digitStrings := true` (not by default), and core does not
-- read the numbers written here
#guard (Lean.toJson (18446744073709551615 : UInt64)).compress = "\"18446744073709551615\""
#guard toJsonString (18446744073709551615 : UInt64) = "18446744073709551615"
#guard [0, 5, 9007199254740993, 18446744073709551615].all fun x : UInt64 => (fromCore x { digitStrings := true }).toOption == some x && (fromCore x).toOption == none &&
  toCore x matches .error _
#guard [0, 5, 4294967295, USize.ofNat (USize.size - 1)].all fun x : USize =>
  (fromCore x { digitStrings := true }).toOption == some x && (fromCore x).toOption == none && toCore x matches .error _

-- core writes a float with six decimals, so some are lost there
#guard (Lean.toJson (1 / 3 : Float)).compress = "0.333333" && asCore (2.5 : Float) && (toCore (1 / 3 : Float)).toOption == some (1 / 3)

-- without `@[json_null_as_none]`: core writes `null` for `none` in a field without a question mark, which is an error here
structure Strict where
  o : Option Nat
  p? : Option Nat
  deriving BEq, ToJson, FromJson, Lean.ToJson, Lean.FromJson

#guard (Lean.toJson ({ o := none, p? := none } : Strict)).compress = "{\"o\":null}" && toJsonString ({ o := none, p? := none } : Strict) = "{}"
#guard fromCore ({ o := none, p? := none } : Strict) matches .error _ && toCore ({ o := none, p? := none } : Strict) matches .ok { o := none, p? := none }
#guard asCore ({ o := some 1, p? := some 2 } : Strict)

-- lost in both: `some none` is `null`
#guard (Lean.toJson (some none : Option (Option Nat))).compress = "null" && toJsonString (some none : Option (Option Nat)) = "null"

end JsonLib.ExamplePlain
