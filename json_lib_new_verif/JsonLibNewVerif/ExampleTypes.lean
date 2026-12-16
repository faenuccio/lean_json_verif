/-
# Examples: types with derived readers and proofs

For each type here deriving defines what is right, and proves that the reader returns it and that its errors are true. The readers
are run in `Examples.lean`. `ExamplePlain.lean` is a file without `module`, with what deriving refuses.
-/
module

public import JsonLibNewVerif.Deriving

@[expose] public section

namespace JsonLib.ExampleTypes

/-! ## Structures -/

structure NoField where
  deriving FromJson, FromJsonSpec, FromJsonErrors

@[json_strict] structure NoFieldStrict where
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure Single where
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure Inner where
  one : Single
  ones : Array (String × Single) := #[]
  no : Option NoField
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- A default may depend on other fields, also on later ones. -/
structure Defaults where
  c : Nat := b + 1
  a : Nat := 1
  b : Nat := a + 1
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- A question mark at the end of a name is left out. -/
@[json_names kind => "type" quoted => "a\"b\\é\n" empty => ""] structure Named where
  kind : String
  quoted : Nat := 0
  empty : Nat := 0
  large? : Bool := false
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- Names that are not in `names` are errors; the second is U+FFFD. -/
@[json_strict, json_names b => "\uFFFD"] structure Known where
  a : Nat
  b : Nat := 0
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure Pair (α β : Type) where
  fst : α
  snd : Option β
  size : Nat := 2
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure Labelled (n : Nat) (α : Type) where
  label : Nat := n
  value : α
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-! ## Inherited fields -/

@[json_names x => "X"] structure Base where
  x : Nat := 1
  y : Nat := 5

structure Left extends Base where
  z : Nat
  x := z + 1

structure Right' extends Base where
  w : Nat := 3

/-- `Base` is inherited twice, its fields are there once, with the last defaults. -/
structure Both extends Left, Right' where
  y := w
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-! ## Inductive types -/

inductive Color where
  | red | green | blue
  deriving FromJson, FromJsonSpec, FromJsonErrors

@[json_names ok => "Ok" ok.value => "the value" none => "\n"] inductive Outcome (α : Type) where
  | none
  | ok (value : α) (weight : Nat := 1)
  | error : String → Nat → Outcome α
  | later : Option Nat → Outcome α
  deriving FromJson, FromJsonSpec, FromJsonErrors

@[json_strict] inductive OnlyArguments where
  | a (n : Nat)
  | b : Nat → OnlyArguments
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-! ## Recursive types -/

structure Person where
  name : String
  boss : Option Person
  team : List (String × Person) := []
  deriving FromJson, FromJsonSpec, FromJsonErrors

inductive Expr where
  | zero
  | lit : Nat → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | call (f : String) (args : Array Expr)
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- The type occurs in types that are themselves derived. -/
inductive Around where
  | stop
  | pair (p : Pair Around Nat)
  | result : Outcome Around → Around
  deriving FromJson, FromJsonSpec, FromJsonErrors

inductive Rose (α : Type) where
  | rose (value : α) (children : List (Rose α))
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-! ## Private parts -/

end JsonLib.ExampleTypes

end

public section

namespace JsonLib.ExampleTypes

private structure Hidden where
  a : Nat
  b : Option Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure HiddenMaker where
  private mk ::
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure HiddenField where
  private a : Nat := 3
  b : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors

inductive HiddenConstructor where
  | leaf
  | private node (c : List HiddenConstructor) (v : Hidden)
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-- What the private type `Hidden` is read for. -/
def hidden (s : String) : Except ReadError (Nat × Option Nat) := (fromString? Hidden s).map fun h => (h.a, h.b)

def HiddenMaker.value (h : HiddenMaker) : Nat := h.a

def HiddenField.sum (h : HiddenField) : Nat := h.a + h.b

/-! ## Many fields -/

structure Wide20 where
  f0 : Nat
  f1 : Nat := 1
  f2 : Option String
  f3 : Bool
  f4 : Array Nat := #[]
  f5 : Nat
  f6 : Nat := 6
  f7 : Option String
  f8 : Bool
  f9 : Array Nat := #[]
  f10 : Nat
  f11 : Nat := 11
  f12 : Option String
  f13 : Bool
  f14 : Array Nat := #[]
  f15 : Nat
  f16 : Nat := 16
  f17 : Option String
  f18 : Bool
  f19 : Array Nat := #[]
  deriving FromJson, FromJsonSpec, FromJsonErrors

structure Wide50 where
  f0 : Nat
  f1 : Nat := 1
  f2 : Option String
  f3 : Bool
  f4 : Array Nat := #[]
  f5 : Nat
  f6 : Nat := 6
  f7 : Option String
  f8 : Bool
  f9 : Array Nat := #[]
  f10 : Nat
  f11 : Nat := 11
  f12 : Option String
  f13 : Bool
  f14 : Array Nat := #[]
  f15 : Nat
  f16 : Nat := 16
  f17 : Option String
  f18 : Bool
  f19 : Array Nat := #[]
  f20 : Nat
  f21 : Nat := 21
  f22 : Option String
  f23 : Bool
  f24 : Array Nat := #[]
  f25 : Nat
  f26 : Nat := 26
  f27 : Option String
  f28 : Bool
  f29 : Array Nat := #[]
  f30 : Nat
  f31 : Nat := 31
  f32 : Option String
  f33 : Bool
  f34 : Array Nat := #[]
  f35 : Nat
  f36 : Nat := 36
  f37 : Option String
  f38 : Bool
  f39 : Array Nat := #[]
  f40 : Nat
  f41 : Nat := 41
  f42 : Option String
  f43 : Bool
  f44 : Array Nat := #[]
  f45 : Nat
  f46 : Nat := 46
  f47 : Option String
  f48 : Bool
  f49 : Array Nat := #[]
  deriving FromJson, FromJsonSpec, FromJsonErrors

/-! ## The theorems on a text

With the derived instances the theorems on `fromString?` hold for these types. -/

/-- If a person was read, the text is JSON and the person is right for its content. -/
theorem person_ok {s : String} {x : Person} (h : fromString? Person s = .ok x) :
    ∃ c, JsonSpec.JsonText s.toList c ∧ Person.Right {} none c x := fromString?_ok h

end JsonLib.ExampleTypes
