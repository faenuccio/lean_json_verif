/-
# Examples: types with derived readers, writers and proofs

For each type here deriving defines what is right, and proves that the reader returns it, that its errors are true, and that what is
written is read back. The readers and writers are run in `Examples.lean`. `ExamplePlain.lean` is a file without `module`, with what deriving refuses.
-/
module

public import JsonLibVerif.DerivingLawful

@[expose] public section

namespace JsonLib.ExampleTypes

/-! ## Structures -/

structure NoField where
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

@[json_allow_unknown] structure NoFieldLenient where
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure Single where
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- With `json_allow_unknown` a member of another name is skipped. -/
@[json_allow_unknown] structure SingleLenient where
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure Inner where
  one : Single
  ones : Array (String × Single) := #[]
  no : Option NoField
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- A default may depend on other fields, also on later ones. -/
structure Defaults where
  c : Nat := b + 1
  a : Nat := 1
  b : Nat := a + 1
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- A question mark at the end of a name is left out. -/
@[json_names kind => "type" quoted => "a\"b\\é\n" empty => ""] structure Named where
  kind : String
  quoted : Nat := 0
  empty : Nat := 0
  large? : Bool := false
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- Names that are not in `names` are errors; the second is U+FFFD. -/
@[json_names b => "\uFFFD"] structure Known where
  a : Nat
  b : Nat := 0
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- Unknown names are errors here too. -/
structure KnownMore extends Known where
  c : Nat := 0
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure KnownMost extends KnownMore where
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- What is right for such a type says so too: the object has no other names. -/
theorem KnownMost.only {o : ReadOptions} {c : JsonSpec.Content} {x : KnownMost} (h : KnownMost.Right o c x) :
    o.Only c #["a", "\uFFFD", "c"] := h.1

structure Pair (α β : Type) where
  fst : α
  snd : Option β
  size : Nat := 2
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure Labelled (n : Nat) (α : Type) where
  label : Nat := n
  value : α
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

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
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-! ## Inductive types -/

inductive Color where
  | red | green | blue
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

@[json_names ok => "Ok" ok.value => "the value" none => "\n"] inductive Outcome (α : Type) where
  | none
  | ok (value : α) (weight : Nat := 1)
  | error : String → Nat → Outcome α
  | later : Option Nat → Outcome α
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

inductive OnlyArguments where
  | a (n : Nat)
  | b : Nat → OnlyArguments
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-! ## Recursive types -/

structure Person where
  name : String
  boss : Option Person
  team : List (String × Person) := []
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

inductive Expr where
  | zero
  | lit : Nat → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | call (f : String) (args : Array Expr)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- The type occurs in types that are themselves derived. -/
inductive Around where
  | stop
  | pair (p : Pair Around Nat)
  | result : Outcome Around → Around
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

inductive Rose (α : Type) where
  | rose (value : α) (children : List (Rose α))
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-! ## Private parts -/

end JsonLib.ExampleTypes

end

public section

namespace JsonLib.ExampleTypes

private structure Hidden where
  a : Nat
  b : Option Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure HiddenMaker where
  private mk ::
  a : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure HiddenField where
  private a : Nat := 3
  b : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

inductive HiddenConstructor where
  | leaf
  | private node (c : List HiddenConstructor) (v : Hidden)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure WideHidden where
  private f0 : Nat := 3
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  f8 : Nat
  private f9 : Hidden
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

structure WideHiddenMaker where
  private mk ::
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : Nat
  f8 : Nat
  f9 : Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- What the private type `Hidden` is read for. -/
def hidden (s : String) : Except ReadError (Nat × Option Nat) := (fromString? Hidden s).map fun h => (h.a, h.b)

def HiddenMaker.value (h : HiddenMaker) : Nat := h.a

def HiddenField.sum (h : HiddenField) : Nat := h.a + h.b

/-! ## Fields that are left out -/

/-- Every field of a type `Option` is left out for `none`, and `some x` is written as `x`; a member that is present is read as the
type inside. So `e` comes back also as `some none`, which is written as `null`. -/
structure Optional where
  a? : Option Nat
  b? : Option (Array Nat) := none
  d : Option Nat
  e : Option (Option Nat)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson, DecidableEq

/-- With `json_null_as_none` the form of Lean core: `null` is `none` as well, and an absent field takes its default. -/
@[json_null_as_none] structure OptionalNull where
  a? : Option Nat
  c? : Option Nat := some 7
  d : Option Nat
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson, DecidableEq

/-- Arguments of constructors keep the question mark in their names; those with names follow the rule for fields. -/
@[json_names given.x? => "y?"] inductive OptionalArgs where
  | one (o? : Option Nat)
  | more (a : Nat) (b? : Option (Array Nat) := none) (d : Option Nat) (e : Option (Option Nat)) (f? : Nat)
  | given (x? : Option Nat)
  | plain : Option Nat → Nat → OptionalArgs
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson, DecidableEq, Repr

/-- The same with `json_null_as_none`, and defaults. -/
@[json_null_as_none] inductive OptionalArgsNull where
  | more (a : Nat) (c? : Option Nat := some 7) (d : Option Nat) (e? : Option Nat := some a)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson, DecidableEq, Repr

/-- `Ok` excludes the numbers that are `-0.0`. -/
structure Measured (α : Type) where
  value : Float
  rest? : Option α
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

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
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-! Readers of more than 8 fields are cut into parts: for types with parameters, recursive types and constructors, with defaults that
depend on fields in other parts. -/

/-- `β` occurs only in the last part. -/
structure WideOf (α β : Type) (k : Nat) where
  f0 : Nat
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  f7 : α
  f8 : Nat := f1 + k
  f9 : Nat := f17
  f10 : Option α
  f11 : Option α
  f12 : Option α
  f13 : Option α
  f14 : Option α
  f15 : Option α
  f16 : Option α
  f17 : Nat := f8 + f0
  f18 : List β
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

@[json_names f9 => "nine"] structure WideTree where
  f0 : Option WideTree
  f1 : Bool
  f2 : Bool
  f3 : Bool
  f4 : Bool
  f5 : Nat := f0.elim 0 fun _ => 1
  f6 : Bool
  f7 : Bool
  f8 : Bool
  f9 : List (String × WideTree)
  f10 : Array WideTree := f9.toArray.map (·.2)
  f11 : Nat
  f12 : Nat
  f13 : Nat
  f14 : Nat
  f15 : Nat
  f16 : Nat
  f17 : Option WideTree
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- The parts of a reader do not take their names from the constructor, which may have none. -/
inductive WideEmpty where
  | «» (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Nat)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-- 8 fields are still read by one function, 9 by two. -/
inductive WideCases (α : Type) where
  | leaf
  | eight (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat)
  | nine (a0 : Nat) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat := a0)
  | many (a0 : WideCases α) (a1 : Nat) (a2 : Nat) (a3 : Nat) (a4 : Nat) (a5 : Nat) (a6 : Nat) (a7 : Nat) (a8 : Nat)
      (a9 : Option α) (a10 : Option α) (a11 : Option α) (a12 : Option α) (a13 : Option α) (a14 : Option α) (a15 : Option α) (a16 : Option α) (a17 : WideCases α := a0)
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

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
  deriving FromJson, FromJsonSpec, FromJsonErrors, ToJson, LawfulJson

/-! ## The theorems on a text

With the derived instances the theorems on `fromString?` hold for these types. -/

/-- If a person was read, the text is JSON and the person is right for its content. -/
theorem person_ok {s : String} {x : Person} (h : fromString? Person s = .ok x) :
    ∃ c, JsonSpec.JsonText s.toList c ∧ Person.Right {} c x := fromString?_ok h

/-- The same for all options, here with one that skips a byte order mark: the text is what follows it. -/
theorem person_ok_mark {s : String} {o : ReadOptions} {x : Person}
    (h : fromString? Person ("\uFEFF" ++ s) { o with skipBom := true } = .ok x) :
    ∃ c, JsonSpec.JsonText s.toList c ∧ Person.Right { o with skipBom := true } c x := by
  obtain ⟨c, h1, h2⟩ := fromString?_ok h
  exact ⟨c, by simpa [ReadOptions.textIn] using h1, h2⟩

/-! ## What is written comes back

`simp` shows that all data of a type without `Float` come back; for a recursive type by an induction. With the default options
integers are read in plain digits, whatever their size; with `integers := .whole` and the default limit their numbers need at most
5000 zeros. (INTERIM: `hw`, that the integers of the text are written in plain digits, is to be proved from the writer.) -/

/-- Every `Optional` that is written is read back, if its text fits into the memory. -/
theorem optional_back (x : Optional) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Optional (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp) hs hw

/-- Every `OptionalArgs` that is written is read back, if its text fits into the memory. -/
theorem optionalArgs_back (x : OptionalArgs) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? OptionalArgs (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp) hs hw

theorem wide_back (x : Wide50) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Wide50 (toJsonString x) = .ok x := fromString?_toJsonString_default x (by simp) hs hw

/-- A measured value comes back exactly under the condition on its number. -/
theorem measured_ok (x : Measured Nat) : Ok none x ↔ x.value ≠ -0.0 := by simp

theorem expr_ok : ∀ x : Expr, Ok none x
  | .zero => by simp
  | .lit _ => by simp
  | .neg x => by simp [expr_ok x]
  | .add x y => by simp [expr_ok x, expr_ok y]
  | .call _ xs => by
    simp only [Expr.ok_call, ok_string, ok_array, true_and]
    exact fun x _ => expr_ok x

/-- The same for expressions, of any depth. -/
theorem expr_back (x : Expr) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : ∀ d, Doc.parse (toJsonString x) = .ok d → d.PlainIntegers) :
    fromString? Expr (toJsonString x) = .ok x := fromString?_toJsonString_default x (expr_ok x) hs hw

/-- All persons come back, however the bosses and teams are nested. -/
theorem person_all_ok {z : Option Nat} : ∀ x : Person, Ok z x
  | ⟨_, boss, team⟩ => by
    simp only [Person.ok_mk, ok_string, ok_option, ok_list, ok_prod, true_and]
    refine ⟨fun y hy => ?_, fun m hm => ?_⟩
    · subst hy
      exact person_all_ok y
    · have := List.sizeOf_lt_of_mem hm
      have : sizeOf m.2 < sizeOf m := by cases m; simp only [Prod.mk.sizeOf_spec]; omega
      exact person_all_ok m.2

/-- What the private type `Hidden` is written as. -/
def hiddenText (a : Nat) (b : Option Nat) : String := toJsonString (Hidden.mk a b)

/-- A type without instances, to which a later module gives attributes and instances (`Examples.lean`). -/
structure Elsewhere where
  size : Option Nat
  deriving Repr

end JsonLib.ExampleTypes
