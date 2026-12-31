/-
# Typed reading

A reader goes from a node to a datum; there is no tree. For a structure the members are gone through once:
the entry of the value of each field is kept (`Doc.Node.choose` decides between repeated names), and then
the fields are decoded with `Doc.Node.fieldAt`. This is what deriving generates (`Deriving.lean`).
-/
module

public import JsonLib.Json
public import JsonLib.Internal.Checked
public import JsonLib.Internal.FromText
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

universe u

/-- Types that are read from JSON. `deriving FromJson` makes an instance for a structure or inductive type. -/
class FromJson (α : Type u) where
  /-- The datum that the node says, or an error. -/
  read : {d : Doc} → d.Node → d.Decode α
  /-- The value of a field of this type that is absent; `none`: the field is required. -/
  onMissing : Option α := none
  /-- Internal, not part of the interface, and may change: a reader straight from the text, with its law against `read`, which
  `fromBytes?` tries first. An instance written by hand need not give one: the instance of low priority gives up at once, and the
  text is read by way of the index, as before. -/
  [fromText : Internal.FromText α read]
attribute [json_internal] JsonLib.FromJson.fromText

namespace Doc.Node

variable {d : Doc}

/-- Decode the field `name` of the object `n`, whose value has the entry `p`, or is absent if `p = 0`. -/
@[json_internal, inline] def fieldAt (n : d.Node) (α : Type) [FromJson α] (name : String) (p : Nat)
    (default? : Option α := FromJson.onMissing) : d.Decode α :=
  if p = 0 then
    match default? with
    | some a => .ok a
    | none => n.fail (.missingField name)
  else FromJson.read (d := d) (Internal.node d p)

/-- Decode a field, for readers written by hand. If it is absent, `default?` is taken, or else `FromJson.onMissing`. Each
call goes through the members. -/
def field (n : d.Node) (α : Type) [FromJson α] (name : String) (default? : Option α := none) : d.Decode α :=
  match n.get? name with
  | .ok m => n.fieldAt α name (m.elim 0 (·.slot)) (default?.or FromJson.onMissing)
  | .error e => .error e

/-- The entry for `fieldAt`, as `field` finds it. -/
@[json_internal, noinline] def fieldSlot? (n : d.Node) (name : @& String) : Except d.Error Nat :=
  match n.get? name with
  | .ok m => .ok (m.elim 0 (·.slot))
  | .error e => .error e

/-- `field`, as it is compiled: usually without an object for each member, and with the reader of `α` in its place. -/
@[json_internal, inline] def fieldFast (n : d.Node) (α : Type) [FromJson α] (name : String) (default? : Option α := none) : d.Decode α :=
  let p := n.slotOf name
  match (if p = 1 then n.fieldSlot? name else .ok p) with
  | .ok p => n.fieldAt α name p (default?.or FromJson.onMissing)
  | .error e => .error e

@[json_internal, csimp] theorem field_fast : @field = @fieldFast := by
  funext d n α _ name default?
  unfold field fieldFast fieldSlot?
  by_cases h : n.slotOf name = 1
  · simp only [ite_eq_left h]
    cases n.get? name <;> rfl
  · simp only [ite_eq_right h, slotOf_eq h]
    by_cases h0 : n.slotOf name = 0 <;> simp [h0]

/-- The room for elements with which an array begins: their number, if all need as many entries as the first one. At most 16. Room for
more would be wasted where this is wrong, and with nested arrays the waste could grow with the square of the text. -/
@[json_internal] def firstRoom (n : d.Node) : Nat :=
  let k := n.entriesInside
  if n.code = Internal.kArray ∧ 1 < k then
    let size := Internal.sizeAt d.packed (n.slot + 1)
    min 16 (if size ≤ 1 then k else (k + size - 1) / size)
  else 1

@[json_internal] theorem firstRoom_le (n : d.Node) : n.firstRoom ≤ 16 := by unfold firstRoom; dsimp only; split <;> omega

/-- Decode the elements of an array. -/
@[json_internal, inline] def readArray (n : d.Node) (α : Type) [FromJson α] : d.Decode (Array α) :=
  n.foldElems (fun xs m => match FromJson.read m with | .ok x => .ok (xs.push x) | .error e => .error e)
    (if n.entriesInside = 0 then #[] else Array.emptyWithCapacity n.firstRoom)

/-- JSON has no numbers for the infinities and NaN ("not a number"); strings stand for them. -/
@[json_internal] def floatNamed? (n : d.Node) : Option Float :=
  if n.code = Internal.kString then
    if n.isString "Infinity" then some Float.inf
    else if n.isString "-Infinity" then some (-Float.inf)
    else if n.isString "NaN" then some Float.nan
    else none
  else none

end Doc.Node

/-- Whether `s` is a natural number as `toString` writes it: digits, and no zero before another digit. -/
def Internal.isNumeral (s : @& String) : Bool :=
  s.utf8ByteSize != 0 && (s.front? != some '0' || s.utf8ByteSize == 1) && s.all Char.isDigit

namespace Doc.Node

variable {d : Doc}

/-- The string, if it is a natural number as `toString` writes it. -/
@[json_internal] def numeral? (n : d.Node) : Option String :=
  match n.str? with
  | .ok s => if Internal.isNumeral s then some s else none
  | .error _ => none

/-- The natural number below `2^bits` whose digits are the string, with `ofNat` applied to it. A number with more than `bits` digits is
not below, and is not computed. -/
@[json_internal] def natInString? {α : Type} (n : d.Node) (bits : Nat) (ofNat : Nat → α) : Option α :=
  match n.numeral? with
  | none => none
  | some s =>
    if bits < s.utf8ByteSize then none
    else match s.toNat? with
      | some k => if Internal.belowPow2 k bits then some (ofNat k) else none
      | none => none                                              -- does not occur

/-- Why the value is neither a number of the type nor the string of its digits: it is out of range, or neither a number nor such a string.
In the second case the error says that a number is expected, since that is usual. -/
@[json_internal] def notNat (n : d.Node) (type : String) : DecodeError.Kind :=
  if n.code = Internal.kNumber ∨ n.numeral?.isSome then .outOfRange type else .wrongType "number" n.kind

/-- A natural number below `2^bits`, as a number or as the string of its digits, with the conversions from both to the type `α`. Both
give an `Option` to the same `match`: with a `match` for each, a compiled loop would allocate a second box for each `UInt64`. -/
@[json_internal, inline] def natOrDigits? {α : Type} (n : d.Node) (bits : Nat) (type : String) (ofNumber? : JsonNumber → Option α)
    (ofNat : Nat → α) : Except d.Error α :=
  match (match n.num? with | .ok y => ofNumber? y | .error _ => n.natInString? bits ofNat) with
  | some x => .ok x
  | none => n.fail (n.notNat type)

end Doc.Node

/-! ## Instances -/

@[always_inline] instance : FromJson Bool where
  read n := n.bool?
  fromText := ⟨Internal.boolFromText, by exact Internal.boolFromText_law⟩
@[always_inline] instance : FromJson String where
  read n := n.str?
  fromText := ⟨Internal.stringFromText, by exact Internal.stringFromText_law⟩
@[always_inline] instance : FromJson Nat where
  read n := n.nat?
  fromText := ⟨Internal.natFromText, by exact Internal.natFromText_law⟩
@[always_inline] instance : FromJson Int where
  read n := n.int?
  fromText := ⟨Internal.intFromText, by exact Internal.intFromText_law⟩
/-- A number, or one of the strings `"Infinity"`, `"-Infinity"` and `"NaN"`. The accessor `float?` takes only numbers. -/
@[always_inline] instance : FromJson Float where
  read n := match n.float? with
    | .ok x => .ok x
    | .error e => match n.floatNamed? with | some x => .ok x | none => .error e
  fromText := ⟨Internal.floatFromText, by
    exact Internal.floatFromText_law (fun n hk => by simp only [Doc.Node.float?, Doc.Node.num?, hk, ite_true])
      fun n x hk his hx => by
        have hn : n.floatNamed? = some x := by
          unfold Doc.Node.floatNamed? Internal.namedFloat at *
          simp only [hk, ite_true, his]
          exact hx
        simp only [Doc.Node.float?, Doc.Node.num?, hk, show ¬ Internal.kString = Internal.kNumber by decide, ite_false,
          Doc.Node.wrongType, Doc.Node.fail, hn]⟩
@[always_inline] instance : FromJson JsonNumber := ⟨fun n => n.num?, none⟩
@[always_inline] instance : FromJson Json := ⟨fun n => n.toJson, none⟩

namespace Doc.Node

variable {d : Doc}

/-- A number, or the string of its digits, see the instance. -/
@[json_internal, inline] def uint64? (n : d.Node) : Except d.Error UInt64 := n.natOrDigits? 64 "UInt64" (·.toUInt64?) .ofNat
/-- Internal, not part of the interface, and may change: the `Int64` that a number stands for, for the instance. -/
@[json_internal, inline] def int64? (n : d.Node) : Except d.Error Int64 :=
  match n.num? with
  | .ok x => match x.toInt64? with | some x => .ok x | none => n.fail (.outOfRange "Int64")
  | .error e => .error e

/-! As for `nat?` and `int?`, the compiled program first asks for a word. -/

/-- Internal, not part of the interface, and may change: `uint64?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def uint64Slow? (n : d.Node) : Except d.Error UInt64 := n.uint64?
/-- Internal, not part of the interface, and may change: `int64?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def int64Slow? (n : d.Node) : Except d.Error Int64 := n.int64?
/-- Internal, not part of the interface, and may change: what the compiled program runs for `uint64?`. -/
@[json_internal, inline] def uint64Fast? (n : d.Node) : Except d.Error UInt64 :=
  let w := n.word
  if w < 0x8000000000000000 then .ok w else n.uint64Slow?
/-- Internal, not part of the interface, and may change: what the compiled program runs for `int64?`. -/
@[json_internal, inline] def int64Fast? (n : d.Node) : Except d.Error Int64 :=
  let w := n.word
  if w = Internal.noWord then n.int64Slow? else .ok w.toInt64

@[json_internal, csimp] theorem uint64?_fast : @uint64? = @uint64Fast? := by
  funext d n
  unfold uint64Fast? uint64Slow?
  simp only
  split
  · next h =>
    obtain ⟨x, h1, h2⟩ := word_eq (n := n) fun e => by rw [e] at h; exact absurd h (by decide)
    simp only [uint64?, natOrDigits?, h1, Internal.toUInt64?_word h2 h]
  · rfl

@[json_internal, csimp] theorem int64?_fast : @int64? = @int64Fast? := by
  funext d n
  unfold int64Fast? int64Slow?
  simp only
  split
  · rfl
  · next h =>
    obtain ⟨x, h1, h2⟩ := word_eq h
    simp only [int64?, h1, Internal.toInt64?_word h2 h]

end Doc.Node

/-- A number, or the string of its digits, such as `"18446744073709551615"`: many programs write integers of this size as strings,
since JavaScript rounds numbers above 2^53. The accessors `num?` and `nat?` take only numbers, and `toJson` gives a number. -/
@[always_inline] instance : FromJson UInt64 := ⟨fun n => n.uint64?, none⟩

@[always_inline] instance : FromJson Int64 := ⟨fun n => n.int64?, none⟩

/-- Internal, not part of the interface, and may change: the step of `readArray`. -/
@[inline] def Internal.readStep {α : Type} [FromJson α] (d : Doc) (xs : Array α) (p : Nat) : d.Decode (Array α) :=
  match FromJson.read (node d p) with
  | .ok x => .ok (xs.push x)
  | .error e => .error e

theorem Internal.readStep_pushes {α : Type} [FromJson α] : Pushes FromJson.read (Internal.readStep (α := α)) :=
  fun h => by simp only [Internal.readStep, h]

theorem Internal.readArray_eq {α : Type} [FromJson α] {d : Doc} (n : d.Node) (hk : n.code = kArray) :
    n.readArray α = Doc.Node.foldFrom d.packed (Internal.readStep d) (n.slot + 1) n.entriesInside #[] := by
  simp only [Doc.Node.readArray, Doc.Node.foldElems, hk, ite_true]
  split <;> (try simp only [Array.emptyWithCapacity_eq]) <;> congr 1 <;> funext xs p <;>
    simp only [Internal.readStep] <;> split <;> next h => simp only [h]

@[always_inline] instance {α : Type} [FromJson α] : FromJson (Array α) where
  read n := n.readArray α
  fromText := ⟨Internal.arrayFromText (FromJson.fromText (α := α)).text, by exact Internal.arrayFromText_law (FromJson.fromText (α := α)).law Internal.readStep_pushes Internal.readArray_eq⟩

@[always_inline] instance {α : Type} [FromJson α] : FromJson (List α) where
  read n := match n.readArray α with | .ok xs => .ok xs.toList | .error e => .error e
  fromText := ⟨(FromJson.fromText (α := Array α)).text.map Array.toList,
    Internal.TextLaw.map (FromJson.fromText (α := Array α)).law Array.toList
      (fun n xs h => by simp only [show n.readArray α = .ok xs from h])⟩

/-- `null` is `none`. -/
@[always_inline] instance {α : Type} [FromJson α] : FromJson (Option α) where
  read n := if n.isNull then .ok none else
    match FromJson.read n with | .ok x => .ok (some x) | .error e => .error e
  onMissing := some none
  fromText := ⟨Internal.optionFromText (FromJson.fromText (α := α)).text,
    Internal.optionFromText_law (FromJson.fromText (α := α)).law (fun n h => by simp only [h, ite_true])
      (fun n x h hx => by simp only [h, hx]; rfl)⟩

/-- An array of two. -/
@[always_inline] instance {α β : Type} [FromJson α] [FromJson β] : FromJson (α × β) where
  read {d} n :=
    if n.code = Internal.kArray then
      let p := n.slot + 1
      let q := Internal.after d.packed p
      if p < n.stopSlot ∧ q < n.stopSlot ∧ Internal.after d.packed q = n.stopSlot then
        match FromJson.read (d := d) (Internal.node d p) with
        | .ok x => match FromJson.read (d := d) (Internal.node d q) with
          | .ok y => .ok (x, y)
          | .error e => .error e
        | .error e => .error e
      else match n.elems? with
        | .ok ms => n.fail (.wrongLength 2 ms.size)
        | .error e => .error e
    else n.wrongType "array"
  fromText := ⟨Internal.pairFromText (FromJson.fromText (α := α)).text (FromJson.fromText (α := β)).text,
    Internal.pairFromText_law (FromJson.fromText (α := α)).law (FromJson.fromText (α := β)).law
      (fun n hk h1 h2 h3 x y hx hy => by simp only [hk, ite_true, h1, h2, h3, and_self, hx, hy])⟩

/-! ## From a node -/

/-- Typed data from the value `n`, with the path and the position of an error. The same warning holds for untrusted input as for
`fromBytes?`. -/
def Doc.Node.decode? {d : Doc} (n : d.Node) (α : Type) [FromJson α] : Except DecodeError α :=
  match FromJson.read n with
  | .ok x => .ok x
  | .error e => .error e.locate

/-- Typed data from a document that has been read: `d.root.decode? α`. (`fromBytes?` does both.) -/
def Doc.decode? (d : Doc) (α : Type) [FromJson α] : Except DecodeError α := d.root.decode? α

/-- The value at the end of `path`, as typed data: `none` if a name or index on the way does not exist, and an error if
there is a value but it is not one of `α`, or if `find?` gives an error (a name looked up in something that is no object, an
index in something that is no array, or, under `.keepAll`, a name that is repeated). Unlike `lookup?`, it shows that error.
`d.root.decodeAt? String #["http", "method"]`. With a target type of `Option α`, a missing path gives `.ok none` and
an explicit JSON null gives `.ok (some none)`. A value that the decoder refuses gives a decode error. -/
def Doc.Node.decodeAt? {d : Doc} (n : d.Node) (α : Type) [FromJson α] (path : Array PathSegment) :
    Except DecodeError (Option α) :=
  match n.find? path with
  | .ok none => .ok none
  | .ok (some m) => (m.decode? α).map some
  | .error e => .error e.locate

/-- `decode?`, with a budget for the zeros that conversions to `Int` and `Nat` write out, in all. `maxZeros` bounds the zeros of
one number; many numbers each within it can still need much memory together, as 100000 times `1e5000`. Here the numbers of
`n` are gone through first, in the order of the text, and their zeros added up (`Node.zeros`): if they come to more than
`budget`, the error is `expansionBudget budget` at the number where they do; otherwise the result is that of `decode?` (both
proved, `node_decode_within`). Every number in `n` counts, also one that the type of `α` skips or reads as a `Float`.

By construction, not stated as a theorem: beyond the budget the reader of `α` does not run, so no integer is computed; and as
the digits of the coefficients stand in the text, the integers that the reader computes from the numbers of `n` have at most
`budget` more digits in all than the text of `n` has bytes, if it converts each number through the conversions of its nodes
once, as the readers of the library and the derived ones do. A reader written by hand that converts a node twice, reaches
numbers outside `n` (from the root, or by a lookup), or makes integers otherwise (from a string, with `JsonNumber.toInt?`) is
not bounded by it. -/
def Doc.Node.decodeWithin? {d : Doc} (n : d.Node) (α : Type) [FromJson α] (budget : Nat) : Except DecodeError α :=
  match Internal.overZeros? d budget n.slot (Internal.after d.packed n.slot) 0 with
  | some p => .error (Doc.Error.locate ⟨Internal.node d p, .expansionBudget budget⟩)
  | none => n.decode? α

/-! ## From a text -/

/-- Read a datum from a JSON text.

The option `maxZeros` limits conversions to `Int` and `Nat` to 5000 zeros per number by default. Keep a limit if you don't
control the input. With `maxZeros := none`, converting `1e1000000000` to an integer uses about 400 MB. Larger exponents
can exhaust memory or terminate the program. Use `fromBytesWithin?` to limit expansion across the complete input. -/
def fromBytes? (α : Type) [FromJson α] (input : ByteArray) (o : ReadOptions := {}) :
    Except ReadError α :=
  match Doc.parseBytes input o with
  | .error e => .error (.parse e)
  | .ok d =>
    match FromJson.read d.root with
    | .ok x => .ok x
    | .error e => .error (.decode e.locate)

/-- Internal, not part of the interface, and may change: the last byte before `n` that is not white space; 0 if there is none. -/
def Internal.lastByte (a : @& ByteArray) : Nat → UInt8
  | 0 => 0
  | n + 1 => if h : n < a.size then (if Internal.isWs a[n] then Internal.lastByte a n else a[n]) else 0

/-- Internal, not part of the interface, and may change: an array, object or string ends where the text ends, as far as its last byte
shows. Where it does not, the reader from the text would read up to the end of the value and then be refused. -/
def Internal.endsLike (a : @& ByteArray) : Bool :=
  let j := Internal.skipWs a 0
  if h : j < a.usize then
    let f := a.uget j (Internal.lt_size h)
    let l := Internal.lastByte a a.size
    if f = 0x5B then l == 0x5D else if f = 0x7B then l == 0x7D else if f = 0x22 then l == 0x22 else true
  else true

/-- Internal, not part of the interface, and may change: `fromBytes?`, as it is compiled. Where the options allow it
(`Internal.directFits`) and the end of the text fits (`Internal.endsLike`), the reader from the text of the instance runs first;
where it does not read the whole text, the text is read by way of the index, which also gives every error. -/
def Internal.fromBytesFast? (α : Type) [inst : FromJson α] (input : ByteArray) (o : ReadOptions := {}) : Except ReadError α :=
  if Internal.directFits input o && Internal.endsLike input then
    match inst.fromText.text o input 0 with
    | .ok x e => if Internal.skipWs input e < input.usize then fromBytes? α input o else .ok x
    | .fail => fromBytes? α input o
  else fromBytes? α input o

@[csimp] theorem Internal.fromBytes?_fast : @fromBytes? = @Internal.fromBytesFast? := by
  funext α inst input o
  unfold Internal.fromBytesFast?
  split
  · next hfit =>
    split
    · next x e h =>
      split
      · rfl
      · next hend =>
        obtain ⟨d, hp, hr⟩ := Internal.parseBytes_of_text inst.fromText.law (Bool.and_eq_true_iff.1 hfit).1 h hend
        have hr' : FromJson.read d.root = .ok x := hr
        simp only [fromBytes?, hp, hr']
    · rfl
  · rfl

/-- Read a datum from a JSON text: `fromBytes?` for a `String`, with the same warning for untrusted input. -/
def fromString? (α : Type) [FromJson α] (input : String) (o : ReadOptions := {}) :
    Except ReadError α := fromBytes? α input.toUTF8 o

/-- `fromBytes?` with a budget for the zeros that conversions to `Int` and `Nat` write out, in all: the text is read, and the
root decoded by `decodeWithin?`. The result is that of `fromBytes?` if the numbers of the text need at most `budget` zeros in
all, and otherwise the error `expansionBudget budget` at the number where they come to more. It reads by way of the index,
also where `fromBytes?` would read straight from the text. -/
def fromBytesWithin? (α : Type) [FromJson α] (input : ByteArray) (budget : Nat) (o : ReadOptions := {}) :
    Except ReadError α :=
  match Doc.parseBytes input o with
  | .error e => .error (.parse e)
  | .ok d =>
    match d.root.decodeWithin? α budget with
    | .ok x => .ok x
    | .error e => .error (.decode e)

/-- `fromBytesWithin?` for a `String`. -/
def fromStringWithin? (α : Type) [FromJson α] (input : String) (budget : Nat) (o : ReadOptions := {}) :
    Except ReadError α := fromBytesWithin? α input.toUTF8 budget o

end JsonLib
