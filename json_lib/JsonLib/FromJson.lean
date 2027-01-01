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
public import JsonLib.Internal.TextWindow
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

universe u

/-- Types that are read from JSON. `deriving FromJson` makes an instance for a structure or inductive type. -/
class FromJson (α : Type u) where
  /-- The datum that the node says, or an error. -/
  read : {d : Doc} → d.Node → d.Decode α
  /-- Value to use for an absent field of this type when the field has no declared default. `none` means the field is required. -/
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

/-- Why the value is neither a number of the type nor the string of its digits: it is out of range, it is a number not in plain
digits (with `integers := .plain`), or it is neither a number nor such a string. In the last case the error says that a number
is expected, since that is usual. -/
@[json_internal] def notNat (n : d.Node) (type : String) : DecodeError.Kind :=
  if n.code = Internal.kNumber then
    if d.options.integers = .whole ∨ Internal.plainAt d.bytes n.start.toUSize n.endOf.toUSize then .outOfRange type
    else .notPlainInteger type
  else if d.options.digitStrings ∧ n.numeral?.isSome then .outOfRange type else .wrongType "number" n.kind

/-- A natural number below `2^bits`, as a number or, with `digitStrings := true`, as the string of its digits, with the conversions
from both to the type `α`. Both give an `Option` to the same `match`: with a `match` for each, a compiled loop would allocate a
second box for each `UInt64`. -/
@[json_internal, inline] def natOrDigits? {α : Type} (n : d.Node) (bits : Nat) (type : String) (ofNumber? : JsonNumber → Option α)
    (ofNat : Nat → α) : Except d.Error α :=
  match (match n.intNum? type with
    | .ok y => ofNumber? y
    | .error _ => if d.options.digitStrings then n.natInString? bits ofNat else none) with
  | some x => .ok x
  | none => n.fail (n.notNat type)

end Doc.Node

/-! ## Instances -/

@[always_inline] instance : FromJson Bool where
  read n := n.bool?
  fromText := ⟨Internal.boolFromText, by exact Internal.boolFromText_law, Internal.boolFromText_local⟩
@[always_inline] instance : FromJson String where
  read n := n.str?
  fromText := ⟨Internal.stringFromText, by exact Internal.stringFromText_law, Internal.stringFromText_local⟩
@[always_inline] instance : FromJson Nat where
  read n := n.nat?
  fromText := ⟨Internal.natFromText, by exact Internal.natFromText_law, Internal.natFromText_local⟩
@[always_inline] instance : FromJson Int where
  read n := n.int?
  fromText := ⟨Internal.intFromText, by exact Internal.intFromText_law, Internal.intFromText_local⟩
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
          Doc.Node.wrongType, Doc.Node.fail, hn], Internal.floatFromText_local⟩
@[always_inline] instance : FromJson JsonNumber := ⟨fun n => n.num?, none⟩
@[always_inline] instance : FromJson Json := ⟨fun n => n.toJson, none⟩

namespace Doc.Node

variable {d : Doc}

/-- A number, or with `digitStrings := true` the string of its digits, see the instance. -/
@[json_internal, inline] def uint64? (n : d.Node) : Except d.Error UInt64 := n.natOrDigits? 64 "UInt64" (·.toUInt64?) .ofNat
/-- Internal, not part of the interface, and may change: the `Int64` that a number stands for, for the instance. -/
@[json_internal, inline] def int64? (n : d.Node) : Except d.Error Int64 :=
  match n.intNum? "Int64" with
  | .ok x => match x.toInt64? with | some x => .ok x | none => n.fail (.outOfRange "Int64")
  | .error e => .error e

/-! As for `nat?` and `int?`, the compiled program first asks for a word. -/

/-- Internal, not part of the interface, and may change: `uint64?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def uint64Slow? (n : d.Node) : Except d.Error UInt64 := n.uint64?
/-- Internal, not part of the interface, and may change: `int64?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def int64Slow? (n : d.Node) : Except d.Error Int64 := n.int64?
/-- Internal, not part of the interface, and may change: what the compiled program runs for `uint64?`. -/
@[json_internal, inline] def uint64Fast? (n : d.Node) : Except d.Error UInt64 :=
  let w := n.intWord
  if w < 0x8000000000000000 then .ok w else n.uint64Slow?
/-- Internal, not part of the interface, and may change: what the compiled program runs for `int64?`. -/
@[json_internal, inline] def int64Fast? (n : d.Node) : Except d.Error Int64 :=
  let w := n.intWord
  if w = Internal.noWord then n.int64Slow? else .ok w.toInt64

/-- A word that the readers of integers use is that of the number that they read. -/
@[json_internal] theorem intWord_eq {n : d.Node} (h : n.intWord ≠ Internal.noWord) :
    ∃ x, (∀ t, n.intNum? t = .ok x) ∧ Internal.wordOf x.neg x.coeff x.exp = n.intWord := by
  unfold intWord at h ⊢
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ite_true] at h ⊢
    obtain ⟨x, h1, h2⟩ := word_eq h
    exact ⟨x, fun t => by rw [intNum?_whole hw, h1], h2⟩
  · simp only [hw, ite_false] at h ⊢
    unfold plainWord at h ⊢
    split at h
    · next hk =>
      obtain ⟨hp, hwd⟩ := Internal.plainWordAt_spec h
      refine ⟨Internal.number d.bytes n.start.toUSize n.endOf.toUSize, fun t => ?_, ?_⟩
      · unfold intNum?
        rw [ite_eq_left hk, ite_eq_left (.inr hp)]
      · rw [ite_eq_left hk, ← hwd]; rfl
    · exact absurd rfl h

@[json_internal, csimp] theorem uint64?_fast : @uint64? = @uint64Fast? := by
  funext d n
  unfold uint64Fast? uint64Slow?
  simp only
  split
  · next h =>
    obtain ⟨x, h1, h2⟩ := intWord_eq (n := n) fun e => by rw [e] at h; exact absurd h (by decide)
    simp only [uint64?, natOrDigits?, h1, Internal.toUInt64?_word h2 h]
  · rfl

@[json_internal, csimp] theorem int64?_fast : @int64? = @int64Fast? := by
  funext d n
  unfold int64Fast? int64Slow?
  simp only
  split
  · rfl
  · next h =>
    obtain ⟨x, h1, h2⟩ := intWord_eq h
    simp only [int64?, h1, Internal.toInt64?_word h2 h]

end Doc.Node

/-- A number in plain digits, as `18446744073709551615`; with `integers := .whole`, any number of the range. With
`digitStrings := true` also the string of its digits, such as `"18446744073709551615"`: many programs write integers of this size as strings, since JavaScript rounds numbers
above 2^53, and Lean's own `Lean.ToJson` does so. The accessors `num?` and `nat?` take only numbers, and `toJson` gives a number. -/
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
  fromText := ⟨Internal.arrayFromText (FromJson.fromText (α := α)).text,
    by exact Internal.arrayFromText_law (FromJson.fromText (α := α)).law Internal.readStep_pushes Internal.readArray_eq,
    Internal.arrayFromText_local (FromJson.fromText (α := α)).loc⟩

@[always_inline] instance {α : Type} [FromJson α] : FromJson (List α) where
  read n := match n.readArray α with | .ok xs => .ok xs.toList | .error e => .error e
  fromText := ⟨(FromJson.fromText (α := Array α)).text.map Array.toList,
    Internal.TextLaw.map (FromJson.fromText (α := Array α)).law Array.toList
      (fun n xs h => by simp only [show n.readArray α = .ok xs from h]),
    Internal.map_local (FromJson.fromText (α := Array α)).loc Array.toList⟩

/-- `null` is `none`. -/
@[always_inline] instance {α : Type} [FromJson α] : FromJson (Option α) where
  read n := if n.isNull then .ok none else
    match FromJson.read n with | .ok x => .ok (some x) | .error e => .error e
  onMissing := some none
  fromText := ⟨Internal.optionFromText (FromJson.fromText (α := α)).text,
    Internal.optionFromText_law (FromJson.fromText (α := α)).law (fun n h => by simp only [h, ite_true])
      (fun n x h hx => by simp only [h, hx]; rfl),
    Internal.optionFromText_local (FromJson.fromText (α := α)).loc⟩

/-- Internal, not part of the interface, and may change: the type with which a derived reader reads a field of the type `Option α`
(`JsonLib.Deriving`): an absent member is `none`, and a member that is present is read as `α`, so that `null` is an error unless
`α` reads it. The same data as `Option α`, with other instances. -/
def Internal.OptionField (α : Type u) : Type u := Option α

/-- Internal, not part of the interface, and may change: the value as an `Option α`, which it is. -/
@[reducible] def Internal.OptionField.get {α : Type u} (x : Internal.OptionField α) : Option α := x

@[always_inline] instance {α : Type} [FromJson α] : FromJson (Internal.OptionField α) where
  read n := match FromJson.read (α := α) n with | .ok x => .ok (some x) | .error e => .error e
  onMissing := some none
  fromText := ⟨(FromJson.fromText (α := α)).text.map (fun x => (some x : Option α)),
    Internal.TextLaw.map (FromJson.fromText (α := α)).law _ (fun n x h => by simp only [h]),
    Internal.map_local (FromJson.fromText (α := α)).loc _⟩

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
      (fun n hk h1 h2 h3 x y hx hy => by simp only [hk, ite_true, h1, h2, h3, and_self, hx, hy]),
    Internal.pairFromText_local (FromJson.fromText (α := α)).loc (FromJson.fromText (α := β)).loc⟩

/-! ## From a node -/

/-- Typed data from the value `n`, with the path and the position of an error. The same warning holds for untrusted input as for
`fromBytes?`. -/
def Doc.Node.decode? {d : Doc} (n : d.Node) (α : Type) [FromJson α] : Except DecodeError α :=
  match FromJson.read n with
  | .ok x => .ok x
  | .error e => .error e.locate

/-- Typed data from a document that has been read: `d.root.decode? α`. (`fromBytes?` does both.) -/
def Doc.decode? (d : Doc) (α : Type) [FromJson α] : Except DecodeError α := d.root.decode? α

/-- Decode the value at `path`. A missing name or index gives `.ok none`. Errors from `find?` or from the decoder
are returned as decode errors. With the standard `FromJson (Option α)` instance, an explicit JSON `null` gives
`.ok (some none)`. -/
def Doc.Node.decodeAt? {d : Doc} (n : d.Node) (α : Type) [FromJson α] (path : Array PathSegment) :
    Except DecodeError (Option α) :=
  match n.find? path with
  | .ok none => .ok none
  | .ok (some m) => (m.decode? α).map some
  | .error e => .error e.locate

/-- Before decoding, sum the zeros after the coefficients of all numbers in `n` in source order (`Node.zeros`). This
includes numbers the decoder skips or reads as `Float`. If the sum exceeds `budget`, return `expansionBudget budget`
at the number that crossed it, without invoking the decoder. Otherwise return the result of `decode?` with the usual
per-number limit `ReadOptions.maxZeros`.

For decoders that use the node conversions once per number, the resulting integers have at most the byte length of
`n`'s source text plus `budget` decimal digits in total. A custom decoder can allocate more by converting a number
repeatedly, accessing numbers outside `n`, or constructing integers from other sources. -/
def Doc.Node.decodeWithin? {d : Doc} (n : d.Node) (α : Type) [FromJson α] (budget : Nat) : Except DecodeError α :=
  match Internal.overZeros? d budget n.slot (Internal.after d.packed n.slot) 0 with
  | some p => .error (Doc.Error.locate ⟨Internal.node d p, .expansionBudget budget⟩)
  | none => n.decode? α

/-! ## From a text -/

/-- Decode typed data from UTF-8 JSON bytes. Returns a parse error for refused input or a decode error for a value
the target decoder cannot read.

By default (`ReadOptions.integers := .plain`) an integer is read only from plain digits, `-?(0|[1-9][0-9]*)` without `-0`, and
never expanded from an exponent. With `integers := .whole`, `ReadOptions.maxZeros` limits the zeros appended per `Int` or `Nat`
conversion. Keep a limit if you don't control the input. With `maxZeros := none`, converting `1e1000000000` creates an integer of
about 400 MB; more than `2^32 - 1` zeros are refused in any case. Use `fromBytesWithin?` to check the total zero expansion in
input numbers before decoding. -/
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
(`Internal.textFits`: no limits, lone surrogates not refused, no byte order mark to skip; repeated names may be refused) and the end of the text fits (`Internal.endsLike`), the reader from the text of the instance runs first;
where it does not read the whole text, the text is read by way of the index, which also gives every error. -/
def Internal.fromBytesFast? (α : Type) [inst : FromJson α] (input : ByteArray) (o : ReadOptions := {}) : Except ReadError α :=
  if Internal.textFits input o && Internal.endsLike input then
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

/-- Decode typed data from the bytes of `input` from `start` to `stop`: `fromBytes? α (input.extract start stop) o`, with the
positions of errors counted from `start`. Where the reader from the text of the instance can read the part of `input` in place,
no copy is made (`Guarantee.slice_text` in `JsonLibVerif`); otherwise the part is copied and read as `fromBytes?` reads it. -/
def fromSlice? (α : Type) [FromJson α] (input : ByteArray) (start stop : Nat) (o : ReadOptions := {}) :
    Except ReadError α :=
  fromBytes? α (input.extract start stop) o

/-- Internal, not part of the interface, and may change: the options and the part of `input` from `start` to `stop` for which
the reader from the text runs in place: those of `Internal.textFits`, with no byte order mark to skip. Repeated names may be
refused, since where the reader gives a value, no object in it has a repeated name. -/
@[inline] def Internal.sliceFits (input : @& ByteArray) (start stop : Nat) (o : ReadOptions) : Bool :=
  o.limits.maxBytes.isNone && o.limits.maxDepth.isNone && o.limits.maxDigits.isNone && o.limits.maxStringLength.isNone &&
    (match o.loneSurrogates with | .reject => false | _ => true) && !o.skipBom &&
    decide (input.size < USize.size) && decide (start ≤ stop) && decide (stop ≤ input.size)

theorem Internal.textFits_of_sliceFits {input : ByteArray} {start stop : Nat} {o : ReadOptions}
    (h : Internal.sliceFits input start stop o = true) : Internal.textFits (input.extract start stop) o = true := by
  rcases o with ⟨rn, ls, ⟨b, d, g, st⟩, sb, z⟩
  simp only [Internal.sliceFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hd⟩, hg⟩, hst⟩, hls⟩, hsb⟩, hs⟩, -⟩, -⟩ := h
  simp only [Option.isNone_iff_eq_none] at hb hd hg hst
  subst hb hd hg hst hsb
  have : (input.extract start stop).size < USize.size := by simp only [ByteArray.size_extract]; omega
  cases ls <;> simp_all [Internal.textFits]

/-- Internal, not part of the interface, and may change: where the reader from the text, started at `start` in `input`, reads a
value that ends by `stop`, followed by nothing but white space up to `stop`, it reads the same value in the copy of the part
from `start` to `stop`, and reads it all. -/
theorem Internal.text_of_slice {α : Type} [inst : FromJson α] {input : ByteArray} {start stop : Nat} {o : ReadOptions}
    {x : α} {e : USize} (hf : Internal.sliceFits input start stop o = true)
    (h : inst.fromText.text o input start.toUSize = .ok x e) (he : e.toNat ≤ stop) (hw : stop ≤ (Internal.skipWs input
        e).toNat) :
    inst.fromText.text o (input.extract start stop) 0 = .ok x (e - start.toUSize) ∧
      ¬ Internal.skipWs (input.extract start stop) (e - start.toUSize) < (input.extract start stop).usize := by
  have hf' := hf
  simp only [Internal.sliceFits, Bool.and_eq_true, decide_eq_true_eq] at hf'
  obtain ⟨⟨⟨-, hs⟩, h1⟩, h2⟩ := hf'
  have hst : start.toUSize.toNat = start := USize.toNat_ofNat_of_lt' (by omega)
  have w := Internal.Win.extract (s := start.toUSize) (stop := stop) hs (by omega) h2
  rw [hst] at w
  have hsz : (input.extract start stop).size = stop - start := by simp only [ByteArray.size_extract]; omega
  have hb := inst.fromText.loc.bound h hs
  have h' := inst.fromText.loc.win w (Nat.le_refl _) h (by omega)
  rw [USize.sub_self] at h'
  refine ⟨h', fun hl => ?_⟩
  have e1 := Internal.skipWs_win w e (by omega) (by omega)
  rw [USize.lt_iff_toNat_lt, w.usize_toNat] at hl
  omega

/-- **A part of a text, read in place**: where the reader from the text of an instance, started at `start` in `input`, reads a
value that ends by `stop`, followed by nothing but white space up to `stop`, `fromBytes?` gives this value for the copy of the
part from `start` to `stop`. This needs only that the reader reads in a window as in the text (`Internal.Local`), which every
reader from the text has. -/
theorem Internal.fromBytes?_of_slice {α : Type} [inst : FromJson α] {input : ByteArray} {start stop : Nat} {o : ReadOptions}
    {x : α} {e : USize} (hf : Internal.sliceFits input start stop o = true)
    (h : inst.fromText.text o input start.toUSize = .ok x e) (he : e.toNat ≤ stop) (hw : stop ≤ (Internal.skipWs input
        e).toNat) :
    fromBytes? α (input.extract start stop) o = .ok x := by
  obtain ⟨h', hend⟩ := Internal.text_of_slice hf h he hw
  obtain ⟨d, hp, hr⟩ := Internal.parseBytes_of_text inst.fromText.law (Internal.textFits_of_sliceFits hf) h' hend
  have hr' : FromJson.read d.root = .ok x := hr
  simp only [fromBytes?, hp, hr']

/-- Internal, not part of the interface, and may change: whether the bytes of `a` from `i` to `j` are all white space. It looks
at no byte from `j` on, so that a check after a value, or of a blank line, costs no more than the bytes up to `j`. -/
def Internal.wsTo (a : @& ByteArray) (i j : Nat) : Bool :=
  if i < j then
    if h : i < a.size then Internal.isWs a[i] && Internal.wsTo a (i + 1) j else true
  else true
termination_by j - i

theorem Internal.wsTo_ws {a : ByteArray} {i j : Nat} (h : Internal.wsTo a i j = true) :
    ∀ k, i ≤ k → k < j → (hk : k < a.size) → Internal.isWs a[k] = true := by
  fun_induction Internal.wsTo a i j with
  | case1 i hij hi ih =>
    simp only [Bool.and_eq_true] at h
    intro k hik hkj hk
    by_cases e : k = i
    · subst e; exact h.1
    · exact ih h.2 k (by omega) hkj hk
  | case2 i hij hi => intro k hik hkj hk; omega
  | case3 i hij => intro k hik hkj hk; omega

/-- Where `wsTo a i j` is false, a byte from `i` to `j` is not white space. -/
theorem Internal.wsTo_not_ws {a : ByteArray} {i j : Nat} (h : Internal.wsTo a i j = false) :
    ∃ k, i ≤ k ∧ k < j ∧ ∃ hk : k < a.size, Internal.isWs a[k] = false := by
  fun_induction Internal.wsTo a i j with
  | case1 i hij hi ih =>
    rcases hw : Internal.isWs a[i] with _ | _
    · exact ⟨i, Nat.le_refl _, hij, hi, hw⟩
    · rw [hw, Bool.true_and] at h
      obtain ⟨k, h1, h2, h3⟩ := ih h
      exact ⟨k, by omega, h2, h3⟩
  | case2 i hij hi => cases h
  | case3 i hij => cases h

/-- Where the bytes from `e` to `stop` are white space, `skipWs` from `e` goes at least to `stop`. -/
theorem Internal.skipWs_of_wsTo {a : ByteArray} {e : USize} {stop : Nat} (hs : a.size < USize.size) (h2 : stop ≤ a.size)
    (h : Internal.wsTo a e.toNat stop = true) : stop ≤ (Internal.skipWs a e).toNat := by
  have hu : a.usize.toNat = a.size := by simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs]
  have hw := Internal.wsTo_ws h
  clear h
  fun_induction Internal.skipWs a e with
  | case1 i hi hb ih =>
    have hs1 := Internal.toNat_succ hi
    by_cases hlt : i.toNat < stop
    · exact ih (fun k h1 h3 hk => hw k (by omega) h3 hk)
    · have := Internal.le_skipWs a (i + 1); omega
  | case2 i hi hb =>
    by_cases hlt : i.toNat < stop
    · have hl := Internal.lt_size hi
      have := hw i.toNat (Nat.le_refl _) hlt hl
      rw [Internal.uget_eq_tw hi] at hb
      rw [this] at hb; exact absurd rfl hb
    · omega
  | case3 i hi =>
    rw [USize.lt_iff_toNat_lt, hu] at hi; omega

/-- Internal, not part of the interface, and may change: `fromSlice?`, as it is compiled. Where the options allow it
(`Internal.sliceFits`), the reader from the text runs in place; where it does not read the whole part, the part is copied and
read by `fromBytes?`. The check after the value looks at no byte from `stop` on (`Internal.wsTo`). -/
def Internal.fromSliceFast? (α : Type) [inst : FromJson α] (input : ByteArray) (start stop : Nat) (o : ReadOptions := {}) :
    Except ReadError α :=
  if Internal.sliceFits input start stop o then
    match inst.fromText.text o input start.toUSize with
    | .ok x e =>
      if e.toNat ≤ stop && Internal.wsTo input e.toNat stop then .ok x else fromBytes? α (input.extract start stop) o
    | .fail => fromBytes? α (input.extract start stop) o
  else fromBytes? α (input.extract start stop) o

@[csimp] theorem Internal.fromSlice?_fast : @fromSlice? = @Internal.fromSliceFast? := by
  funext α inst input start stop o
  unfold Internal.fromSliceFast? fromSlice?
  split
  · next hf =>
    split
    · next x e h =>
      split
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hf' := hf
        simp only [Internal.sliceFits, Bool.and_eq_true, decide_eq_true_eq] at hf'
        exact Internal.fromBytes?_of_slice hf h hc.1 (Internal.skipWs_of_wsTo hf'.1.1.2 hf'.2 hc.2)
      · rfl
    · rfl
  · rfl

/-- Decode typed data from a `String` using `fromBytes?` on its UTF-8 bytes. The same numeric limits apply. -/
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
