/-
# Documents

`Doc.parseBytes` checks a text and writes its index; the values are computed from text and index when they are
asked for. Entries of the index are described in `JsonLib.Internal.Packed`; that they describe what
the text says is `index_entry` in `JsonLibVerif`.
-/
module

public import JsonLib.Internal.Refuse
public import JsonLib.Internal.IndexNames
public import JsonLib.Internal.Resume
public import JsonLib.Internal.Digits
public import JsonLib.Internal.Ends
public import JsonLib.Errors
public import JsonLib.Options
public import Std.Data.TreeSet
public import Std.Data.TreeSet.Lemmas
public meta import JsonLib.Internal.Tag
import JsonLib.Internal.CRoutine

@[expose] public section

namespace JsonLib

universe u

open Internal

/-- A text that has been read: its bytes, without a byte order mark that was skipped, and the index of its
values. -/
structure Doc where
  /-- the text, without a byte order mark that was skipped -/
  bytes : ByteArray
  /-- one number for each value and name: where it starts, what it is, and how far it goes -/
  packed : Array Nat
  /-- the options with which it was read; the accessors follow them -/
  options : ReadOptions
  /-- The number of bytes before `bytes` in the input: 3 if a byte order mark was skipped, or 0. -/
  offset : Nat
  /-- The number of lines before `bytes` in the input, if it is one of many lines (`LineReader`), or 0. -/
  above : Nat
  /-- A longer text has no document. -/
  small : bytes.size < USize.size
  /-- The index is that of the text. -/
  valid : Internal.index bytes = some packed
attribute [json_internal] JsonLib.Doc.above JsonLib.Doc.mk JsonLib.Doc.offset JsonLib.Doc.packed JsonLib.Doc.small JsonLib.Doc.valid

/-- A value or a name inside `d`. At run time a number. -/
structure Doc.Node (d : Doc) where
  private mk ::
  /-- the number of values and names before it in the text -/
  slot : Nat
attribute [json_internal] JsonLib.Doc.Node.slot

/-- A number that identifies the node in its document: `Doc.node?` gives the node back. -/
@[inline] def Doc.Node.entry {d : Doc} (n : d.Node) : Nat := 2 * n.slot

namespace Internal

set_option linter.missingDocs false

/-- The node with its entry at the place `p` of the packed index. Every `p` below the size of this index is the place of an entry. For
another number the accessors return something arbitrary, so the constructor is private, and `Doc.node?` checks the number. -/
@[inline, no_expose] def node (d : Doc) (p : Nat) : d.Node := ⟨p⟩

@[simp] theorem node_slot (d : Doc) (p : Nat) : (node d p).slot = p := by rw [node]

/-- A node is given by the place of its entry. -/
@[simp] theorem node_eta {d : Doc} (n : d.Node) : node d n.slot = n := by rw [node]

@[simp] theorem node_inj {d : Doc} {p q : Nat} : node d p = node d q ↔ p = q :=
  ⟨fun h => by simpa using congrArg Doc.Node.slot h, congrArg _⟩

end Internal

/-- An error at a node. Making one costs nothing; `locate` looks up path and position. -/
structure Doc.Error (d : Doc) where
  /-- the value or name at fault -/
  node : d.Node
  /-- why -/
  kind : DecodeError.Kind

/-- The result of a typed reader: a datum, or an error at a node. -/
abbrev Doc.Decode (d : Doc) (α : Type u) : Type u := Except d.Error α

namespace Internal

set_option linter.missingDocs false

/-! ## The index -/

@[inline] def kindOf (k : Nat) : JsonKind :=
  if k = kNumber then .number else if k = kString then .string else if k = kArray then .array
  else if k = kObject then .object else if k = kNull then .null else .bool

end Internal

namespace Doc

/-- Two numbers for each value and name, as `JsonLib.Internal.Machine` describes them: the index by which the proofs say what a
node stands for. The accessors use `packed`. -/
@[json_internal] def index (d : Doc) : Array Nat := unpack d.packed

/-- Read a text without a byte order mark. -/
@[json_internal] def parseFrom (a : ByteArray) (o : ReadOptions) (offset : Nat) : Except ParseError Doc :=
  match o.limits.maxBytes with
  | some n => if n < a.size then .error ⟨position a offset n, .overLimit .bytes n⟩ else go
  | none => go
where
  /-- without the limit on the size -/
  go : Except ParseError Doc :=
    if small : a.size < USize.size then
      match h : indexText a with
      | .stopped m i t st => .error (parseError a offset m i t st)
      | .complete t =>
        match objection? a o t with
        | some (i, k) => .error ⟨position a offset i, k⟩
        | none => .ok ⟨a, t, o, offset, 0, small, by rw [Internal.index, h]⟩
    else .error ⟨⟨0, 1, 1⟩, .overLimit .bytes (USize.size - 1)⟩

/-- `parseFrom`, as it is compiled: where repeated names are refused, names without escapes are read without a second check of
UTF-8. -/
def _root_.JsonLib.Internal.parseFromChecked (a : ByteArray) (o : ReadOptions) (offset : Nat) : Except ParseError Doc :=
  match o.limits.maxBytes with
  | some n => if n < a.size then .error ⟨position a offset n, .overLimit .bytes n⟩ else go
  | none => go
where
  /-- without the limit on the size -/
  go : Except ParseError Doc :=
    if small : a.size < USize.size then
      match h : indexText a with
      | .stopped m i t st => .error (parseError a offset m i t st)
      | .complete t =>
        match objectionChecked? a o t (index_strings small (by rw [Internal.index, h])) with
        | some (i, k) => .error ⟨position a offset i, k⟩
        | none => .ok ⟨a, t, o, offset, 0, small, by rw [Internal.index, h]⟩
    else .error ⟨⟨0, 1, 1⟩, .overLimit .bytes (USize.size - 1)⟩

/-- `parseFromChecked`, where only repeated names are refused: the names of each object are compared as the index is made
(`indexNames`), and only where this has not settled it after the index is complete. -/
def _root_.JsonLib.Internal.parseFromFused (a : ByteArray) (o : ReadOptions) (offset : Nat) : Except ParseError Doc :=
  match o.limits.maxBytes with
  | some n => if n < a.size then .error ⟨position a offset n, .overLimit .bytes n⟩ else go
  | none => go
where
  /-- without the limit on the size -/
  go : Except ParseError Doc :=
    if small : a.size < USize.size then
      if o.loneSurrogates != .reject && o.repeatedNames == .reject then
        match h : indexNames a with
        | (.stopped m i t st, _) => .error (parseError a offset m i t st)
        | (.complete t, true) =>
          match overLimit? a o.limits t with
          | some (i, k) => .error ⟨position a offset i, k⟩
          | none => .ok ⟨a, t, o, offset, 0, small, by rw [Internal.index, ← indexNames_fst, h]⟩
        | (.complete t, false) =>
          have hi : indexText a = .complete t := by rw [← indexNames_fst, h]
          match objectionChecked? a o t (index_strings small (by rw [Internal.index, hi])) with
          | some (i, k) => .error ⟨position a offset i, k⟩
          | none => .ok ⟨a, t, o, offset, 0, small, by rw [Internal.index, hi]⟩
      else parseFromChecked.go a o offset
    else .error ⟨⟨0, 1, 1⟩, .overLimit .bytes (USize.size - 1)⟩

theorem _root_.JsonLib.Internal.parseFrom_go_checked (a : ByteArray) (o : ReadOptions) (offset : Nat) :
    parseFrom.go a o offset = parseFromChecked.go a o offset := by
  unfold parseFrom.go parseFromChecked.go
  split
  · split
    · rfl
    · simp only [objectionChecked?_eq]
  · rfl

theorem _root_.JsonLib.Internal.parseFrom_checked_eq : @parseFrom = @parseFromChecked := by
  funext a o offset
  unfold parseFrom parseFromChecked
  simp only [parseFrom_go_checked]

theorem _root_.JsonLib.Internal.parseFrom_fused_eq : @parseFrom = @parseFromFused := by
  have fused : ∀ a o offset (small : a.size < USize.size), o.loneSurrogates ≠ .reject → o.repeatedNames = .reject →
      parseFrom.go a o offset = parseFromFused.go a o offset := by
    intro a o offset small hl hr
    have hc : (o.loneSurrogates != .reject && o.repeatedNames == .reject) = true := by simp [hl, hr]
    unfold parseFromFused.go parseFrom.go
    rw [dite_eq_left small, dite_eq_left small, ite_eq_left hc]
    have hi := indexNames_fst a
    split
    · rename_i h
      rw [h] at hi
      split <;> rename_i h' <;> rw [h'] at hi <;> simp at hi
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi; rfl
    · rename_i t h
      rw [h] at hi
      have hob := objectionChecked?_eq (o := o) (index_strings small (by rw [Internal.index, h]))
      generalize hx : objection? a o t = x at hob ⊢
      rcases x with _ | ⟨i, k⟩ <;> dsimp only
      all_goals split
      all_goals first
        | (rename_i h'; rw [h'] at hi; simp at hi; done)
        | skip
      all_goals
        rename_i t' h'
        have e : t' = t := by rw [h'] at hi; simp at hi; exact hi
        subst e
        first
          | (rw [objection_fused small h' hl hr] at hx; rw [hx])
          | simp only [objectionChecked?_eq, hx]
  have go : ∀ a o offset, parseFrom.go a o offset = parseFromFused.go a o offset := by
    intro a o offset
    by_cases small : a.size < USize.size
    · by_cases hc : (o.loneSurrogates != .reject && o.repeatedNames == .reject) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
        exact fused a o offset small hc.1 hc.2
      · unfold parseFromFused.go
        rw [dite_eq_left small, ite_eq_right hc, parseFrom_go_checked]
    · unfold parseFrom.go parseFromFused.go
      rw [dite_eq_right small, dite_eq_right small]
  funext a o offset
  unfold parseFrom parseFromFused
  simp only [go]

c_routine @[csimp] theorem _root_.JsonLib.Internal.parseFrom_checked : @parseFrom = @parseFromChecked := parseFrom_checked_eq
lean_routine @[csimp] theorem _root_.JsonLib.Internal.parseFrom_fused : @parseFrom = @parseFromFused := parseFrom_fused_eq

/-- Parse UTF-8 bytes and return an indexed document. The default options accept every JSON text shorter than
`USize.size` in which no name is repeated in an object, unpaired surrogate escapes included; with
`repeatedNames := .keepAll` repeated names are accepted too.

The byte limit is checked before indexing, so an input beyond `maxBytes` yields a byte-limit error even if it is
syntactically invalid. -/
def parseBytes (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Doc :=
  if o.skipBom && input.extract 0 3 == bom then
    -- the limit first, so that a text that is too long is not copied without the mark
    match o.limits.maxBytes with
    | some n =>
      if n + 3 < input.size then .error ⟨position (input.extract 3 (n + 3)) 3 n, .overLimit .bytes n⟩
      else parseFrom (input.extract 3 input.size) o 3
    | none => parseFrom (input.extract 3 input.size) o 3
  else parseFrom input o 0

/-- Check a JSON text given as a `String`: `parseBytes` of its UTF-8 bytes. -/
def parse (input : String) (o : ReadOptions := {}) : Except ParseError Doc := parseBytes input.toUTF8 o

/-- The whole value. -/
@[inline] def root (d : Doc) : d.Node := Internal.node d 0

/-- The value or name with this `entry`. For programs that keep `n.entry`, a number, instead of the node `n`: the entries are the
even numbers below `2 * k`, where `k` is the number of all values and names. `none` if there is no such node. -/
def node? (d : Doc) (entry : Nat) : Option d.Node :=
  if entry % 2 = 0 ∧ entry / 2 < d.packed.size then some (Internal.node d (entry / 2)) else none

/-- Whether a lone surrogate is replaced. -/
@[json_internal, inline] def replaces (d : Doc) : Bool := d.options.loneSurrogates == .replace

namespace Node

variable {d : Doc}

/-- For readers written by hand: an error at this node. -/
@[inline] def fail {α : Type u} (n : d.Node) (kind : DecodeError.Kind) : Except d.Error α := .error ⟨n, kind⟩

/-- The position of the first byte. -/
@[json_internal, inline] def start (n : d.Node) : Nat := startAt d.packed n.slot
/-- The kind as a number. -/
@[json_internal, inline] def code (n : d.Node) : Nat := kindAt d.packed n.slot
/-- For a string or name twice the position after it, plus 1 if it contains an escape. -/
@[json_internal, inline] def second (n : d.Node) : Nat := stringAt d.packed n.slot
/-- The position after a number or literal. -/
@[json_internal, inline] def endOf (n : d.Node) : Nat := endAt d.packed n.slot
/-- The entry after the last one in an array or object. -/
@[json_internal, inline] def stopSlot (n : d.Node) : Nat := stopAt d.packed n.slot
/-- For an array or object the number of entries inside it. -/
@[json_internal, inline] def entriesInside (n : d.Node) : Nat := restOf (entryAt d.packed n.slot) - 1

/-- What kind of value it is. -/
@[inline] def kind (n : d.Node) : JsonKind := kindOf n.code
/-- Whether it is `null`. -/
@[inline] def isNull (n : d.Node) : Bool := n.code == kNull

/-- The error that this node is not `expected`. -/
@[inline] def wrongType {α : Type u} (n : d.Node) (expected : String) : Except d.Error α :=
  n.fail (.wrongType expected n.kind)

/-! ## Scalars -/

/-- The value of `true` or `false`; an error for other values. -/
@[inline] def bool? (n : d.Node) : Except d.Error Bool :=
  let k := n.code
  if k = kTrue then .ok true else if k = kFalse then .ok false else n.wrongType "Boolean"

/-- The string, with its escapes decoded. A lone surrogate is an error, unless the option is to replace it. -/
@[inline] def str? (n : d.Node) : Except d.Error String :=
  if n.code = kString then
    match string? d.bytes d.replaces (n.start + 1).toUSize n.second with
    | some s => .ok s
    | none => n.fail .loneSurrogate
  else n.wrongType "string"

/-- The UTF-16 code units, whatever the option for lone surrogates. -/
def units? (n : d.Node) : Except d.Error (Array UInt16) :=
  if n.code = kString then .ok (units d.bytes (n.start + 1).toUSize (n.second / 2 - 1).toUSize)
  else n.wrongType "string"

/-- The number, exactly, however long it is. -/
@[inline] def num? (n : d.Node) : Except d.Error JsonNumber :=
  if n.code = kNumber then .ok (number d.bytes n.start.toUSize n.endOf.toUSize) else n.wrongType "number"

/-- An error of a conversion at this node. -/
@[json_internal] def convertError {α : Type u} (n : d.Node) (type : String) : ConvertError → Except d.Error α
  | .tooManyZeros z => n.fail (.tooManyZeros z)
  | _ => n.fail (.outOfRange type)

/-- The number at the node, for a reader of integers of the type `type`: with the option `integers := .plain`, the default, it
must be written in plain digits, otherwise the error is `notPlainInteger`. -/
@[json_internal, inline] def intNum? (n : d.Node) (type : String) : Except d.Error JsonNumber :=
  if n.code = kNumber then
    if d.options.integers = .whole ∨ plainAt d.bytes n.start.toUSize n.endOf.toUSize then
      .ok (number d.bytes n.start.toUSize n.endOf.toUSize)
    else n.fail (.notPlainInteger type)
  else n.wrongType "number"

@[json_internal] theorem intNum?_whole {n : d.Node} {type : String} (h : d.options.integers = .whole) : n.intNum? type = n.num? := by
  unfold intNum? num?
  split
  · rw [ite_eq_left (.inl h)]
  · rfl

/-- `int?` with `integers := .plain`: the integer of the digits, which need no conversion of a `JsonNumber`. -/
@[json_internal] def intPlain? (n : d.Node) : Except d.Error Int :=
  if n.code = kNumber then
    if plainAt d.bytes n.start.toUSize n.endOf.toUSize then
      if byteAt d.bytes n.start.toUSize = 0x2D then .ok (-(digits d.bytes (n.start.toUSize + 1) n.endOf.toUSize : Int))
      else .ok (digits d.bytes n.start.toUSize n.endOf.toUSize)
    else n.fail (.notPlainInteger "Int")
  else n.wrongType "number"

/-- `nat?` with `integers := .plain`. -/
@[json_internal] def natPlain? (n : d.Node) : Except d.Error Nat :=
  if n.code = kNumber then
    if plainAt d.bytes n.start.toUSize n.endOf.toUSize then
      if byteAt d.bytes n.start.toUSize = 0x2D then n.fail (.outOfRange "Nat")
      else .ok (digits d.bytes n.start.toUSize n.endOf.toUSize)
    else n.fail (.notPlainInteger "Nat")
  else n.wrongType "number"

/-- The number as an integer. With the option `integers := .plain`, the default, it must be written in plain digits, as `-7`;
`1.0`, `1e3` and `-0` are refused with `notPlainInteger`. With `integers := .whole`, every number whose value is an integer, as
`JsonNumber.toIntUpTo?` with the limit `maxZeros` of the options, by default 5000 zeros: a number with more is refused with
`tooManyZeros`; for the danger of `maxZeros := none` see `JsonNumber.toInt?`. -/
@[inline] def int? (n : d.Node) : Except d.Error Int :=
  if d.options.integers = .whole then
    match n.num? with
    | .ok x => match x.toIntUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Int" e
    | .error e => .error e
  else n.intPlain?

/-- The number as a natural number, as for `int?`. -/
@[inline] def nat? (n : d.Node) : Except d.Error Nat :=
  if d.options.integers = .whole then
    match n.num? with
    | .ok x => match x.toNatUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Nat" e
    | .error e => .error e
  else n.natPlain?

/-- The zeros that `int?` and `nat?` write out after the coefficient of the number `n`: its exponent, or 0 for a number that
is no integer, and for anything that is no number. -/
@[inline] def zerosOf (n : d.Node) : Nat :=
  match n.num? with
  | .ok x => x.exp.toNat
  | .error _ => 0

/-- The float nearest to the number, as `JsonNumber.toFloat`. -/
@[inline] def float? (n : d.Node) : Except d.Error Float :=
  match n.num? with
  | .ok x => .ok x.toFloat
  | .error e => .error e

/-! The compiled program first asks for the number as a word, `Internal.wordAt`. Then it makes no `JsonNumber`, and no object for "no
error". What is no small integer, and the errors, are left to a function of its own, so that the code for a field stays short. -/

/-- `word` for a number of more than 18 characters. With more than 19, or if the first of 19 is a 9, it would mostly be too large, and be computed
a second time. So this is not tried. -/
@[json_internal, noinline] def longWord (n : d.Node) : UInt64 :=
  if n.endOf - n.start = 19 ∧ byteAt d.bytes n.start.toUSize < 0x39 then wordAt d.bytes n.start.toUSize n.endOf.toUSize else noWord

/-- The number as a word, or `noWord`. -/
@[json_internal] def word (n : d.Node) : UInt64 :=
  if n.code = kNumber then
    if n.endOf - n.start ≤ 18 then wordAt d.bytes n.start.toUSize n.endOf.toUSize else n.longWord
  else noWord

/-- Internal, not part of the interface, and may change: `int?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def intSlow? (n : d.Node) : Except d.Error Int := n.int?
/-- Internal, not part of the interface, and may change: `nat?`, which the compiled program calls when the word does not answer. -/
@[json_internal, noinline] def natSlow? (n : d.Node) : Except d.Error Nat := n.nat?

/-- The word of the number at the node if it is written in plain digits, with at most 18 digits; `noWord` otherwise. -/
@[json_internal] def plainWord (n : d.Node) : UInt64 :=
  if n.code = kNumber then plainWordAt d.bytes n.start.toUSize n.endOf.toUSize else noWord

/-- The word that the readers of integers use: `word`, or with `integers := .plain` that of plain digits. -/
@[json_internal, inline] def intWord (n : d.Node) : UInt64 :=
  if d.options.integers = .whole then n.word else n.plainWord

/-- `int?`, as it is compiled. -/
@[json_internal, inline] def intFast? (n : d.Node) : Except d.Error Int :=
  let w := if d.options.integers = .whole then (if wordZeros d.options.maxZeros then n.word else noWord) else n.plainWord
  if w = noWord then n.intSlow? else .ok w.toInt64.toInt

/-- `nat?`, as it is compiled. -/
@[json_internal, inline] def natFast? (n : d.Node) : Except d.Error Nat :=
  let w := if d.options.integers = .whole then (if wordZeros d.options.maxZeros then n.word else noWord) else n.plainWord
  if w < 0x8000000000000000 then .ok w.toNat else n.natSlow?

/-- `float?`, as it is compiled. -/
@[json_internal, inline] def floatFast? (n : d.Node) : Except d.Error Float :=
  if n.code = kNumber then .ok (floatAt d.bytes n.start.toUSize n.endOf.toUSize) else n.wrongType "number"

/-- A word is that of the number at the node. -/
@[json_internal] theorem word_eq {n : d.Node} (h : n.word ≠ noWord) :
    ∃ x, n.num? = .ok x ∧ wordOf x.neg x.coeff x.exp = n.word := by
  unfold word longWord at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hk =>
  refine ⟨_, ite_eq_left hk, ?_⟩
  rw [ite_eq_left hk]
  split at h
  · next h1 => rw [ite_eq_left h1]; rfl
  · next h1 =>
    rw [ite_eq_right h1]
    split at h
    · next h2 => rw [ite_eq_left h2]; rfl
    · exact absurd rfl h

@[json_internal, csimp] theorem int?_fast : @int? = @intFast? := by
  funext d n
  unfold intFast? intSlow?
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ite_true]
    by_cases hz : wordZeros d.options.maxZeros = true
    · simp only [hz, ite_true]
      split
      · rfl
      · next h =>
        obtain ⟨x, h1, h2⟩ := word_eq h
        simp only [int?, hw, ite_true, h1, toInt?_word h2 h hz]
    · simp only [hz, Bool.false_eq_true, ite_false]
      rfl
  · simp only [hw, ite_false]
    split
    · rfl
    · next h =>
      unfold plainWord at h ⊢
      split at h
      · next hk =>
        obtain ⟨hp, -⟩ := plainWordAt_spec h
        obtain ⟨hv, -, -⟩ := plainWordAt_value h
        simp only [int?, hw, ite_false, intPlain?, hk, hp, ite_true]
        rw [hv]
        split <;> rfl
      · exact absurd rfl h

@[json_internal, csimp] theorem nat?_fast : @nat? = @natFast? := by
  funext d n
  unfold natFast? natSlow?
  by_cases hw : d.options.integers = .whole
  · simp only [hw, ite_true]
    by_cases hz : wordZeros d.options.maxZeros = true
    · simp only [hz, ite_true]
      split
      · next h =>
        obtain ⟨x, h1, h2⟩ := word_eq (n := n) fun e => by rw [e] at h; exact absurd h (by decide)
        simp only [nat?, hw, ite_true, h1, toNat?_word h2 h hz]
      · rfl
    · simp only [hz, Bool.false_eq_true, ite_false]
      rfl
  · simp only [hw, ite_false]
    split
    · next h =>
      unfold plainWord at h ⊢
      split at h
      · next hk =>
        have h' : plainWordAt d.bytes n.start.toUSize n.endOf.toUSize ≠ noWord := fun e => by
          rw [e] at h; exact absurd h (by decide)
        obtain ⟨hp, -⟩ := plainWordAt_spec h'
        obtain ⟨-, hv, hn⟩ := plainWordAt_value h'
        have hg : byteAt d.bytes n.start.toUSize ≠ 0x2D := fun e => hn e h
        simp only [nat?, hw, ite_false, natPlain?, hk, hp, ite_true, ite_false, hg, (hv hg).1]
      · exact absurd h (by decide)
    · rfl

/-- Internal, not part of the interface, and may change: `zerosOf`, which the compiled program calls when the word does not
answer. -/
@[json_internal, noinline] def zerosOfSlow (n : d.Node) : Nat := n.zerosOf

/-- Internal, not part of the interface, and may change: `zerosOf`, as it is compiled. What is no number needs no zeros, and
neither does a number that is a word and does not end in the digit 0, whatever its sign: no `JsonNumber` is made for these.
The others take the slow path, such as about one in ten of arbitrary integers (those that end in 0), so the pass costs more
on arrays of plain integers than on records. -/
@[json_internal, inline] def zerosOfFast (n : d.Node) : Nat :=
  if n.code = kNumber then
    let w := n.word
    if w ≠ noWord ∧ w % 10 ≠ 0 ∧ (0 - w) % 10 ≠ 0 then 0 else n.zerosOfSlow
  else 0

@[json_internal, csimp] theorem zerosOf_fast : @zerosOf = @zerosOfFast := by
  funext d n
  unfold zerosOfFast zerosOfSlow
  by_cases hk : n.code = kNumber
  · simp only [hk, ite_true]
    split
    · next h =>
      obtain ⟨hw, h10, h10'⟩ := h
      obtain ⟨x, h1, h2⟩ := word_eq hw
      obtain ⟨_, _, h3, h4⟩ := wordOf_spec (h2 ▸ hw)
      rw [h2] at h4
      simp only [zerosOf, h1]
      apply Decidable.byContradiction
      intro hx
      have hd : (x.coeff * 10 ^ x.exp.toNat) % 10 = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, x.exp.toNat = j + 1 := ⟨x.exp.toNat - 1, by omega⟩
        rw [hj, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      have hu : (x.coeff * 10 ^ x.exp.toNat).toUInt64 % 10 = 0 := by
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_mod, toUInt64_small h3]
        exact hd
      cases hn : x.neg
      · simp only [hn, Bool.false_eq_true, ite_false] at h4
        exact h10 (h4 ▸ hu)
      · simp only [hn, ite_true] at h4
        exact h10' (by rw [h4, UInt64.zero_sub, UInt64.neg_neg]; exact hu)
    · rfl
  · simp only [hk, ite_false, zerosOf, num?]
    rfl

@[json_internal, csimp] theorem float?_fast : @float? = @floatFast? := by
  funext d n
  unfold float? floatFast? num?
  by_cases h : n.code = kNumber
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h]; rfl

/-! ## Arrays -/

/-- Go through the values from entry `p` on, which have `left` entries. -/
@[json_internal, specialize] def foldFrom {β ε : Type} (t : @& Array Nat) (f : β → Nat → Except ε β) (p left : Nat) (x : β) :
    Except ε β :=
  if 0 < left then
    let k := sizeAt t p
    if _ : 0 < k ∧ p < t.size then
      match f x p with
      | .ok x => foldFrom t f (p + k) (left - k) x
      | .error e => .error e
    else .ok x
  else .ok x
termination_by t.size - p

/-- Go through the elements of an array. -/
@[inline] def foldElems {β : Type} (n : d.Node) (f : β → d.Node → Except d.Error β) (x : β) : Except d.Error β :=
  if n.code = kArray then foldFrom d.packed (fun x p => f x (Internal.node d p)) (n.slot + 1) n.entriesInside x
  else n.wrongType "array"

/-- The elements of an array. `foldElems` goes through them without making an array of them. -/
def elems? (n : d.Node) : Except d.Error (Array d.Node) := n.foldElems (fun ns m => .ok (ns.push m)) #[]

/-- Return the element at zero-based index `i`. Walks the preceding elements in order. Returns `.ok none` for an
out-of-bounds index and an error if the node is not an array. -/
def at? (n : d.Node) (i : Nat) : Except d.Error (Option d.Node) :=
  if n.code = kArray then .ok (find (n.slot + 1) i) else n.wrongType "array"
where
  /-- The value that stands `i` values after the one at `p`. -/
  find (p i : Nat) : Option d.Node :=
    if p < n.stopSlot then
      match i with
      | 0 => some (Internal.node d p)
      | i + 1 => find (after d.packed p) i
    else none
attribute [json_internal] JsonLib.Doc.Node.at?.find

/-! ## Objects -/

/-- Go through the members from entry `p` on, which have `left` entries. -/
@[json_internal, specialize] def foldMembersFrom {β ε : Type} (t : @& Array Nat) (f : β → Nat → Except ε β) (p left : Nat)
    (x : β) : Except ε β :=
  if 0 < left then
    let k := sizeAt t (p + 1)
    if _ : p < t.size then
      match f x p with
      | .ok x => foldMembersFrom t f (p + 1 + k) (left - 1 - k) x
      | .error e => .error e
    else .ok x
  else .ok x
termination_by t.size - p

/-- Go through all members of an object in the order of the text, whatever the option for repeated names. `f`
is given the nodes of the name and of the value. -/
@[inline] def foldMembers {β : Type} (n : d.Node) (f : β → d.Node → d.Node → Except d.Error β) (x : β) :
    Except d.Error β :=
  if n.code = kObject then foldMembersFrom d.packed (fun x p => f x (Internal.node d p) (Internal.node d (p + 1))) (n.slot + 1)
      n.entriesInside x
  else n.wrongType "object"

/-- Whether this node, a string or a name, is `s`. -/
@[inline] def isString (n : d.Node) (s : @& String) : Bool :=
  stringIs d.bytes d.replaces (n.start + 1).toUSize n.second s

/-- All members, the nodes of name and value, also those with repeated names. -/
def allMembers? (n : d.Node) : Except d.Error (Array (d.Node × d.Node)) :=
  n.foldMembers (fun ms k v => .ok (ms.push (k, v))) #[]

/-- Take the value `v` of a member with the name `k` after `old` for the same name, as the option for repeated
names demands. An entry 0 stands for "none": it is the root, which is no member. -/
@[json_internal, inline] def choose (old : Nat) (k v : d.Node) : Except d.Error Nat :=
  if old = 0 then .ok v.slot
  else match d.options.repeatedNames with
    | .keepFirst => .ok old
    | .keepAll => k.fail (.repeatedName (k.str?.toOption.getD ""))
    | _ => .ok v.slot

/-- Find a member by name, scanning the members in order and applying the repeated-name policy. Returns `.ok none`
for an absent name. A non-object or a repeated match under `.keepAll` gives an error. -/
def get? (n : d.Node) (name : String) : Except d.Error (Option d.Node) := do
  let p ← n.foldMembers (fun old k v => if k.isString name then choose old k v else .ok old) 0
  return if p = 0 then none else some (Internal.node d p)

/-- The number of elements of an array, or of members of an object as they are written, those with repeated names included;
0 for other values. The time is proportional to this number. -/
def size (n : d.Node) : Nat :=
  let r := if n.code = kArray then n.foldElems (fun k _ => .ok (k + 1)) 0 else n.foldMembers (fun k _ _ => .ok (k + 1)) 0
  match r with
  | .ok k => k
  | .error _ => 0

/-! The same without an object for each member, for `Doc.Node.field`. -/

/-- The loop of `get?`, with 1 for an error. An entry 1 is the first one in an array or the first name, so it is no value of a member. -/
@[json_internal] def slotFrom (d : Doc) (name : @& String) (p left old : Nat) : Nat :=
  if 0 < left then
    let size := sizeAt d.packed (p + 1)
    if _ : p < d.packed.size then
      let k := Internal.node d p
      if k.isString name then
        match k.choose old (Internal.node d (p + 1)) with
        | .ok v =>
          -- With `keepFirst` the members after the first with this name change nothing.
          if d.options.repeatedNames = .keepFirst then v else slotFrom d name (p + 1 + size) (left - 1 - size) v
        | .error _ => 1
      else slotFrom d name (p + 1 + size) (left - 1 - size) old
    else old
  else old
termination_by d.packed.size - p

/-- The entry of the value of the member `name`; 0 if there is none, 1 for an error. -/
@[json_internal] def slotOf (n : d.Node) (name : @& String) : Nat :=
  if n.code = kObject then slotFrom d name (n.slot + 1) n.entriesInside 0 else 1

/-- A fold that keeps its value from some point on. -/
private theorem foldMembersFrom_const {β ε : Type} {t : Array Nat} {f : β → Nat → Except ε β} {x : β}
    (hf : ∀ p, f x p = .ok x) : ∀ {p left : Nat}, foldMembersFrom t f p left x = .ok x := by
  intro p left
  induction hn : t.size - p using Nat.strongRecOn generalizing p left with
  | ind n ih =>
    rw [foldMembersFrom]
    simp only [hf]
    split
    · split
      · exact ih _ (by omega) rfl
      · rfl
    · rfl

@[json_internal] theorem slotFrom_eq {name : String} : ∀ {p left old : Nat}, slotFrom d name p left old =
    match foldMembersFrom d.packed (fun old p => if (Internal.node d p).isString name then
      choose old (Internal.node d p) (Internal.node d (p + 1)) else .ok old) p left old with | .ok v => v | .error _ => 1 := by
  intro p left old
  induction hn : d.packed.size - p using Nat.strongRecOn generalizing p left old with
  | ind n ih =>
    rw [slotFrom, foldMembersFrom]
    simp only
    split
    · split
      · split
        · cases hc : choose old (Internal.node d p) (Internal.node d (p + 1)) with
          | ok v =>
            simp only
            split
            · next hk =>
              have hv : v ≠ 0 := by
                unfold choose at hc
                split at hc
                · cases hc; simp
                · next h0 => rw [hk] at hc; cases hc; exact h0
              rw [foldMembersFrom_const (fun q => by split <;> simp only [choose, hv, hk, ite_false])]
            · exact ih _ (by omega) rfl
          | error e => rfl
        · exact ih _ (by omega) rfl
      · rfl
    · rfl

/-- If `slotOf` gives 1, nothing is said; `get?` decides. -/
@[json_internal] theorem slotOf_eq {n : d.Node} {name : String} (h : n.slotOf name ≠ 1) :
    n.get? name = .ok (if n.slotOf name = 0 then none else some (Internal.node d (n.slotOf name))) := by
  unfold slotOf at h ⊢
  unfold get? foldMembers
  split at h
  · next hk =>
    simp only [ite_eq_left hk, slotFrom_eq] at h ⊢
    split at h
    · next v hv => rw [hv]; rfl
    · exact absurd rfl h
  · exact absurd rfl h

/-- Internal, not part of the interface, and may change: `get?`, which the compiled program calls when the fast search does not answer. -/
@[json_internal, noinline] def getSlow? (n : d.Node) (name : String) : Except d.Error (Option d.Node) := n.get? name

/-- `get?`, as it is compiled: the loop of `slotOf`, without an object for each member. -/
@[json_internal, inline] def getFast? (n : d.Node) (name : String) : Except d.Error (Option d.Node) :=
  let p := n.slotOf name
  if p = 1 then n.getSlow? name else .ok (if p = 0 then none else some (Internal.node d p))

@[json_internal, csimp] theorem get?_fast : @get? = @getFast? := by
  funext d n name
  unfold getFast? getSlow?
  by_cases h : n.slotOf name = 1
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact slotOf_eq h

/-- What is at the end of the path; `.ok none` if a name or index on the way does not exist. There are three kinds of error:
a name looked up in something that is no object, an index looked up in something that is no array, and, when the document was
read with `.keepAll`, a name that is repeated in the object where it is looked up. Names and indices can be written as they
are: `d.root.find? #["statuses", 0, "user"]`. `lookup?` is the same without the error. -/
def find? (n : d.Node) (path : Array PathSegment) : Except d.Error (Option d.Node) :=
  path.foldlM (init := some n) fun
    | none, _ => .ok none
    | some n, .name k => n.get? k
    | some n, .index i => n.at? i

/-- What is at the end of the path, or `none`. It is `none` also where `find?` gives an error: where a name is looked up in
something that is no object, an index in something that is no array, or, under `.keepAll`, a name that is repeated. Use
`find?` or `decodeAt?` to see the error. `d.root.lookup? #["statuses", 0, "user"]`. -/
def lookup? (n : d.Node) (path : Array PathSegment) : Option d.Node :=
  match n.find? path with
  | .ok m => m
  | .error _ => none

/-! ## The text of a node -/

/-- The position after the last byte. A container ends with the first closing bracket after its last
entry. -/
@[json_internal] def stop (n : d.Node) : Nat :=
  let k := n.code
  if k = kString then n.second / 2
  else if k = kArray ∨ k = kObject then
    -- behind the last entry that is not a container, as many brackets as containers end there
    close n.start 0 d.bytes.size
  else n.endOf
where
  /-- Count brackets outside strings from `i` on. -/
  close (i depth fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      let b := d.bytes[i]?.getD 0
      if b = 0x22 then close (stringEnd d.bytes (i + 1).toUSize false / 2) depth fuel
      else if b = 0x5B ∨ b = 0x7B then close (i + 1) (depth + 1) fuel
      else if b = 0x5D ∨ b = 0x7D then if depth ≤ 1 then i + 1 else close (i + 1) (depth - 1) fuel
      else close (i + 1) depth fuel

-- As `RawValue` of serde_json (https://docs.rs/serde_json/latest/serde_json/value/struct.RawValue.html); see CREDITS.md.
/-- A copy of the value's original bytes. For an array or object, scans its text to find the closing delimiter. -/
def source (n : d.Node) : ByteArray := d.bytes.extract n.start n.stop

/-- Where the value starts. The time is proportional to the text before it. -/
def position (n : d.Node) : Position :=
  let p := Internal.position d.bytes d.offset n.start
  { p with line := d.above + p.line }

end Node

/-! ## Where an error is -/

/-- The way down to the entry `e` from the value at `p`, after `path`. For a name it is that of its
object. -/
@[json_internal] def pathTo (d : Doc) (e : Nat) (p : Nat) (path : Array PathSegment) : Nat → Array PathSegment
  | 0 => path
  | fuel + 1 =>
    let n : d.Node := Internal.node d p
    if e ≤ p then path
    else if n.code = kArray then
      let (i, q) := child (after d.packed) (p + 1) 0 d.packed.size
      d.pathTo e q (path.push (.index i)) fuel
    else if n.code = kObject then
      let (_, q) := child (fun q => after d.packed (q + 1)) (p + 1) 0 d.packed.size
      if e < q + 1 then path
      else
        let k : d.Node := Internal.node d q
        let name := (string? d.bytes true (k.start + 1).toUSize k.second).getD ""
        d.pathTo e (q + 1) (path.push (.name name)) fuel
    else path
where
  /-- The number and the entry of the child that contains `e`. -/
  child (next : Nat → Nat) (q i : Nat) : Nat → Nat × Nat
    | 0 => (i, q)
    | fuel + 1 => let q' := next q; if e < q' then (i, q) else child next q' (i + 1) fuel

/-! ## The zeros of the numbers in a value -/

/-- Internal, not part of the interface, and may change: the zeros of the entries from `p` to `stop`, `zerosOf` added up. -/
@[json_internal] def _root_.JsonLib.Internal.zerosIn (d : Doc) (p stop : Nat) : Nat :=
  if p < stop ∧ p < d.packed.size then (Internal.node d p).zerosOf + Internal.zerosIn d (p + 1) stop else 0
termination_by stop - p

/-- Internal, not part of the interface, and may change: the first entry from `p` to `stop` at which `total` and the zeros of
the entries from `p` on come to more than `budget`; `none` if they never do. It stops there. -/
@[json_internal] def _root_.JsonLib.Internal.overZeros? (d : Doc) (budget p stop total : Nat) : Option Nat :=
  if p < stop ∧ p < d.packed.size then
    let t := total + (Internal.node d p).zerosOf
    if budget < t then some p else Internal.overZeros? d budget (p + 1) stop t
  else none
termination_by stop - p

/-- The zeros that the numbers in the value `n` need after their digits as integers, in all: `zerosOf` of each number in it,
also those under a name that is repeated and those that are not asked for. `1e5000` needs 5000, `[1e3, 80, 1.5, 12]` 4. This is
what `decodeWithin?` holds against its budget. -/
def Node.zeros {d : Doc} (n : d.Node) : Nat := Internal.zerosIn d n.slot (Internal.after d.packed n.slot)

/-- Path and position of an error. -/
def Error.locate {d : Doc} (e : d.Error) : DecodeError :=
  ⟨d.pathTo e.node.slot 0 #[] d.packed.size, some e.node.position, e.kind⟩

instance {d : Doc} : ToString d.Error := ⟨fun e => toString e.locate⟩

end Doc

end JsonLib
