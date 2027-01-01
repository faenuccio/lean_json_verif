/-
# Documents

`Doc.parseBytes` checks a text and writes its index; the values are computed from text and index when they are
asked for. Entries of the index are described in `JsonLib.Internal.Packed`; that they describe what
the text says is `index_entry` in `JsonLibVerif`.
-/
module

public import JsonLib.Internal.Resume
public import JsonLib.Internal.Digits
public import JsonLib.Internal.Ends
public import JsonLib.Errors
public import JsonLib.Options
public import Std.Data.TreeSet
public import Std.Data.TreeSet.Lemmas
public meta import JsonLib.Internal.Tag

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

/-! ## Positions in the text -/

/-- Line and column of the byte `i`, reading from `j`. -/
def positionFrom (a : @& ByteArray) (i j line column : Nat) : Nat × Nat :=
  if h : j < a.size then
    if j < i then
      let b := a[j]
      if b = 0x0A then positionFrom a i (j + 1) (line + 1) 1
      else positionFrom a i (j + 1) line (if b &&& 0xC0 = 0x80 then column else column + 1)
    else (line, column)
  else (line, column)
termination_by a.size - j

/-- The same in words, with line and column counted from 0. Counted from 1, the number of a line could be too large for a word. -/
def placeFrom (a : @& ByteArray) (i j line column : USize) : USize × USize :=
  if h : j < a.usize then
    if j < i then
      let b := a.uget j (lt_size h)
      if b = 0x0A then placeFrom a i (j + 1) (line + 1) 0
      else placeFrom a i (j + 1) line (if b &&& 0xC0 = 0x80 then column else column + 1)
    else (line, column)
  else (line, column)
termination_by a.size - j.toNat
decreasing_by all_goals (have := lt_size h; have := toNat_succ h; omega)

/-- The place of the byte `i`. `offset` bytes stand before `a` in the input. It is counted in words, except for a text that is too
long for a document. -/
def position (a : @& ByteArray) (offset i : Nat) : Position :=
  let (line, column) :=
    if a.size < USize.size then
      let (line, column) := placeFrom a (min i a.size).toUSize 0 0 0
      (line.toNat + 1, column.toNat + 1)
    else positionFrom a i 0 1 1
  ⟨offset + i, line, column⟩

/-! ## What the options refuse -/

/-- A name as a key for comparison by code units: a name with a lone surrogate equals no `String`, so such
names are compared among themselves, by their code units. -/
structure NameSet where
  strings : Std.TreeSet String := {}
  others : Std.TreeSet (Array UInt16) := {}

/-- The first entry from `p` to `stop` of a name that stands before it in the same object, whose names so
far are `seen`. -/
def repeatedName? (a : @& ByteArray) (replace : Bool) (t : @& Array Nat) (p stop : Nat) (seen : NameSet) :
    Option Nat :=
  if _ : p < stop ∧ p < t.size then
    let i := (startAt t p + 1).toUSize
    let v := stringAt t p
    let q := after t (p + 1)
    let step (seen : NameSet) : Option Nat :=
      if _ : p < q then repeatedName? a replace t q stop seen else none
    match string? a replace i v with
    | some s => if s ∈ seen.strings then some p else step { seen with strings := seen.strings.insert s }
    | none =>
      let us := units a i (v / 2 - 1).toUSize
      if us ∈ seen.others then some p else step { seen with others := seen.others.insert us }
  else none
termination_by t.size - p

/-- The earlier of two violations, by position in the text. -/
def earlier : Option (Nat × ParseError.Kind) → Option (Nat × ParseError.Kind) → Option (Nat × ParseError.Kind)
  | some x, some y => if y.1 < x.1 then some y else some x
  | some x, none => some x
  | none, y => y

/-- The first place, in the entries from `p`, that the options refuse: a lone surrogate, or a repeated
name, with its position in the text. -/
def refused? (a : @& ByteArray) (o : ReadOptions) (t : @& Array Nat) (p : Nat)
    (found : Option (Nat × ParseError.Kind)) : Option (Nat × ParseError.Kind) :=
  if p < t.size then
    let i := startAt t p
    let v := stringAt t p
    let k := kindAt t p
    let replace := o.loneSurrogates == .replace
    let new :=
      if k = kString then
        if o.loneSurrogates == .reject && v % 2 == 1 then
          (loneFrom a (i + 1).toUSize (v / 2 - 1).toUSize).map fun (j, u) => (j.toNat, .loneSurrogate u)
        else none
      else if k = kObject then
        if o.repeatedNames == .reject then
          (repeatedName? a replace t (p + 1) (stopAt t p) {}).map fun q =>
            let name := string? a true (startAt t q + 1).toUSize (stringAt t q)
            (startAt t q, .repeatedName (name.getD ""))
        else none
      else none
    refused? a o t (p + 1) (earlier found new)
  else found
termination_by t.size - p

/-! ## Limits

The size is checked before a text is read, so that a limit on it also bounds the memory for the index. The other
limits are checked afterwards, in the index, or for the digits in the text, and only if they are set: without them
the indexer has no counters. -/

/-- Leave the arrays and objects that end at `p` or before: `stops` are the ends of those that are open, the innermost
first, and `depth` is their number. -/
def leave (p : Nat) : List Nat → Nat → List Nat × Nat
  | s :: r, depth => if s ≤ p then leave p r (depth - 1) else (s :: r, depth)
  | [], depth => ([], depth)

/-- The first entry from `p` on of an array or object that stands inside `n` others. -/
def deep? (t : @& Array Nat) (n p : Nat) (stops : List Nat) (depth : Nat) : Option Nat :=
  if p < t.size then
    let (stops, depth) := leave p stops depth
    let k := kindAt t p
    if k = kArray ∨ k = kObject then
      if n ≤ depth then some p else deep? t n (p + 1) (stopAt t p :: stops) (depth + 1)
    else deep? t n (p + 1) stops depth
  else none
termination_by t.size - p

/-- The digit from `i` on that is one more than `n` in a number, where `count` digits of the number have been read. -/
def longNumber? (a : @& ByteArray) (n i count : Nat) (inString : Bool) : Option Nat :=
  if h : i < a.size then
    let b := a[i]
    if inString then
      if b = 0x5C then longNumber? a n (i + 2) 0 true else longNumber? a n (i + 1) 0 (b != 0x22)
    else if isDigit b then if n ≤ count then some i else longNumber? a n (i + 1) (count + 1) false
    else if b = 0x2E ∨ b = 0x2D ∨ b = 0x2B ∨ b = 0x65 ∨ b = 0x45 then longNumber? a n (i + 1) count false
    else longNumber? a n (i + 1) 0 (b == 0x22)
  else none
termination_by a.size - i

/-- The first entry from `p` on of a string or name with more than `n` code units. These are not more than the
bytes between the quotation marks, so most strings need not be read. -/
def longString? (a : @& ByteArray) (t : @& Array Nat) (n p : Nat) : Option Nat :=
  if p < t.size then
    let i := startAt t p + 1
    let e := stringAt t p / 2 - 1
    if kindAt t p == kString && decide (n < e - i) && decide (n < countUnits a i.toUSize e.toUSize n 0) then
      some p
    else longString? a t n (p + 1)
  else none
termination_by t.size - p

/-- The earliest of the places, one for each limit, where the limit is exceeded. -/
def overLimit? (a : @& ByteArray) (l : Limits) (t : @& Array Nat) : Option (Nat × ParseError.Kind) :=
  earlier
    (match l.maxDepth with
      | none => none
      | some n => (deep? t n 0 [] 0).map fun p => (startAt t p, .overLimit .depth n))
    (earlier
      (match l.maxDigits with
        | none => none
        | some n => (longNumber? a n 0 0 false).map fun i => (i, .overLimit .digits n))
      (match l.maxStringLength with
        | none => none
        | some n => (longString? a t n 0).map fun p => (startAt t p, .overLimit .stringLength n)))

/-- What the options have against the JSON text `a` with the index `t`. -/
def objection? (a : @& ByteArray) (o : ReadOptions) (t : @& Array Nat) : Option (Nat × ParseError.Kind) :=
  match overLimit? a o.limits t with
  | some x => some x
  | none => if o.loneSurrogates == .reject || o.repeatedNames == .reject then refused? a o t 0 none else none

/-! ### The same, for an index: names without escapes are read without a second check of UTF-8 -/

/-- `repeatedName?`, for the index `t` of `a`. -/
def repeatedNameChecked? (a : @& ByteArray) (replace : Bool) (t : @& Array Nat) (hs : StringsEnd a t) (p stop : Nat)
    (seen : NameSet) : Option Nat :=
  if _ : p < stop ∧ p < t.size then
    let i := (startAt t p + 1).toUSize
    let v := stringAt t p
    let q := after t (p + 1)
    let step (seen : NameSet) : Option Nat :=
      if _ : p < q then repeatedNameChecked? a replace t hs q stop seen else none
    match checkedString? a replace t hs p with
    | some s => if s ∈ seen.strings then some p else step { seen with strings := seen.strings.insert s }
    | none =>
      let us := units a i (v / 2 - 1).toUSize
      if us ∈ seen.others then some p else step { seen with others := seen.others.insert us }
  else none
termination_by t.size - p

theorem repeatedNameChecked?_eq {a : ByteArray} {replace : Bool} {t : Array Nat} (hs : StringsEnd a t) (p stop : Nat)
    (seen : NameSet) : repeatedNameChecked? a replace t hs p stop seen = repeatedName? a replace t p stop seen := by
  fun_induction repeatedName? a replace t p stop seen <;>
    rw [repeatedNameChecked?] <;> first | rw [dite_eq_right (by assumption)] | simp_all +zetaDelta [checkedString?_eq]

/-! ### Names compared in the text

For an object of at most 32 entries, `repeatedNameIn?` compares the names where they stand in the text, without making a string
of any, and the lengths first (`earlierSameFast`). A name with an escape, or two names of the same length of more than 126 bytes,
hand the object to `repeatedNameChecked?`. -/

/-- The `n` bytes from `i` and from `j` of `a` are equal, compared from the last: names that share a beginning differ at the end. -/
def sameNameBytes (a : @& ByteArray) (i j : USize) : Nat → Bool
  | 0 => true
  | n + 1 => byteAt a (i + n.toUSize) == byteAt a (j + n.toUSize) && sameNameBytes a i j n

/-- The names at the entries `p` and `q`, both without escapes: 1 if they are the same, else 0. -/
@[inline] def compareNames (a : @& ByteArray) (t : @& Array Nat) (p q : Nat) : Nat :=
  let i := (startAt t p + 1).toUSize
  let j := (startAt t q + 1).toUSize
  let n := (stringAt t p / 2 - 1).toUSize - i
  if n != (stringAt t q / 2 - 1).toUSize - j then 0
  else if (n < 2 || (byteAt a i == byteAt a j && byteAt a (i + 1) == byteAt a (j + 1))) && sameNameBytes a i j n.toNat then 1 else 0

/-- The entry `p` is a name that `scanNames` compares: a string without escapes. -/
def PlainName (t : Array Nat) (p : Nat) : Prop := kindAt t p = kString ∧ stringAt t p % 2 = 0 ∧ stringAt t p ≠ 0

instance (t : Array Nat) (p : Nat) : Decidable (PlainName t p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem lt_nextName (t : Array Nat) (q : Nat) : q < after t (q + 1) := by unfold after; omega

/-- The entries of the names from `q` on that stand before `p`. -/
def chainList (t : Array Nat) (p q : Nat) : List Nat :=
  if q < p then q :: chainList t p (after t (q + 1)) else []
termination_by p - q
decreasing_by have := lt_nextName t q; omega

/-- 1 if a name from the entry `q` on, before `p`, is the same as the one at `p`, else 0. -/
def earlierSame (a : @& ByteArray) (t : @& Array Nat) (p q : Nat) : Nat :=
  if _ : q < p then
    match compareNames a t p q with
    | 0 => earlierSame a t p (after t (q + 1))
    | c => c
  else 0
termination_by p - q
decreasing_by have := lt_nextName t q; omega

/-- `earlierSame`, with the lengths of two names compared first, where they stand in the index: as `rest`, twice the length with
the quotation marks. Two names of the same length of more than 126 bytes are not compared: 2, which leaves the object undecided. -/
def earlierSameFast (a : @& ByteArray) (t : @& Array Nat) (p q : Nat) : Nat :=
  if _ : q < p then
    let rq := restOf (entryAt t q)
    let rp := restOf (entryAt t p)
    if rq != rp && rq != 0 && rp != 0 then earlierSameFast a t p (after t (q + 1))
    else if rp < 256 then
      match compareNames a t p q with
      | 0 => earlierSameFast a t p (after t (q + 1))
      | c => c
    else 2
  else 0
termination_by p - q
decreasing_by all_goals (have := lt_nextName t q; omega)

/-- A number below 63 for the name at the entry `q`, from its length and its first and last bytes: two names that are the same have
the same number (`nameSig_eq`). -/
@[inline] def nameSig (a : @& ByteArray) (t : @& Array Nat) (q : Nat) : Nat :=
  let r := restOf (entryAt t q)
  let i := (startAt t q + 1).toUSize
  let n := r / 2 - 2
  (if n = 0 then r else r + 7 * (byteAt a (i + (0 : Nat).toUSize)).toNat + 31 * (byteAt a (i + (n - 1).toUSize)).toNat) % 63

/-- 0 if the names from the entry `p` to `stop` are distinct, 1 if this cannot be seen without decoding, and `p' + 2` if the name
at `p'` stands before in the same object, which has its first name at `first`. `mask` has the bits `nameSig` of the names before
`p`, of which there are `count`; a name is compared with those before it only if its bit is there already. After 64 names the
object is left undecided. -/
def scanNames (a : @& ByteArray) (t : @& Array Nat) (first stop p mask count : Nat) : Nat :=
  if _ : p < stop ∧ p < t.size then
    if PlainName t p ∧ restOf (entryAt t p) ≠ 0 ∧ count < 64 then
      let b := nameSig a t p
      if mask.testBit b then
        match earlierSameFast a t p first with
        | 0 => scanNames a t first stop (after t (p + 1)) mask (count + 1)
        | 1 => p + 2
        | _ => 1
      else scanNames a t first stop (after t (p + 1)) (mask ||| 1 <<< b) (count + 1)
    else 1
  else 0
termination_by t.size - p
decreasing_by all_goals (have := lt_nextName t p; omega)

/-- `repeatedNameChecked?` from the first name, with the names compared in the text. -/
def repeatedNameIn? (a : @& ByteArray) (replace : Bool) (t : @& Array Nat) (hs : StringsEnd a t) (p stop : Nat) : Option Nat :=
  let r := scanNames a t p stop p 0 0
  if r = 0 then none
  else if r = 1 then repeatedNameChecked? a replace t hs p stop {}
  else some (r - 2)

/-! #### That this is `repeatedName?` -/

section Scan

variable {a : ByteArray} {t : Array Nat}

theorem nameUAdd (x : USize) (k : Nat) (h : x.toNat + k < USize.size) : (x + k.toUSize).toNat = x.toNat + k := by
  rw [USize.toNat_add]
  simp only [Nat.toUSize, USize.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : k < USize.size), Nat.mod_eq_of_lt h]

theorem nameOfNat_toNat (k : Nat) (h : k < USize.size) : k.toUSize.toNat = k := by
  simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem nameByteAt_eq {x : USize} (h : x.toNat < a.usize.toNat) : byteAt a x = a[x.toNat]'(Nat.lt_of_lt_of_le h (usize_le a)) := by
  simp only [byteAt, dite_eq_left (USize.lt_iff_toNat_lt.2 h), ByteArray.uget]
  rfl

theorem sameNameBytes_iff {i j : USize} {n : Nat} :
    sameNameBytes a i j n = true ↔ ∀ k < n, byteAt a (i + k.toUSize) = byteAt a (j + k.toUSize) := by
  induction n with
  | zero => simp [sameNameBytes]
  | succ n ih =>
    rw [sameNameBytes, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases e : k = n
      · subst e; exact h1
      · exact h2 k (by omega)
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- The bytes of the name at the entry `q`. -/
def nameBytes (a : ByteArray) (t : Array Nat) (q : Nat) : ByteArray :=
  a.extract (startAt t q + 1).toUSize.toNat (stringAt t q / 2 - 1)

theorem plainName_facts (hs : StringsEnd a t) (replace : Bool) {q : Nat} (h : PlainName t q) :
    (startAt t q + 1).toUSize.toNat ≤ stringAt t q / 2 - 1 ∧ stringAt t q / 2 ≤ a.usize.toNat ∧
      ∃ hv, string? a replace (startAt t q + 1).toUSize (stringAt t q) = some (String.fromUTF8 (nameBytes a t q) hv) := by
  obtain ⟨hk, he, h0⟩ := h
  have hv := hs q hk
  obtain ⟨-, h1, h2, h3⟩ := stringEnd_valid a (startAt t q + 1).toUSize false (hv ▸ h0) (hv ▸ he)
  rw [← hv] at h1 h2 h3
  refine ⟨by omega, h2, ?_, ?_⟩
  · exact h3
  · rw [← scanned?_eq a replace _ _ hv.symm]
    unfold scanned?
    rw [dite_eq_left ⟨h0, he⟩]
    rfl

/-- Two plain names are equal as strings exactly when their bytes are. -/
theorem names_eq_iff (hs : StringsEnd a t) (replace : Bool) {p q : Nat} (hp : PlainName t p) (hq : PlainName t q) :
    string? a replace (startAt t p + 1).toUSize (stringAt t p) = string? a replace (startAt t q + 1).toUSize (stringAt t q) ↔
      nameBytes a t p = nameBytes a t q := by
  obtain ⟨-, -, hv1, e1⟩ := plainName_facts hs replace hp
  obtain ⟨-, -, hv2, e2⟩ := plainName_facts hs replace hq
  rw [e1, e2, Option.some.injEq]
  constructor
  · intro h
    exact congrArg String.toByteArray h
  · intro h
    apply String.toByteArray_inj.1
    exact h

theorem nameBytes_size (hs : StringsEnd a t) {q : Nat} (h : PlainName t q) :
    (nameBytes a t q).size = stringAt t q / 2 - 1 - (startAt t q + 1).toUSize.toNat := by
  obtain ⟨h1, h2, -⟩ := plainName_facts hs true h
  have := usize_le a
  simp only [nameBytes, ByteArray.size_extract]
  omega

theorem nameBytes_get (hs : StringsEnd a t) {q : Nat} (h : PlainName t q) {k : Nat}
    (hk : k < stringAt t q / 2 - 1 - (startAt t q + 1).toUSize.toNat) (hk' : k < (nameBytes a t q).size) :
    (nameBytes a t q)[k] = byteAt a ((startAt t q + 1).toUSize + k.toUSize) := by
  obtain ⟨h1, h2, -⟩ := plainName_facts hs true h
  have hl := a.usize.toNat_lt_size
  have hu := nameUAdd (startAt t q + 1).toUSize k (by simp only [USize.size] at hl ⊢; omega)
  rw [nameByteAt_eq (by rw [hu]; omega)]
  simp only [nameBytes, hu]
  exact ByteArray.getElem_extract ..

theorem nameBytes_eq_iff (hs : StringsEnd a t) {p q : Nat} (hp : PlainName t p) (hq : PlainName t q) :
    nameBytes a t p = nameBytes a t q ↔
      (stringAt t p / 2 - 1 - (startAt t p + 1).toUSize.toNat = stringAt t q / 2 - 1 - (startAt t q + 1).toUSize.toNat ∧
       ∀ k < stringAt t p / 2 - 1 - (startAt t p + 1).toUSize.toNat,
         byteAt a ((startAt t p + 1).toUSize + k.toUSize) = byteAt a ((startAt t q + 1).toUSize + k.toUSize)) := by
  constructor
  · intro h
    have hsz := congrArg ByteArray.size h
    rw [nameBytes_size hs hp, nameBytes_size hs hq] at hsz
    refine ⟨hsz, fun k hk => ?_⟩
    have h1 : k < (nameBytes a t p).size := by rw [nameBytes_size hs hp]; exact hk
    have h2 : k < (nameBytes a t q).size := by rw [nameBytes_size hs hq]; omega
    rw [← nameBytes_get hs hp hk h1, ← nameBytes_get hs hq (by omega) h2]
    exact getElem_congr_coll h
  · rintro ⟨hsz, h⟩
    apply ByteArray.ext_getElem (by rw [nameBytes_size hs hp, nameBytes_size hs hq]; exact hsz)
    intro k h1 h2
    have h1' := h1
    rw [nameBytes_size hs hp] at h1'
    rw [nameBytes_get hs hp h1' h1, nameBytes_get hs hq (by omega) h2]
    exact h k h1'

theorem compareNames_spec (hs : StringsEnd a t) {p q : Nat} (hp : PlainName t p) (hq : PlainName t q) :
    (compareNames a t p q = 0 → nameBytes a t p ≠ nameBytes a t q) ∧
      (compareNames a t p q = 1 → nameBytes a t p = nameBytes a t q) := by
  obtain ⟨hp1, hp2, -⟩ := plainName_facts hs true hp
  obtain ⟨hq1, hq2, -⟩ := plainName_facts hs true hq
  have hl := a.usize.toNat_lt_size
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  have key := nameBytes_eq_iff hs hp hq
  have he : ((stringAt t p / 2 - 1).toUSize).toNat = stringAt t p / 2 - 1 := nameOfNat_toNat _ (by omega)
  have hf : ((stringAt t q / 2 - 1).toUSize).toNat = stringAt t q / 2 - 1 := nameOfNat_toNat _ (by omega)
  have hn : ((stringAt t p / 2 - 1).toUSize - (startAt t p + 1).toUSize).toNat = stringAt t p / 2 - 1 - (startAt t p + 1).toUSize.toNat := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, he]; exact hp1), he]
  have hm : ((stringAt t q / 2 - 1).toUSize - (startAt t q + 1).toUSize).toNat = stringAt t q / 2 - 1 - (startAt t q + 1).toUSize.toNat := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hf]; exact hq1), hf]
  unfold compareNames
  dsimp only
  generalize hN : (stringAt t p / 2 - 1).toUSize - (startAt t p + 1).toUSize = n at *
  generalize hM : (stringAt t q / 2 - 1).toUSize - (startAt t q + 1).toUSize = m at *
  by_cases c1 : n = m
  · subst c1
    have hkey : nameBytes a t p = nameBytes a t q ↔
        ∀ k < n.toNat, byteAt a ((startAt t p + 1).toUSize + k.toUSize) = byteAt a ((startAt t q + 1).toUSize + k.toUSize) := by
      rw [key]
      exact ⟨fun h k hk => h.2 k (by omega), fun h => ⟨by omega, fun k hk => h k (by omega)⟩⟩
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    split
    · next c3 =>
      rw [Bool.and_eq_true] at c3
      exact ⟨fun h => absurd h (by decide), fun _ => hkey.2 (sameNameBytes_iff.1 c3.2)⟩
    · next c3 =>
      refine ⟨fun _ h => c3 ?_, fun h => absurd h (by decide)⟩
      have hall := hkey.1 h
      rw [Bool.and_eq_true]
      refine ⟨?_, sameNameBytes_iff.2 hall⟩
      by_cases hn2 : n < 2
      · simp [hn2]
      · have h2 : 2 ≤ n.toNat := by
          have : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
          rw [USize.lt_iff_toNat_lt, this] at hn2; omega
        have e0 := hall 0 (by omega)
        have e1 := hall 1 (by omega)
        have z : (0 : Nat).toUSize = 0 := rfl
        have o : (1 : Nat).toUSize = 1 := rfl
        rw [z, USize.add_zero, USize.add_zero] at e0
        rw [o] at e1
        rw [Bool.or_eq_true, Bool.and_eq_true]
        exact Or.inr ⟨beq_iff_eq.2 e0, beq_iff_eq.2 e1⟩
  · have hne : nameBytes a t p ≠ nameBytes a t q := fun h => c1 (by
      have := (key.1 h).1
      exact USize.toNat_inj.1 (by omega))
    have : (n != m) = true := by simpa using c1
    simp only [this, ite_true]
    exact ⟨fun _ => hne, fun h => absurd h (by decide)⟩

/-- The first name `first` of an object is followed by the names `after` it, as far as `p`. -/
inductive OnChain (t : Array Nat) : Nat → Nat → Prop
  | refl (q : Nat) : OnChain t q q
  | cons {q p : Nat} : OnChain t (after t (q + 1)) p → OnChain t q p

theorem OnChain.le {q p : Nat} : OnChain t q p → q ≤ p
  | .refl _ => Nat.le_refl _
  | .cons h => Nat.le_trans (Nat.le_of_lt (lt_nextName t _)) h.le

theorem OnChain.snoc {q p : Nat} : OnChain t q p → OnChain t q (after t (p + 1))
  | .refl _ => .cons (.refl _)
  | .cons h => .cons h.snoc

theorem chainList_snoc {first p : Nat} (h : OnChain t first p) :
    chainList t (after t (p + 1)) first = chainList t p first ++ [p] := by
  induction h with
  | refl q =>
    rw [chainList, ite_eq_left (lt_nextName t q), chainList, ite_eq_right (Nat.lt_irrefl _), chainList, ite_eq_right (Nat.lt_irrefl _)]
    rfl
  | @cons q p h ih =>
    have h1 := h.le
    have h2 := lt_nextName t q
    have h3 := lt_nextName t p
    rw [chainList.eq_1 t (after t (p + 1)) q, ite_eq_left (by omega : q < after t (p + 1)), ih, chainList.eq_1 t p q,
      ite_eq_left (by omega : q < p)]
    rfl

theorem earlierSame_spec (hs : StringsEnd a t) {p : Nat} (hp : PlainName t p) (q : Nat) :
    (∀ x ∈ chainList t p q, PlainName t x) →
      (earlierSame a t p q = 0 → ∀ x ∈ chainList t p q, nameBytes a t x ≠ nameBytes a t p) ∧
      (earlierSame a t p q = 1 → ∃ x ∈ chainList t p q, nameBytes a t x = nameBytes a t p) := by
  intro hall
  by_cases hq : q < p
  · rw [chainList, ite_eq_left hq] at hall ⊢
    rw [earlierSame, dite_eq_left hq]
    have spec := compareNames_spec hs hp (hall q (List.mem_cons_self ..))
    split
    · next hc =>
      have h0 := spec.1 hc
      obtain ⟨i1, i2⟩ := earlierSame_spec hs hp (after t (q + 1)) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨fun h x hx => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact fun e => h0 e.symm
        · exact i1 h x hx
      · obtain ⟨x, hx, e⟩ := i2 h
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · next c hne =>
      refine ⟨fun h => absurd h (by omega), fun h => ⟨q, List.mem_cons_self .., (spec.2 h).symm⟩⟩
  · rw [chainList, ite_eq_right hq]
    rw [earlierSame, dite_eq_right hq]
    exact ⟨fun _ x hx => absurd hx (by simp), fun h => absurd h (by decide)⟩
termination_by p - q
decreasing_by have := lt_nextName t q; omega

theorem plainName_size (hs : StringsEnd a t) {q : Nat} (h : PlainName t q) (hr : restOf (entryAt t q) ≠ 0) :
    (nameBytes a t q).size + 2 = restOf (entryAt t q) / 2 := by
  obtain ⟨h1, h2, -⟩ := plainName_facts hs true h
  have hpar := h.2.1
  have hlt := a.usize.toNat_lt_size
  have hst : stringAt t q = 2 * startAt t q + restOf (entryAt t q) := rfl
  rw [nameBytes_size hs h]
  have hb : startAt t q + 1 < USize.size := by
    simp only [USize.size] at hlt ⊢; omega
  rw [nameOfNat_toNat _ hb] at h1 ⊢
  omega

theorem earlierSameFast_spec (hs : StringsEnd a t) {p : Nat} (hp : PlainName t p) (q : Nat) :
    (∀ x ∈ chainList t p q, PlainName t x) →
      (earlierSameFast a t p q = 0 → ∀ x ∈ chainList t p q, nameBytes a t x ≠ nameBytes a t p) ∧
      (earlierSameFast a t p q = 1 → ∃ x ∈ chainList t p q, nameBytes a t x = nameBytes a t p) := by
  intro hall
  by_cases hq : q < p
  · rw [chainList, ite_eq_left hq] at hall ⊢
    have hqn := hall q (List.mem_cons_self ..)
    have hrest := fun (_ : Unit) => earlierSameFast_spec hs hp (after t (q + 1)) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    rw [earlierSameFast, dite_eq_left hq]
    dsimp only
    split
    · next hne =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
      obtain ⟨⟨hne, hq0⟩, hp0⟩ := hne
      obtain ⟨i1, i2⟩ := hrest ()
      have hd : nameBytes a t q ≠ nameBytes a t p := fun e => by
        have := congrArg ByteArray.size e
        have e1 := plainName_size hs hqn hq0
        have e2 := plainName_size hs hp hp0
        have p1 := hqn.2.1
        have p2 := hp.2.1
        have s1 : stringAt t q = 2 * startAt t q + restOf (entryAt t q) := rfl
        have s2 : stringAt t p = 2 * startAt t p + restOf (entryAt t p) := rfl
        omega
      refine ⟨fun h x hx => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hd
        · exact i1 h x hx
      · obtain ⟨x, hx, e⟩ := i2 h
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · split
      · have spec := compareNames_spec hs hp hqn
        split
        · next hc =>
          have h0 := spec.1 hc
          obtain ⟨i1, i2⟩ := hrest ()
          refine ⟨fun h x hx => ?_, fun h => ?_⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact fun e => h0 e.symm
            · exact i1 h x hx
          · obtain ⟨x, hx, e⟩ := i2 h
            exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
        · next c hne =>
          refine ⟨fun h => absurd h (by omega), fun h => ⟨q, List.mem_cons_self .., (spec.2 h).symm⟩⟩
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [chainList, ite_eq_right hq]
    rw [earlierSameFast, dite_eq_right hq]
    exact ⟨fun _ x hx => absurd hx (by simp), fun h => absurd h (by decide)⟩
termination_by p - q
decreasing_by all_goals (have := lt_nextName t q; omega)

/-- The names before `p` of the object with its first name at `first`, and the strings of them. -/
def SeenOk (a : ByteArray) (replace : Bool) (t : Array Nat) (first p : Nat) (seen : NameSet) : Prop :=
  (∀ q ∈ chainList t p first, PlainName t q) ∧
    ∀ s, s ∈ seen.strings ↔ ∃ q ∈ chainList t p first, string? a replace (startAt t q + 1).toUSize (stringAt t q) = some s

theorem nameSig_eq (hs : StringsEnd a t) {p q : Nat} (hp : PlainName t p) (hq : PlainName t q)
    (rp : restOf (entryAt t p) ≠ 0) (rq : restOf (entryAt t q) ≠ 0) (e : nameBytes a t p = nameBytes a t q) :
    nameSig a t p = nameSig a t q := by
  have sp := plainName_size hs hp rp
  have sq := plainName_size hs hq rq
  have hsz := congrArg ByteArray.size e
  have p1 := hp.2.1
  have p2 := hq.2.1
  have s1 : stringAt t p = 2 * startAt t p + restOf (entryAt t p) := rfl
  have s2 : stringAt t q = 2 * startAt t q + restOf (entryAt t q) := rfl
  have hr : restOf (entryAt t p) = restOf (entryAt t q) := by omega
  have byte : ∀ k, k < (nameBytes a t p).size →
      byteAt a ((startAt t p + 1).toUSize + k.toUSize) = byteAt a ((startAt t q + 1).toUSize + k.toUSize) := by
    intro k hk
    have hk' : k < (nameBytes a t q).size := hsz ▸ hk
    have h1 := hk
    have h2 := hk'
    rw [nameBytes_size hs hp] at h1
    rw [nameBytes_size hs hq] at h2
    rw [← nameBytes_get hs hp h1 hk, ← nameBytes_get hs hq h2 hk']
    exact getElem_congr_coll e
  unfold nameSig
  dsimp only
  rw [hr]
  split
  · rfl
  · next hn => rw [byte 0 (by omega), byte _ (by omega)]

theorem scanNames_spec (hs : StringsEnd a t) (replace : Bool) (first stop p mask count : Nat) (seen : NameSet)
    (hc : OnChain t first p) (hseen : SeenOk a replace t first p seen)
    (hmask : ∀ x ∈ chainList t p first, restOf (entryAt t x) ≠ 0 ∧ mask.testBit (nameSig a t x) = true) :
    (scanNames a t first stop p mask count = 0 → repeatedName? a replace t p stop seen = none) ∧
      (∀ r, scanNames a t first stop p mask count = r + 2 → repeatedName? a replace t p stop seen = some r) := by
  by_cases hr : p < stop ∧ p < t.size
  · by_cases hpl : PlainName t p ∧ restOf (entryAt t p) ≠ 0 ∧ count < 64
    · obtain ⟨hpl, hp0, hcount⟩ := hpl
      obtain ⟨-, -, hv, hsome⟩ := plainName_facts hs replace hpl
      obtain ⟨hall, hmem⟩ := hseen
      have hsnoc := chainList_snoc hc
      have hlt := lt_nextName t p
      have hrep : repeatedName? a replace t p stop seen =
          if String.fromUTF8 (nameBytes a t p) hv ∈ seen.strings then some p
          else repeatedName? a replace t (after t (p + 1)) stop
            { seen with strings := seen.strings.insert (String.fromUTF8 (nameBytes a t p) hv) } := by
        rw [repeatedName?, dite_eq_left hr]
        simp only [hsome]
        split
        · rfl
        · first | rfl | rw [dite_eq_left hlt]
      -- the set and the mask after the name at `p`
      have hseen' : SeenOk a replace t first (after t (p + 1))
          { seen with strings := seen.strings.insert (String.fromUTF8 (nameBytes a t p) hv) } := by
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [hsnoc] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hall x hx
          · rw [List.mem_singleton.1 hx]; exact hpl
        · intro s'
          simp only [Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, hsnoc, List.mem_append, List.mem_singleton]
          constructor
          · rintro (rfl | h)
            · exact ⟨p, Or.inr rfl, hsome⟩
            · obtain ⟨x, hx, ex⟩ := (hmem _).1 h
              exact ⟨x, Or.inl hx, ex⟩
          · rintro ⟨x, hx | rfl, ex⟩
            · exact Or.inr ((hmem _).2 ⟨x, hx, ex⟩)
            · rw [hsome] at ex; exact Or.inl (Option.some.inj ex)
      have hnot_of : (∀ x ∈ chainList t p first, nameBytes a t x ≠ nameBytes a t p) →
          String.fromUTF8 (nameBytes a t p) hv ∉ seen.strings := fun hn hm => by
        obtain ⟨x, hx, ex⟩ := (hmem _).1 hm
        exact hn x hx ((names_eq_iff hs replace (hall x hx) hpl).1 (by rw [ex, hsome]))
      have hnext : ∀ m : Nat, m.testBit (nameSig a t p) = true → (∀ x ∈ chainList t p first, m.testBit (nameSig a t x) = true) →
          ∀ x ∈ chainList t (after t (p + 1)) first, restOf (entryAt t x) ≠ 0 ∧ m.testBit (nameSig a t x) = true := by
        intro m hm hm' x hx
        rw [hsnoc] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨(hmask x hx).1, hm' x hx⟩
        · rw [List.mem_singleton.1 hx]; exact ⟨hp0, hm⟩
      rw [hrep]
      by_cases hbit : mask.testBit (nameSig a t p) = true
      · obtain ⟨hn0, hn1⟩ := earlierSameFast_spec hs hpl first hall
        have hscan : scanNames a t first stop p mask count = match earlierSameFast a t p first with
            | 0 => scanNames a t first stop (after t (p + 1)) mask (count + 1)
            | 1 => p + 2
            | _ => 1 := by
          rw [scanNames, dite_eq_left hr, ite_eq_left ⟨hpl, hp0, hcount⟩]
          simp only [hbit, ite_true]
        rcases hes : earlierSameFast a t p first with _ | _ | c
        · have hnot := hnot_of (hn0 hes)
          rw [ite_eq_right hnot, show scanNames a t first stop p mask count =
            scanNames a t first stop (after t (p + 1)) mask (count + 1) by rw [hscan, hes] <;> rfl]
          exact scanNames_spec hs replace first stop (after t (p + 1)) mask (count + 1) _ hc.snoc hseen'
            (hnext mask hbit fun x hx => (hmask x hx).2)
        · obtain ⟨x, hx, ex⟩ := hn1 hes
          have hm : String.fromUTF8 (nameBytes a t p) hv ∈ seen.strings := by
            rw [hmem]
            refine ⟨x, hx, ?_⟩
            rw [(names_eq_iff hs replace (hall x hx) hpl).2 ex, hsome]
          rw [ite_eq_left hm, show scanNames a t first stop p mask count = p + 2 by rw [hscan, hes] <;> rfl]
          exact ⟨fun h => absurd h (by omega), fun r h => congrArg some (by omega)⟩
        · rw [show scanNames a t first stop p mask count = 1 by rw [hscan, hes] <;> rfl]
          exact ⟨fun h => absurd h (by omega), fun r h => absurd h (by omega)⟩
      · -- no name before has the same number, so none is the same
        have hnot : String.fromUTF8 (nameBytes a t p) hv ∉ seen.strings := hnot_of fun x hx e =>
          hbit (by rw [← nameSig_eq hs (hall x hx) hpl (hmask x hx).1 hp0 e]; exact (hmask x hx).2)
        have hscan : scanNames a t first stop p mask count =
            scanNames a t first stop (after t (p + 1)) (mask ||| 1 <<< nameSig a t p) (count + 1) := by
          rw [scanNames, dite_eq_left hr, ite_eq_left ⟨hpl, hp0, hcount⟩]
          simp only [hbit, Bool.false_eq_true, ite_false]
        rw [ite_eq_right hnot, hscan]
        exact scanNames_spec hs replace first stop (after t (p + 1)) _ (count + 1) _ hc.snoc hseen'
          (hnext _ (by simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self])
            fun x hx => by simp [Nat.testBit_or, (hmask x hx).2])
    · have : scanNames a t first stop p mask count = 1 := by rw [scanNames, dite_eq_left hr, ite_eq_right hpl]
      rw [this]
      exact ⟨fun h => absurd h (by omega), fun r h => absurd h (by omega)⟩
  · have : scanNames a t first stop p mask count = 0 := by rw [scanNames, dite_eq_right hr]
    rw [this, repeatedName?, dite_eq_right hr]
    exact ⟨fun _ => rfl, fun r h => absurd h (by omega)⟩
termination_by t.size - p
decreasing_by all_goals (have := lt_nextName t p; omega)

theorem repeatedNameIn?_eq (hs : StringsEnd a t) (replace : Bool) (p stop : Nat) :
    repeatedNameIn? a replace t hs p stop = repeatedName? a replace t p stop {} := by
  have hnil : chainList t p p = [] := by rw [chainList, ite_eq_right (Nat.lt_irrefl p)]
  have spec := scanNames_spec hs replace p stop p 0 0 {} (.refl p)
    ⟨by rw [hnil]; simp, fun s => by rw [hnil]; simp⟩ (by rw [hnil]; simp)
  have hc := repeatedNameChecked?_eq hs (replace := replace) p stop {}
  unfold repeatedNameIn?
  dsimp only
  rcases h : scanNames a t p stop p 0 0 with _ | _ | r
  · exact (spec.1 h).symm
  · exact hc
  · exact (spec.2 r h).symm

end Scan

/-- `refused?`, for the index `t` of `a`. -/
def refusedChecked? (a : @& ByteArray) (o : ReadOptions) (t : @& Array Nat) (hs : StringsEnd a t) (p : Nat)
    (found : Option (Nat × ParseError.Kind)) : Option (Nat × ParseError.Kind) :=
  if p < t.size then
    let i := startAt t p
    let v := stringAt t p
    let k := kindAt t p
    let replace := o.loneSurrogates == .replace
    let new :=
      if k = kString then
        if o.loneSurrogates == .reject && v % 2 == 1 then
          (loneFrom a (i + 1).toUSize (v / 2 - 1).toUSize).map fun (j, u) => (j.toNat, .loneSurrogate u)
        else none
      else if k = kObject then
        if o.repeatedNames == .reject then
          (repeatedNameIn? a replace t hs (p + 1) (stopAt t p)).map fun q =>
            let name := string? a true (startAt t q + 1).toUSize (stringAt t q)
            (startAt t q, .repeatedName (name.getD ""))
        else none
      else none
    refusedChecked? a o t hs (p + 1) (earlier found new)
  else found
termination_by t.size - p

theorem refusedChecked?_eq {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hs : StringsEnd a t) (p : Nat)
    (found : Option (Nat × ParseError.Kind)) : refusedChecked? a o t hs p found = refused? a o t p found := by
  fun_induction refused? a o t p found <;>
    rw [refusedChecked?] <;> first | rw [ite_eq_right (by omega)] | simp_all +zetaDelta [repeatedNameIn?_eq hs]

/-- `refusedChecked?` where only repeated names are refused: only objects are looked at, until one has a repeated name. -/
def refusedNamesFast? (a : @& ByteArray) (o : ReadOptions) (t : @& Array Nat) (hs : StringsEnd a t) (p : Nat) :
    Option (Nat × ParseError.Kind) :=
  if p < t.size then
    if kindAt t p = kObject then
      match repeatedNameIn? a (o.loneSurrogates == .replace) t hs (p + 1) (stopAt t p) with
      | none => refusedNamesFast? a o t hs (p + 1)
      | some _ => refusedChecked? a o t hs p none
    else refusedNamesFast? a o t hs (p + 1)
  else none
termination_by t.size - p

theorem refusedNamesFast?_eq {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hs : StringsEnd a t)
    (hl : o.loneSurrogates ≠ .reject) (hr : o.repeatedNames = .reject) (p : Nat) :
    refusedNamesFast? a o t hs p = refusedChecked? a o t hs p none := by
  have hl' : (o.loneSurrogates == .reject) = false := by simpa using hl
  fun_induction refusedNamesFast? a o t hs p with
  | case1 p hp hk hn ih =>
    rw [ih, refusedChecked?.eq_1 a o t hs p, ite_eq_left hp]
    simp only [hk, hr, hn, ite_true, beq_self_eq_true, Option.map_none, earlier]
    rfl
  | case2 p hp hk q hq => rfl
  | case3 p hp hk ih =>
    rw [ih, refusedChecked?.eq_1 a o t hs p, ite_eq_left hp]
    simp only [hk, hl', Bool.false_and, ite_false, earlier]
    split <;> rfl
  | case4 p hp =>
    rw [refusedChecked?.eq_1 a o t hs p, ite_eq_right hp]

/-- `objection?`, for the index `t` of `a`. -/
def objectionChecked? (a : @& ByteArray) (o : ReadOptions) (t : @& Array Nat) (hs : StringsEnd a t) :
    Option (Nat × ParseError.Kind) :=
  match overLimit? a o.limits t with
  | some x => some x
  | none =>
    if o.loneSurrogates != .reject && o.repeatedNames == .reject then refusedNamesFast? a o t hs 0
    else if o.loneSurrogates == .reject || o.repeatedNames == .reject then refusedChecked? a o t hs 0 none else none

theorem objectionChecked?_eq {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hs : StringsEnd a t) :
    objectionChecked? a o t hs = objection? a o t := by
  unfold objectionChecked? objection?
  split
  · rfl
  · split
    · next h =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
      rw [refusedNamesFast?_eq hs h.1 h.2, refusedChecked?_eq, ite_eq_left (by simp [h.2])]
    · rw [refusedChecked?_eq]

/-! ## Errors of the machine -/

def convertKind (a : ByteArray) (i : Nat) : Internal.Kind → ParseError.Kind
  | .unexpected e => .unexpected e a[i]?
  | .controlCharacter => .controlCharacter (a[i]?.getD 0)
  | .invalidUtf8 => .invalidUtf8

/-- The error of a text that the indexer has refused at the position `i`. -/
def parseError (a : ByteArray) (offset : Nat) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) : ParseError :=
  match runFrom a i ⟨m.resume t st, #[], st⟩ with
  | .error (i, k) => ⟨position a offset i, convertKind a i k⟩
  | .ok _ => ⟨position a offset 0, .unexpected .value none⟩     -- does not occur

def bom : ByteArray := ⟨#[0xEF, 0xBB, 0xBF]⟩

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

@[csimp] theorem _root_.JsonLib.Internal.parseFrom_checked : @parseFrom = @parseFromChecked := by
  have go : ∀ a o offset, parseFrom.go a o offset = parseFromChecked.go a o offset := by
    intro a o offset
    unfold parseFrom.go parseFromChecked.go
    split
    · split
      · rfl
      · simp only [objectionChecked?_eq]
    · rfl
  funext a o offset
  unfold parseFrom parseFromChecked
  simp only [go]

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

/-- The number as an integer, as `JsonNumber.toIntUpTo?` with the limit `maxZeros` of the options, by default 5000 zeros. A
number with more is refused with `tooManyZeros`; for the danger of `maxZeros := none` see `JsonNumber.toInt?`. -/
@[inline] def int? (n : d.Node) : Except d.Error Int :=
  match n.num? with
  | .ok x => match x.toIntUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Int" e
  | .error e => .error e

/-- The number as a natural number, with the same limit as for `int?`. -/
@[inline] def nat? (n : d.Node) : Except d.Error Nat :=
  match n.num? with
  | .ok x => match x.toNatUpTo? d.options.maxZeros with | .ok i => .ok i | .error e => n.convertError "Nat" e
  | .error e => .error e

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

/-- `int?`, as it is compiled. -/
@[json_internal, inline] def intFast? (n : d.Node) : Except d.Error Int :=
  let w := if wordZeros d.options.maxZeros then n.word else noWord
  if w = noWord then n.intSlow? else .ok w.toInt64.toInt

/-- `nat?`, as it is compiled. -/
@[json_internal, inline] def natFast? (n : d.Node) : Except d.Error Nat :=
  let w := if wordZeros d.options.maxZeros then n.word else noWord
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
  by_cases hz : wordZeros d.options.maxZeros = true
  · simp only [hz, ite_true]
    split
    · rfl
    · next h =>
      obtain ⟨x, h1, h2⟩ := word_eq h
      simp only [int?, h1, toInt?_word h2 h hz]
  · simp only [hz, Bool.false_eq_true, ite_false]
    rfl

@[json_internal, csimp] theorem nat?_fast : @nat? = @natFast? := by
  funext d n
  unfold natFast? natSlow?
  by_cases hz : wordZeros d.options.maxZeros = true
  · simp only [hz, ite_true]
    split
    · next h =>
      obtain ⟨x, h1, h2⟩ := word_eq (n := n) fun e => by rw [e] at h; exact absurd h (by decide)
      simp only [nat?, h1, toNat?_word h2 h hz]
    · rfl
  · simp only [hz, Bool.false_eq_true, ite_false]
    rfl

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
