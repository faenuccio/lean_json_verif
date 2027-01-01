/-
# The tree from the index

`buildFrom` goes through the entries from left to right with a stack of the open arrays and objects, so
nesting is limited by memory only.
-/
module

public import JsonLib.Doc
public import JsonLib.Names
public import JsonLib.Internal.NumberScan

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- The arrays and objects around the innermost one. -/
inductive Frames where
  | nil
  | cons (isObject : Bool) (entry stop : Nat) (names : Array String) (values : Array Json) (rest : Frames)

def Frames.length : Frames → Nat
  | .nil => 0
  | .cons _ _ _ _ _ r => r.length + 1

/-- The object with these members. -/
def mkObject (d : Doc) (entry stop : Nat) (guess : Names) (ks : Array String) (vs : Array Json) :
    Except d.Error Json :=
  match Internal.Names.ofKeysLike? guess ks with
  | some names => .ok (.obj names vs)
  | none =>
    match d.options.repeatedNames with
    | .keepLast | .keepFirst =>
      let (ks, vs) := selectMembers (d.options.repeatedNames == .keepLast) ks vs
      match Names.ofKeys? ks with
      | some names => .ok (.obj names vs)
      | none => .ok .null                                         -- does not occur
    | _ =>
      let p := (repeatedName? d.bytes d.replaces d.packed (entry + 1) stop {}).getD entry
      let k : d.Node := Internal.node d p
      k.fail (.repeatedName (k.str?.toOption.getD ""))

/-- The same without a check of the names that `selectMembers` returns, which are distinct, and without one before it. It is
inlined into `buildFrom`, so that no `Except` is allocated for an object whose names are found at once. -/
@[inline] def mkObjectFast (d : Doc) (entry stop : Nat) (guess : Names) (ks : Array String) (vs : Array Json) : Except d.Error Json :=
  if guess.keys == ks then .ok (.obj guess vs)
  else if h : ks.size ≤ 16 ∧ Internal.Names.distinctPairs ks ks.size (Nat.le_refl _) then
    .ok (.obj ⟨ks, Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)⟩ vs)
  else if ks.size = vs.size ∧ (d.options.repeatedNames = .keepLast ∨ d.options.repeatedNames = .keepFirst) then
    let last := d.options.repeatedNames == .keepLast
    let r := selectMembers last ks vs
    .ok (.obj ⟨r.1, selectMembers_nodup last ks vs⟩ r.2)
  else mkObject d entry stop guess ks vs

@[csimp] theorem mkObject_fast : @mkObject = @mkObjectFast := by
  funext d entry stop guess ks vs
  have ofKeys : ∀ {ks : Array String} (h : ks.toList.Nodup), Names.ofKeys? ks = some ⟨ks, h⟩ := fun h => by
    rw [Names.ofKeys?, dite_eq_left (Internal.Names.distinctKeys_iff.2 h)]
  unfold mkObjectFast
  split
  · next h => rw [mkObject, Internal.Names.ofKeysLike?, ite_eq_left h]
  · next hg =>
    split
    · next h =>
      rw [mkObject, Internal.Names.ofKeysLike?, ite_eq_right hg,
        ofKeys (Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2))]
    · split
      · next h =>
        obtain ⟨hl, ho⟩ := h
        rw [mkObject, Internal.Names.ofKeysLike?, ite_eq_right hg]
        by_cases hd : ks.toList.Nodup
        · have := selectMembers_of_distinct (last := d.options.repeatedNames == .keepLast) hl fun a b k ha hb => by
            have hs : a < ks.toList.length := by simpa using (Array.getElem?_eq_some_iff.1 ha).1
            exact (List.Nodup.getElem?_inj hs hd).1 (by simp [ha, hb])
          have same : ∀ r (h : r.1.toList.Nodup), r = (ks, vs) →
              (.ok (.obj ⟨ks, hd⟩ vs) : Except d.Error Json) = .ok (.obj ⟨r.1, h⟩ r.2) := by rintro _ _ rfl; rfl
          rw [ofKeys hd]
          exact same _ _ this
        · have hn : Names.ofKeys? ks = none := by
            rw [Names.ofKeys?, dite_eq_right fun h => hd (Internal.Names.distinctKeys_spec h)]
          rw [hn]
          have := ofKeys (selectMembers_nodup (d.options.repeatedNames == .keepLast) ks vs)
          rcases ho with ho | ho <;> simp only [ho] at this ⊢ <;> rw [this]
      · rfl

/-! ## Values that occur often

There is one of each in memory, however often it occurs in a text. -/

def jsonTrue : Json := .bool true
def jsonFalse : Json := .bool false
def jsonEmpty : Json := .str ""

/-- The numbers 0, …, 511. -/
def smallNumbers : Array Json := Array.ofFn (n := 512) fun i => .num (.ofInt i.val)

/-- The number that the one, two or three digits from `i` to `e` denote, or 1000 if there is something else. -/
@[inline] def small (a : @& ByteArray) (i e : USize) : USize :=
  let x := byteAt a i - 0x30
  if 9 < x then 1000
  else if e = i + 1 then x.toUSize
  else
    let y := byteAt a (i + 1) - 0x30
    if 9 < y then 1000
    else if e = i + 2 then 10 * x.toUSize + y.toUSize
    else
      let z := byteAt a (i + 2) - 0x30
      if 9 < z then 1000 else 100 * x.toUSize + 10 * y.toUSize + z.toUSize

/-- The number from `i` to `e`, at most three bytes. -/
def shortNumber (a : @& ByteArray) (i e : USize) : Json :=
  let x := (small a i e).toNat
  if h : x < smallNumbers.size then smallNumbers[x] else .num (number a i e)

/-- The number from `i` to `e`. -/
@[inline] def numberJson (a : @& ByteArray) (i e : USize) : Json :=
  if 3 < e - i then .num (number a i e) else shortNumber a i e

/-- `shortNumber`, as it is compiled: no `JsonNumber` is made. -/
def shortNumberFast (a : @& ByteArray) (i e : USize) : Json :=
  let x := (small a i e).toNat
  if h : x < smallNumbers.size then smallNumbers[x] else numberWith numberOf a i e

@[csimp] theorem shortNumber_fast : @shortNumber = @shortNumberFast := by
  funext a i e; simp only [shortNumber, shortNumberFast, numberWith_numberOf]

/-- `numberJson`, as it is compiled: a number of more than three bytes in one pass. -/
@[inline] def numberJsonFast (a : @& ByteArray) (i e : USize) : Json :=
  if 3 < e - i then numberScan a i e else shortNumber a i e

@[csimp] theorem numberJson_fast : @numberJson = @numberJsonFast := by
  funext a i e; simp only [numberJson, numberJsonFast, numberScan_eq]

/-- A value that is not an array or object. -/
@[inline] def scalar (d : Doc) (p k : Nat) : Except d.Error Json :=
  let n : d.Node := Internal.node d p
  if k = kString then
    if n.second = 2 * (n.start + 2) then .ok jsonEmpty          -- nothing between the quotation marks
    else match checkedString? d.bytes d.replaces d.packed (index_strings d.small d.valid) p with
    | some s => .ok (.str s)
    | none => n.fail .loneSurrogate
  else if k = kNumber then .ok (numberJson d.bytes n.start.toUSize n.endOf.toUSize)
  else if k = kNull then .ok .null
  else .ok (if k = kTrue then jsonTrue else jsonFalse)

/-- Names already read, so that objects with the same names share them: `strings` holds single names, each at
the place given by `slot`, and `names` the names of whole objects, at the place given by their number. Both are
empty for small texts, where they do not pay. What they hold does not change a result. -/
structure Cache where
  strings : Array String
  names : Array Names

def Cache.new (d : Doc) : Cache :=
  if d.packed.size < 64 then ⟨#[], #[]⟩ else ⟨Array.replicate 256 "", Array.replicate 16 default⟩

/-- A place for the name of `n` bytes at `i`. -/
@[inline] def Cache.slot (a : @& ByteArray) (i : USize) (n : USize) : Nat :=
  ((n * 31 + (byteAt a i).toUSize * 7 + (byteAt a (i + n - 1)).toUSize) &&& 255).toNat

/-- Build the values from entry `p` on, until all arrays and objects are closed. The innermost has the entry
`entry` and ends before `stop`; `names` and `values` are what it contains so far, and `rest` is around it. `strings` and `shared` are the
two parts of a `Cache`. -/
def buildFrom (d : Doc) (p : Nat) (isObject : Bool) (entry stop : Nat) (names : Array String)
    (values : Array Json) (rest : Frames) (strings : Array String) (shared : Array Names) : Except d.Error Json :=
  if _ : p < stop ∧ p < d.packed.size then
    -- `q` is the entry of the value
    let value (q : Nat) (_ : p ≤ q) (names : Array String) (strings : Array String) : Except d.Error Json :=
      let k := kindAt d.packed q
      if k = kArray ∨ k = kObject then
        let stop' := stopAt d.packed q
        buildFrom d (q + 1) (k == kObject) q stop' #[] #[]
          (.cons isObject entry stop names values rest) strings shared
      else match scalar d q k with
        | .ok v => buildFrom d (q + 1) isObject entry stop names (values.push v) rest strings shared
        | .error e => .error e
    if isObject then
      let i := (startAt d.packed p + 1).toUSize
      let v := stringAt d.packed p
      let slot := Cache.slot d.bytes i ((v / 2 - 1).toUSize - i)
      let old := strings.getD slot ""
      if stringIs d.bytes d.replaces i v old then value (p + 1) (by omega) (names.push old) strings
      else match checkedString? d.bytes d.replaces d.packed (index_strings d.small d.valid) p with
        | some name => value (p + 1) (by omega) (names.push name) (strings.setIfInBounds slot name)
        | none => .error ⟨Internal.node d p, .loneSurrogate⟩
    else value p (Nat.le_refl p) names strings
  else
    if isObject then
      match mkObject d entry stop (shared.getD (names.size % 16) default) names values with
      | .error e => .error e
      | .ok v =>
        match rest with
        | .nil => .ok v
        | .cons o e s ks vs r =>
          let shared := match v with
            | .obj names _ => shared.setIfInBounds (names.keys.size % 16) names
            | _ => shared
          buildFrom d p o e s ks (vs.push v) r strings shared
    else
      match rest with
      | .nil => .ok (.arr values)
      | .cons o e s ks vs r => buildFrom d p o e s ks (vs.push (.arr values)) r strings shared
termination_by (d.packed.size - p, rest.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [Frames.length]; omega)

end Internal

open Internal in
/-- Build a tree for this value using the document's read policies. A tree cannot represent repeated names or lone
surrogates. Returns an error if the chosen policies leave either in the value. Use `Doc.Node.source` to get its original bytes. -/
def Doc.Node.toJson {d : Doc} (n : d.Node) : Except d.Error Json :=
  let k := n.code
  if k = kArray ∨ k = kObject then
    let c := Cache.new d
    buildFrom d (n.slot + 1) (k == kObject) n.slot n.stopSlot #[] #[] .nil c.strings c.names
  else scalar d n.slot k

namespace Json

/-- What a tree cannot hold is refused: `keepAll` and `onAccess` mean `reject`. -/
def _root_.JsonLib.Internal.Json.treeOptions (o : ReadOptions) : ReadOptions where
  repeatedNames := if o.repeatedNames = .keepAll then .reject else o.repeatedNames
  loneSurrogates := if o.loneSurrogates = .onAccess then .reject else o.loneSurrogates
  limits := o.limits
  skipBom := o.skipBom
  maxZeros := o.maxZeros

/-- Parse UTF-8 bytes as a JSON tree. Trees require distinct member names and valid Lean strings, so `.keepAll` for
repeated names and `.onAccess` for unpaired surrogates behave as `.reject`. -/
def parseBytes (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Json :=
  match Doc.parseBytes input o with
  | .error e => .error e
  | .ok d =>
    match d.root.toJson with
    | .ok j => .ok j
    | .error _ =>
      match Internal.refused? d.bytes (Internal.Json.treeOptions o) d.packed 0 none with
      | some (i, k) => .error ⟨Internal.position d.bytes d.offset i, k⟩
      | none => .error ⟨⟨0, 1, 1⟩, .unexpected .value none⟩       -- does not occur

/-- Whether the value is JSON `null`. -/
def isNull : Json → Bool
  | .null => true
  | _ => false

/-- The members of an object in tree order. Returns an empty array for other values. -/
def members : Json → Array (String × Json)
  | .obj names values => names.keys.zip values
  | _ => #[]

/-- The value of the member with this name. Returns `none` if there is no match or `j` is not an object. Scans the keys in order. -/
def get? (j : Json) (name : String) : Option Json :=
  match j with
  | .obj names values => (names.keys.idxOf? name).bind (values[·]?)
  | _ => none

/-- The element `i`, counted from 0. Indexes the array directly. Returns `none` if the index is out of bounds or `j` is not an array. -/
def at? (j : Json) (i : Nat) : Option Json :=
  match j with
  | .arr elems => elems[i]?
  | _ => none

/-- The kind of the value. -/
def kind : Json → JsonKind
  | .null => .null
  | .bool _ => .bool
  | .number .. => .number
  | .str _ => .string
  | .arr _ => .array
  | .obj .. => .object

/-- The truth value; `none` if `j` is no `true` or `false`. -/
def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- The string; `none` if `j` is no string. -/
def str? : Json → Option String
  | .str s => some s
  | _ => none

/-- The elements; `none` if `j` is no array. -/
def elems? : Json → Option (Array Json)
  | .arr es => some es
  | _ => none

/-- Convert a JSON number to `Int`. Returns `none` if the value is not a number, is fractional, or requires more than
`maxZeros` zeros after its coefficient. The default limit is 5000. With `maxZeros := none`, a short input can expand into
a very large integer, with at most `2^32 - 1` zeros. Keep a limit if you don't control the input. A tree does not say how its
numbers were written: `1e3` is the integer 1000 here. -/
def int? (j : Json) (maxZeros : Option Nat := some 5000) : Option Int :=
  j.num?.bind fun x => (x.toIntUpTo? maxZeros).toOption

/-- The number as a natural number; `none` if `j` is no number or the number is no natural number. `maxZeros` as for `int?`. -/
def nat? (j : Json) (maxZeros : Option Nat := some 5000) : Option Nat :=
  j.num?.bind fun x => (x.toNatUpTo? maxZeros).toOption

end Json

end JsonLib
