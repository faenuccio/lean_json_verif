/-
# The tree from the index

`buildFrom` goes through the entries from left to right with a stack of the open arrays and objects, so
nesting is limited by memory only.
-/
module

public import JsonLib.Doc

@[expose] public section

namespace JsonLib

namespace Names

/-- The first `j` names are different from `k`. -/
def absent (ks : @& Array String) (k : @& String) : (j : Nat) → j ≤ ks.size → Bool
  | 0, _ => true
  | j + 1, h => ks[j] != k && absent ks k j (by omega)

/-- The first `i` names are distinct. -/
def distinctPairs (ks : @& Array String) : (i : Nat) → i ≤ ks.size → Bool
  | 0, _ => true
  | i + 1, h => absent ks ks[i] i (by omega) && distinctPairs ks i (by omega)

/-- The names from `i` on have distinct values of `f`, none of them in `seen`. -/
@[specialize] def distinctFrom {α : Type} [Ord α] (f : String → α) (ks : @& Array String) (i : Nat)
    (seen : Std.TreeSet α) : Bool :=
  if h : i < ks.size then
    let (found, seen) := seen.containsThenInsert (f ks[i])
    !found && distinctFrom f ks (i + 1) seen
  else true
termination_by ks.size - i

/-- A hash value that is a small number at run time. -/
@[inline] def hashOf (k : String) : Nat := (hash k >>> 1).toNat

/-- All pairs for few names. For many, a search tree of hash values, and if two of these are equal one of the
names themselves. No choice of names makes this quadratic. -/
def distinctKeys (ks : @& Array String) : Bool :=
  if ks.size ≤ 16 then distinctPairs ks ks.size (Nat.le_refl _)
  else distinctFrom hashOf ks 0 {} || distinctFrom id ks 0 {}

theorem absent_spec {ks : Array String} {k : String} : ∀ {j : Nat} {h : j ≤ ks.size}, absent ks k j h = true →
    ∀ i (hi : i < j), ks[i] ≠ k
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, h, e, i, hi => by
    simp only [absent, Bool.and_eq_true, bne_iff_ne] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact absent_spec e.2 i hi
    · exact e.1

theorem distinctPairs_spec {ks : Array String} : ∀ {n : Nat} {h : n ≤ ks.size}, distinctPairs ks n h = true →
    ∀ i j (hij : i < j) (hj : j < n), ks[i] ≠ ks[j]
  | 0, _, _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, e, i, j, hij, hj => by
    simp only [distinctPairs, Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact distinctPairs_spec e.2 i j hij hj
    · exact absent_spec e.1 i hij

theorem distinctFrom_spec {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {f : String → α}
    {ks : Array String} {i : Nat} {seen : Std.TreeSet α} (e : distinctFrom f ks i seen = true) :
    (∀ j (_ : i ≤ j) (hj : j < ks.size), f ks[j] ∉ seen) ∧
      ∀ j k (_ : i ≤ j) (hjk : j < k) (hk : k < ks.size), f ks[j] ≠ f ks[k] := by
  fun_induction distinctFrom f ks i seen with
  | case1 i seen h found seen' heq ih =>
    obtain rfl : found = seen.contains (f ks[i]) := by
      rw [← Std.TreeSet.containsThenInsert_fst (k := f ks[i]), heq]
    obtain rfl : seen' = seen.insert (f ks[i]) := by
      rw [← Std.TreeSet.containsThenInsert_snd (k := f ks[i]), heq]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
    obtain ⟨h1, h2⟩ := ih e.2
    have h1' : ∀ j (_ : i + 1 ≤ j) (hj : j < ks.size), f ks[i] ≠ f ks[j] ∧ f ks[j] ∉ seen := by
      intro j hi hj
      have := h1 j hi hj
      rw [Std.TreeSet.mem_insert] at this
      simpa using this
    constructor
    · intro j hi hj
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [← Std.TreeSet.contains_iff_mem, e.1]; exact Bool.false_ne_true
      · exact (h1' j hi hj).2
    · intro j k hi hjk hk
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact (h1' k hjk hk).1
      · exact h2 j k hi hjk hk
  | case2 i seen h => exact ⟨fun j _ _ => by omega, fun j k _ _ _ => by omega⟩

theorem distinctKeys_spec {ks : Array String} (e : distinctKeys ks = true) : ks.toList.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.getElem_toList]
  unfold distinctKeys at e
  split at e
  · exact distinctPairs_spec e i j hij hj
  · rw [Bool.or_eq_true] at e
    rcases e with e | e
    · exact fun h => (distinctFrom_spec e).2 i j (Nat.zero_le _) hij hj (congrArg hashOf h)
    · exact (distinctFrom_spec e).2 i j (Nat.zero_le _) hij hj

/-- The names as `Names`, if they are distinct. -/
@[inline] def ofKeys? (ks : Array String) : Option Names :=
  if h : distinctKeys ks = true then some ⟨ks, distinctKeys_spec h⟩ else none

/-- The same, and if `ks` are the names of `guess`, then `guess` itself: to compare two arrays is faster than
to compare all pairs, and objects with the same names then share them. -/
@[inline] def ofKeysLike? (guess : Names) (ks : Array String) : Option Names :=
  if guess.keys == ks then some guess else ofKeys? ks

instance : Inhabited Names := ⟨⟨#[], by simp⟩⟩

end Names

namespace Internal

/-- Keep one of the members with equal names, the first or the last, at the place of the first. -/
def selectMembers (last : Bool) (ks : Array String) (vs : Array Json) : Array String × Array Json :=
  let (ks, vs, _) := (ks.zip vs).foldl (init := (#[], #[], ({} : Std.TreeMap String Nat)))
    fun (ks, vs, at_) (k, v) => match at_[k]? with
      | none =>
        let i := ks.size                                          -- before `push`, so that `ks` is not copied
        (ks.push k, vs.push v, at_.insert k i)
      | some i => (ks, if last then vs.set! i v else vs, at_)
  (ks, vs)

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
  match Names.ofKeysLike? guess ks with
  | some names => .ok (.obj names vs)
  | none =>
    match d.options.repeatedNames with
    | .keepLast | .keepFirst =>
      let (ks, vs) := selectMembers (d.options.repeatedNames == .keepLast) ks vs
      match Names.ofKeys? ks with
      | some names => .ok (.obj names vs)
      | none => .ok .null                                         -- does not occur
    | _ =>
      let p := (repeatedName? d.bytes d.replaces d.index (entry + 2) stop {}).getD entry
      let k : d.Node := Internal.node d p
      k.fail (.repeatedName (k.str?.toOption.getD ""))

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

/-- A value that is not an array or object. -/
@[inline] def scalar (d : Doc) (p k : Nat) : Except d.Error Json :=
  let n : d.Node := Internal.node d p
  if k = kString then
    if n.second = 2 * (n.start + 2) then .ok jsonEmpty          -- nothing between the quotation marks
    else match string? d.bytes d.replaces (n.start + 1).toUSize n.second with
    | some s => .ok (.str s)
    | none => n.fail .loneSurrogate
  else if k = kNumber then .ok (numberJson d.bytes n.start.toUSize n.second.toUSize)
  else if k = kNull then .ok .null
  else .ok (if k = kTrue then jsonTrue else jsonFalse)

/-- Names already read, so that objects with the same names share them: `strings` holds single names, each at
the place given by `slot`, and `names` the names of whole objects, at the place given by their number. Both are
empty for small texts, where they do not pay. What they hold does not change a result. -/
structure Cache where
  strings : Array String
  names : Array Names

def Cache.new (d : Doc) : Cache :=
  if d.index.size < 128 then ⟨#[], #[]⟩ else ⟨Array.replicate 256 "", Array.replicate 16 default⟩

/-- A place for the name of `n` bytes at `i`. -/
@[inline] def Cache.slot (a : @& ByteArray) (i : USize) (n : USize) : Nat :=
  ((n * 31 + (byteAt a i).toUSize * 7 + (byteAt a (i + n - 1)).toUSize) &&& 255).toNat

/-- Build the values from entry `p` on, until all arrays and objects are closed. The innermost has the entry
`entry` and ends before `stop`; `names` and `values` are what it contains so far, and `rest` is around it. `strings` and `shared` are the
two parts of a `Cache`. -/
def buildFrom (d : Doc) (p : Nat) (isObject : Bool) (entry stop : Nat) (names : Array String)
    (values : Array Json) (rest : Frames) (strings : Array String) (shared : Array Names) : Except d.Error Json :=
  if _ : p < stop ∧ p < d.index.size then
    -- `q` is the entry of the value
    let value (q : Nat) (_ : p ≤ q) (names : Array String) (strings : Array String) : Except d.Error Json :=
      let k := numAt d.index q % 8
      if k = kArray ∨ k = kObject then
        let stop' := numAt d.index (q + 1)
        buildFrom d (q + 2) (k == kObject) q stop' #[] #[]
          (.cons isObject entry stop names values rest) strings shared
      else match scalar d q k with
        | .ok v => buildFrom d (q + 2) isObject entry stop names (values.push v) rest strings shared
        | .error e => .error e
    if isObject then
      let i := (numAt d.index p / 8 + 1).toUSize
      let v := numAt d.index (p + 1)
      let slot := Cache.slot d.bytes i ((v / 2 - 1).toUSize - i)
      let old := strings.getD slot ""
      if stringIs d.bytes d.replaces i v old then value (p + 2) (by omega) (names.push old) strings
      else match string? d.bytes d.replaces i v with
        | some name => value (p + 2) (by omega) (names.push name) (strings.setIfInBounds slot name)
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
termination_by (d.index.size - p, rest.length)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [Frames.length]; omega)

end Internal

open Internal in
/-- The tree of a value. -/
def Doc.Node.toJson {d : Doc} (n : d.Node) : Except d.Error Json :=
  let k := n.code
  if k = kArray ∨ k = kObject then
    let c := Cache.new d
    buildFrom d (n.entry + 2) (k == kObject) n.entry n.second #[] #[] .nil c.strings c.names
  else scalar d n.entry k

namespace Json

/-- What a tree cannot hold is refused: `keepAll` and `onAccess` mean `reject`. -/
def treeOptions (o : ReadOptions) : ReadOptions where
  repeatedNames := if o.repeatedNames = .keepAll then .reject else o.repeatedNames
  loneSurrogates := if o.loneSurrogates = .onAccess then .reject else o.loneSurrogates
  limits := o.limits
  skipBom := o.skipBom
  maxZeros := o.maxZeros

/-- Read a tree. -/
def parseBytes (input : ByteArray) (o : ReadOptions := {}) : Except ParseError Json :=
  match Doc.parse input o with
  | .error e => .error e
  | .ok d =>
    match d.root.toJson with
    | .ok j => .ok j
    | .error _ =>
      match Internal.refused? d.bytes (treeOptions o) d.index 0 none with
      | some (i, k) => .error ⟨Internal.position d.bytes d.offset i, k⟩
      | none => .error ⟨⟨0, 1, 1⟩, .unexpected .value none⟩       -- does not occur

/-- Read a tree from a text. By default the last of repeated names counts, and a lone surrogate is an error. -/
def parse (input : String) (o : ReadOptions := {}) : Except ParseError Json := parseBytes input.toUTF8 o

/-- The value `null`. -/
def isNull : Json → Bool
  | .null => true
  | _ => false

/-- The members of an object, none for other values. -/
def members : Json → Array (String × Json)
  | .obj names values => names.keys.zip values
  | _ => #[]

/-- The value of the member with this name; `none` if there is none or `j` is no object. -/
def get? (j : Json) (name : String) : Option Json :=
  match j with
  | .obj names values => (names.keys.idxOf? name).bind (values[·]?)
  | _ => none

/-- The element `i`, counted from 0; `none` if there are fewer or `j` is no array. -/
def at? (j : Json) (i : Nat) : Option Json :=
  match j with
  | .arr elems => elems[i]?
  | _ => none

end Json

end JsonLib
