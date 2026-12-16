/-
# The tree from the index

`buildFrom` goes through the entries from left to right with a stack of the open arrays and objects, so
nesting is limited by memory only.
-/
module

public import JsonLibNew.Doc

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

/-- The names from `i` on are distinct and not in `seen`. -/
def distinctFrom (ks : @& Array String) (i : Nat) (seen : Std.TreeSet String) : Bool :=
  if h : i < ks.size then !seen.contains ks[i] && distinctFrom ks (i + 1) (seen.insert ks[i]) else true
termination_by ks.size - i

/-- All pairs for few names, a search tree for many: no choice of names makes this quadratic. -/
def distinctKeys (ks : @& Array String) : Bool :=
  if ks.size ≤ 16 then distinctPairs ks ks.size (Nat.le_refl _) else distinctFrom ks 0 {}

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

theorem distinctFrom_spec {ks : Array String} {i : Nat} {seen : Std.TreeSet String}
    (e : distinctFrom ks i seen = true) :
    (∀ j (_ : i ≤ j) (hj : j < ks.size), ks[j] ∉ seen) ∧
      ∀ j k (_ : i ≤ j) (hjk : j < k) (hk : k < ks.size), ks[j] ≠ ks[k] := by
  fun_induction distinctFrom ks i seen with
  | case1 i seen h ih =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
    obtain ⟨h1, h2⟩ := ih e.2
    have h1' : ∀ j (_ : i + 1 ≤ j) (hj : j < ks.size), ks[i] ≠ ks[j] ∧ ks[j] ∉ seen := by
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
  · exact (distinctFrom_spec e).2 i j (Nat.zero_le _) hij hj

/-- The names as `Names`, if they are distinct. -/
@[inline] def ofKeys? (ks : Array String) : Option Names :=
  if h : distinctKeys ks = true then some ⟨ks, distinctKeys_spec h⟩ else none

end Names

namespace Internal

/-- Keep one of the members with equal names, the first or the last, at the place of the first. -/
def selectMembers (last : Bool) (ks : Array String) (vs : Array Json) : Array String × Array Json :=
  let (ks, vs, _) := (ks.zip vs).foldl (init := (#[], #[], ({} : Std.TreeMap String Nat)))
    fun (ks, vs, at_) (k, v) => match at_[k]? with
      | none => (ks.push k, vs.push v, at_.insert k ks.size)
      | some i => (ks, if last then vs.set! i v else vs, at_)
  (ks, vs)

/-- The open arrays and objects, the innermost first. `stop` is the entry after the last, `acc` what has been
read. -/
inductive Frames where
  | nil
  | array (stop : Nat) (acc : Array Json) (rest : Frames)
  | object (entry stop : Nat) (names : Array String) (acc : Array Json) (rest : Frames)

def Frames.length : Frames → Nat
  | .nil => 0
  | .array _ _ r | .object _ _ _ _ r => r.length + 1

/-- The value `v` is the next in the innermost array or object. -/
@[inline] def Frames.add (v : Json) : Frames → Frames
  | .nil => .nil
  | .array s acc r => .array s (acc.push v) r
  | .object e s ks acc r => .object e s ks (acc.push v) r

theorem Frames.length_add (v : Json) (fs : Frames) : (fs.add v).length = fs.length := by cases fs <;> rfl

/-- The object with these members. -/
def mkObject (d : Doc) (entry stop : Nat) (ks : Array String) (vs : Array Json) : Except d.Error Json :=
  match Names.ofKeys? ks with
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
      let k : d.Node := ⟨p⟩
      k.fail (.repeatedName (k.str?.toOption.getD ""))

/-- A value that is not an array or object. -/
@[inline] def scalar (d : Doc) (p k : Nat) : Except d.Error Json :=
  let n : d.Node := ⟨p⟩
  if k = kString then
    match string? d.bytes d.replaces (n.start + 1).toUSize n.second with
    | some s => .ok (.str s)
    | none => n.fail .loneSurrogate
  else if k = kNumber then .ok (.num (number d.bytes n.start.toUSize n.second.toUSize))
  else if k = kNull then .ok .null
  else .ok (.bool (k == kTrue))

/-- Build the values from entry `p` on, until all open arrays and objects are closed. -/
def buildFrom (d : Doc) (p : Nat) (fs : Frames) : Except d.Error Json :=
  match fs with
  | .nil => .ok .null                                             -- does not occur
  | .array stop acc rest =>
    if _ : p < stop ∧ p < d.index.size then
      let k := numAt d.index p % 8
      if k = kArray then buildFrom d (p + 2) (.array (numAt d.index (p + 1)) #[] (.array stop acc rest))
      else if k = kObject then
        buildFrom d (p + 2) (.object p (numAt d.index (p + 1)) #[] #[] (.array stop acc rest))
      else match scalar d p k with
        | .ok v => buildFrom d (p + 2) (.array stop (acc.push v) rest)
        | .error e => .error e
    else
      match rest with
      | .nil => .ok (.arr acc)
      | rest => buildFrom d p (rest.add (.arr acc))
  | .object entry stop ks acc rest =>
    if _ : p < stop ∧ p < d.index.size then
      match string? d.bytes d.replaces (numAt d.index p / 8 + 1).toUSize (numAt d.index (p + 1)) with
      | none => .error ⟨⟨p⟩, .loneSurrogate⟩
      | some name =>
        let q := p + 2
        let ks := ks.push name
        let k := numAt d.index q % 8
        if k = kArray then
          buildFrom d (p + 4) (.array (numAt d.index (q + 1)) #[] (.object entry stop ks acc rest))
        else if k = kObject then
          buildFrom d (p + 4) (.object q (numAt d.index (q + 1)) #[] #[] (.object entry stop ks acc rest))
        else match scalar d q k with
          | .ok v => buildFrom d (p + 4) (.object entry stop ks (acc.push v) rest)
          | .error e => .error e
    else
      match mkObject d entry stop ks acc with
      | .error e => .error e
      | .ok v =>
        match rest with
        | .nil => .ok v
        | rest => buildFrom d p (rest.add v)
termination_by (d.index.size - p, fs.length)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Frames.length_add, Frames.length]
  all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

end Internal

open Internal in
/-- The tree of a value. -/
def Doc.Node.toJson {d : Doc} (n : d.Node) : Except d.Error Json :=
  let k := n.code
  if k = kArray then buildFrom d (n.entry + 2) (.array n.second #[] .nil)
  else if k = kObject then buildFrom d (n.entry + 2) (.object n.entry n.second #[] #[] .nil)
  else scalar d n.entry k

namespace Json

/-- What a tree cannot hold is refused: `keepAll` and `onAccess` mean `reject`. -/
def treeOptions (o : ReadOptions) : ReadOptions where
  repeatedNames := if o.repeatedNames = .keepAll then .reject else o.repeatedNames
  loneSurrogates := if o.loneSurrogates = .onAccess then .reject else o.loneSurrogates
  skipBom := o.skipBom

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

def parse (input : String) (o : ReadOptions := {}) : Except ParseError Json := parseBytes input.toUTF8 o

/-- The members of an object, none for other values. -/
def members : Json → Array (String × Json)
  | .obj names values => names.keys.zip values
  | _ => #[]

def get? (j : Json) (name : String) : Option Json :=
  match j with
  | .obj names values => (names.keys.idxOf? name).bind (values[·]?)
  | _ => none

def at? (j : Json) (i : Nat) : Option Json :=
  match j with
  | .arr elems => elems[i]?
  | _ => none

end Json

end JsonLib
