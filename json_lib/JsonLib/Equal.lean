/-
# Equality and hash of trees

Two trees are equal if they are the same JSON value: the order of the members of an object does not matter. `==` and
`hash` go through the trees with a stack, so nesting is limited by memory only. The members of two objects are first
brought into the same order; with many names a search tree finds them, so no choice of names makes this quadratic.
-/
module

public import JsonLib.Json

@[expose] public section

namespace JsonLib

instance : Hashable JsonNumber := ⟨fun n => mixHash (hash n.neg) (mixHash (hash n.coeff) (hash n.exp))⟩

namespace Internal

set_option linter.missingDocs false

/-! ## Equality -/

/-- The position of each name. -/
def positions (ks : @& Array String) (i : Nat) (found : Std.TreeMap String Nat) : Std.TreeMap String Nat :=
  if h : i < ks.size then positions ks (i + 1) (found.insert ks[i] i) else found
termination_by ks.size - i

/-- The values that `find` gives for the names `ks` from `i` on, after `acc`; `none` if one is missing. -/
@[specialize] def collect (find : String → Option Nat) (vs : @& Array Json) (ks : @& Array String) (i n : Nat)
    (acc : Array Json) : Option (Array Json) :=
  if h : i < ks.size ∧ i < n then
    match (find ks[i]).bind (vs[·]?) with
    | some v => collect find vs ks (i + 1) n (acc.push v)
    | none => none
  else some acc
termination_by ks.size - i

/-- The values of an object: those that have a name. -/
@[inline] def named (ks : Array String) (vs : Array Json) : Array Json :=
  if ks.size < vs.size then vs.extract 0 ks.size else vs

/-- The values of two objects, in the order of the first; `none` if their names are different. -/
def align (ks : Array String) (vs : Array Json) (ks' : Array String) (vs' : Array Json) :
    Option (Array Json × Array Json) :=
  let vs := named ks vs
  let vs' := named ks' vs'
  if vs.size ≠ vs'.size then none
  else if ks == ks' then some (vs, vs')
  else
    let found :=
      if ks'.size ≤ 16 then collect (fun k => ks'.idxOf? k) vs' ks 0 vs.size #[]
      else
        let at_ := positions ks' 0 {}
        collect (fun k => at_[k]?) vs' ks 0 vs.size #[]
    found.map (vs, ·)

/-- Arrays still to be compared, from a position on. -/
inductive Pairs where
  | nil
  | cons (as bs : Array Json) (i : Nat) (rest : Pairs)

noncomputable def Pairs.remaining : Pairs → Nat
  | .nil => 0
  | .cons as _ i rest => sizeOf (as.toList.drop i) + 1 + rest.remaining

/-- Equality of values that are not both arrays or both objects. -/
@[inline] def scalarEqual : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .number n c x _, .number n' c' x' _ => n == n' && c == c' && x == x'
  | .str a, .str b => a == b
  | _, _ => false

theorem sizeOf_take (l : List Json) (n : Nat) : sizeOf (l.take n) ≤ sizeOf l := by
  induction l generalizing n with
  | nil => simp
  | cons v l ih => cases n with
    | zero => simp; omega
    | succ n => simpa using ih n

theorem sizeOf_named (ks : Array String) (vs : Array Json) : sizeOf (named ks vs) ≤ sizeOf vs := by
  obtain ⟨vs⟩ := vs
  unfold named
  split
  · have := sizeOf_take vs ks.size
    simp; omega
  · exact Nat.le_refl _

theorem align_fst {ks ks' : Array String} {vs vs' : Array Json} {r : Array Json × Array Json}
    (h : align ks vs ks' vs' = some r) : r.1 = named ks vs := by
  unfold align at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl

theorem sizeOf_drop' {vs : Array Json} {i : Nat} (h : i < vs.size) :
    sizeOf (vs.toList.drop i) = 1 + sizeOf vs[i] + sizeOf (vs.toList.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

/-- The elements from `i` on are equal in pairs, and so are those of `rest`. -/
def equalPairs (as bs : Array Json) (i : Nat) (rest : Pairs) : Bool :=
  if h : i < as.size ∧ i < bs.size then
    match _ : as[i], bs[i] with
    | .arr es, .arr es' => if es.size = es'.size then equalPairs es es' 0 (.cons as bs (i + 1) rest) else false
    | .obj ks vs, .obj ks' vs' =>
      match _ : align ks.keys vs ks'.keys vs' with
      | some (es, es') => equalPairs es es' 0 (.cons as bs (i + 1) rest)
      | none => false
    | a, b => if scalarEqual a b then equalPairs as bs (i + 1) rest else false
  else
    match rest with
    | .nil => true
    | .cons as bs i rest => equalPairs as bs i rest
termination_by sizeOf (as.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Pairs.remaining, List.drop_zero]
  · have e := sizeOf_drop' h.1
    rename_i e' _
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop' h.1
    rename_i e' e''
    rw [e'] at e
    have e1 := align_fst e''
    have e2 := sizeOf_named ks.keys vs
    rw [← e1] at e2
    obtain ⟨es⟩ := es
    simp at e e2 ⊢; omega
  · have e := sizeOf_drop' h.1
    omega
  · omega

/-! ## Hash -/

/-- Open arrays and objects, with the hash of what is finished in them. -/
inductive Hashing where
  | nil
  | cons (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (acc : UInt64) (rest : Hashing)

noncomputable def Hashing.remaining : Hashing → Nat
  | .nil => 0
  | .cons _ _ vs i _ rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

@[inline] def hashScalar : Json → UInt64
  | .null => 3
  | .bool b => hash b
  | .number n c x h => mixHash 5 (hash (⟨n, c, x, h⟩ : JsonNumber))
  | .str s => hash s
  | _ => 0

/-- Add an element or member. The order of members does not matter. -/
@[inline] def hashStep (isObject : Bool) (names : Array String) (i : Nat) (acc h : UInt64) : UInt64 :=
  if isObject then acc + mixHash (hash (names.getD i "")) h else mixHash acc h

/-- Other numbers than the hashes of `true` and `false`, 11 and 13, and that of `null`. -/
@[inline] def hashStart (isObject : Bool) : UInt64 := if isObject then 19 else 17

def hashFrom (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (acc : UInt64) (rest : Hashing) :
    UInt64 :=
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    match _ : values[i] with
    | .arr es => hashFrom false #[] es 0 (hashStart false) (.cons isObject names values (i + 1) acc rest)
    | .obj ns vs => hashFrom true ns.keys vs 0 (hashStart true) (.cons isObject names values (i + 1) acc rest)
    | v => hashFrom isObject names values (i + 1) (hashStep isObject names i acc (hashScalar v)) rest
  else
    match rest with
    | .nil => acc
    | .cons o ns vs i acc' rest => hashFrom o ns vs i (hashStep o ns (i - 1) acc' acc) rest
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Hashing.remaining, List.drop_zero]
  · have e := sizeOf_drop' h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop' h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop' h.1
    omega
  · omega

end Internal

namespace Json

/-- The same JSON value; the order of members does not matter. -/
protected def _root_.JsonLib.Internal.Json.beq (a b : Json) : Bool := Internal.equalPairs #[a] #[b] 0 .nil

instance : BEq Json := ⟨Internal.Json.beq⟩

/-- Equal trees have equal hashes. -/
protected def hash (j : Json) : UInt64 := Internal.hashFrom false #[] #[j] 0 0 .nil

instance : Hashable Json := ⟨Json.hash⟩

end Json

end JsonLib
