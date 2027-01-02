/-
# The canonical text

`Json.writeCanonical` writes a tree by the rules of RFC 8785 (JCS, JSON Canonicalization Scheme), so that equal data have
equal texts, for signatures and hashes: no whitespace, members in the order of the UTF-16 code units of their names,
numbers as ECMAScript writes them. A number that is not the shortest form of a float is an error.

`canonicalFrom` first rebuilds the tree with sorted members, with a stack of the open arrays and objects, so nesting is
limited by memory only; then the ordinary writer writes it.

This is the definition. The compiled program writes the same text without the second tree (`Json.writeCanonical_fast`).
-/
module

public import JsonLib.Internal.Append
public import JsonLib.OfFloat
public import JsonLib.Errors
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

/-- The number is the shortest form of a float. -/
def JsonNumber.isShortest (n : JsonNumber) : Bool := ofFloat? n.toFloat = some n

/-- `isShortest` of the number with these parts, which needs no `JsonNumber` for them. -/
def Internal.JsonNumber.isShortestParts (neg : Bool) (c : Nat) (x : Int) : Bool :=
  match JsonNumber.ofFloat? (floatOf neg c x) with
  | some m => m.neg == neg && m.coeff == c && m.exp == x
  | none => false

/-- `isShortest`, as it is compiled: a number of a tree is not made into a `JsonNumber` for it. -/
@[inline] def Internal.JsonNumber.isShortestFast (n : JsonNumber) : Bool := isShortestParts n.neg n.coeff n.exp

theorem JsonNumber.isShortest_mk (neg : Bool) (c : Nat) (x : Int) (h : c % 10 ≠ 0 ∨ neg = false ∧ c = 0 ∧ x = 0) :
    isShortest ⟨neg, c, x, h⟩ = Internal.JsonNumber.isShortestParts neg c x := by
  unfold isShortest Internal.JsonNumber.isShortestParts toFloat
  generalize ofFloat? (Internal.JsonNumber.floatOf neg c x) = r
  cases r with
  | none => simp only [reduceCtorEq, decide_false]
  | some m =>
    obtain ⟨mn, mc, mx, mh⟩ := m
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Option.some.injEq, JsonNumber.mk.injEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

@[json_internal, csimp] theorem JsonNumber.isShortest_fast : @isShortest = @Internal.JsonNumber.isShortestFast := by
  funext n
  obtain ⟨neg, c, x, h⟩ := n
  exact isShortest_mk neg c x h

/-- No names. -/
def Internal.Names.empty : Names := ⟨#[], by simp⟩

namespace Internal

set_option linter.missingDocs false

/-- Bytes of UTF-8 in the order of the UTF-16 code units: U+E000 to U+FFFF, which begin with 0xEE or 0xEF, come after the
characters with two code units, which begin with 0xF0 to 0xF4. -/
@[inline] def rank (b : UInt8) : UInt8 := if b = 0xEE ∨ b = 0xEF then b + 0x10 else b

/-- Whether `s` from byte `i` on is not after `t` from byte `i` on, in the order of the UTF-16 code units. They need not be
computed: the first byte that differs decides. -/
def notAfter (s t : @& String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    if h' : i < t.utf8ByteSize then
      let b := s.getUTF8Byte ⟨i⟩ h
      let c := t.getUTF8Byte ⟨i⟩ h'
      if b = c then notAfter s t (i + 1) else rank b ≤ rank c
    else false
  else true
termination_by s.utf8ByteSize - i

/-- The members in the order of their names. -/
def sortMembers (ks : List String) (vs : List Json) : List (String × Json) :=
  (ks.zip vs).mergeSort fun a b => notAfter a.1 b.1 0

theorem sortMembers_perm (ks : List String) (vs : List Json) : (sortMembers ks vs).Perm (ks.zip vs) :=
  List.mergeSort_perm _ _

theorem sortMembers_nodup {ks : List String} {vs : List Json} (h : ks.Nodup) :
    ((sortMembers ks vs).map (·.1)).Nodup := by
  refine (((sortMembers_perm ks vs).map (·.1)).nodup_iff).2 (h.sublist ?_)
  clear h
  induction ks generalizing vs with
  | nil => simp
  | cons k ks ih => cases vs with
    | nil => simp
    | cons v vs => exact (ih (vs := vs)).cons_cons k

/-- The object with sorted members. -/
def sortedObject (names : Names) (vs : Array Json) : Json :=
  let ms := sortMembers names.keys.toList vs.toList
  .obj ⟨(ms.map (·.1)).toArray, by simpa using sortMembers_nodup names.distinct⟩ (ms.map (·.2)).toArray

/-- The arrays and objects around the innermost one: how many of their elements are read, and the results for those
before the one that is open. -/
inductive Rebuilt where
  | nil
  | cons (isObject : Bool) (names : Names) (values : Array Json) (i : Nat) (done : Array Json) (rest : Rebuilt)

noncomputable def Rebuilt.remaining : Rebuilt → Nat
  | .nil => 0
  | .cons _ _ vs i _ rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

/-- The path that leads to element `i` of the innermost array or object, followed by `path`. -/
def Rebuilt.path (isObject : Bool) (names : Names) (i : Nat) (rest : Rebuilt) (path : List PathSegment) :
    List PathSegment :=
  let path := (if isObject then .name (names.keys.getD i "") else .index i) :: path
  match rest with
  | .nil => path
  | .cons o ns _ i _ rest => Rebuilt.path o ns (i - 1) rest path

/-- A number that is not the shortest form of a float. -/
def notCanonical (path : List PathSegment) : DecodeError :=
  { path := path.toArray, kind := .notCanonical }

/-- Rebuild the elements from `i` on, then what is around. -/
def canonicalFrom (isObject : Bool) (names : Names) (values : Array Json) (i : Nat) (done : Array Json)
    (rest : Rebuilt) : Except DecodeError Json :=
  if h : i < values.size ∧ (isObject = false ∨ i < names.keys.size) then
    match _ : values[i] with
    | .arr es => canonicalFrom false Internal.Names.empty es 0 #[] (.cons isObject names values (i + 1) done rest)
    | .obj ns vs => canonicalFrom true ns vs 0 #[] (.cons isObject names values (i + 1) done rest)
    | .number n c x hr =>
      if JsonNumber.isShortest ⟨n, c, x, hr⟩ then canonicalFrom isObject names values (i + 1) (done.push (.number n c x hr)) rest
      else .error (notCanonical (Rebuilt.path isObject names i rest []))
    | v => canonicalFrom isObject names values (i + 1) (done.push v) rest
  else
    let v := if isObject then sortedObject names done else .arr done
    match rest with
    | .nil => .ok v
    | .cons o ns vs i done rest => canonicalFrom o ns vs i (done.push v) rest
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Rebuilt.remaining, List.drop_zero]
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    omega
  · have e := sizeOf_drop h.1
    omega
  · omega

/-- No whitespace, and numbers as ECMAScript writes them. -/
def canonicalSpace : Space := compactSpace true

end Internal

/-- The tree with the members of all objects in the order of their names; an error if a number is not the shortest form
of a float. -/
def Internal.Json.canonical? (j : Json) : Except DecodeError Json :=
  match j with
  | .arr es => Internal.canonicalFrom false Internal.Names.empty es 0 #[] .nil
  | .obj ns vs => Internal.canonicalFrom true ns vs 0 #[] .nil
  | .number n c x h => if JsonNumber.isShortest ⟨n, c, x, h⟩ then .ok (.number n c x h) else .error (Internal.notCanonical [])
  | j => .ok j

/-- Write canonical JSON according to RFC 8785. Each number must have the same exact value as the shortest decimal
rendering of a finite binary64 value. Otherwise return an error whose path identifies the number.

To canonicalize received bytes, reject repeated names, unpaired surrogate escapes, and a leading byte order mark during
parsing. -/
def Json.writeCanonical (j : Json) : Except DecodeError String :=
  match (Internal.Json.canonical? j) with
  | .ok j => .ok (Id.run (Internal.writeValue pure Internal.canonicalSpace false j ""))
  | .error e => .error e

/-! ## The compiled program

It makes no second tree. For each object whose names are not in order it sorts the positions of the members, and writes them in
that order. If a number is not allowed, it gives up, and the error comes from `canonical?`: the first one in the order of the
tree, which need not be the first in the order of the names. -/

namespace Internal

set_option linter.missingDocs false

/-- Whether the names from `i` on ascend. -/
def ascends (names : @& Array String) (i : Nat) : Bool :=
  if h : i + 1 < names.size then !notAfter names[i + 1] names[i] 0 && ascends names (i + 1) else true
termination_by names.size - i

/-- The positions of the first `n` names in their order; `#[]` if the names are in order already. -/
def sortedPositions (names : @& Array String) (n : Nat) : Array Nat :=
  if ascends names 0 then #[]
  else ((List.range n).mergeSort fun i j => notAfter (names.getD i "") (names.getD j "") 0).toArray

/-- Append the canonical text of `v`, if it has one, by way of the tree with sorted members, and without recursion. -/
def appendCanonical (v : Json) (out : String) : Option String :=
  match (Internal.Json.canonical? v) with
  | .ok v => some (Id.run (writeValue pure canonicalSpace false v out))
  | .error _ => none

/-- Append the canonical text of the elements from `i` on and the end, if they have one. Element `i` is at the position
`order[i]`, or at `i` if `order` is empty. As in `writeNear`, what is more than `room` levels below is done without recursion. -/
def appendSorted (room : Nat) (isObject : Bool) (names : @& Array String) (values : @& Array Json) (order : @& Array Nat)
    (i : Nat) (out : String) : Option String :=
  if i < values.size ∧ (isObject = false ∨ i < names.size) then
    let k := if order.size = 0 then i else order.getD i 0
    let out := appendHead isObject (names.getD k "") i out
    let written :=
      match values.getD k .null with
      | .arr es => match _ : room with
        | 0 => appendCanonical (.arr es) out
        | room + 1 => appendSorted room false #[] es #[] 0 (out.push '[')
      | .obj ns vs => match _ : room with
        | 0 => appendCanonical (.obj ns vs) out
        | room + 1 =>
          appendSorted room true ns.keys vs (sortedPositions ns.keys (min ns.keys.size vs.size)) 0 (out.push '{')
      | .number n c x h => if JsonNumber.isShortest ⟨n, c, x, h⟩ then some (pushNumber out ⟨n, c, x, h⟩ true) else none
      | v => some (pushScalar false true (some 5000) out v)
    match written with
    | some out => appendSorted room isObject names values order (i + 1) out
    | none => none
  else some (out.push (if isObject then '}' else ']'))
termination_by (room, values.size - i)

/-- The canonical text, if there is one. -/
def writeSorted (j : @& Json) : Option String :=
  match j with
  | .arr es => appendSorted nearRoom false #[] es #[] 0 "["
  | .obj ns vs => appendSorted nearRoom true ns.keys vs (sortedPositions ns.keys (min ns.keys.size vs.size)) 0 "{"
  | j => appendCanonical j ""

end Internal

/-- What the compiled program runs. If there is no canonical text, the definition finds the error. -/
def Internal.Json.writeCanonicalFast (j : @& Json) : Except DecodeError String :=
  match Internal.writeSorted j with
  | some s => .ok s
  | none => j.writeCanonical

/-! ### It gives the same text -/

namespace Internal

set_option linter.missingDocs false

/-- The canonical form of `v`, if it has one. -/
def canonicalOf (v : Json) : Json := match (Internal.Json.canonical? v) with
  | .ok w => w
  | .error _ => v

/-- `v` has a canonical form. -/
def HasCanonical (v : Json) : Prop := (Internal.Json.canonical? v) = .ok (canonicalOf v)

theorem hasCanonical_of {v w : Json} (h : (Internal.Json.canonical? v) = .ok w) : HasCanonical v ∧ canonicalOf v = w := by
  simp [HasCanonical, canonicalOf, h]

theorem canonical?_scalar {v : Json} (h1 : ∀ es, v ≠ .arr es) (h2 : ∀ ns vs, v ≠ .obj ns vs) (h3 : ∀ n, v ≠ .num n) :
    (Internal.Json.canonical? v) = .ok v := by
  cases v with
  | arr es => exact absurd rfl (h1 es)
  | obj ns vs => exact absurd rfl (h2 ns vs)
  | num n => exact absurd rfl (h3 n)
  | _ => rfl

/-- What is around the array or object is rebuilt after it. -/
def RestIsLast (o : Bool) (ns : Names) (vs : Array Json) (i : Nat) (done : Array Json) : Prop :=
    (∀ {v}, canonicalFrom o ns vs i done .nil = .ok v → ∀ {o' ns' vs' i' done' rest},
      canonicalFrom o ns vs i done (.cons o' ns' vs' i' done' rest) = canonicalFrom o' ns' vs' i' (done'.push v) rest) ∧
    (∀ {x}, canonicalFrom o ns vs i done .nil = .error x → ∀ rest, ∃ e, canonicalFrom o ns vs i done rest = .error e)

theorem canonicalFrom_rest : ∀ (k : Nat) {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} {done : Array Json},
    sizeOf (vs.toList.drop i) ≤ k → RestIsLast o ns vs i done := by
  intro k
  induction k with
  | zero =>
    intro o ns vs i done h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro o ns vs i done hk
    by_cases h : i < vs.size ∧ (o = false ∨ i < ns.keys.size)
    · have hs := sizeOf_drop h.1
      have b := fun done => ih (o := o) (ns := ns) (vs := vs) (i := i + 1) (done := done) (by omega)
      -- an array or object at `i`, with the elements `es`
      have inner : ∀ {o₁ : Bool} {ns₁ : Names} {es : Array Json}, sizeOf (es.toList.drop 0) ≤ k →
          (∀ rest, canonicalFrom o ns vs i done rest =
            canonicalFrom o₁ ns₁ es 0 #[] (.cons o ns vs (i + 1) done rest)) → RestIsLast o ns vs i done := by
        intro o₁ ns₁ es h1 u
        have a := ih (o := o₁) (ns := ns₁) (vs := es) (i := 0) (done := #[]) h1
        unfold RestIsLast
        rw [u]
        cases e : canonicalFrom o₁ ns₁ es 0 #[] .nil with
        | ok w =>
          rw [a.1 e]
          refine ⟨fun h => ?_, fun h rest => ?_⟩
          · intros; rw [u, a.1 e]; exact (b _).1 h
          · rw [u, a.1 e]; exact (b _).2 h rest
        | error x =>
          obtain ⟨y, hy⟩ := a.2 e (.cons o ns vs (i + 1) done .nil)
          rw [hy]; exact ⟨fun h => (nomatch h), fun _ rest => by rw [u]; exact a.2 e _⟩
      cases e : vs[i] with
      | arr es =>
        rw [e] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        refine inner (o₁ := false) (ns₁ := Internal.Names.empty) (es := es) (by omega) fun rest => ?_
        rw [canonicalFrom.eq_def, dite_eq_left h]; split <;> simp_all
      | obj ns' es =>
        rw [e] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' es) := by obtain ⟨es⟩ := es; simp; omega
        refine inner (o₁ := true) (ns₁ := ns') (es := es) (by omega) fun rest => ?_
        rw [canonicalFrom.eq_def, dite_eq_left h]; split <;> simp_all
      | num n =>
        obtain ⟨nn, nc, nx, nh⟩ := n
        by_cases hn : JsonNumber.isShortest ⟨nn, nc, nx, nh⟩
        · have u : ∀ rest, canonicalFrom o ns vs i done rest =
              canonicalFrom o ns vs (i + 1) (done.push (.num ⟨nn, nc, nx, nh⟩)) rest := by
            intro rest; rw [canonicalFrom.eq_def, dite_eq_left h]; split <;> simp_all
          unfold RestIsLast; simp only [u]; exact b _
        · -- For the last case `split` says that `vs[i]` is no number; `forall_ne_number` says it before `simp` looks inside.
          have u : ∀ rest, ∃ e, canonicalFrom o ns vs i done rest = .error e := by
            intro rest; rw [canonicalFrom.eq_def, dite_eq_left h]
            split <;> simp_all [↓Json.forall_ne_number]
          obtain ⟨x, hx⟩ := u .nil
          exact ⟨fun h => (by rw [hx] at h; cases h), fun _ => u⟩
      | _ =>
        have u : ∀ rest, canonicalFrom o ns vs i done rest = canonicalFrom o ns vs (i + 1) (done.push vs[i]) rest := by
          intro rest; rw [canonicalFrom.eq_def, dite_eq_left h]; split <;> simp_all
        unfold RestIsLast; simp only [u]; exact b _
    · have u := fun rest => canonicalFrom.eq_def o ns vs i done rest
      simp only [dite_eq_right h] at u
      unfold RestIsLast
      simp only [u]
      exact ⟨fun h => (by cases h; intros; rfl), fun h => nomatch h⟩

/-- One element is rebuilt by itself. -/
theorem canonicalFrom_step {o : Bool} {ns : Names} {vs : Array Json} {i : Nat} {done : Array Json} {rest : Rebuilt}
    (h : i < vs.size) (hn : o = false ∨ i < ns.keys.size) (hc : HasCanonical vs[i]) :
    canonicalFrom o ns vs i done rest = canonicalFrom o ns vs (i + 1) (done.push (canonicalOf vs[i])) rest := by
  rw [canonicalFrom.eq_def, dite_eq_left ⟨h, hn⟩]
  generalize vs[i] = v at hc ⊢
  unfold HasCanonical at hc
  split
  · next es =>
    have a := canonicalFrom_rest _ (o := false) (ns := Internal.Names.empty) (vs := es) (i := 0) (done := #[]) (Nat.le_refl _)
    exact a.1 hc
  · next ns' es =>
    have a := canonicalFrom_rest _ (o := true) (ns := ns') (vs := es) (i := 0) (done := #[]) (Nat.le_refl _)
    exact a.1 hc
  · next n =>
    rw [Internal.Json.canonical?] at hc
    split
    · next hs => rw [ite_eq_left hs] at hc; rw [← Except.ok.inj hc]
    · next hs => rw [ite_eq_right hs] at hc; cases hc
  · next h1 h2 h3 =>
    rw [(hasCanonical_of (canonical?_scalar h1 h2 fun n => h3 n.neg n.coeff n.exp n.reduced)).2]

/-- The elements that count are the first `n`. -/
theorem canonicalFrom_all {o : Bool} {ns : Names} {vs : Array Json} {n : Nat}
    (hb : ∀ i, (i < vs.size ∧ (o = false ∨ i < ns.keys.size)) ↔ i < n)
    (hc : ∀ i (h : i < vs.size), i < n → HasCanonical vs[i]) : ∀ (k i : Nat), n - i ≤ k → i ≤ n →
    canonicalFrom o ns vs i ((vs.toList.take i).map canonicalOf).toArray .nil =
      let ws := ((vs.toList.take n).map canonicalOf).toArray
      .ok (if o then sortedObject ns ws else .arr ws) := by
  intro k
  induction k with
  | zero =>
    intro i h hi
    have : i = n := by omega
    subst this
    rw [canonicalFrom, dite_eq_right (by rw [hb]; omega)]
  | succ k ih =>
    intro i h hi
    by_cases hl : i < n
    · have h' := (hb i).2 hl
      rw [canonicalFrom_step h'.1 h'.2 (hc i h'.1 hl), ← ih (i + 1) (by omega) (by omega)]
      congr 1
      rw [List.take_succ_eq_append_getElem (by simpa using h'.1)]
      simp
    · exact ih i (by omega) hi

theorem canonical?_arr {es : Array Json} (h : ∀ i (h : i < es.size), HasCanonical es[i]) :
    (Internal.Json.canonical? (Json.arr es)) = .ok (.arr (es.map canonicalOf)) := by
  refine (canonicalFrom_all (o := false) (ns := Internal.Names.empty) (n := es.size) (by simp) (fun i hi _ => h i hi) _ 0
    (Nat.le_refl _) (Nat.zero_le _)).trans ?_
  rw [List.take_of_length_le (by simp)]
  simp [← Array.toList_map]

theorem canonical?_obj {ns : Names} {vs : Array Json} (h : ∀ m ∈ ns.keys.toList.zip vs.toList, HasCanonical m.2) :
    (Internal.Json.canonical? (Json.obj ns vs)) = .ok (sortedObject ns (vs.map canonicalOf)) := by
  refine (canonicalFrom_all (o := true) (ns := ns) (n := min ns.keys.size vs.size) (by simp; omega) (fun i hi hn => ?_) _ 0
    (Nat.le_refl _) (Nat.zero_le _)).trans ?_
  · refine h (ns.keys[i]'(by omega), vs[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  · have : ns.keys.toList.zip ((vs.toList.take (min ns.keys.size vs.size)).map canonicalOf) =
        ns.keys.toList.zip (vs.toList.map canonicalOf) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    simp only [ite_true, sortedObject, sortMembers, this, Array.toList_map]

/-! The order. `ascends` asks for `!notAfter t s` and not for `notAfter s t`, as only the first is transitive for all bytes: `rank` takes
0xEE and 0xFE to the same value, and that 0xFE does not occur in UTF-8 would have to be proved. -/

/-- The order without equality: `s` comes before `t` if not `notAfter t s`. -/
theorem before_iff {s t : String} {i : Nat} : notAfter t s i = false ↔ ∃ ht : i < t.utf8ByteSize, ∀ hs : i < s.utf8ByteSize,
    t.getUTF8Byte ⟨i⟩ ht = s.getUTF8Byte ⟨i⟩ hs ∧ notAfter t s (i + 1) = false ∨
      (rank (s.getUTF8Byte ⟨i⟩ hs)).toNat < (rank (t.getUTF8Byte ⟨i⟩ ht)).toNat := by
  rw [notAfter]
  by_cases ht : i < t.utf8ByteSize
  · by_cases hs : i < s.utf8ByteSize
    · by_cases e : t.getUTF8Byte ⟨i⟩ ht = s.getUTF8Byte ⟨i⟩ hs
      · simp [ht, hs, e]
      · simp [ht, hs, e, UInt8.lt_iff_toNat_lt]
    · simp [ht, hs]
  · simp [ht]

theorem before_trans {s t u : String} : ∀ (k : Nat) {i : Nat}, s.utf8ByteSize - i ≤ k → notAfter t s i = false →
    notAfter u t i = false → notAfter u s i = false := by
  intro k
  induction k with
  | zero =>
    intro i hk _ h2
    obtain ⟨hu, _⟩ := before_iff.1 h2
    exact before_iff.2 ⟨hu, fun hs => by omega⟩
  | succ k ih =>
    intro i hk h1 h2
    obtain ⟨ht, h1⟩ := before_iff.1 h1
    obtain ⟨hu, h2⟩ := before_iff.1 h2
    refine before_iff.2 ⟨hu, fun hs => ?_⟩
    rcases h1 hs with ⟨e1, h1⟩ | h1 <;> rcases h2 ht with ⟨e2, h2⟩ | h2
    · exact .inl ⟨e2.trans e1, ih (by omega) h1 h2⟩
    · exact .inr (e1 ▸ h2)
    · exact .inr (e2 ▸ h1)
    · exact .inr (Nat.lt_trans h1 h2)

theorem notAfter_of_before {s t : String} {i : Nat} (h : notAfter t s i = false) : notAfter s t i = true := by
  fun_induction notAfter s t i with
  | case1 i hs ht b c e ih =>
    obtain ⟨_, h⟩ := before_iff.1 h
    rcases h hs with h | h
    · exact ih h.2
    · rw [show s.getUTF8Byte ⟨i⟩ hs = _ from e] at h; exact absurd h (Nat.lt_irrefl _)
  | case2 i hs ht b c e =>
    obtain ⟨_, h⟩ := before_iff.1 h
    rcases h hs with h | h
    · exact absurd h.1.symm e
    · exact decide_eq_true (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt h))
  | case3 i hs ht => exact absurd (before_iff.1 h).1 ht
  | case4 => rfl

theorem ascends_spec {names : Array String} {i : Nat} (h : ascends names i = true) :
    (names.toList.drop i).Pairwise fun s t => notAfter t s 0 = false := by
  fun_induction ascends names i with
  | case1 i hi ih =>
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    have a := ih h.2
    rw [List.drop_eq_getElem_cons (by simp; omega)] at a ⊢
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    refine List.pairwise_cons.2 ⟨fun t ht => ?_, a⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · simpa using h.1
    · exact before_trans _ (Nat.le_refl _) (by simpa using h.1) ((List.pairwise_cons.1 a).1 t ht)
  | case2 i hi =>
    have : (names.toList.drop i).length ≤ 1 := by simp; omega
    match names.toList.drop i, this with
    | [], _ => exact .nil
    | [_], _ => exact List.pairwise_singleton _ _

/-- The members in their order are those at the positions. -/
theorem sortMembers_eq {names : Array String} {vs : Array Json} {i : Nat}
    (h : i < (sortMembers names.toList vs.toList).length) :
    let order := sortedPositions names (min names.size vs.size)
    let k := if order.size = 0 then i else order.getD i 0
    (sortMembers names.toList vs.toList)[i] = (names.getD k "", vs.getD k .null) := by
  have hl : i < min names.size vs.size := by simpa [(sortMembers_perm _ _).length_eq] using h
  by_cases ha : ascends names 0 = true
  · have e : sortMembers names.toList vs.toList = names.toList.zip vs.toList := by
      refine List.mergeSort_of_pairwise ?_
      have a := ascends_spec ha
      rw [List.drop_zero] at a
      have : ((names.toList.zip vs.toList).map (·.1)).Pairwise fun s t => notAfter t s 0 = false := by
        have : (names.toList.zip vs.toList).map (·.1) = names.toList.take (min names.size vs.size) :=
          List.ext_getElem (by simp) fun i h1 h2 => by simp
        rw [this]; exact a.sublist (List.take_sublist _ _)
      exact (List.pairwise_map.1 this).imp notAfter_of_before
    simp only [e, sortedPositions, ite_eq_left ha]
    simp [Array.getD, show i < names.size by omega, show i < vs.size by omega]
  · have e : sortMembers names.toList vs.toList = (sortedPositions names (min names.size vs.size)).toList.map
        fun k => (names.getD k "", vs.getD k .null) := by
      rw [sortedPositions, ite_eq_right ha, List.toList_toArray,
        List.map_mergeSort (s := fun a b : String × Json => notAfter a.1 b.1 0) fun _ _ _ _ => rfl]
      refine congrArg (List.mergeSort · _) (List.ext_getElem (by simp) fun i h1 h2 => ?_)
      have : i < min names.size vs.size := by simpa using h1
      simp [Array.getD, show i < names.size by omega, show i < vs.size by omega]
    have hs : i < (sortedPositions names (min names.size vs.size)).size := by simpa [e] using h
    simp only [e, List.getElem_map]
    rw [ite_eq_right (by omega)]
    simp [Array.getD, hs]

/-! The loop. -/

theorem appendCanonical_eq {v : Json} {out s : String} (h : appendCanonical v out = some s) :
    HasCanonical v ∧ Id.run (writeValue pure canonicalSpace false (canonicalOf v) out) = s := by
  unfold appendCanonical at h
  split at h
  · next w e =>
    rw [(hasCanonical_of e).2]
    exact ⟨(hasCanonical_of e).1, Option.some.inj h⟩
  · cases h

/-- What `appendSorted` does with `room` levels. `us` are the elements in their order, and `ks` their names. -/
def IsCanonicalLoop (room : Nat) : Prop := ∀ (k : Nat) {o : Bool} {names ks : Array String} {values us : Array Json}
    {order : Array Nat} {i : Nat} {out s : String}, us.size - i ≤ k →
    (∀ i, (i < values.size ∧ (o = false ∨ i < names.size)) ↔ i < us.size) → (o = true → ks.size = us.size) →
    (∀ i (h : i < us.size), let k := if order.size = 0 then i else order.getD i 0
      (o = true → names.getD k "" = ks.getD i "") ∧ values.getD k .null = us[i]) →
    appendSorted room o names values order i out = some s →
    (∀ j (h : j < us.size), i ≤ j → HasCanonical us[j]) ∧ appendRest o ks (us.map canonicalOf) i out true = s

theorem IsCanonicalLoop.arr {room : Nat} (hl : IsCanonicalLoop room) {es : Array Json} {out s : String}
    (h : appendSorted room false #[] es #[] 0 (out.push '[') = some s) : HasCanonical (.arr es) ∧
      Id.run (writeValue pure canonicalSpace false (canonicalOf (.arr es)) out) = s := by
  obtain ⟨h1, h2⟩ := hl _ (ks := #[]) (us := es) (Nat.le_refl _) (by simp) (by simp) (fun i h => by simp [h]) h
  obtain ⟨h3, h4⟩ := hasCanonical_of (canonical?_arr fun i h => h1 i h (Nat.zero_le _))
  rw [h4]; exact ⟨h3, h2⟩

theorem IsCanonicalLoop.obj {room : Nat} (hl : IsCanonicalLoop room) {ns : Names} {vs : Array Json} {out s : String}
    (h : appendSorted room true ns.keys vs (sortedPositions ns.keys (min ns.keys.size vs.size)) 0 (out.push '{') = some s) :
    HasCanonical (.obj ns vs) ∧ Id.run (writeValue pure canonicalSpace false (canonicalOf (.obj ns vs)) out) = s := by
  have hm := fun i h => sortMembers_eq (names := ns.keys) (vs := vs) (i := i) h
  have hp := sortMembers_perm ns.keys.toList vs.toList
  have hf : sortMembers ns.keys.toList (vs.map canonicalOf).toList =
      (sortMembers ns.keys.toList vs.toList).map fun m => (m.1, canonicalOf m.2) := by
    rw [sortMembers, sortMembers, List.map_mergeSort (s := fun a b : String × Json => notAfter a.1 b.1 0) fun _ _ _ _ => rfl,
      Array.toList_map, List.zip_map_right]
    rfl
  generalize sortMembers ns.keys.toList vs.toList = ms at hm hp hf
  have hn : ms.length = min ns.keys.size vs.size := by simpa using hp.length_eq
  obtain ⟨h1, h2⟩ := hl _ (ks := (ms.map (·.1)).toArray) (us := (ms.map (·.2)).toArray) (Nat.le_refl _)
    (by simp; omega) (by simp) (fun i h => by
      have hi : i < ms.length := by simpa using h
      have := hm i hi
      dsimp only at this ⊢
      simp [hi, this]) h
  obtain ⟨h3, h4⟩ := hasCanonical_of (canonical?_obj (ns := ns) (vs := vs) fun m h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hp.mem_iff.2 h)
    have := h1 i (by simpa using hi) (Nat.zero_le _)
    simp only [List.getElem_toArray, List.getElem_map] at this
    exact this)
  rw [h4]
  refine ⟨h3, Eq.trans ?_ h2⟩
  show appendRest true _ _ 0 _ true = _
  congr 1
  · simp [-Array.toList_map, hf]
  · simp [-Array.toList_map, hf]

/-- One more level. -/
theorem isCanonicalLoop_step {room : Nat} (ihr : ∀ r, room = r + 1 → IsCanonicalLoop r) : IsCanonicalLoop room := by
  intro k
  induction k with
  | zero =>
    intro o names ks values us order i out s hk hc hs hv h
    rw [appendSorted, ite_eq_right (by rw [hc]; omega)] at h
    refine ⟨fun j h h' => by omega, ?_⟩
    rw [appendRest_end (by simp; omega)]; exact Option.some.inj h
  | succ k ih =>
    intro o names ks values us order i out s hk hc hs hv h
    by_cases hi : i < us.size
    · rw [appendSorted, ite_eq_left ((hc i).2 hi)] at h
      obtain ⟨hn, hw⟩ := hv i hi
      dsimp only at h hn hw
      rw [hw] at h
      have hh : appendHead o (names.getD (if order.size = 0 then i else order.getD i 0) "") i out =
          appendHead o (ks.getD i "") i out := by
        cases o with
        | false => rfl
        | true => rw [hn rfl]
      rw [hh] at h
      rw [appendRest_value (by simpa using hi) (by cases o <;> simp [hs, hi])]
      simp only [Array.getElem_map]
      generalize appendHead o (ks.getD i "") i out = out' at h ⊢
      split at h
      · next out'' hw =>
        have hb : HasCanonical us[i] ∧ Id.run (writeValue pure canonicalSpace false (canonicalOf us[i]) out') = out'' := by
          clear h
          generalize us[i] = v at hw
          split at hw
          · split at hw
            · exact appendCanonical_eq hw
            · exact (ihr _ rfl).arr hw
          · split at hw
            · exact appendCanonical_eq hw
            · exact (ihr _ rfl).obj hw
          · next n c x hr =>
            split at hw
            · next hn =>
              obtain ⟨h3, h4⟩ := hasCanonical_of (v := .number n c x hr) (w := .number n c x hr) (by simp [Internal.Json.canonical?, hn])
              rw [h4]; exact ⟨h3, Option.some.inj hw⟩
            · cases hw
          · next h1 h2 h3 =>
            obtain ⟨h4, h5⟩ := hasCanonical_of (canonical?_scalar h1 h2 fun m => h3 m.neg m.coeff m.exp m.reduced)
            rw [h5]
            refine ⟨h4, Eq.trans ?_ (Option.some.inj hw)⟩
            unfold writeValue
            split
            · exact absurd rfl (h1 _)
            · exact absurd rfl (h2 _ _)
            · rfl
        obtain ⟨h1, h2⟩ := ih (i := i + 1) (by omega) hc hs hv h
        refine ⟨fun j hj h' => ?_, ?_⟩
        · by_cases e : j = i
          · subst e; exact hb.1
          · exact h1 j hj (by omega)
        · rw [show Id.run (writeValue pure (compactSpace true) false _ _) = _ from hb.2]; exact h2
      · cases h
    · exact ih (by omega) hc hs hv h

theorem isCanonicalLoop : ∀ room, IsCanonicalLoop room
  | 0 => isCanonicalLoop_step fun r h => by cases h
  | room + 1 => isCanonicalLoop_step fun r h => by cases h; exact isCanonicalLoop room

theorem writeSorted_eq {j : Json} {s : String} (h : writeSorted j = some s) : j.writeCanonical = .ok s := by
  have : HasCanonical j ∧ Id.run (writeValue pure canonicalSpace false (canonicalOf j) "") = s := by
    unfold writeSorted at h
    split at h
    · exact (isCanonicalLoop _).arr h
    · exact (isCanonicalLoop _).obj h
    · exact appendCanonical_eq h
  unfold Json.writeCanonical
  rw [show (Internal.Json.canonical? j) = _ from this.1, ← this.2]

end Internal

@[json_internal, csimp] theorem Json.writeCanonical_fast : @Json.writeCanonical = @Internal.Json.writeCanonicalFast := by
  funext j
  unfold Internal.Json.writeCanonicalFast
  split
  · next h => exact Internal.writeSorted_eq h
  · rfl

end JsonLib
