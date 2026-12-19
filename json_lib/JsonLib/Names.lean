/-
# The names of an object

Whether names are distinct, and which of the members with equal names are kept. `selectMembers` is the plain function. Compiled code
takes `selectMembersFast` instead, by a theorem marked `csimp`, which proves that they are equal.
-/
module

public import JsonLib.Types
public import Std.Data.TreeSet
public import Std.Data.TreeMap
public import Std.Data.TreeMap.Lemmas
public import Std.Data.TreeSet.Lemmas
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib

namespace Names

/-- The first `j` names are different from `k`. -/
def _root_.JsonLib.Internal.Names.absent (ks : @& Array String) (k : @& String) : (j : Nat) → j ≤ ks.size → Bool
  | 0, _ => true
  | j + 1, h => ks[j] != k && Internal.Names.absent ks k j (by omega)

/-- The first `i` names are distinct. -/
def _root_.JsonLib.Internal.Names.distinctPairs (ks : @& Array String) : (i : Nat) → i ≤ ks.size → Bool
  | 0, _ => true
  | i + 1, h => Internal.Names.absent ks ks[i] i (by omega) && Internal.Names.distinctPairs ks i (by omega)

/-- The names from `i` on have distinct values of `f`, none of them in `seen`. -/
@[specialize] def _root_.JsonLib.Internal.Names.distinctFrom {α : Type} [Ord α] (f : String → α) (ks : @& Array String) (i : Nat)
    (seen : Std.TreeSet α) : Bool :=
  if h : i < ks.size then
    let (found, seen) := seen.containsThenInsert (f ks[i])
    !found && Internal.Names.distinctFrom f ks (i + 1) seen
  else true
termination_by ks.size - i

/-- A hash value that is a small number at run time, also plus one (below 2^62). -/
@[inline] def _root_.JsonLib.Internal.Names.hashOf (k : String) : Nat := (hash k >>> 2).toNat

/-! ## A table of hash values

For many names the hash values are first put in a table, by open addressing with linear probing (Knuth, The Art of Computer
Programming, vol. 3, section 6.4, algorithm L): a value `x` is stored as `x + 1` (0 is an Internal.Names.empty slot) in the first Internal.Names.empty slot from
`x &&& mask` on. The table has room for two to four times as many values as there are names, and `probes` slots at its end, so that a
search never goes round. If the value of a name is found, or no Internal.Names.empty slot within `probes`, or the searches together have looked at
more than `4 * n + Internal.Names.probes` slots (`budget`), the table says nothing and the search trees run, as they did before the table.

A table alone could be made quadratic: names can be chosen whose hash values are equal or fall into one slot, a known weakness of
such hash functions (Aumasson, Bernstein and Boßlet, https://www.aumasson.jp/siphash/siphashdos_appsec12_slides.pdf; see
CREDITS.md). Here all searches together look at no more than `4 * n + 64` slots, so no choice of names makes the check slower than
the search trees and about four steps for each name. In a table at a load of a quarter to a half, ordinary names take one to two
slots each. The cap of one search matters too: with 16 in place of 64, ordinary objects of 50,000 names and more sometimes found no
slot (with 800,000 names and a table of 2^21 slots the longest search was 22 slots). Without the budget, names chosen so that every
search goes through 64 slots made the tree of an object 1.2 to 1.65 times as slow; with it, at most 1.12 times (step N3 of
`docs/proposals/performance.md`). -/

/-- The most slots that a search looks at. -/
@[inline] def _root_.JsonLib.Internal.Names.probes : Nat := 64

/-- From slot `j` on, at most `left` slots: the first empty one, or `t.size` if `x` stands before it, or if there is none. -/
def _root_.JsonLib.Internal.Names.probe (t : @& Array Nat) (x j : Nat) : Nat → Nat
  | 0 => t.size
  | left + 1 =>
    if h : j < t.size then
      let v := t[j]
      if v = 0 then j else if v = x + 1 then t.size else Internal.Names.probe t x (j + 1) left
    else t.size

/-- The names from `i` on have distinct hash values, also distinct from those in the table; `false` says nothing. The searches
look at no more than `budget` slots together. -/
def _root_.JsonLib.Internal.Names.hashesFrom (ks : @& Array String) (mask : Nat) (i : Nat) (t : Array Nat) (budget : Nat) : Bool :=
  if h : i < ks.size then
    let x := Internal.Names.hashOf ks[i]
    let j := Internal.Names.probe t x (x &&& mask) (min Internal.Names.probes budget)
    if hj : j < t.size then Internal.Names.hashesFrom ks mask (i + 1) (t.set j (x + 1) hj) (budget - (j + 1 - (x &&& mask))) else false
  else true
termination_by ks.size - i

/-- The names have distinct hash values; `false` says nothing. -/
def _root_.JsonLib.Internal.Names.hashesDistinct (ks : Array String) : Bool :=
  let k := Nat.log2 ks.size + 2
  Internal.Names.hashesFrom ks ((1 <<< k) - 1) 0 (Array.replicate ((1 <<< k) + Internal.Names.probes) 0) (4 * ks.size + Internal.Names.probes)

/-- All pairs for few names. For many, a table of hash values; if it says nothing, a search tree of hash values, and if two of
these are equal one of the names themselves. No choice of names makes this quadratic. -/
def _root_.JsonLib.Internal.Names.distinctKeys (ks : @& Array String) : Bool :=
  if ks.size ≤ 16 then Internal.Names.distinctPairs ks ks.size (Nat.le_refl _)
  else Internal.Names.hashesDistinct ks || Internal.Names.distinctFrom Internal.Names.hashOf ks 0 {} || Internal.Names.distinctFrom id ks 0 {}

theorem _root_.JsonLib.Internal.Names.absent_spec {ks : Array String} {k : String} : ∀ {j : Nat} {h : j ≤ ks.size}, Internal.Names.absent ks k j h = true →
    ∀ i (hi : i < j), ks[i] ≠ k
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, h, e, i, hi => by
    simp only [Internal.Names.absent, Bool.and_eq_true, bne_iff_ne] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Internal.Names.absent_spec e.2 i hi
    · exact e.1

theorem _root_.JsonLib.Internal.Names.distinctPairs_spec {ks : Array String} : ∀ {n : Nat} {h : n ≤ ks.size}, Internal.Names.distinctPairs ks n h = true →
    ∀ i j (hij : i < j) (hj : j < n), ks[i] ≠ ks[j]
  | 0, _, _, _, j, _, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, e, i, j, hij, hj => by
    simp only [Internal.Names.distinctPairs, Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Internal.Names.distinctPairs_spec e.2 i j hij hj
    · exact Internal.Names.absent_spec e.1 i hij

theorem _root_.JsonLib.Internal.Names.distinctFrom_spec {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {f : String → α}
    {ks : Array String} {i : Nat} {seen : Std.TreeSet α} (e : Internal.Names.distinctFrom f ks i seen = true) :
    (∀ j (_ : i ≤ j) (hj : j < ks.size), f ks[j] ∉ seen) ∧
      ∀ j k (_ : i ≤ j) (hjk : j < k) (hk : k < ks.size), f ks[j] ≠ f ks[k] := by
  fun_induction Internal.Names.distinctFrom f ks i seen with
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

/-- What `probe` returns, if it is a slot. -/
theorem _root_.JsonLib.Internal.Names.probe_spec {t : Array Nat} {x : Nat} : ∀ {j left r : Nat}, Internal.Names.probe t x j left = r → r < t.size →
    ∃ hr : r < t.size, t[r] = 0 ∧ j ≤ r ∧ ∀ m (hm : m < t.size), j ≤ m → m < r → t[m] ≠ 0 ∧ t[m] ≠ x + 1
  | j, 0, r, e, h => by simp [Internal.Names.probe] at e; omega
  | j, left + 1, r, e, h => by
    by_cases hj : j < t.size
    · by_cases h0 : t[j] = 0
      · have e' : Internal.Names.probe t x j (left + 1) = j := by simp [Internal.Names.probe, hj, h0]
        rw [e'] at e; subst e
        exact ⟨hj, h0, Nat.le_refl _, fun m _ h1 h2 => by omega⟩
      · by_cases h1 : t[j] = x + 1
        · have e' : Internal.Names.probe t x j (left + 1) = t.size := by simp [Internal.Names.probe, hj, h1]
          omega
        · have e' : Internal.Names.probe t x j (left + 1) = Internal.Names.probe t x (j + 1) left := by simp [Internal.Names.probe, hj, h0, h1]
          rw [e'] at e
          obtain ⟨hr, h2, hle, hm⟩ := Internal.Names.probe_spec e h
          refine ⟨hr, h2, by omega, fun m hm' h3 h4 => ?_⟩
          rcases Nat.eq_or_lt_of_le h3 with rfl | h3
          · exact ⟨h0, h1⟩
          · exact hm m hm' h3 h4
    · have e' : Internal.Names.probe t x j (left + 1) = t.size := by simp [Internal.Names.probe, hj]
      omega

/-- The value `y` stands in the table, and no slot before it from `y &&& mask` on is empty. -/
def _root_.JsonLib.Internal.Names.Stored (t : Array Nat) (mask y : Nat) : Prop :=
  ∃ j, ∃ hj : j < t.size, t[j] = y + 1 ∧ y &&& mask ≤ j ∧ ∀ m (hm : m < t.size), y &&& mask ≤ m → m < j → t[m] ≠ 0

theorem _root_.JsonLib.Internal.Names.Stored.set {t : Array Nat} {mask y j v : Nat} (hs : Internal.Names.Stored t mask y) (hj : j < t.size) (h0 : t[j] = 0) (hv : v ≠ 0) :
    Internal.Names.Stored (t.set j v hj) mask y := by
  obtain ⟨j', hj', e, hle, hm⟩ := hs
  have hne : j' ≠ j := fun h => by subst h; omega
  refine ⟨j', by simpa using hj', by simpa [Array.getElem_set, Ne.symm hne] using e, hle, fun m hm' h1 h2 => ?_⟩
  rw [Array.getElem_set]
  split
  · exact hv
  · exact hm m (by simpa using hm') h1 h2

/-- A value that `probe` finds an empty slot for does not stand in the table. -/
@[json_internal] theorem not_stored {t : Array Nat} {mask x left : Nat} (hp : Internal.Names.probe t x (x &&& mask) left < t.size) : ¬ Internal.Names.Stored t mask x := by
  rintro ⟨j', hj', e, hle, hm⟩
  obtain ⟨hr, h0, hle', hm'⟩ := Internal.Names.probe_spec rfl hp
  rcases Nat.lt_trichotomy j' (Internal.Names.probe t x (x &&& mask) left) with h | h | h
  · exact (hm' j' hj' hle h).2 e
  · subst h; omega
  · exact hm _ hr hle' h h0

theorem _root_.JsonLib.Internal.Names.hashesFrom_spec {ks : Array String} {mask i budget : Nat} {t : Array Nat} (e : Internal.Names.hashesFrom ks mask i t budget = true)
    (hs : ∀ a (_ : a < i) (h : a < ks.size), Internal.Names.Stored t mask (Internal.Names.hashOf ks[a]))
    (hd : ∀ a b (_ : a < b) (_ : b < i) (hb : b < ks.size), Internal.Names.hashOf ks[a] ≠ Internal.Names.hashOf ks[b]) :
    ∀ a b (_ : a < b) (hb : b < ks.size), Internal.Names.hashOf ks[a] ≠ Internal.Names.hashOf ks[b] := by
  fun_induction Internal.Names.hashesFrom ks mask i t budget with
  | case1 i t budget h x j hj ih =>
    have hp : Internal.Names.probe t x (x &&& mask) (min Internal.Names.probes budget) < t.size := hj
    obtain ⟨_, h0, _, _⟩ := Internal.Names.probe_spec rfl hp
    refine ih e (fun a ha h' => ?_) fun a b hab hb h' => ?_
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · exact (hs a ha h').set hj h0 (by omega)
      · obtain ⟨_, h0, hle, hm⟩ := Internal.Names.probe_spec rfl hp
        refine ⟨j, by simpa using hj, by simp [x], hle, fun m hm' h1 h2 => ?_⟩
        have := (hm m (by simpa using hm') h1 h2).1
        simpa [Array.getElem_set, show j ≠ m by omega] using this
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
      · exact hd a b hab hb h'
      · intro he
        have := hs a hab (by omega)
        rw [he] at this
        exact not_stored hp this
  | case2 i t budget h x j hj => cases e
  | case3 i t budget h => exact fun a b hab hb => hd a b hab (by omega) hb

theorem _root_.JsonLib.Internal.Names.hashesDistinct_spec {ks : Array String} (e : Internal.Names.hashesDistinct ks = true) :
    ∀ a b (_ : a < b) (hb : b < ks.size), Internal.Names.hashOf ks[a] ≠ Internal.Names.hashOf ks[b] :=
  Internal.Names.hashesFrom_spec e (fun _ h _ => absurd h (Nat.not_lt_zero _)) fun _ _ _ h _ => absurd h (Nat.not_lt_zero _)

theorem _root_.JsonLib.Internal.Names.distinctKeys_spec {ks : Array String} (e : Internal.Names.distinctKeys ks = true) : ks.toList.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [Array.getElem_toList]
  unfold Internal.Names.distinctKeys at e
  split at e
  · exact Internal.Names.distinctPairs_spec e i j hij hj
  · rw [Bool.or_eq_true, Bool.or_eq_true] at e
    rcases e with (e | e) | e
    · exact fun h => Internal.Names.hashesDistinct_spec e i j hij hj (congrArg Internal.Names.hashOf h)
    · exact fun h => (Internal.Names.distinctFrom_spec e).2 i j (Nat.zero_le _) hij hj (congrArg Internal.Names.hashOf h)
    · exact (Internal.Names.distinctFrom_spec e).2 i j (Nat.zero_le _) hij hj

theorem _root_.JsonLib.Internal.Names.absent_complete {ks : Array String} {k : String} : ∀ {j : Nat} {h : j ≤ ks.size},
    (∀ i (hi : i < j), ks[i] ≠ k) → Internal.Names.absent ks k j h = true
  | 0, _, _ => rfl
  | j + 1, h, e => by
    simp only [Internal.Names.absent, Bool.and_eq_true, bne_iff_ne]
    exact ⟨e j (Nat.lt_succ_self j), Internal.Names.absent_complete fun i hi => e i (Nat.lt_succ_of_lt hi)⟩

theorem _root_.JsonLib.Internal.Names.distinctPairs_complete {ks : Array String} : ∀ {n : Nat} {h : n ≤ ks.size},
    (∀ i j (hij : i < j) (hj : j < n), ks[i] ≠ ks[j]) → Internal.Names.distinctPairs ks n h = true
  | 0, _, _ => rfl
  | n + 1, h, e => by
    simp only [Internal.Names.distinctPairs, Bool.and_eq_true]
    exact ⟨Internal.Names.absent_complete fun i hi => e i n hi (Nat.lt_succ_self n),
      Internal.Names.distinctPairs_complete fun i j hij hj => e i j hij (Nat.lt_succ_of_lt hj)⟩

theorem _root_.JsonLib.Internal.Names.distinctFrom_complete {ks : Array String} {i : Nat} {seen : Std.TreeSet String}
    (h1 : ∀ j (_ : i ≤ j) (hj : j < ks.size), ks[j] ∉ seen)
    (h2 : ∀ j k (_ : i ≤ j) (hjk : j < k) (hk : k < ks.size), ks[j] ≠ ks[k]) :
    Internal.Names.distinctFrom id ks i seen = true := by
  fun_induction Internal.Names.distinctFrom id ks i seen with
  | case1 i seen h found seen' heq ih =>
    obtain rfl : found = seen.contains (id ks[i]) := by
      rw [← Std.TreeSet.containsThenInsert_fst (k := id ks[i]), heq]
    obtain rfl : seen' = seen.insert (id ks[i]) := by
      rw [← Std.TreeSet.containsThenInsert_snd (k := id ks[i]), heq]
    rw [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · have := h1 i (Nat.le_refl i) h
      rw [← Std.TreeSet.contains_iff_mem] at this
      exact Bool.eq_false_iff.2 this
    · refine ih (fun j hi hj => ?_) fun j k hi hjk hk => h2 j k (by omega) hjk hk
      rw [Std.TreeSet.mem_insert]
      have := h1 j (by omega) hj
      have := h2 i j (Nat.le_refl i) hi hj
      simp_all
  | case2 => rfl

theorem _root_.JsonLib.Internal.Names.distinctKeys_iff {ks : Array String} : Internal.Names.distinctKeys ks = true ↔ ks.toList.Nodup := by
  refine ⟨Internal.Names.distinctKeys_spec, fun h => ?_⟩
  have h : ∀ i j (hij : i < j) (hj : j < ks.size), ks[i] ≠ ks[j] := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at h
    intro i j hij hj
    exact h i j (by simpa using Nat.lt_trans hij hj) (by simpa using hj) hij
  unfold Internal.Names.distinctKeys
  split
  · exact Internal.Names.distinctPairs_complete h
  · rw [Bool.or_eq_true]
    exact .inr (Internal.Names.distinctFrom_complete (fun _ _ _ => by simp) fun j k _ => h j k)

/-- The names as `Names`, if they are distinct. -/
@[inline] def ofKeys? (ks : Array String) : Option Names :=
  if h : Internal.Names.distinctKeys ks = true then some ⟨ks, Internal.Names.distinctKeys_spec h⟩ else none

/-- The same, and if `ks` are the names of `guess`, then `guess` itself: to compare two arrays is faster than
to compare all pairs, and objects with the same names then share them. -/
@[inline] def _root_.JsonLib.Internal.Names.ofKeysLike? (guess : Names) (ks : Array String) : Option Names :=
  if guess.keys == ks then some guess else ofKeys? ks

instance : Inhabited Names := ⟨⟨#[], by simp⟩⟩

end Names

namespace Internal

set_option linter.missingDocs false

/-- Keep one of the members with equal names, the first or the last, at the place of the first. -/
def selectMembers (last : Bool) (ks : Array String) (vs : Array Json) : Array String × Array Json :=
  let (ks, vs, _) := (ks.zip vs).foldl (init := (#[], #[], ({} : Std.TreeMap String Nat)))
    fun (ks, vs, at_) (k, v) => match at_[k]? with
      | none =>
        let i := ks.size                                          -- before `push`, so that `ks` is not copied
        (ks.push k, vs.push v, at_.insert k i)
      | some i => (ks, if last then vs.set! i v else vs, at_)
  (ks, vs)

/-- One step of `selectMembers`. -/
def selectStep (last : Bool) :
    Array String × Array Json × Std.TreeMap String Nat → String × Json →
      Array String × Array Json × Std.TreeMap String Nat :=
  fun (ks, vs, at_) (k, v) => match at_[k]? with
    | none => (ks.push k, vs.push v, at_.insert k ks.size)
    | some i => (ks, if last then vs.set! i v else vs, at_)

theorem selectMembers_eq (last : Bool) (ks : Array String) (vs : Array Json) :
    selectMembers last ks vs =
      (((ks.toList.zip vs.toList).foldl (selectStep last) (#[], #[], {})).1,
        ((ks.toList.zip vs.toList).foldl (selectStep last) (#[], #[], {})).2.1) := by
  unfold selectMembers
  rw [← Array.foldl_toList, Array.toList_zip]
  rfl

/-! ## The same with one search tree of numbers

The tree has the places of the hash values. The names are compared only if their hash values are equal. If two different names have the
same, it is done again with a tree of the names, so no choice of names makes this quadratic. -/

/-- The first name from `i` on whose value of `f` occurs before, or `ks.size`, and the places of the values before it. -/
@[specialize] def firstRepeated {α : Type} [Ord α] (f : String → α) (ks : @& Array String) (i : Nat) (places : Std.TreeMap α Nat) :
    Nat × Std.TreeMap α Nat :=
  if h : i < ks.size then
    match places.containsThenInsertIfNew (f ks[i]) i with
    | (true, places) => (i, places)
    | (false, places) => firstRepeated f ks (i + 1) places
  else (ks.size, places)
termination_by ks.size - i

/-- The members from `i` on are put after those in `ks'` and `vs'`, each name once. `places` has the place in `ks'` of each value of
`f`. `none` if two different names have the same value of `f`. -/
@[specialize] def selectFrom {α : Type} [Ord α] (f : String → α) (last : Bool) (ks : @& Array String) (vs : @& Array Json) (i : Nat)
    (ks' : Array String) (vs' : Array Json) (places : Std.TreeMap α Nat) : Option (Array String × Array Json) :=
  if h : i < ks.size ∧ i < vs.size then
    let k := ks[i]
    let n := ks'.size                                             -- before `push`, so that `ks'` is not copied
    match places.getThenInsertIfNew? (f k) n with
    | (none, places) => selectFrom f last ks vs (i + 1) (ks'.push k) (vs'.push vs[i]) places
    | (some j, places) =>
      if ks'.getD j "" == k then selectFrom f last ks vs (i + 1) ks' (if last then vs'.set! j vs[i] else vs') places
      else none
  else some (ks', vs')
termination_by ks.size - i

/-- `selectMembers` with the tree of the values of `f`. -/
@[inline] def selectBy {α : Type} [Ord α] (f : String → α) (last : Bool) (ks : Array String) (vs : Array Json) :
    Option (Array String × Array Json) :=
  let (i, places) := firstRepeated f ks 0 {}
  if i = ks.size then some (ks, vs) else selectFrom f last ks vs i (ks.extract 0 i) (vs.extract 0 i) places

def selectMembersFast (last : Bool) (ks : Array String) (vs : Array Json) : Array String × Array Json :=
  if ks.size = vs.size then
    if 16 < ks.size && Internal.Names.hashesDistinct ks then (ks, vs) else
    match selectBy Internal.Names.hashOf last ks vs with
    | some r => r
    | none => (selectBy id last ks vs).getD (#[], #[])
  else selectMembers last ks vs

/-- `places` has the place of the value of `f` for each of the names, and these values are distinct. -/
def Places {α : Type} [Ord α] (f : String → α) (ks : Array String) (places : Std.TreeMap α Nat) : Prop :=
  ∀ a i, places[a]? = some i ↔ ks[i]?.map f = some a

section
variable {α : Type} [DecidableEq α] [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] {f : String → α} {last : Bool} {ks ks' : Array String}
  {vs vs' : Array Json} {places : Std.TreeMap α Nat} {i j : Nat}

theorem extract_succ {β : Type} {xs : Array β} (h : i < xs.size) : xs.extract 0 (i + 1) = (xs.extract 0 i).push xs[i] := by
  rw [Array.extract_succ_right (by omega) h]

omit [DecidableEq α] [Std.LawfulEqOrd α] in
theorem Places.empty : Places f #[] {} := fun a i => by simp

omit [DecidableEq α] [Std.TransOrd α] [Std.LawfulEqOrd α] in
theorem Places.inj (h : Places f ks places) {k : String} (hi : ks[i]? = some k) (hj : ks[j]? = some k) : i = j := by
  have h1 := (h (f k) i).2 (by rw [hi]; rfl)
  rw [(h (f k) j).2 (by rw [hj]; rfl)] at h1
  exact (Option.some.inj h1).symm

omit [DecidableEq α] [Std.TransOrd α] [Std.LawfulEqOrd α] in
theorem Places.nodup (h : Places f ks places) : ks.toList.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have := h.inj (i := i) (j := j) (k := ks.toList[i]) (by simp at hi ⊢) (by rw [e]; simp at hj ⊢)
  omega

omit [Std.TransOrd α] [Std.LawfulEqOrd α] in
/-- A new name. -/
theorem Places.push (h : Places f ks places) {k : String} (hk : places[f k]? = none) {places' : Std.TreeMap α Nat}
    (h' : ∀ a, places'[a]? = if f k = a then some ks.size else places[a]?) : Places f (ks.push k) places' := by
  intro a i
  rw [h', Array.getElem?_push]
  by_cases hi : i = ks.size
  · subst hi
    by_cases e : f k = a
    · simp [e]
    · have : places[a]? ≠ some ks.size := fun hp => by have := (h a _).1 hp; simp at this
      simp [e, this]
  · rw [ite_eq_right hi, ← h a i]
    by_cases e : f k = a
    · subst e; simp [hk, Ne.symm hi]
    · simp [e]

theorem getElem?_insertIfNew_of_none {a : α} (h : places[a]? = none) (n : Nat) (b : α) :
    (places.insertIfNew a n)[b]? = if a = b then some n else places[b]? := by
  have : a ∉ places := by rw [← Std.TreeMap.isSome_getElem?_iff_mem, h]; exact Bool.false_ne_true
  rw [Std.TreeMap.getElem?_insertIfNew]; simp [this]

omit [DecidableEq α] in
theorem getElem?_insertIfNew_of_some {a : α} (h : places[a]? = some j) (n : Nat) (b : α) :
    (places.insertIfNew a n)[b]? = places[b]? := by
  have : a ∈ places := by rw [← Std.TreeMap.isSome_getElem?_iff_mem, h]; rfl
  rw [Std.TreeMap.getElem?_insertIfNew]; simp [this]

theorem firstRepeated_spec (h : Places f (ks.extract 0 i) places) (hi : i ≤ ks.size) :
    (firstRepeated f ks i places).1 ≤ ks.size ∧
      Places f (ks.extract 0 (firstRepeated f ks i places).1) (firstRepeated f ks i places).2 := by
  fun_induction firstRepeated f ks i places with
  | case1 i places hlt places' e =>
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [Std.TreeMap.containsThenInsertIfNew_fst] at e1
    rw [Std.TreeMap.containsThenInsertIfNew_snd] at e2
    refine ⟨hi, fun a n => ?_⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (Std.TreeMap.isSome_getElem?_iff_mem.2 (Std.TreeMap.contains_iff_mem.1 e1))
    simp only at e2 ⊢
    rw [← e2, getElem?_insertIfNew_of_some hj]
    exact h a n
  | case2 i places hlt places' e ih =>
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [Std.TreeMap.containsThenInsertIfNew_fst] at e1
    rw [Std.TreeMap.containsThenInsertIfNew_snd] at e2
    have hn : places[f ks[i]]? = none := by
      apply Std.TreeMap.getElem?_eq_none; rw [← Std.TreeMap.contains_iff_mem]; simp only at e1; rw [e1]; exact Bool.false_ne_true
    refine ih ?_ hlt
    rw [extract_succ hlt]
    refine h.push hn fun a => ?_
    simp only at e2
    rw [← e2, getElem?_insertIfNew_of_none hn, Array.size_extract, Nat.min_eq_left hi, Nat.sub_zero]
  | case3 i places hlt =>
    have : i = ks.size := by omega
    exact ⟨Nat.le_refl _, this ▸ h⟩

/-! What the fold in `selectMembers` does. -/

theorem Places.step {s : Array String × Array Json × Std.TreeMap String Nat} (h : Places id s.1 s.2.2) (m : String × Json) :
    Places id (selectStep last s m).1 (selectStep last s m).2.2 := by
  obtain ⟨ks, vs, places⟩ := s
  obtain ⟨k, v⟩ := m
  unfold selectStep
  cases hk : places[k]? with
  | none =>
    simp only [hk]
    exact Places.push h (k := k) hk fun a => by simp [Std.TreeMap.getElem?_insert]
  | some i => simp only [hk]; exact h

theorem places_foldl (l : List (String × Json)) {s : Array String × Array Json × Std.TreeMap String Nat} (h : Places id s.1 s.2.2) :
    Places id (l.foldl (selectStep last) s).1 (l.foldl (selectStep last) s).2.2 := by
  induction l generalizing s with
  | nil => exact h
  | cons m l ih => exact ih (h.step m)

theorem selectMembers_nodup (last : Bool) (ks : Array String) (vs : Array Json) : (selectMembers last ks vs).1.toList.Nodup := by
  rw [selectMembers_eq]
  exact (places_foldl _ Places.empty).nodup

/-- Members with distinct names are kept. -/
theorem foldl_take (hl : ks.size = vs.size) (j : Nat) (hj : j ≤ ks.size)
    (hd : ∀ a b k, a < j → b < j → ks[a]? = some k → ks[b]? = some k → a = b) :
    ∃ places, Places id (ks.extract 0 j) places ∧
      ((ks.toList.zip vs.toList).take j).foldl (selectStep last) (#[], #[], {}) = (ks.extract 0 j, vs.extract 0 j, places) := by
  induction j with
  | zero => exact ⟨{}, by simpa using Places.empty, by simp⟩
  | succ j ih =>
    obtain ⟨places, hp, e⟩ := ih (by omega) fun a b k ha hb => hd a b k (by omega) (by omega)
    have hj' : j < vs.size := by omega
    have hn : places[ks[j]]? = none := by
      cases h : places[ks[j]]? with
      | none => rfl
      | some i =>
        have h := (hp _ _).1 h
        rw [Option.map_id, id, Array.getElem?_extract] at h
        split at h
        · next hi =>
          rw [Nat.zero_add] at h
          have := hd i j ks[j] (by omega) (by omega) h (Array.getElem?_eq_getElem _)
          omega
        · cases h
    refine ⟨places.insert ks[j] (ks.extract 0 j).size, ?_, ?_⟩
    · rw [extract_succ hj]
      exact hp.push (k := ks[j]) hn fun a => by simp [Std.TreeMap.getElem?_insert]
    · rw [List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, e, extract_succ hj,
        extract_succ hj']
      simp [selectStep, hn]

theorem selectMembers_of_distinct (hl : ks.size = vs.size)
    (hd : ∀ (a b : Nat) (k : String), ks[a]? = some k → ks[b]? = some k → a = b) : selectMembers last ks vs = (ks, vs) := by
  obtain ⟨places, _, e⟩ := foldl_take (last := last) hl ks.size (Nat.le_refl _) fun a b k _ _ => hd a b k
  rw [List.take_of_length_le (by simp; omega)] at e
  rw [selectMembers_eq, e, Array.extract_size, hl, Array.extract_size]

/-- `selectFrom` does what the fold does, if it returns something, and for `id` it does. -/
theorem selectFrom_spec {at_ : Std.TreeMap String Nat} (hl : ks.size = vs.size) (hp : Places f ks' places) (ha : Places id ks' at_) :
    (∀ r, selectFrom f last ks vs i ks' vs' places = some r →
      (((ks.toList.zip vs.toList).drop i).foldl (selectStep last) (ks', vs', at_)).1 = r.1 ∧
      (((ks.toList.zip vs.toList).drop i).foldl (selectStep last) (ks', vs', at_)).2.1 = r.2) ∧
    ((∀ k k', f k = f k' → k = k') → selectFrom f last ks vs i ks' vs' places ≠ none) := by
  have drop : ∀ i (h : i < ks.size ∧ i < vs.size),
      (ks.toList.zip vs.toList).drop i = (ks[i], vs[i]) :: (ks.toList.zip vs.toList).drop (i + 1) := by
    intro i h
    rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
  fun_induction selectFrom f last ks vs i ks' vs' places generalizing at_ with
  | case1 i ks' vs' places h k n places' e ih =>
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [Std.TreeMap.getThenInsertIfNew?_fst] at e1
    rw [Std.TreeMap.getThenInsertIfNew?_snd] at e2
    simp only at e1 e2
    have hn : at_[k]? = none := by
      cases hk : at_[k]? with
      | none => rfl
      | some j =>
        have := (ha _ _).1 hk
        rw [(hp (f k) j).2 (by simpa using congrArg (Option.map f) this)] at e1
        cases e1
    rw [drop i h, List.foldl_cons]
    have := ih (at_ := at_.insert k ks'.size) (hp.push e1 fun a => by rw [← e2, getElem?_insertIfNew_of_none e1])
      (ha.push (k := k) hn fun a => by simp [Std.TreeMap.getElem?_insert])
    simpa [selectStep, hn, k] using this
  | case2 i ks' vs' places h k n j places' e hj ih =>
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [Std.TreeMap.getThenInsertIfNew?_fst] at e1
    rw [Std.TreeMap.getThenInsertIfNew?_snd] at e2
    simp only at e1 e2
    have hk : ks'[j]? = some k := by
      have h1 := (hp _ _).1 e1
      cases hj' : ks'[j]? with
      | none => rw [hj'] at h1; cases h1
      | some x => rw [Array.getD_eq_getD_getElem?, hj'] at hj; exact congrArg some (eq_of_beq hj)
    have ha' : at_[k]? = some j := (ha k j).2 (by simpa using hk)
    rw [drop i h, List.foldl_cons]
    have := ih (at_ := at_) (fun a n => by rw [← e2, getElem?_insertIfNew_of_some e1]; exact hp a n) ha
    simpa [selectStep, ha', k] using this
  | case3 i ks' vs' places h k n j places' e hj =>
    have e1 := congrArg Prod.fst e
    rw [Std.TreeMap.getThenInsertIfNew?_fst] at e1
    refine ⟨fun r h => (nomatch h), fun hf => absurd ?_ hj⟩
    have h1 := (hp _ _).1 e1
    cases hj' : ks'[j]? with
    | none => rw [hj'] at h1; cases h1
    | some x =>
      rw [hj'] at h1
      rw [Array.getD_eq_getD_getElem?, hj', hf _ _ (Option.some.inj h1)]
      exact beq_self_eq_true _
  | case4 i ks' vs' places h =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    exact ⟨fun r h => by cases h; exact ⟨rfl, rfl⟩, fun _ h => by cases h⟩

theorem selectBy_spec (hl : ks.size = vs.size) : (∀ r, selectBy f last ks vs = some r → selectMembers last ks vs = r) ∧
    ((∀ k k', f k = f k' → k = k') → selectBy f last ks vs ≠ none) := by
  obtain ⟨hi, hp⟩ := firstRepeated_spec (f := f) (ks := ks) (i := 0) (places := {}) (by simpa using Places.empty) (Nat.zero_le _)
  unfold selectBy
  generalize firstRepeated f ks 0 {} = s at hi hp
  obtain ⟨i, places⟩ := s
  simp only at hi hp ⊢
  split
  · next e =>
    subst e
    rw [Array.extract_size] at hp
    exact ⟨fun r h => by cases h; exact selectMembers_of_distinct hl fun a b k => hp.inj, fun _ h => by cases h⟩
  · obtain ⟨at_, ha, e⟩ := foldl_take (last := last) hl i hi fun a b k h1 h2 h3 h4 =>
      hp.inj (k := k) (by rw [Array.getElem?_extract]; simpa [h1, Nat.min_eq_left hi] using h3)
        (by rw [Array.getElem?_extract]; simpa [h2, Nat.min_eq_left hi] using h4)
    obtain ⟨h1, h2⟩ := selectFrom_spec (last := last) (i := i) (vs' := vs.extract 0 i) hl hp ha
    refine ⟨fun r h => ?_, h2⟩
    have := h1 r h
    rw [← e, ← List.foldl_append, List.take_append_drop] at this
    rw [selectMembers_eq, this.1, this.2]

end

@[csimp] theorem selectMembers_fast : @selectMembers = @selectMembersFast := by
  funext last ks vs
  unfold selectMembersFast
  split
  · next hl =>
    split
    · next h =>
      rw [Bool.and_eq_true] at h
      refine selectMembers_of_distinct hl fun a b k ha hb => ?_
      obtain ⟨ha', rfl⟩ := Array.getElem?_eq_some_iff.1 ha
      obtain ⟨hb', e⟩ := Array.getElem?_eq_some_iff.1 hb
      have hd := Internal.Names.hashesDistinct_spec h.2
      rcases Nat.lt_trichotomy a b with hab | hab | hab
      · exact absurd (congrArg Internal.Names.hashOf e.symm) (hd a b hab hb')
      · exact hab
      · exact absurd (congrArg Internal.Names.hashOf e) (hd b a hab ha')
    split
    · next r h => exact (selectBy_spec hl).1 r h
    · cases h : selectBy id last ks vs with
      | none => exact absurd h ((selectBy_spec hl).2 fun _ _ h => h)
      | some r => exact (selectBy_spec hl).1 r h
  · rfl

end Internal

end JsonLib
