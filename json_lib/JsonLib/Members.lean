/-
# The members of an object, and `for`

`Doc.Node.members?` gives each name once, with the value that the option for repeated names chooses, as `get?` does.
`for x in n do` goes through the elements of an array without making an array of them.
-/
module

public import Std.Data.TreeMap
public import JsonLib.Doc
-- For the `csimp` theorem `str?_checked`: the names that `Distinct.put` takes with `str?` are then not checked for UTF-8 again.
public import JsonLib.Internal.Checked
public import JsonLib.Names

@[expose] public section

namespace JsonLib

namespace Internal

set_option linter.missingDocs false

/-- The members so far, and the place of each name among them. -/
structure Distinct (d : Doc) where
  /-- the place of each name -/
  places : Std.TreeMap String Nat := {}
  /-- the members -/
  list : Array (String × d.Node) := #[]

/-- Take the member with the nodes `k` and `v`. A repeated name stays at its first place; the option decides which value it
has. -/
@[inline] def Distinct.put {d : Doc} : Distinct d → (k v : d.Node) → Except d.Error (Distinct d)
  | ⟨places, list⟩, k, v =>
    match k.str? with
    | .error e => .error e
    | .ok s =>
      match places[s]? with
      | none => let i := list.size; .ok ⟨places.insert s i, list.push (s, v)⟩
      | some i =>
        match k.choose (if h : i < list.size then list[i].2.slot else 0) v with
        | .ok p => .ok ⟨places, list.setIfInBounds i (s, Internal.node d p)⟩
        | .error e => .error e

/-- The result of one round of a loop, where the errors are also the early ends. -/
@[inline] def stepOf {ε β : Type} : Except ε (ForInStep β) → Except (Except ε β) β
  | .ok (.yield x) => .ok x
  | .ok (.done x) => .error (.ok x)
  | .error e => .error (.error e)

/-- The result of the loop. -/
@[inline] def resultOf {ε β : Type} : Except (Except ε β) β → Except ε β
  | .ok x => .ok x
  | .error r => r

end Internal

namespace Doc.Node

variable {d : Doc}

/-- The members of an object, each name once, in the order in which the names occur first. The option for repeated names
chooses the value, as for `get?`. A name with a lone surrogate is an error, unless the option is to replace it.
(`allMembers?` gives all members as they stand in the text.) -/
def members? (n : d.Node) : Except d.Error (Array (String × d.Node)) :=
  match n.foldMembers Internal.Distinct.put ({} : Internal.Distinct d) with
  | .ok ms => .ok ms.list
  | .error e => .error e

/-- `for x in n do` goes through the elements of an array, in `Except d.Error`; an error if `n` is no array. For the members
of an object write `for (name, x) in ← n.members? do`. -/
@[always_inline] instance : ForIn (Except d.Error) d.Node d.Node where
  forIn n x f :=
    if n.code = Internal.kArray then
      Internal.resultOf (foldFrom d.packed (fun x p => Internal.stepOf (f (Internal.node d p) x)) (n.slot + 1) n.entriesInside x)
    else n.wrongType "array"

end Doc.Node

namespace Internal

set_option linter.missingDocs false

/-! ## `members?` as it is compiled

The names are read first; if they are distinct, as they mostly are, the members are the result as they stand, without a search tree.
Otherwise the search tree is made from the names already read. -/

/-- `Distinct.put` with the name `s` of `k` already read. -/
@[inline] def Distinct.putName {d : Doc} : Distinct d → (s : String) → (k v : d.Node) → Except d.Error (Distinct d)
  | ⟨places, list⟩, s, k, v =>
    match places[s]? with
    | none => let i := list.size; .ok ⟨places.insert s i, list.push (s, v)⟩
    | some i =>
      match k.choose (if h : i < list.size then list[i].2.slot else 0) v with
      | .ok p => .ok ⟨places, list.setIfInBounds i (s, Internal.node d p)⟩
      | .error e => .error e

/-- The names read so far, and the members with them. -/
@[inline] def collectMember {d : Doc} (acc : Array String × Array (String × d.Node)) (k v : d.Node) :
    Except d.Error (Array String × Array (String × d.Node)) :=
  match k.str? with
  | .ok s => .ok (acc.1.push s, acc.2.push (s, v))
  | .error e => .error e

/-- Distinct names, for certain; `false` says nothing. All pairs for few names, else a table of hash values. -/
@[inline] def surelyDistinct (ks : Array String) : Bool :=
  if _ : ks.size ≤ 16 then Names.distinctPairs ks ks.size (Nat.le_refl _) else Names.hashesDistinct ks

theorem surelyDistinct_spec {ks : Array String} (h : surelyDistinct ks = true) : ks.toList.Nodup := by
  apply Names.distinctKeys_spec
  unfold surelyDistinct at h
  unfold Names.distinctKeys
  split at h
  · next hs => rw [ite_eq_left hs]; exact h
  · next hs => rw [ite_eq_right hs, h]; rfl

/-- The entries of the names of the members from entry `p` on, as `foldMembersFrom` goes through them. -/
def memberSlots (t : Array Nat) (p left : Nat) : List Nat :=
  if 0 < left then
    if p < t.size then p :: memberSlots t (p + 1 + sizeAt t (p + 1)) (left - 1 - sizeAt t (p + 1)) else []
  else []
termination_by t.size - p

theorem foldMembersFrom_foldlM {β ε : Type} {t : Array Nat} {f : β → Nat → Except ε β} :
    ∀ {p left : Nat} {x : β}, Doc.Node.foldMembersFrom t f p left x = (memberSlots t p left).foldlM f x := by
  intro p
  generalize hn : t.size - p = n
  induction n using Nat.strongRecOn generalizing p with
  | _ n ih =>
    intro left x
    rw [Doc.Node.foldMembersFrom, memberSlots]
    by_cases h : 0 < left
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases hp : p < t.size
      · rw [dite_eq_left hp, ite_eq_left hp, List.foldlM_cons]
        cases f x p with
        | ok x' => exact ih (t.size - (p + 1 + sizeAt t (p + 1))) (by omega) rfl
        | error e => rfl
      · rw [dite_eq_right hp, ite_eq_right hp]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl

variable {d : Doc}

theorem Distinct.put_eq {dist : Distinct d} {k v : d.Node} {s : String} (h : k.str? = .ok s) :
    dist.put k v = dist.putName s k v := by
  cases dist
  simp only [Distinct.put, Distinct.putName, h]

/-- The members collected, with the names read once, give the search tree that `members?` makes. -/
theorem collect_put (ps : List Nat) : ∀ (acc R : Array String × Array (String × d.Node)),
    ps.foldlM (fun acc p => collectMember acc (node d p) (node d (p + 1))) acc = .ok R →
    ∃ ms : List (String × d.Node), R.1.toList = acc.1.toList ++ ms.map Prod.fst ∧ R.2.toList = acc.2.toList ++ ms ∧
      ∀ dist : Distinct d, ps.foldlM (fun dist p => dist.put (node d p) (node d (p + 1))) dist =
        ms.foldlM (fun dist m => dist.putName m.1 (node d (m.2.slot - 1)) m.2) dist := by
  induction ps with
  | nil =>
    intro acc R h
    cases h
    exact ⟨[], by simp, by simp, fun _ => rfl⟩
  | cons p ps ih =>
    intro acc R h
    rw [List.foldlM_cons] at h
    unfold collectMember at h
    cases hs : (node d p).str? with
    | error e => rw [hs] at h; cases h
    | ok s =>
      rw [hs] at h
      obtain ⟨ms, h1, h2, h3⟩ := ih _ R h
      refine ⟨(s, node d (p + 1)) :: ms, by simp [h1], by simp [h2], fun dist => ?_⟩
      rw [List.foldlM_cons, List.foldlM_cons, Distinct.put_eq hs]
      simp only [node_slot, Nat.add_sub_cancel]
      congr 1
      funext dist'
      exact h3 dist'

/-- Members with distinct names, put one after the other: no search finds an earlier one. -/
theorem putName_distinct (ms : List (String × d.Node)) : ∀ dist : Distinct d,
    (dist.list.toList.map Prod.fst ++ ms.map Prod.fst).Nodup →
    (∀ s, dist.places[s]? = none ↔ s ∉ dist.list.toList.map Prod.fst) →
    ∃ D : Distinct d, ms.foldlM (fun dist m => dist.putName m.1 (node d (m.2.slot - 1)) m.2) dist = .ok D ∧
      D.list.toList = dist.list.toList ++ ms := by
  induction ms with
  | nil => intro dist _ _; exact ⟨dist, rfl, by simp⟩
  | cons m ms ih =>
    intro ⟨places, list⟩ hn hp
    have hm : m.1 ∉ list.toList.map Prod.fst := by
      intro h
      simp only [List.map_cons] at hn
      exact (List.nodup_append.1 hn).2.2 _ h _ (List.mem_cons_self ..) rfl
    have e : places[m.1]? = none := (hp m.1).2 hm
    rw [List.foldlM_cons]
    simp only [Distinct.putName, e]
    obtain ⟨D, h1, h2⟩ := ih ⟨places.insert m.1 list.size, list.push (m.1, m.2)⟩ (by simpa using hn) (fun s => by
      rw [Std.TreeMap.getElem?_insert]
      by_cases q : m.1 = s
      · subst q; simp
      · have : compare m.1 s ≠ .eq := fun c => q (Std.LawfulEqCmp.compare_eq_iff_eq.1 c)
        rw [ite_eq_right this, hp s]
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · intro h h'; rcases h' with h' | h'
          · exact h h'
          · exact q h'.symm
        · intro h h'; exact h (.inl h'))
    exact ⟨D, h1, by rw [h2]; simp⟩


/-- `Distinct.putName` for few names: the place of a name is found by a scan of the names so far, without a search tree. -/
@[inline] def scanPut {d : Doc} (acc : Array String × Array (String × d.Node)) (s : String) (k v : d.Node) :
    Except d.Error (Array String × Array (String × d.Node)) :=
  match acc.1.findIdx? (· == s) with
  | none => .ok (acc.1.push s, acc.2.push (s, v))
  | some i =>
    match k.choose (if h : i < acc.2.size then acc.2[i].2.slot else 0) v with
    | .ok p => .ok (acc.1, acc.2.setIfInBounds i (s, Internal.node d p))
    | .error e => .error e

/-- `scanPut` with the name of `k` read. -/
@[inline] def scanMember {d : Doc} (acc : Array String × Array (String × d.Node)) (k v : d.Node) :
    Except d.Error (Array String × Array (String × d.Node)) :=
  match k.str? with
  | .ok s => scanPut acc s k v
  | .error e => .error e

/-- The scan finds each name where the search tree finds it. -/
theorem scanMember_eq (ps : List Nat) : ∀ (dist : Distinct d) (S : Array String × Array (String × d.Node)),
    (∀ s, dist.places[s]? = S.1.findIdx? (· == s)) → S.1.size = S.2.size → S.2 = dist.list →
    (match ps.foldlM (fun dist p => dist.put (node d p) (node d (p + 1))) dist with
      | .ok D => .ok D.list | .error e => .error e) =
    (match ps.foldlM (fun S p => scanMember S (node d p) (node d (p + 1))) S with
      | .ok S => (.ok S.2 : Except d.Error (Array (String × d.Node))) | .error e => .error e) := by
  induction ps with
  | nil => intro ⟨_, _⟩ ⟨_, list'⟩ _ _ h; simp only at h; subst list'; rfl
  | cons q ps ih =>
    intro ⟨places, list⟩ ⟨names, list'⟩ hp hs hl
    simp only at hp hs hl
    subst list'
    rw [List.foldlM_cons, List.foldlM_cons]
    cases hk : (node d q).str? with
    | error e => simp only [Distinct.put, scanMember, hk]; rfl
    | ok m =>
      rw [Distinct.put_eq hk]
      simp only [Distinct.putName, scanMember, scanPut, hk, ← hp m]
      cases e : places[m]? with
      | none =>
        apply ih
        · intro s
          simp only
          rw [Std.TreeMap.getElem?_insert, Array.findIdx?_push, ← hp s]
          by_cases q : m = s
          · subst q; simp [e, hs]
          · have : compare m s ≠ .eq := fun c => q (Std.LawfulEqCmp.compare_eq_iff_eq.1 c)
            rw [ite_eq_right this]
            simp [q]
        · simp [hs]
        · rfl
      | some i =>
        simp only
        cases (node d q).choose (if h : i < list.size then list[i].2.slot else 0) (node d (q + 1)) with
        | error => rfl
        | ok p => exact ih _ _ hp (by simp [hs]) rfl

end Internal

namespace Doc.Node

variable {d : Doc}

open Internal in
/-- `members?`, as it is compiled: the names are read first, and if they are distinct, as they mostly are, no search tree is
made. Otherwise it is made from the names already read. -/
def _root_.JsonLib.Internal.membersFast? (n : d.Node) : Except d.Error (Array (String × d.Node)) :=
  if n.code = kObject ∧ n.entriesInside = 0 then .ok #[] else
  if n.code = kObject ∧ n.entriesInside ≤ 32 then
    match n.foldMembers scanMember (#[], #[]) with
    | .ok S => .ok S.2
    | .error e => .error e
  else
  match n.foldMembers collectMember (#[], #[]) with
  | .ok R =>
    if surelyDistinct R.1 then .ok R.2
    else
      match R.2.foldlM (fun dist m => dist.putName m.1 (Internal.node d (m.2.slot - 1)) m.2) ({} : Distinct d) with
      | .ok r => .ok r.list
      | .error e => .error e
  | .error _ => n.members?

open Internal in
@[csimp] theorem _root_.JsonLib.Internal.members?_fast : @members? = @membersFast? := by
  funext d n
  unfold membersFast?
  by_cases h0 : n.code = kObject ∧ n.entriesInside = 0
  · rw [ite_eq_left h0]
    unfold members? foldMembers
    rw [ite_eq_left h0.1, foldMembersFrom_foldlM, h0.2, memberSlots, ite_eq_right (Nat.lt_irrefl 0)]
    rfl
  rw [ite_eq_right h0]
  by_cases he : n.code = kObject ∧ n.entriesInside ≤ 32
  · rw [ite_eq_left he]
    unfold members? foldMembers
    rw [ite_eq_left he.1, ite_eq_left he.1, foldMembersFrom_foldlM, foldMembersFrom_foldlM]
    exact scanMember_eq _ {} (#[], #[]) (fun s => by simp) rfl rfl
  rw [ite_eq_right he]
  cases hf : n.foldMembers collectMember (#[], #[]) with
  | error => rfl
  | ok R =>
    simp only
    have hc : n.code = kObject := by
      unfold foldMembers at hf
      split at hf
      · assumption
      · simp [wrongType, fail] at hf
    unfold foldMembers at hf
    rw [ite_eq_left hc, foldMembersFrom_foldlM] at hf
    obtain ⟨ms, h1, h2, h3⟩ := collect_put _ _ _ hf
    simp only [List.nil_append] at h1 h2
    unfold members? foldMembers
    rw [ite_eq_left hc, foldMembersFrom_foldlM, h3]
    by_cases hd : surelyDistinct R.1 = true
    · rw [ite_eq_left hd]
      have hn := surelyDistinct_spec hd
      rw [h1] at hn
      obtain ⟨D, e1, e2⟩ := putName_distinct ms {} (by simpa using hn) (fun s => by simp)
      rw [e1]
      simp only [List.nil_append] at e2
      exact congrArg Except.ok (Array.toList_inj.1 (e2.trans h2.symm))
    · rw [ite_eq_right hd, ← Array.foldlM_toList, h2]

end Doc.Node

end JsonLib
