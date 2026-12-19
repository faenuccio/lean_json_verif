/-
# The parts of derived readers

What `deriving FromJson` composes. A structure is read in one pass over the members: `Doc.Node.entries` keeps for each
name the entry of the value that the option for repeated names chooses. A constructor with arguments is an object with
one name, one without arguments is a string: `Doc.Node.variant`.
-/
module

public import JsonLib.FromJson
public meta import JsonLib.Internal.Tag

@[expose] public section

namespace JsonLib.Doc

open Internal

variable {d : Doc}

namespace Node

/-- The first place from `i` on where `names` has the string or name `k`; `names.size` if there is none. -/
@[json_internal] def place (k : d.Node) (names : @& Array String) (i : Nat := 0) : Nat :=
  if h : i < names.size then
    if k.isString names[i] then i else k.place names (i + 1)
  else names.size

/-- A string or name as errors show it: lone surrogates as U+FFFD. -/
@[json_internal] def display (k : d.Node) : String := (string? d.bytes true (k.start + 1).toUSize k.second).getD ""

/-- For each of the `names` the entry of the value of the member with this name, 0 if there is none. Of repeated names
the option decides. A member with another name is the error `unknown`, or is ignored. -/
@[json_internal, inline] def entries (n : d.Node) (names : Array String) (unknown : Option (String → DecodeError.Kind)) :
    Except d.Error (Array Nat) :=
  n.foldMembers (fun s k v =>
    let i := k.place names
    if h : i < s.size then
      match k.choose s[i] v with
      | .ok p => .ok (s.set i p h)
      | .error e => .error e
    else match unknown with
      | some f => k.fail (f k.display)
      | none => .ok s) (Array.replicate names.size 0)

/-! ## Members in the order of the fields

Mostly the members come in the order of the fields. So the compiled program looks for a name first after the field found last, then
at this field and before it, and so on outwards. This gives the same place if the names are distinct. -/

/-- The place of `k` in `names`, if it is not one of those from `lo` up to but not including `hi`; `names.size` if there is none. Looks
at `hi`, then at `lo - 1`, then further outwards. -/
@[json_internal] def placeNear (k : d.Node) (names : @& Array String) (lo hi : Nat) : Nat :=
  if h : hi < names.size then
    if k.isString names[hi] then hi
    else if h' : 0 < lo ∧ lo ≤ hi then
      if k.isString (names[lo - 1]'(by omega)) then lo - 1 else k.placeNear names (lo - 1) (hi + 1)
    else k.placeNear names 0 (hi + 1)
  else if h' : 0 < lo ∧ lo ≤ names.size then
    if k.isString (names[lo - 1]'(by omega)) then lo - 1 else k.placeNear names (lo - 1) hi
  else names.size
termination_by lo + (names.size - hi)

/-! ## The length first

A name without escapes is compared in place: its length first, then its bytes. The compiled program computes where it begins and its
length once for each member, not once for each name that it is compared with. -/

/-- `k.isString s` for a name without escapes of `l` bytes at `a`. -/
@[json_internal, inline] def isAt (a : USize) (l : Nat) (s : @& String) : Bool := l == s.utf8ByteSize && equalFrom d.bytes a s 0

@[json_internal] theorem isString_eq_isAt {k : d.Node} {s : String} (h : k.second % 2 = 0) :
    k.isString s = isAt (d := d) (k.start + 1).toUSize (k.second / 2 - 1 - (k.start + 1).toUSize.toNat) s := by
  unfold isString stringIs isAt
  rw [ite_eq_left h]

/-- `place` for a name without escapes of `l` bytes at `a`. -/
@[json_internal] def placeAt (names : @& Array String) (a : USize) (l : Nat) (i : Nat) : Nat :=
  if h : i < names.size then
    if isAt (d := d) a l names[i] then i else placeAt names a l (i + 1)
  else names.size

/-- `place` from `i` on, with the length first if `k` has no escapes. It is compiled before `place_fast`, so that it calls the `place`
from before for escapes, not `placeFast`, which calls this function. -/
@[json_internal] def placeLen (k : d.Node) (names : @& Array String) (i : Nat) : Nat :=
  if k.second % 2 = 0 then placeAt (d := d) names (k.start + 1).toUSize (k.second / 2 - 1 - (k.start + 1).toUSize.toNat) i
  else k.place names i

/-- `place`, as it is compiled: the field at `i` as before, which is mostly the right one, and only then the others length first. -/
@[json_internal] def placeFast (k : d.Node) (names : @& Array String) (i : Nat := 0) : Nat :=
  if h : i < names.size then
    if k.isString names[i] then i else k.placeLen names (i + 1)
  else names.size

@[json_internal] theorem placeAt_eq {k : d.Node} {names : Array String} {a : USize} {l : Nat} (hk : ∀ s, k.isString s = isAt (d := d) a l s) (i : Nat) :
    placeAt (d := d) names a l i = k.place names i := by
  fun_induction place k names i <;> rw [placeAt] <;> simp_all <;> (intros; omega)

@[json_internal] theorem placeLen_eq {k : d.Node} {names : Array String} (i : Nat) : k.placeLen names i = k.place names i := by
  unfold placeLen
  split
  · next h => exact placeAt_eq (fun _ => isString_eq_isAt h) i
  · rfl

@[json_internal, csimp] theorem place_fast : @place = @placeFast := by
  funext d k names i
  unfold placeFast
  rw [place, placeLen_eq]

/-- `placeNear` for a name without escapes of `l` bytes at `a`. -/
@[json_internal] def placeNearAt (names : @& Array String) (a : USize) (l : Nat) (lo hi : Nat) : Nat :=
  if h : hi < names.size then
    if isAt (d := d) a l names[hi] then hi
    else if h' : 0 < lo ∧ lo ≤ hi then
      if isAt (d := d) a l (names[lo - 1]'(by omega)) then lo - 1 else placeNearAt names a l (lo - 1) (hi + 1)
    else placeNearAt names a l 0 (hi + 1)
  else if h' : 0 < lo ∧ lo ≤ names.size then
    if isAt (d := d) a l (names[lo - 1]'(by omega)) then lo - 1 else placeNearAt names a l (lo - 1) hi
  else names.size
termination_by lo + (names.size - hi)

/-- `placeNear`, with the length first if `k` has no escapes. As for `placeLen`, it is compiled before `placeNear_fast`. -/
@[json_internal] def placeNearLen (k : d.Node) (names : @& Array String) (lo hi : Nat) : Nat :=
  if k.second % 2 = 0 then placeNearAt (d := d) names (k.start + 1).toUSize (k.second / 2 - 1 - (k.start + 1).toUSize.toNat) lo hi
  else k.placeNear names lo hi

/-- `placeNear`, as it is compiled: the field at `hi` as before, and only then the others, length first if `k` has no escapes. -/
@[json_internal] def placeNearFast (k : d.Node) (names : @& Array String) (lo hi : Nat) : Nat :=
  if h : hi < names.size then
    if k.isString names[hi] then hi
    else if k.second % 2 = 0 then
      placeNearAt (d := d) names (k.start + 1).toUSize (k.second / 2 - 1 - (k.start + 1).toUSize.toNat) lo hi
    else if h' : 0 < lo ∧ lo ≤ hi then
      if k.isString (names[lo - 1]'(by omega)) then lo - 1 else k.placeNear names (lo - 1) (hi + 1)
    else k.placeNear names 0 (hi + 1)
  else k.placeNearLen names lo hi

@[json_internal] theorem placeNearAt_eq {k : d.Node} {names : Array String} {a : USize} {l : Nat} (hk : ∀ s, k.isString s = isAt (d := d) a l s)
    (lo hi : Nat) : placeNearAt (d := d) names a l lo hi = k.placeNear names lo hi := by
  fun_induction placeNear k names lo hi <;> rw [placeNearAt] <;> simp_all <;> first | (intros; omega) | grind

@[json_internal] theorem placeNearLen_eq {k : d.Node} {names : Array String} (lo hi : Nat) : k.placeNearLen names lo hi = k.placeNear names lo hi := by
  unfold placeNearLen
  split
  · next h => exact placeNearAt_eq (fun _ => isString_eq_isAt h) lo hi
  · rfl

@[json_internal, csimp] theorem placeNear_fast : @placeNear = @placeNearFast := by
  funext d k names lo hi
  unfold placeNearFast
  rw [placeNearLen_eq]
  split
  · next h =>
    split
    · next h' => rw [placeNear, dite_eq_left h, ite_eq_left h']
    · next h' =>
      split
      · next he => exact (placeNearAt_eq (fun _ => isString_eq_isAt he) lo hi).symm
      · rw [placeNear, dite_eq_left h, ite_eq_right h']
  · rfl

/-- `place`, but first the name at `j - 1`, where the member before was found: an object that repeats a name costs one comparison for
each repeat, not a search. -/
@[json_internal] def placeAgain (k : d.Node) (names : @& Array String) (j : Nat) : Nat :=
  if h : 0 < j ∧ j ≤ names.size then
    if k.isString (names[j - 1]'(by omega)) then j - 1 else k.place names
  else k.place names

/-- No name is there twice. This takes time for the square of the number of names. It is not inlined, so that in a derived reader, where `names`
is a constant of the program, the result is one too. A function that gets `names` as an argument must not call it. -/
@[json_internal, noinline] def distinctNames (names : Array String) : Bool := decide names.toList.Nodup

/-- The loop of `entries`, from the entry `p` on, with `left` entries still to come. If `near`, the search for the
next name begins at `j`. -/
@[json_internal] def entriesFrom (d : Doc) (names : @& Array String) (unknown : @& Option (String → DecodeError.Kind)) (near : Bool) (p left j : Nat)
    (s : Array Nat) : Except d.Error (Array Nat) :=
  if 0 < left then
    let size := sizeAt d.packed (p + 1)
    if _ : p < d.packed.size then
      let k := Internal.node d p
      let i := if near then k.placeNear names j j else k.placeAgain names j
      if h : i < s.size then
        match k.choose s[i] (Internal.node d (p + 1)) with
        | .ok v => entriesFrom d names unknown near (p + 1 + size) (left - 1 - size) (i + 1) (s.set i v h)
        | .error e => .error e
      else match unknown with
        | some f => k.fail (f k.display)
        | none => entriesFrom d names unknown near (p + 1 + size) (left - 1 - size) j s
    else .ok s
  else .ok s
termination_by d.packed.size - p

/-- `entries` with this loop, which begins with `s`. The compiled program takes it when there is an error. -/
@[json_internal, noinline] def entriesSlow (n : d.Node) (names : @& Array String) (unknown : Option (String → DecodeError.Kind)) (near : Bool)
    (s : Array Nat) : Except d.Error (Array Nat) :=
  if n.code = kObject then
    entriesFrom d names unknown near (n.slot + 1) n.entriesInside 0 s
  else n.wrongType "object"

@[json_internal] theorem equalFrom_unique {a : ByteArray} {i : USize} {s t : String} {j : Nat} (hs : equalFrom a i s j) (ht : equalFrom a i t j)
    (h : s.utf8ByteSize = t.utf8ByteSize) : ∀ m (h1 : m < s.utf8ByteSize) (h2 : m < t.utf8ByteSize), j ≤ m →
      s.getUTF8Byte ⟨m⟩ h1 = t.getUTF8Byte ⟨m⟩ h2 := by
  fun_induction equalFrom a i s j with
  | case1 i j hj ih =>
    rw [equalFrom, dite_eq_left (by omega)] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hs ht
    intro m h1 h2 hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm
    · exact hs.1.symm.trans ht.1
    · exact ih hs.2 ht.2 m h1 h2 hm
  | case2 i j hj => intro m h1 _ hm; omega

/-- A node is one string at most. -/
theorem isString_unique {k : d.Node} {s t : String} (hs : k.isString s) (ht : k.isString t) : s = t := by
  unfold isString stringIs at hs ht
  split at hs
  · next h =>
    rw [ite_eq_left h] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hs ht
    have e := hs.1.symm.trans ht.1
    have := equalFrom_unique hs.2 ht.2 e
    apply String.toByteArray_inj.1
    apply ByteArray.ext_getElem (by simpa using e)
    intro m h1 h2
    exact this m (by simpa using h1) (by simpa using h2) (Nat.zero_le _)
  · next h =>
    rw [ite_eq_right h] at ht
    simp only [beq_iff_eq] at hs ht
    exact Option.some.inj (hs.symm.trans ht)

@[json_internal] theorem place_eq {k : d.Node} {names : Array String} (hd : names.toList.Nodup) {i : Nat} (hi : i < names.size)
    (h : k.isString names[i]) {j : Nat} (hj : j ≤ i) : k.place names j = i := by
  fun_induction place k names j with
  | case1 j hj' h' =>
    exact (List.Nodup.getElem_inj hd (hi := by simpa using hj') (hj := by simpa using hi)).1 (by simpa using isString_unique h' h)
  | case2 j hj' h' ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact absurd h h'
    · exact ih hj
  | case3 => omega

@[json_internal] theorem place_none {k : d.Node} {names : Array String} (h : ∀ l (h : l < names.size), ¬ k.isString names[l]) (j : Nat) :
    k.place names j = names.size := by
  fun_induction place k names j with grind

@[json_internal] theorem placeNear_eq {k : d.Node} {names : Array String} (hd : names.toList.Nodup) (lo hi : Nat) (hl : lo ≤ hi) (hs : lo ≤ names.size)
    (h : ∀ l (h : l < names.size), lo ≤ l → l < hi → ¬ k.isString names[l]) : k.placeNear names lo hi = k.place names := by
  fun_induction placeNear k names lo hi with
  | case1 lo hi h1 h2 => exact (place_eq hd h1 h2 (Nat.zero_le _)).symm
  | case2 lo hi h1 h2 h3 h4 => exact (place_eq hd (by omega) h4 (Nat.zero_le _)).symm
  | case5 lo hi h1 h3 h4 => exact (place_eq hd (by omega) h4 (Nat.zero_le _)).symm
  | case7 lo hi h1 h3 => exact (place_none (fun l hl' => h l hl' (by omega) (by omega)) _).symm
  | _ => grind

@[json_internal] theorem place_lt {k : d.Node} {names : Array String} (j : Nat) (hi : k.place names j < names.size) :
    k.isString names[k.place names j] ∧ ∀ l (h : l < names.size), j ≤ l → l < k.place names j → ¬ k.isString names[l] := by
  fun_induction place k names j with
  | case1 j hj h' => exact ⟨h', fun l _ a b => by omega⟩
  | case2 j hj h' ih =>
    obtain ⟨h1, h2⟩ := ih hi
    refine ⟨h1, fun l hl a b => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl | a
    · exact h'
    · exact h2 l hl a b
  | case3 => omega

@[json_internal] theorem place_first {k : d.Node} {names : Array String} {i : Nat} (hi : i < names.size) (h : k.isString names[i])
    (h' : ∀ l (h : l < names.size), l < i → ¬ k.isString names[l]) {j : Nat} (hj : j ≤ i) : k.place names j = i := by
  fun_induction place k names j with
  | case1 j hj' h'' =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rfl
    · exact absurd h'' (h' j hj' hj)
  | case2 j hj' h'' ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact absurd h h''
    · exact ih hj
  | case3 => omega

/-- What `placeAgain` needs: the name at `j - 1` is not there before. -/
@[json_internal] def FirstAt (names : Array String) (j : Nat) : Prop :=
  ∀ (h : 0 < j ∧ j ≤ names.size) l (hl : l < j - 1), names[l] ≠ names[j - 1]

@[json_internal] theorem placeAgain_eq {k : d.Node} {names : Array String} {j : Nat} (hf : FirstAt names j) :
    k.placeAgain names j = k.place names := by
  unfold placeAgain
  split
  · next h =>
    split
    · next h' =>
      refine (place_first (by omega) h' (fun l hl hl' e => hf h l hl' ?_) (Nat.zero_le _)).symm
      exact isString_unique e h'
    · rfl
  · rfl

@[json_internal] theorem firstAt_place {k : d.Node} {names : Array String} (hi : k.place names < names.size) :
    FirstAt names (k.place names + 1) := by
  intro h l hl e
  obtain ⟨h1, h2⟩ := place_lt 0 hi
  simp only [Nat.add_sub_cancel] at hl e
  exact h2 l (by omega) (Nat.zero_le _) hl (e ▸ h1)

@[json_internal] theorem entries_slow {n : d.Node} {names : Array String} {unknown : Option (String → DecodeError.Kind)} {near : Bool}
    (hd : near → names.toList.Nodup) :
    n.entries names unknown = n.entriesSlow names unknown near (Array.replicate names.size 0) := by
  unfold entries entriesSlow foldMembers
  split
  · have key : ∀ (f : Array Nat → Nat → Except d.Error (Array Nat)) (near : Bool) (p left j : Nat) (s : Array Nat),
        j ≤ names.size → FirstAt names j → s.size = names.size → (near → names.toList.Nodup) →
        (∀ s p, f s p = if h : (Internal.node d p).place names < s.size then
            match (Internal.node d p).choose s[(Internal.node d p).place names] (Internal.node d (p + 1)) with
            | .ok v => .ok (s.set ((Internal.node d p).place names) v h)
            | .error e => .error e
          else match unknown with
            | some f => (Internal.node d p).fail (f (Internal.node d p).display)
            | none => .ok s) →
        foldMembersFrom d.packed f p left s = entriesFrom d names unknown near p left j s := by
      intro f near p left j s hj hj' hs ha hf
      induction hn : d.packed.size - p using Nat.strongRecOn generalizing p left j s with
      | ind n ih =>
        have e : (if near then (Internal.node d p).placeNear names j j else (Internal.node d p).placeAgain names j) =
            (Internal.node d p).place names := by
          split
          · next h => exact placeNear_eq (ha h) j j (Nat.le_refl _) hj fun l _ a b => by omega
          · exact placeAgain_eq hj'
        rw [foldMembersFrom, entriesFrom.eq_def]
        simp only [e, hf]
        split
        · split
          · next hq =>
            by_cases h : (Internal.node d p).place names < s.size
            · simp only [dite_eq_left h]
              cases (Internal.node d p).choose s[(Internal.node d p).place names] (Internal.node d (p + 1)) with
              | ok v => exact ih _ (by omega) _ _ _ _ (by omega) (firstAt_place (by omega)) (by simpa using hs) rfl
              | error e => rfl
            · simp only [dite_eq_right h]
              cases unknown with
              | none => exact ih _ (by omega) _ _ _ _ hj hj' hs rfl
              | some f => rfl
          · rfl
        · rfl
    exact key _ _ _ _ _ _ (Nat.zero_le _) (fun h => by omega) (by simp) hd fun _ _ => rfl
  · rfl

/-! ## Without an object for "no error"

The compiled program first takes a loop that gives the array alone, and `#[]` for an error. Then `entriesSlow` finds the error. -/

/-- `entriesFrom` with `#[]` for every error; `strict`: an unknown name is one. -/
@[json_internal] def plainEntriesFrom (d : Doc) (names : @& Array String) (strict near : Bool) (p left j : Nat) (s : Array Nat) : Array Nat :=
  if 0 < left then
    let size := sizeAt d.packed (p + 1)
    if _ : p < d.packed.size then
      let k := Internal.node d p
      let i := if near then k.placeNear names j j else k.placeAgain names j
      if h : i < s.size then
        match k.choose s[i] (Internal.node d (p + 1)) with
        | .ok v => plainEntriesFrom d names strict near (p + 1 + size) (left - 1 - size) (i + 1) (s.set i v h)
        | .error _ => #[]
      else if strict then #[] else plainEntriesFrom d names strict near (p + 1 + size) (left - 1 - size) j s
    else s
  else s
termination_by d.packed.size - p

/-- The loop for a whole object. It is not inlined: so `near` and the array of zeros `s` are constants of the program where the names are,
and are made once. -/
@[json_internal, noinline] def plainEntries (n : d.Node) (names : @& Array String) (strict near : Bool) (s : Array Nat) : Array Nat :=
  if n.code = kObject then plainEntriesFrom d names strict near (n.slot + 1) n.entriesInside 0 s else #[]

/-- `entries`, as it is compiled. -/
@[json_internal, inline] def entriesFast (n : d.Node) (names : Array String) (unknown : Option (String → DecodeError.Kind)) :
    Except d.Error (Array Nat) :=
  let near := distinctNames names
  let zeros := Array.replicate names.size 0
  if 0 < names.size then
    let s := n.plainEntries names unknown.isSome near zeros
    if 0 < s.size then .ok s else n.entriesSlow names unknown near zeros
  else n.entriesSlow names unknown near zeros

@[json_internal] theorem plainEntriesFrom_eq {names : Array String} {unknown : Option (String → DecodeError.Kind)} {near : Bool} :
    ∀ {p left j : Nat} {s : Array Nat}, plainEntriesFrom d names unknown.isSome near p left j s =
      match entriesFrom d names unknown near p left j s with | .ok t => t | .error _ => #[] := by
  intro p left j s
  induction hn : d.packed.size - p using Nat.strongRecOn generalizing p left j s with
  | ind n ih =>
    rw [plainEntriesFrom, entriesFrom.eq_def]
    simp only
    split
    · split
      · next hp =>
        generalize (if near = true then (Internal.node d p).placeNear names j j else (Internal.node d p).placeAgain names j) = i
        split
        · cases (Internal.node d p).choose s[i] (Internal.node d (p + 1)) with
          | ok v => exact ih _ (by omega) rfl
          | error e => rfl
        · cases unknown with
          | none => exact ih _ (by omega) rfl
          | some f => rfl
      · rfl
    · rfl

@[json_internal, csimp] theorem entries_fast : @entries = @entriesFast := by
  funext d n names unknown
  rw [entries_slow (near := distinctNames names) (by simp [distinctNames])]
  unfold entriesFast plainEntries
  simp only
  split
  case isFalse => rfl
  by_cases hk : n.code = kObject
  · simp only [ite_eq_left hk, plainEntriesFrom_eq]
    unfold entriesSlow
    rw [ite_eq_left hk]
    cases entriesFrom d names unknown (distinctNames names) (n.slot + 1) n.entriesInside 0 (Array.replicate names.size 0) with
    | ok t => simp
    | error e => rfl
  · simp [ite_eq_right hk]

/-- The error for a name that is not one of `tagged`. -/
@[json_internal] def nameError (plain tagged : Array String) (s : String) : DecodeError.Kind :=
  if s ∈ plain then .constructorForm s false else .unknownConstructor s (plain ++ tagged)

/-- The constructor that `n` names, by its place in `plain ++ tagged`, and the node of its arguments. Those of `plain` have
none and are strings; the others are objects with one name. -/
@[json_internal] def variant (n : d.Node) (plain tagged : Array String) : Except d.Error (Nat × d.Node) :=
  if n.code = kString then
    let i := n.place plain
    if i < plain.size then .ok (i, n)
    else match n.str? with
      | .ok s => n.fail (if s ∈ tagged then .constructorForm s true else .unknownConstructor s (plain ++ tagged))
      | .error e => .error e
  else if n.code = kObject then
    match n.entries tagged (some (nameError plain tagged)) with
    | .ok s =>
      if s.countP (· != 0) = 1 then
        let i := s.findIdx (· != 0)
        .ok (plain.size + i, Internal.node d (s.getD i 0))
      else if tagged.size = 0 then n.wrongType "string"
      else n.fail .notOneName
    | .error e => .error e
  else n.wrongType (if tagged.size = 0 then "string" else if plain.size = 0 then "object" else "string or object")

/-- The place of the constructor, if `n` is a string of `plain` or an object with one member, whose name is in `tagged`. The number of all
constructors and 1 for a string that is not there, and 0 for an object with one member whose name is not there; otherwise 2. -/
@[json_internal] def variantPlace (n : d.Node) (plain tagged : @& Array String) : Nat :=
  if n.code = kString then
    let i := n.place plain
    if i < plain.size then i else plain.size + tagged.size + 1
  else if n.code = kObject then
    let k := n.entriesInside
    if 0 < k ∧ k = 1 + sizeAt d.packed (n.slot + 2) ∧ n.slot + 1 < d.packed.size then
      plain.size + (Internal.node d (n.slot + 1)).place tagged
    else plain.size + tagged.size + 2
  else plain.size + tagged.size + 2

/-- `variant` where `variantPlace` finds no constructor; `kind` is what it gave, less the number of constructors. The names are not compared
with each other, which would take time for the square of their number. -/
@[json_internal, noinline] def variantSlow (n : d.Node) (plain tagged : @& Array String) (kind : Nat) : Except d.Error (Nat × d.Node) :=
  let k := Internal.node d (n.slot + 1)
  if kind = 0 then k.fail (nameError plain tagged k.display)
  else if kind = 1 then
    match n.str? with
    | .ok s => n.fail (if s ∈ tagged then .constructorForm s true else .unknownConstructor s (plain ++ tagged))
    | .error e => .error e
  else if n.code = kObject then
    match n.entriesSlow tagged (some (nameError plain tagged)) false (Array.replicate tagged.size 0) with
    | .ok s =>
      if s.countP (· != 0) = 1 then
        let i := s.findIdx (· != 0)
        .ok (plain.size + i, Internal.node d (s.getD i 0))
      else if tagged.size = 0 then n.wrongType "string"
      else n.fail .notOneName
    | .error e => .error e
  else n.variant plain tagged

/-- `variant`, as it is compiled: usually without a list of entries, and where it is inlined without a pair. -/
@[json_internal, inline] def variantFast (n : d.Node) (plain tagged : Array String) : Except d.Error (Nat × d.Node) :=
  let i := n.variantPlace plain tagged
  if i < plain.size then .ok (i, n)
  else if i < plain.size + tagged.size then .ok (i, Internal.node d (n.slot + 2))
  else n.variantSlow plain tagged (i - (plain.size + tagged.size))

@[json_internal] theorem place_le {k : d.Node} {names : Array String} (i : Nat) : k.place names i ≤ names.size := by
  fun_induction place k names i <;> omega

private theorem countP_set {m i v : Nat} (h : i < m) (hv : v ≠ 0) :
    ((Array.replicate m 0).set i v (by simpa using h)).countP (· != 0) = 1 ∧
    ((Array.replicate m 0).set i v (by simpa using h)).findIdx (· != 0) = i := by
  constructor
  · rw [Array.countP_set]; simp [Array.countP_replicate, hv]
  · rw [Array.findIdx_eq (by simpa using h)]
    refine ⟨by simp [hv], fun j hj => ?_⟩
    simp only [Array.getElem_set, Array.getElem_replicate]
    rw [ite_eq_right (by omega)]
    rfl

@[json_internal] theorem variantSlow_eq {n : d.Node} {plain tagged : Array String} (hs : ¬ n.code = kString) :
    n.variantSlow plain tagged 2 = n.variant plain tagged := by
  unfold variantSlow
  simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ite_false]
  split
  · next h => rw [variant, ite_eq_right hs, ite_eq_left h, entries_slow (near := false) (by simp)]
  · rfl

@[json_internal, csimp] theorem variant_fast : @variant = @variantFast := by
  funext d n plain tagged
  unfold variantFast variantPlace
  have h0' : ¬ plain.size + tagged.size + 1 < plain.size := by omega
  have h1' : ¬ plain.size + tagged.size + 1 < plain.size + tagged.size := by omega
  have h2' : plain.size + tagged.size + 1 - (plain.size + tagged.size) = 1 := by omega
  have h0'' : ¬ plain.size + tagged.size + 2 < plain.size := by omega
  have h1'' : ¬ plain.size + tagged.size + 2 < plain.size + tagged.size := by omega
  have h2'' : plain.size + tagged.size + 2 - (plain.size + tagged.size) = 2 := by omega
  by_cases hs : n.code = kString
  · simp only [ite_eq_left hs]
    by_cases hi : n.place plain < plain.size
    · rw [ite_eq_left hi, ite_eq_left hi, variant, ite_eq_left hs]
      simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, ite_eq_right h0', ite_eq_right h1', h2', variantSlow, show ¬ (1 = 0) by omega, ite_false, ite_true]
      rw [variant, ite_eq_left hs]
      simp only [ite_eq_right hi]
  simp only [ite_eq_right hs]
  by_cases ho : n.code = kObject
  case neg => simp only [ite_eq_right ho, ite_eq_right h0'', ite_eq_right h1'', h2'', variantSlow_eq hs]
  simp only [ite_eq_left ho]
  split
  case isFalse => simp only [h2'', variantSlow_eq hs]
  next hk =>
  obtain ⟨h3, h4, h5⟩ := hk
  have h4 : n.entriesInside = 1 + sizeAt d.packed (n.slot + 1 + 1) := h4
  rw [ite_eq_right (by omega)]
  have he : n.entries tagged (some (nameError plain tagged)) =
      if hi : (Internal.node d (n.slot + 1)).place tagged < tagged.size then
        .ok ((Array.replicate tagged.size 0).set ((Internal.node d (n.slot + 1)).place tagged) (n.slot + 2) (by simpa using hi))
      else (Internal.node d (n.slot + 1)).fail (nameError plain tagged (Internal.node d (n.slot + 1)).display) := by
    rw [entries, foldMembers, ite_eq_left ho, foldMembersFrom, ite_eq_left h3]
    by_cases hi : (Internal.node d (n.slot + 1)).place tagged < tagged.size
    · simp only [dite_eq_left h5, Array.size_replicate, dite_eq_left hi, choose, Array.getElem_replicate, ite_true]
      rw [foldMembersFrom, ite_eq_right (by rw [h4]; omega)]
      simp only [node_slot]
    · simp only [dite_eq_left h5, Array.size_replicate, dite_eq_right hi]
      rfl
  rw [variant, ite_eq_right hs, ite_eq_left ho, he]
  by_cases hi : (Internal.node d (n.slot + 1)).place tagged < tagged.size
  · obtain ⟨h6, h7⟩ := countP_set hi (v := n.slot + 2) (by omega)
    have h8 : plain.size + (Internal.node d (n.slot + 1)).place tagged < plain.size + tagged.size := by omega
    simp only [dite_eq_left hi, h6, h7, ite_true, ite_eq_left h8]
    simp [hi]
  · have e : (Internal.node d (n.slot + 1)).place tagged = tagged.size := Nat.le_antisymm (place_le _) (by omega)
    simp only [e, Nat.lt_irrefl, dite_false, ite_false, Nat.sub_self, variantSlow, ite_true]
    rfl

/-- The elements of an array of the length `k`. -/
@[json_internal] def items (n : d.Node) (k : Nat) : Except d.Error (Array d.Node) :=
  match n.elems? with
  | .ok ms => if ms.size = k then .ok ms else n.fail (.wrongLength k ms.size)
  | .error e => .error e

/-- The number of entries from that of `n` on. It is smaller for every node inside `n`.
Public only because derived readers use it (`termination_by` for recursive types), and so do the proofs about them. -/
@[inline] def _root_.JsonLib.Internal.Doc.Node.rest (n : d.Node) : Nat := d.packed.size - n.slot

end Node

namespace Decode

variable {α β : Type}

/-- The result `x`. -/
@[json_internal, inline] def done (x : α) : d.Decode α := .ok x

/-- Go on with the result of a reader. -/
@[json_internal, inline] def andThen (r : d.Decode α) (f : α → d.Decode β) : d.Decode β :=
  match r with
  | .ok x => f x
  | .error e => .error e

/-- The reader for the parts of `n` of the type that is being read: `go` for the nodes inside `n`. No reader of the library
asks it for others; one written by hand that does gets the error `impossible`. -/
@[json_internal, inline, instance_reducible] def inside (n : d.Node) (go : {d' : Doc} → (m : d'.Node) → (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) → d'.Decode α) :
    FromJson α where
  read m := if h : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) then go m h else m.fail .impossible

end Decode

end JsonLib.Doc
