/-
# The parts of derived readers

What `deriving FromJson` composes. A structure is read in one pass over the members: `Doc.Node.entries` keeps for each
name the entry of the value that the option for repeated names chooses. A constructor with arguments is an object with
one name, one without arguments is a string: `Doc.Node.variant`.
-/
module

public import JsonLib.FromJson

@[expose] public section

namespace JsonLib.Doc

open Internal

variable {d : Doc}

namespace Node

/-- The first place from `i` on where `names` has the string or name `k`; `names.size` if there is none. -/
def place (k : d.Node) (names : @& Array String) (i : Nat := 0) : Nat :=
  if h : i < names.size then
    if k.is names[i] then i else k.place names (i + 1)
  else names.size

/-- A string or name as errors show it: lone surrogates as U+FFFD. -/
def display (k : d.Node) : String := (string? d.bytes true (k.start + 1).toUSize k.second).getD ""

/-- For each of the `names` the entry of the value of the member with this name, 0 if there is none. Of repeated names
the option decides. A member with another name is the error `unknown`, or is ignored. -/
@[inline] def entries (n : d.Node) (names : Array String) (unknown : Option (String → DecodeError.Kind)) :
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

/-- The error for a name that is not one of `tagged`. -/
def nameError (plain tagged : Array String) (s : String) : DecodeError.Kind :=
  if s ∈ plain then .constructorForm s false else .unknownConstructor s (plain ++ tagged)

/-- The constructor that `n` names, by its place in `plain ++ tagged`, and the node of its arguments. Those of `plain` have
none and are strings; the others are objects with one name. -/
def variant (n : d.Node) (plain tagged : Array String) : Except d.Error (Nat × d.Node) :=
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

/-! ## Members in the order of the fields

Mostly the members come in the order of the fields. So the compiled program looks for a name first after the field found last, then
at this field and before it, and so on outwards. This gives the same place if the names are distinct. -/

/-- Where `names` has `k`, if it is not from `lo` to `hi`, these not included: first at `hi`, then just below `lo`, then further outwards. -/
def placeNear (k : d.Node) (names : @& Array String) (lo hi : Nat) : Nat :=
  if h : hi < names.size then
    if k.is names[hi] then hi
    else if h' : 0 < lo ∧ lo ≤ hi then
      if k.is (names[lo - 1]'(by omega)) then lo - 1 else k.placeNear names (lo - 1) (hi + 1)
    else k.placeNear names 0 (hi + 1)
  else if h' : 0 < lo ∧ lo ≤ names.size then
    if k.is (names[lo - 1]'(by omega)) then lo - 1 else k.placeNear names (lo - 1) hi
  else names.size
termination_by lo + (names.size - hi)

/-- No name is there twice. The program computes this once for each list of names that is a constant, since it is not inlined. -/
@[noinline] def distinctNames (names : Array String) : Bool := decide names.toList.Nodup

/-- The loop of `entries`. If `near`, the search for the next name begins at `j`. -/
def entriesFrom (d : Doc) (names : @& Array String) (unknown : @& Option (String → DecodeError.Kind)) (near : Bool) (p stop j : Nat)
    (s : Array Nat) : Except d.Error (Array Nat) :=
  if p < stop then
    let q := after d.index (p + 2)
    if _ : p < q ∧ p < d.index.size then
      let k := Internal.node d p
      let i := if near then k.placeNear names j j else k.place names
      if h : i < s.size then
        match k.choose s[i] (Internal.node d (p + 2)) with
        | .ok v => entriesFrom d names unknown near q stop (i + 1) (s.set i v h)
        | .error e => .error e
      else match unknown with
        | some f => k.fail (f k.display)
        | none => entriesFrom d names unknown near q stop j s
    else .ok s
  else .ok s
termination_by d.index.size - p

/-- `entries` in the compiled program. -/
@[inline] def entriesFast (n : d.Node) (names : Array String) (unknown : Option (String → DecodeError.Kind)) :
    Except d.Error (Array Nat) :=
  if n.code = kObject then
    entriesFrom d names unknown (distinctNames names) (n.entry + 2) n.second 0 (Array.replicate names.size 0)
  else n.wrongType "object"

theorem equalFrom_unique {a : ByteArray} {i : USize} {s t : String} {j : Nat} (hs : equalFrom a i s j) (ht : equalFrom a i t j)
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
theorem is_unique {k : d.Node} {s t : String} (hs : k.is s) (ht : k.is t) : s = t := by
  unfold is stringIs at hs ht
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

/-- What the search for a name finds. -/
def IsPlace (k : d.Node) (names : Array String) (i : Nat) : Prop :=
  (∃ h : i < names.size, k.is names[i]) ∨ i = names.size ∧ ∀ l (h : l < names.size), ¬ k.is names[l]

theorem IsPlace.unique {k : d.Node} {names : Array String} {i j : Nat} (hd : names.toList.Nodup) (hi : IsPlace k names i)
    (hj : IsPlace k names j) : i = j := by
  rcases hi with ⟨hi, h1⟩ | ⟨rfl, h1⟩ <;> rcases hj with ⟨hj, h2⟩ | ⟨rfl, h2⟩
  · exact (List.Nodup.getElem_inj hd (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using is_unique h1 h2)
  · exact absurd h1 (h2 _ hi)
  · exact absurd h2 (h1 _ hj)
  · rfl

theorem place_found (k : d.Node) (names : Array String) (i : Nat) : (∃ h : k.place names i < names.size, k.is names[k.place names i]) ∨
    k.place names i = names.size ∧ ∀ l (h : l < names.size), i ≤ l → ¬ k.is names[l] := by
  fun_induction place k names i with
  | case1 i hi h => exact .inl ⟨hi, h⟩
  | case2 i hi h ih =>
    rcases ih with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · refine .inr ⟨h1, fun l hl hl' => ?_⟩
      rcases Nat.eq_or_lt_of_le hl' with rfl | hl'
      · exact h
      · exact h2 l hl hl'
  | case3 i hi => exact .inr ⟨rfl, fun l hl hl' => by omega⟩

theorem placeNear_found (k : d.Node) (names : Array String) (lo hi : Nat) (hl : lo ≤ hi) (hs : lo ≤ names.size)
    (h : ∀ l (h : l < names.size), lo ≤ l → l < hi → ¬ k.is names[l]) : IsPlace k names (k.placeNear names lo hi) := by
  fun_induction placeNear k names lo hi with
  | case1 lo hi h1 h2 => exact .inl ⟨h1, h2⟩
  | case2 lo hi h1 h2 h3 h4 => exact .inl ⟨by omega, h4⟩
  | case3 lo hi h1 h2 h3 h4 ih =>
    refine ih (by omega) (by omega) fun l hl' a b => ?_
    by_cases e : l = hi
    · subst e; exact h2
    · by_cases e' : l = lo - 1
      · subst e'; exact h4
      · exact h l hl' (by omega) (by omega)
  | case4 lo hi h1 h2 h3 ih =>
    refine ih (by omega) (by omega) fun l hl' a b => ?_
    by_cases e : l = hi
    · subst e; exact h2
    · exact h l hl' (by omega) (by omega)
  | case5 lo hi h1 h3 h4 => exact .inl ⟨by omega, h4⟩
  | case6 lo hi h1 h3 h4 ih =>
    refine ih (by omega) (by omega) fun l hl' a b => ?_
    by_cases e' : l = lo - 1
    · subst e'; exact h4
    · exact h l hl' (by omega) (by omega)
  | case7 lo hi h1 h3 => exact .inr ⟨rfl, fun l hl' => h l hl' (by omega) (by omega)⟩

theorem placeNear_eq {k : d.Node} {names : Array String} (hd : names.toList.Nodup) {j : Nat} (hj : j ≤ names.size) :
    k.placeNear names j j = k.place names :=
  IsPlace.unique hd (placeNear_found k names j j (Nat.le_refl _) hj fun l _ a b => by omega)
    ((place_found k names 0).imp id fun h => ⟨h.1, fun l hl => h.2 l hl (Nat.zero_le _)⟩)

@[csimp] theorem entries_fast : @entries = @entriesFast := by
  funext d n names unknown
  unfold entries entriesFast foldMembers
  split
  · have key : ∀ (f : Array Nat → Nat → Except d.Error (Array Nat)) (near : Bool) (p stop j : Nat) (s : Array Nat),
        j ≤ names.size → s.size = names.size → (near → names.toList.Nodup) →
        (∀ s p, f s p = if h : (Internal.node d p).place names < s.size then
            match (Internal.node d p).choose s[(Internal.node d p).place names] (Internal.node d (p + 2)) with
            | .ok v => .ok (s.set ((Internal.node d p).place names) v h)
            | .error e => .error e
          else match unknown with
            | some f => (Internal.node d p).fail (f (Internal.node d p).display)
            | none => .ok s) →
        foldMembersFrom d.index f p stop s = entriesFrom d names unknown near p stop j s := by
      intro f near p stop j s hj hs ha hf
      induction hn : d.index.size - p using Nat.strongRecOn generalizing p j s with
      | ind n ih =>
        have e : (if near then (Internal.node d p).placeNear names j j else (Internal.node d p).place names) =
            (Internal.node d p).place names := by
          split
          · next h => exact placeNear_eq (ha h) hj
          · rfl
        rw [foldMembersFrom, entriesFrom.eq_def]
        simp only [e, hf]
        split
        · split
          · next hq =>
            by_cases h : (Internal.node d p).place names < s.size
            · simp only [dite_eq_left h]
              cases (Internal.node d p).choose s[(Internal.node d p).place names] (Internal.node d (p + 2)) with
              | ok v => exact ih _ (by omega) _ _ _ (by omega) (by simpa using hs) rfl
              | error e => rfl
            · simp only [dite_eq_right h]
              cases unknown with
              | none => exact ih _ (by omega) _ _ _ hj hs rfl
              | some f => rfl
          · rfl
        · rfl
    exact key _ _ _ _ _ _ (Nat.zero_le _) (by simp) (fun h => by simpa [distinctNames] using h) fun _ _ => rfl
  · rfl

/-- The elements of an array of the length `k`. -/
def items (n : d.Node) (k : Nat) : Except d.Error (Array d.Node) :=
  match n.elems? with
  | .ok ms => if ms.size = k then .ok ms else n.fail (.wrongLength k ms.size)
  | .error e => .error e

/-- The number of entries from that of `n` on. It is smaller for every node inside `n`. -/
@[inline] def rest (n : d.Node) : Nat := d.index.size - n.entry

end Node

namespace Decode

variable {α β : Type}

/-- The result `x`. -/
@[inline] def done (x : α) : d.Decode α := .ok x

/-- Go on with the result of a reader. -/
@[inline] def andThen (r : d.Decode α) (f : α → d.Decode β) : d.Decode β :=
  match r with
  | .ok x => f x
  | .error e => .error e

/-- The reader for the parts of `n` of the type that is being read: `go` for the nodes inside `n`. No reader of the library
asks it for others; one written by hand that does gets the error `impossible`. -/
@[inline, instance_reducible] def inside (n : d.Node) (go : {d' : Doc} → (m : d'.Node) → m.rest < n.rest → d'.Decode α) :
    FromJson α where
  read m := if h : m.rest < n.rest then go m h else m.fail .impossible

end Decode

end JsonLib.Doc
