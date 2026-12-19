/-
# Derived structures straight from the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The reader from the text of a derived structure goes through the members in the order of the fields. For each field it looks at the
next member: if its name, without escapes, is that of the field, the value is read with the reader from the text of the field.
Otherwise, unless the type is `json_strict`, it skips the members with names, without escapes, that are not of any field, values of
every kind included (`skipFrom`), and looks again. If the name is still another, the field is absent and takes its default, or the
reader gives up. After the last field, and unknown members, the object has to end. So a member that is out of order or repeated, or
has an escape in its name, makes the reader give up, and the text is read by way of the index, which also gives every error.

The law is composed field by field (`fieldLaw`, `closeLaw`), as the derived reader is: `RestLaw` says what the rest of the reader from
a field on does, between two members. Where the reader reads the object, the members read are those of the object, unknown ones
(`none`) and those with names of increasing places in `names` (`ReadMembers`), so that `Doc.Node.entries` gives for each field the
entry of its value, or 0 if it is absent (`objectLaw`). The deriving handler generates the reader and the proof from these parts.
-/
module

public import JsonLib.Fields

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Members -/

/-- The name at `j` (its quote), whose string has the second number `v`, is `s`, without escapes. -/
@[inline] def nameIs (a : @& ByteArray) (j : USize) (v : Nat) (s : @& String) : Bool :=
  v % 2 == 0 && v / 2 - 1 - (j + 1).toNat == s.utf8ByteSize && equalFrom a (j + 1) s 0

/-- After `i` a name, of which `ok` holds with its quote and its second number, and a colon: the position after the colon; 0 if
not. -/
@[inline] def memberFrom (a : @& ByteArray) (i : USize) (ok : USize → Nat → Bool) : USize :=
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x22 then
      let v := stringEnd a (j + 1) false
      let e := (v / 2).toUSize
      if i < e ∧ ok j v = true then
        let c := skipWs a e
        if hc : c < a.usize then
          if a.uget c (lt_size hc) = 0x3A then c + 1 else 0
        else 0
      else 0
    else 0
  else 0

/-- The next member, at `cur`, which is after the `{` if `first` and else after a value: `f` of the position before its name; 0 if
there is none. -/
@[inline] def memberAt (a : @& ByteArray) (cur : USize) (first : Bool) (f : USize → USize) : USize :=
  let j := skipWs a cur
  if h : j < a.usize then
    if first then
      if a.uget j (lt_size h) = 0x7D then 0 else f j
    else if a.uget j (lt_size h) = 0x2C then f (j + 1) else 0
  else 0

/-- After `i` the name `s` without escapes and a colon: the position after the colon; 0 if not. -/
@[inline] def nameFrom (a : @& ByteArray) (i : USize) (s : @& String) : USize :=
  memberFrom a i fun j v => nameIs a j v s

/-- The next member has the name `s`: the position of its value; 0 if not. -/
@[inline] def nameAt (a : @& ByteArray) (cur : USize) (first : Bool) (s : @& String) : USize :=
  memberAt a cur first fun i => nameFrom a i s

/-- The object ends after `cur`: the position after it; 0 if not. -/
@[inline] def closeAt (a : @& ByteArray) (cur : USize) : USize :=
  let j := skipWs a cur
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x7D then j + 1 else 0
  else 0

/-! ## Skipping a value -/

/-- After `i` a string, number, `null`, `true` or `false`: the position after it; 0 if there is none. -/
@[inline] def skipScalar (a : @& ByteArray) (i : USize) : USize :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x22 then
      let e := (stringEnd a (j + 1) false / 2).toUSize
      if i < e then e else 0
    else if b = 0x2D ∨ isDigit b then
      let e := numberEnd a j b
      if i < e then e else 0
    else if b = 0x6E then
      let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
      if i < e then e else 0
    else if b = 0x74 then
      let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
      if i < e then e else 0
    else if b = 0x66 then
      let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
      if i < e then e else 0
    else 0
  else 0

/-- What `skipFrom` skips: a value; the rest of an array from an element on; the rest of an object from a name on. -/
inductive SkipMode
  | value
  | elems
  | members

/-- After `i` what `m` says, of at most `depth` arrays and objects inside each other: the position after it; 0 if there is none, or
if the steps `fuel` are too few. -/
def skipFrom (a : @& ByteArray) (fuel depth : Nat) (m : SkipMode) (i : USize) : USize :=
  match fuel, m with
  | 0, _ => 0
  | n + 1, .value =>
    let j := skipWs a i
    if h : j < a.usize then
      let b := a.uget j (lt_size h)
      if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x5D then k + 1
          else if depth = 0 then 0 else skipFrom a n (depth - 1) .elems k
        else 0
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x7D then k + 1
          else if depth = 0 then 0 else skipFrom a n (depth - 1) .members k
        else 0
      else skipScalar a i
    else 0
  | n + 1, .elems =>
    let c := skipFrom a n depth .value i
    if c = 0 then 0
    else
      let j := skipWs a c
      if h : j < a.usize then
        let b := a.uget j (lt_size h)
        if b = 0x2C then skipFrom a n depth .elems (j + 1)
        else if b = 0x5D then j + 1 else 0
      else 0
  | n + 1, .members =>
    let c := memberFrom a i fun _ _ => true
    if c = 0 then 0
    else
      let c := skipFrom a n depth .value c
      if c = 0 then 0
      else
        let j := skipWs a c
        if h : j < a.usize then
          let b := a.uget j (lt_size h)
          if b = 0x2C then skipFrom a n depth .members (j + 1)
          else if b = 0x7D then j + 1 else 0
        else 0
termination_by fuel

/-- After `i` a member whose name, without escapes, is none of `names`: the position after its value; 0 if not. A value with more
than 1024 arrays and objects inside each other is not skipped. -/
@[inline] def unknownFrom (a : @& ByteArray) (names : @& Array String) (i : USize) : USize :=
  let c := memberFrom a i fun j v => v % 2 == 0 && names.all fun s => !nameIs a j v s
  if c = 0 then 0 else skipFrom a (2 * a.size + 2) 1023 .value c

/-- The members from `cur` on with names, without escapes, that are none of `names`: the position after the last; `cur` if there
is none. -/
def skipUnknown (a : @& ByteArray) (names : @& Array String) (cur : USize) (first : Bool) : USize :=
  let c := memberAt a cur first (unknownFrom a names)
  if _h : c ≠ 0 ∧ cur < c then skipUnknown a names c false else cur
termination_by USize.size - cur.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.1 _h.2
  have h2 := USize.toNat_lt_size c
  show USize.size - c.toNat < USize.size - cur.toNat
  omega

/-! ## The reader -/

/-- The rest of a reader of an object, from a position between members on. -/
abbrev Cont (γ : Type) : Type := USize → Bool → TextResult γ

/-- The field whose value is at `v`, read by `r`, or absent at `c`, if `v` is 0, with the default `dflt`; then `k`. -/
@[inline] def fieldStep {β γ : Type} (o : ReadOptions) (a : @& ByteArray) (r : TextReader β) (dflt : Option β) (k : β → Cont γ)
    (v c : USize) (first : Bool) : TextResult γ :=
  if v ≠ 0 then
    match r o a v with
    | .ok x e => k x e false
    | .fail => .fail
  else
    match dflt with
    | some x => k x c first
    | none => .fail

/-- `nameAt` after unknown members, out of line. -/
@[noinline] def nameAfter (a : @& ByteArray) (c : USize) (s : @& String) : USize := nameAt a c false s

/-- The field with the name `name`, read by `r`, or absent with the default `dflt`; then `k`. If `skip`, unknown members before it
are skipped. The reader of the field and `k` stand once in the code. -/
@[inline] def fieldText {β γ : Type} (o : ReadOptions) (a : @& ByteArray) (names : @& Array String) (skip : Bool) (name : @& String)
    (r : TextReader β) (dflt : Option β) (k : β → Cont γ) : Cont γ := fun cur first =>
  let v := nameAt a cur first name
  let c := if v = 0 ∧ skip = true then skipUnknown a names cur first else cur
  let same := c == cur
  fieldStep o a r dflt k (if same then v else nameAfter a c name) c (first && same)

/-- The end of the object, with the result `x`. If `skip`, unknown members before it are skipped. -/
@[inline] def closeText {γ : Type} (a : @& ByteArray) (names : @& Array String) (skip : Bool) (x : γ) : Cont γ := fun cur first =>
  let e := closeAt a cur
  if e ≠ 0 then .ok x e
  else if skip then
    let e := closeAt a (skipUnknown a names cur first)
    if e ≠ 0 then .ok x e else .fail
  else .fail

/-- An object with the fields `names`, whose members `body` reads. -/
@[inline] def objectText {γ : Type} (names : Array String) (body : ReadOptions → ByteArray → Cont γ) : TextReader γ :=
  fun o a i =>
    let j := skipWs a i
    if h : j < a.usize then
      if a.uget j (lt_size h) = 0x7B then
        if Doc.Node.distinctNames names then body o a (j + 1) true else .fail
      else .fail
    else .fail

/-! ## What is read -/

/-- Between two members of the object that begins at `skipWs a i0`, with the entries `t0` before it: at `cur`, with the entries `tk`. -/
inductive At (a : ByteArray) (i0 : USize) (t0 : Array Nat) : USize → Bool → Array Nat → Prop
  | first (h : skipWs a i0 < a.usize) (hb : a.uget (skipWs a i0) (lt_size h) = 0x7B) :
      At a i0 t0 (skipWs a i0 + 1) true (t0.push (openEntry (skipWs a i0) 3))
  | next {cur : USize} {tk : Array Nat} (h : skipWs a i0 < a.usize) (hb : a.uget (skipWs a i0) (lt_size h) = 0x7B)
      (hlt : t0.size < tk.size) (hkeep : ∀ q ≤ t0.size, entryAt tk q = entryAt (t0.push (openEntry (skipWs a i0) 3)) q)
      (hgo : ∀ st, go a .value i0 t0 st = go a .after cur tk (.object t0.size st)) : At a i0 t0 cur false tk

/-- The object is read up to `e`, with the entries `t'`. -/
structure Closed (a : ByteArray) (i0 : USize) (t0 : Array Nat) (e : USize) (t' : Array Nat) : Prop where
  grows : Grows a i0 t0 t'
  go : ∀ st, go a .value i0 t0 st = go a .after e t' st
  kind : kindAt t' t0.size = kObject
  rest : restOf (entryAt t' t0.size) = t'.size - t0.size

/-- The entry `p` of `t` is a name that is `s`, in every document of the text `a` that has this entry. -/
def NameIs (a : ByteArray) (t : Array Nat) (p : Nat) (s : String) : Prop :=
  ∀ d : Doc, d.bytes = a → entryAt d.packed p = entryAt t p → (node d p).isString s = true

/-- The entry `p` of `t` is a name that is none of `names`, in every document of the text `a` that has this entry. -/
def NotName (a : ByteArray) (names : Array String) (t : Array Nat) (p : Nat) : Prop :=
  ∀ d : Doc, d.bytes = a → entryAt d.packed p = entryAt t p → ∀ k (h : k < names.size), (node d p).isString names[k] = false

/-- The members of `t` from the entry `p` up to its end: those with the names of the places `some k` in `names`, increasing from `i`,
and, if `skip`, members `none` with names that are not in `names`. -/
def ReadMembers (a : ByteArray) (names : Array String) (skip : Bool) (t : Array Nat) : Nat → Nat → List (Option Nat) → Prop
  | p, _, [] => p = t.size
  | p, i, some k :: ks => i ≤ k ∧ ∃ h : k < names.size, p + 1 < t.size ∧ NameIs a t p names[k] ∧
      ReadMembers a names skip t (p + 1 + sizeAt t (p + 1)) (k + 1) ks
  | p, i, none :: ks => skip = true ∧ p + 1 < t.size ∧ NotName a names t p ∧
      ReadMembers a names skip t (p + 1 + sizeAt t (p + 1)) i ks

/-- ReadMembers of `t` with names that are not in `names`, from the entry `p` to `q`. -/
inductive Unknowns (a : ByteArray) (names : Array String) (t : Array Nat) : Nat → Nat → Prop
  | refl (p : Nat) : Unknowns a names t p p
  | step {p q : Nat} (hlt : p + 1 < t.size) (hpos : 0 < sizeAt t (p + 1)) (hn : NotName a names t p)
      (rest : Unknowns a names t (p + 1 + sizeAt t (p + 1)) q) : Unknowns a names t p q

/-- The entry of the value of the field `k` among the members `ks` from `p` on; 0 if there is none. -/
def slotOf (t : Array Nat) : Nat → List (Option Nat) → Nat → Nat
  | _, [], _ => 0
  | p, some k' :: ks, k => if k = k' then p + 1 else slotOf t (p + 1 + sizeAt t (p + 1)) ks k
  | p, none :: ks, k => slotOf t (p + 1 + sizeAt t (p + 1)) ks k

/-- `s` with the entries of the values of the members `ks` from `p` on. -/
def slots (t : Array Nat) : Nat → List (Option Nat) → Array Nat → Array Nat
  | _, [], s => s
  | p, some k :: ks, s => slots t (p + 1 + sizeAt t (p + 1)) ks (s.setIfInBounds k (p + 1))
  | p, none :: ks, s => slots t (p + 1 + sizeAt t (p + 1)) ks s

/-- `s` has the entries of the fields from `i` on, for the members `ks` from `p` on. -/
def FitsSlots (t : Array Nat) (i : Nat) (s : Array Nat) (p : Nat) (ks : List (Option Nat)) : Prop :=
  ∀ k, i ≤ k → s.getD k 0 = slotOf t p ks k

/-- What the rest of a reader from the text gives at `e` with the result `y`, from the field `i` on and the entries `tk`, against the
rest `kr` of the derived reader, which is given the entries of the fields. -/
abbrev Result {γ : Type} (o : ReadOptions) (a : ByteArray) (names : Array String) (skip : Bool) (i : Nat)
    (kr : {d : Doc} → d.Node → Array Nat → d.Decode γ) (i0 : USize) (t0 tk : Array Nat) (e : USize) (y : γ) : Prop :=
  ∃ t' : Array Nat, ∃ ks : List (Option Nat), tk.size ≤ t'.size ∧ (∀ q < tk.size, t0.size < q → entryAt t' q = entryAt tk q) ∧
    Closed a i0 t0 e t' ∧ ReadMembers a names skip t' tk.size i ks ∧
    ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t0.size → ∀ s, FitsSlots t' i s tk.size ks → kr (node d t0.size) s = .ok y

/-- What the rest `kt` of a reader from the text does, from the field `i` on, against the rest `kr` of the derived reader. -/
structure RestLaw {γ : Type} (o : ReadOptions) (a : ByteArray) (names : Array String) (skip : Bool) (i : Nat) (kt : Cont γ)
    (kr : {d : Doc} → d.Node → Array Nat → d.Decode γ) : Prop where
  holds : ∀ {cur : USize} {first : Bool} {y : γ} {e : USize}, kt cur first = .ok y e → a.size < USize.size →
    ∀ {i0 : USize} {t0 tk : Array Nat}, At a i0 t0 cur first tk → Result o a names skip i kr i0 t0 tk e y

/-- Unknown members are ignored. -/
theorem ignoresUnknown {α : Type} : true = true → (none : Option α) = none := fun _ => rfl

/-- No member is skipped. -/
theorem skipsNone {α : Type} (u : Option α) : false = true → u = none := fun h => nomatch h

/-! ## Lemmas -/

section
variable {a : ByteArray} {names : Array String} {skip : Bool}

theorem members_le {t : Array Nat} : ∀ {p i : Nat} {ks : List (Option Nat)}, ReadMembers a names skip t p i ks → p ≤ t.size
  | _, _, [], h => Nat.le_of_eq h
  | _, _, some _ :: _, ⟨_, _, h, _⟩ => by omega
  | _, _, none :: _, ⟨_, h, _⟩ => by omega

theorem members_ge {t : Array Nat} : ∀ {p i : Nat} {ks : List (Option Nat)}, ReadMembers a names skip t p i ks →
    ∀ k, some k ∈ ks → i ≤ k
  | _, _, [], _, _, h => by cases h
  | _, _, some _ :: _, ⟨hi, _, _, _, hm⟩, k, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hi
    · have := members_ge hm k h; omega
  | _, _, none :: _, ⟨_, _, _, hm⟩, k, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact members_ge hm k h

theorem members_mono {t : Array Nat} : ∀ {p i j : Nat} {ks : List (Option Nat)}, ReadMembers a names skip t p j ks → i ≤ j →
    ReadMembers a names skip t p i ks
  | _, _, _, [], h, _ => h
  | _, _, _, some _ :: _, ⟨hj, rest⟩, hij => ⟨by omega, rest⟩
  | _, _, _, none :: _, ⟨hsk, hlt, hn, hm⟩, hij => ⟨hsk, hlt, hn, members_mono hm hij⟩

theorem slotOf_lt {t : Array Nat} : ∀ {p j : Nat} {ks : List (Option Nat)}, ReadMembers a names skip t p j ks → ∀ {k}, k < j →
    slotOf t p ks k = 0
  | _, _, [], _, _, _ => rfl
  | _, _, some _ :: _, ⟨hj, _, _, _, hm⟩, k, hk => by
    rw [slotOf, ite_eq_right (by omega)]
    exact slotOf_lt hm (by omega)
  | _, _, none :: _, ⟨_, _, _, hm⟩, k, hk => by
    rw [slotOf]
    exact slotOf_lt hm hk

theorem getD_slots {t : Array Nat} : ∀ {p i : Nat} {ks : List (Option Nat)} {s : Array Nat}, ReadMembers a names skip t p i ks →
    s.size = names.size → ∀ k, (slots t p ks s).getD k 0 = if slotOf t p ks k = 0 then s.getD k 0 else slotOf t p ks k
  | _, _, [], _, _, _, k => by simp [slots, slotOf]
  | p, _, some k' :: ks, s, ⟨_, hk', _, _, hm⟩, hs, k => by
    rw [slots, getD_slots hm (by simp [hs]) k, slotOf]
    by_cases e : k = k'
    · subst e
      rw [slotOf_lt hm (Nat.lt_succ_self k), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega)]
      simp [hs, hk']
    · rw [ite_eq_right e]
      split
      · simp [Ne.symm e]
      · rfl
  | _, _, none :: _, _, ⟨_, _, _, hm⟩, hs, k => by
    rw [slots, slotOf]
    exact getD_slots hm hs k

theorem fits_slots {t : Array Nat} {p i : Nat} {ks : List (Option Nat)} (h : ReadMembers a names skip t p i ks) :
    FitsSlots t 0 (slots t p ks (Array.replicate names.size 0)) p ks := fun k _ => by
  rw [getD_slots h (by simp) k]
  split
  · next e => rw [e]; simp [Array.getElem?_replicate]; split <;> rfl
  · rfl

theorem unknowns_le {t : Array Nat} {p q : Nat} (h : Unknowns a names t p q) : p ≤ q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ ih => omega

theorem unknowns_trans {t : Array Nat} {p q r : Nat} (h : Unknowns a names t p q) (h' : Unknowns a names t q r) :
    Unknowns a names t p r := by
  induction h with
  | refl => exact h'
  | step hlt hpos hn _ ih => exact .step hlt hpos hn (ih h')

theorem unknowns_congr {t t' : Array Nat} {p q : Nat} (h : Unknowns a names t p q) (hq : q ≤ t'.size)
    (he : ∀ r, p ≤ r → r < q → entryAt t' r = entryAt t r) : Unknowns a names t' p q := by
  induction h with
  | refl => exact .refl _
  | @step p q hlt hpos hn rest ih =>
    have hle := unknowns_le rest
    have e1 : sizeAt t' (p + 1) = sizeAt t (p + 1) := sizeAt_congr (he _ (by omega) (by omega))
    have e0 := he p (Nat.le_refl _) (by omega)
    refine .step (by omega) (by rw [e1]; exact hpos) (fun d hd hp => hn d hd (by rw [hp, e0])) ?_
    rw [e1]
    exact ih hq fun r h1 h2 => he r (by omega) h2

theorem unknowns_prepend (hsk : skip = true) {t : Array Nat} {p q : Nat} (h : Unknowns a names t p q) :
    ∀ {i : Nat} {ks : List (Option Nat)}, ReadMembers a names skip t q i ks →
      ∃ ks' : List (Option Nat), ReadMembers a names skip t p i ks' ∧ ∀ k, slotOf t p ks' k = slotOf t q ks k := by
  induction h with
  | refl => exact fun hm => ⟨_, hm, fun _ => rfl⟩
  | step hlt _ hn _ ih =>
    intro i ks hm
    obtain ⟨ks', hm', hs'⟩ := ih hm
    exact ⟨none :: ks', ⟨hsk, hlt, hn, hm'⟩, fun k => by rw [slotOf]; exact hs' k⟩

theorem closed_object {t t1 : Array Nat} {j : USize} (hlt : t.size < t1.size)
    (hk : entryAt t1 t.size = openEntry j 3) :
    kindAt (setRest t1 t.size (t1.size - t.size)) t.size = kObject ∧
      restOf (entryAt (setRest t1 t.size (t1.size - t.size)) t.size) = t1.size - t.size ∧
      sizeAt (setRest t1 t.size (t1.size - t.size)) t.size = t1.size - t.size := by
  have k1 : kindAt (setRest t1 t.size (t1.size - t.size)) t.size = kObject := by
    rw [kindAt_setRest, kindAt, hk]
    have := kindAt_openEntry t (i := j) (k := 3) (by rw [toNat_three]; decide)
    rw [kindAt, entryAt_push, ite_eq_left rfl, toNat_three] at this
    exact this
  have k2 : restOf (entryAt (setRest t1 t.size (t1.size - t.size)) t.size) = t1.size - t.size := by
    rw [entryAt_setRest hlt, ite_eq_left rfl, restOf_pack (firstOf_lt _)]
  refine ⟨k1, k2, ?_⟩
  unfold sizeAt
  simp only [kindAt] at k1
  rw [ite_eq_left (.inr k1), k2]

theorem byteKind_object {b : UInt8} (hb : b = 0x7B) : byteKind b = kObject := by subst hb; decide

theorem byteKind_array {b : UInt8} (hb : b = 0x5B) : byteKind b = kArray := by subst hb; decide

theorem At.base {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} (h : At a i0 t0 cur first tk) :
    ∃ hj : skipWs a i0 < a.usize, a.uget (skipWs a i0) (lt_size hj) = 0x7B ∧ t0.size < tk.size ∧
      ∀ q ≤ t0.size, entryAt tk q = entryAt (t0.push (openEntry (skipWs a i0) 3)) q := by
  cases h with
  | first hj hb => exact ⟨hj, hb, by simp, fun _ _ => rfl⟩
  | next hj hb hlt hkeep _ => exact ⟨hj, hb, hlt, hkeep⟩

/-- The object, closed at `e` after the entries `tk`. -/
theorem closed_at {i0 cur e : USize} {first : Bool} {t0 tk : Array Nat} (hat : At a i0 t0 cur first tk)
    (hlt : t0.size < tk.size) (hk : entryAt tk t0.size = openEntry (skipWs a i0) 3)
    (hgo : ∀ st, go a .value i0 t0 st = go a .after e (setRest tk t0.size (tk.size - t0.size)) st) :
    Closed a i0 t0 e (setRest tk t0.size (tk.size - t0.size)) := by
  obtain ⟨hj, hb, -, hkeep⟩ := hat.base
  obtain ⟨k1, k2, k3⟩ := closed_object (j := skipWs a i0) hlt hk
  refine ⟨⟨by simp; omega, fun q hq => by rw [entryAt_setRest_ne (by omega), hkeep q (by omega), entryAt_push_lt hq], by
    rw [k3, size_setRest], ⟨hj, by rw [k1, byteKind_object hb]⟩⟩, hgo, k1, by rw [k2, size_setRest]⟩

/-! ### ReadMembers and values skipped -/

theorem stringIs_even {r : Bool} {j : USize} {v : Nat} {s : String} (h : v % 2 = 0) :
    stringIs a r (j + 1) v s = nameIs a j v s := by
  simp [stringIs, nameIs, h]

theorem memberFrom_spec {i : USize} {ok : USize → Nat → Bool} (h : memberFrom a i ok ≠ 0) (hs : a.size < USize.size) :
    ∃ y : Nat, ∃ j : USize, ∃ v : Nat, ok j v = true ∧
      (∀ t st, go a .name i t st = go a .value (memberFrom a i ok) (t.push y) st) ∧
      ∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → ∀ s, (node d p).isString s = stringIs a d.replaces (j + 1) v s := by
  have hn := h
  simp only [memberFrom] at hn
  split at hn
  case isFalse => exact absurd rfl hn
  next hj =>
  split at hn
  case isFalse => exact absurd rfl hn
  next hb =>
  split at hn
  case isFalse => exact absurd rfl hn
  next hm =>
  split at hn
  case isFalse => exact absurd rfl hn
  next hc =>
  split at hn
  case isFalse => exact absurd rfl hn
  next hcb =>
  have hv : memberFrom a i ok = skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1 := by
    simp only [memberFrom]
    rw [dite_eq_left hj, ite_eq_left hb, ite_eq_left hm, dite_eq_left hc, ite_eq_left hcb]
  obtain ⟨he, hje, -⟩ := string_end hs hj hm.1
  refine ⟨stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false),
    skipWs a i, stringEnd a (skipWs a i + 1) false, hm.2, fun t st => by rw [hv, go_name rfl hj hb rfl rfl hm.1 rfl hc hcb],
    fun d p hd hp s => ?_⟩
  have k := decode_string (T := d.packed) (p := p) hp he hje
  simp only [Doc.Node.isString, Doc.Node.start, Doc.Node.second, node_slot, k.2.1, k.2.2, toUSize_succ, hd]

theorem nameFrom_spec {i : USize} {s : String} (h : nameFrom a i s ≠ 0) (hs : a.size < USize.size) :
    ∃ y : Nat, (∀ t st, go a .name i t st = go a .value (nameFrom a i s) (t.push y) st) ∧
      ∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → (node d p).isString s = true := by
  obtain ⟨y, j, v, hok, hgo, hstr⟩ := memberFrom_spec h hs
  refine ⟨y, hgo, fun d p hd hp => ?_⟩
  have hv : v % 2 = 0 := by simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1
  rw [hstr d p hd hp, stringIs_even hv]
  exact hok

theorem memberAt_spec {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} {f : USize → USize} (hat : At a i0 t0 cur first tk)
    (h : memberAt a cur first f ≠ 0) :
    ∃ i, memberAt a cur first f = f i ∧ ∀ st, go a .value i0 t0 st = go a .name i tk (.object t0.size st) := by
  have hn := h
  simp only [memberAt] at hn
  split at hn
  case isFalse => exact absurd rfl hn
  next hj =>
  cases hat with
  | first hj0 hb0 =>
    simp only [ite_true] at hn
    split at hn
    · exact absurd rfl hn
    next hb =>
    refine ⟨skipWs a (skipWs a i0 + 1), ?_, fun st => go_objectOpen rfl hj0 hb0 rfl hj hb⟩
    simp only [memberAt]; rw [dite_eq_left hj]; simp only [ite_true]; rw [ite_eq_right hb]
  | next _ _ _ _ hgo0 =>
    simp only [Bool.false_eq_true, ite_false] at hn
    split at hn
    case isFalse => exact absurd rfl hn
    next hb =>
    refine ⟨skipWs a cur + 1, ?_, fun st => by rw [hgo0, go_objectNext rfl hj hb]⟩
    simp only [memberAt]; rw [dite_eq_left hj]; simp only [Bool.false_eq_true, ite_false]; rw [ite_eq_left hb]

theorem nameAt_spec {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} {s : String} (hat : At a i0 t0 cur first tk)
    (h : nameAt a cur first s ≠ 0) (hs : a.size < USize.size) :
    ∃ y : Nat, (∀ st, go a .value i0 t0 st = go a .value (nameAt a cur first s) (tk.push y) (.object t0.size st)) ∧
      ∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → (node d p).isString s = true := by
  obtain ⟨i, hi, hgo⟩ := memberAt_spec (f := fun i => nameFrom a i s) hat h
  have hi' : nameAt a cur first s = nameFrom a i s := hi
  rw [hi'] at h ⊢
  obtain ⟨y, hgo1, hname⟩ := nameFrom_spec h hs
  exact ⟨y, fun st => by rw [hgo, hgo1], hname⟩

theorem skipScalar_spec {i e : USize} (h : skipScalar a i = e) (he : e ≠ 0) (hs : a.size < USize.size) (t : Array Nat) :
    ∃ y, Grows a i t (t.push y) ∧ ∀ st, go a .value i t st = go a .after e (t.push y) st := by
  simp only [skipScalar] at h
  split at h
  case isFalse => exact absurd h.symm he
  next hj =>
  split at h
  · next hb =>
    split at h
    case isFalse => exact absurd h.symm he
    next hie =>
    subst h
    obtain ⟨he', hje, -⟩ := string_end hs hj hie
    have k := decode_string (T := t.push (stringEntry (skipWs a i) ((stringEnd a (skipWs a i + 1) false / 2).toUSize)
      (stringEnd a (skipWs a i + 1) false))) (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) he' hje
    exact ⟨_, grows_scalar hj (by rw [k.1, byteKind, ite_eq_left hb]) (by rw [k.1]; decide), fun st => go_string rfl hj hb rfl rfl hie⟩
  split at h
  · next hd =>
    split at h
    case isFalse => exact absurd h.symm he
    next hie =>
    subst h
    obtain ⟨hg, hgo, -⟩ := number_step (t := t) hj (by simpa using hd) rfl hie
    exact ⟨_, hg, hgo⟩
  split at h
  · next hb =>
    split at h
    case isFalse => exact absurd h.symm he
    next hie =>
    subst h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x75, 0x6C, 0x6C]) 4))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_four]; decide) hje
    exact ⟨_, grows_scalar hj (by rw [k.1, toNat_four, byteKind, hb]; decide) (by rw [k.1, toNat_four]; decide),
      fun st => go_null rfl hj hb rfl hie⟩
  split at h
  · next hb =>
    split at h
    case isFalse => exact absurd h.symm he
    next hie =>
    subst h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x72, 0x75, 0x65]) 5))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_five]; decide) hje
    exact ⟨_, grows_scalar hj (by rw [k.1, toNat_five, byteKind, hb]; decide) (by rw [k.1, toNat_five]; decide),
      fun st => go_true rfl hj hb rfl hie⟩
  split at h
  · next hb =>
    split at h
    case isFalse => exact absurd h.symm he
    next hie =>
    subst h
    have hje := le_of_literal hj rfl hie
    have k := decode_scalar (T := t.push (scalarEntry (skipWs a i) (literalEnd a (skipWs a i + 1) [0x61, 0x6C, 0x73, 0x65]) 6))
      (p := t.size) (by rw [entryAt_push, ite_eq_left rfl]) (by rw [toNat_six]; decide) hje
    exact ⟨_, grows_scalar hj (by rw [k.1, toNat_six, byteKind, hb]; decide) (by rw [k.1, toNat_six]; decide),
      fun st => go_false rfl hj hb rfl hie⟩
  · exact absurd h.symm he

/-- What `skipFrom` skips, as the indexer reads it. -/
theorem skipFrom_spec (hs : a.size < USize.size) : ∀ n : Nat,
    (∀ {depth : Nat} {i e : USize}, skipFrom a n depth .value i = e → e ≠ 0 → ∀ t : Array Nat,
      ∃ t', Grows a i t t' ∧ ∀ st, go a .value i t st = go a .after e t' st) ∧
    (∀ {depth : Nat} {i e : USize}, skipFrom a n depth .elems i = e → e ≠ 0 → ∀ (t : Array Nat) (p : Nat), p < t.size →
      ∃ t1 : Array Nat, t.size ≤ t1.size ∧ (∀ q < t.size, entryAt t1 q = entryAt t q) ∧
        ∀ st, go a .value i t (.array p st) = go a .after e (setRest t1 p (t1.size - p)) st) ∧
    (∀ {depth : Nat} {i e : USize}, skipFrom a n depth .members i = e → e ≠ 0 → ∀ (t : Array Nat) (p : Nat), p < t.size →
      ∃ t1 : Array Nat, t.size ≤ t1.size ∧ (∀ q < t.size, entryAt t1 q = entryAt t q) ∧
        ∀ st, go a .name i t (.object p st) = go a .after e (setRest t1 p (t1.size - p)) st)
  | 0 => ⟨fun h he => absurd (by rw [← h, skipFrom]) he, fun h he => absurd (by rw [← h, skipFrom]) he,
      fun h he => absurd (by rw [← h, skipFrom]) he⟩
  | n + 1 => by
    have ih := skipFrom_spec hs n
    refine ⟨fun {depth i e} h he t => ?_, fun {depth i e} h he t p hp => ?_, fun {depth i e} h he t p hp => ?_⟩
    · simp only [skipFrom] at h
      split at h
      case isFalse => exact absurd h.symm he
      next hj =>
      split at h
      · next hb =>
        split at h
        case isFalse => exact absurd h.symm he
        next hk =>
        split at h
        · next hb' =>
          subst h
          have hlt : t.size < (t.push (openEntry (skipWs a i) 2)).size := by simp
          obtain ⟨k1, k2, k3⟩ := closed_array (j := skipWs a i) hlt (by rw [entryAt_push, ite_eq_left rfl])
          exact ⟨_, ⟨by simp, fun q hq => by rw [entryAt_setRest_ne (by omega), entryAt_push_lt hq], by rw [k3]; simp,
            ⟨hj, by rw [k1, byteKind_array hb]⟩⟩, fun st => go_arrayEmpty rfl hj hb rfl hk hb'⟩
        · next hb' =>
          split at h
          · exact absurd h.symm he
          obtain ⟨t1, hle1, hkeep, hgo⟩ := ih.2.1 h he (t.push (openEntry (skipWs a i) 2)) t.size (by simp)
          simp only [Array.size_push] at hle1
          obtain ⟨k1, k2, k3⟩ := closed_array (j := skipWs a i) (t := t) (t1 := t1) (by omega)
            (by rw [hkeep t.size (by simp), entryAt_push, ite_eq_left rfl])
          exact ⟨_, ⟨by rw [size_setRest t1 t.size (t1.size - t.size)]; omega, fun q hq => by
              rw [entryAt_setRest_ne (by omega), hkeep q (by simp; omega), entryAt_push_lt hq],
            by rw [k3, size_setRest t1 t.size (t1.size - t.size)], ⟨hj, by rw [k1, byteKind_array hb]⟩⟩,
            fun st => by rw [go_arrayOpen rfl hj hb rfl hk hb', hgo]⟩
      split at h
      · next hb =>
        split at h
        case isFalse => exact absurd h.symm he
        next hk =>
        split at h
        · next hb' =>
          subst h
          have hlt : t.size < (t.push (openEntry (skipWs a i) 3)).size := by simp
          obtain ⟨k1, k2, k3⟩ := closed_object (j := skipWs a i) hlt (by rw [entryAt_push, ite_eq_left rfl])
          exact ⟨_, ⟨by simp, fun q hq => by rw [entryAt_setRest_ne (by omega), entryAt_push_lt hq], by rw [k3]; simp,
            ⟨hj, by rw [k1, byteKind_object hb]⟩⟩, fun st => go_objectEmpty rfl hj hb rfl hk hb'⟩
        · next hb' =>
          split at h
          · exact absurd h.symm he
          obtain ⟨t1, hle1, hkeep, hgo⟩ := ih.2.2 h he (t.push (openEntry (skipWs a i) 3)) t.size (by simp)
          simp only [Array.size_push] at hle1
          obtain ⟨k1, k2, k3⟩ := closed_object (j := skipWs a i) (t := t) (t1 := t1) (by omega)
            (by rw [hkeep t.size (by simp), entryAt_push, ite_eq_left rfl])
          exact ⟨_, ⟨by rw [size_setRest t1 t.size (t1.size - t.size)]; omega, fun q hq => by
              rw [entryAt_setRest_ne (by omega), hkeep q (by simp; omega), entryAt_push_lt hq],
            by rw [k3, size_setRest t1 t.size (t1.size - t.size)], ⟨hj, by rw [k1, byteKind_object hb]⟩⟩,
            fun st => by rw [go_objectOpen rfl hj hb rfl hk hb', hgo]⟩
      · obtain ⟨_, hg, hgo⟩ := skipScalar_spec h he hs t
        exact ⟨_, hg, hgo⟩
    · simp only [skipFrom] at h
      split at h
      · exact absurd h.symm he
      next hc =>
      obtain ⟨t2, hg, hgo⟩ := ih.1 rfl hc t
      have l2 := hg.lt
      split at h
      case isFalse => exact absurd h.symm he
      next hj =>
      split at h
      · next hb =>
        obtain ⟨t1, hle, hkeep, hgo1⟩ := ih.2.1 h he t2 p (by omega)
        exact ⟨t1, by omega, fun q hq => by rw [hkeep q (by omega), hg.keep q hq],
          fun st => by rw [hgo, go_arrayNext rfl hj hb, hgo1]⟩
      split at h
      · next hb =>
        subst h
        exact ⟨t2, by omega, fun q hq => hg.keep q hq, fun st => by rw [hgo, go_arrayClose rfl hj hb]⟩
      · exact absurd h.symm he
    · simp only [skipFrom] at h
      split at h
      · exact absurd h.symm he
      next hc0 =>
      obtain ⟨y, -, -, -, hgo0, -⟩ := memberFrom_spec hc0 hs
      split at h
      · exact absurd h.symm he
      next hc =>
      obtain ⟨t2, hg, hgo⟩ := ih.1 rfl hc (t.push y)
      have l2 := hg.lt
      simp only [Array.size_push] at l2
      split at h
      case isFalse => exact absurd h.symm he
      next hj =>
      split at h
      · next hb =>
        obtain ⟨t1, hle, hkeep, hgo1⟩ := ih.2.2 h he t2 p (by omega)
        exact ⟨t1, by omega, fun q hq => by rw [hkeep q (by omega), hg.keep q (by simp; omega), entryAt_push_lt hq],
          fun st => by rw [hgo0, hgo, go_objectNext rfl hj hb, hgo1]⟩
      split at h
      · next hb =>
        subst h
        exact ⟨t2, by omega, fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt hq],
          fun st => by rw [hgo0, hgo, go_objectClose rfl hj hb]⟩
      · exact absurd h.symm he

theorem unknownFrom_spec {i : USize} (h : unknownFrom a names i ≠ 0) (hs : a.size < USize.size) (tk : Array Nat) :
    ∃ t2 : Array Nat, tk.size + 1 < t2.size ∧ (∀ q < tk.size, entryAt t2 q = entryAt tk q) ∧
      sizeAt t2 (tk.size + 1) = t2.size - (tk.size + 1) ∧ NotName a names t2 tk.size ∧
      ∀ st, go a .name i tk st = go a .after (unknownFrom a names i) t2 st := by
  have hn := h
  simp only [unknownFrom] at hn
  split at hn
  · exact absurd rfl hn
  next hc =>
  obtain ⟨y, j, v, hok, hgo0, hstr⟩ := memberFrom_spec hc hs
  obtain ⟨t2, hg, hgo⟩ := (skipFrom_spec hs _).1 rfl hn (tk.push y)
  have l2 := hg.lt
  have s2 := hg.size
  simp only [Array.size_push] at l2 s2
  refine ⟨t2, by omega, fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt hq], s2, fun d hd hp k hk => ?_,
    fun st => by simp only [unknownFrom, hc, ite_false]; rw [hgo0, hgo]⟩
  rw [hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
  rw [hstr d _ hd hp]
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true, Bool.not_eq_true'] at hok
  rw [stringIs_even hok.1]
  exact hok.2 k hk

theorem unknownAt_spec {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} (hat : At a i0 t0 cur first tk)
    (h : memberAt a cur first (unknownFrom a names) ≠ 0) (hs : a.size < USize.size) :
    ∃ t2 : Array Nat, At a i0 t0 (memberAt a cur first (unknownFrom a names)) false t2 ∧ tk.size + 1 < t2.size ∧
      (∀ q < tk.size, entryAt t2 q = entryAt tk q) ∧ sizeAt t2 (tk.size + 1) = t2.size - (tk.size + 1) ∧
      NotName a names t2 tk.size := by
  obtain ⟨i, hi, hgo⟩ := memberAt_spec hat h
  rw [hi] at h ⊢
  obtain ⟨t2, hlt, hkeep, hsz, hnn, hgo2⟩ := unknownFrom_spec h hs tk
  obtain ⟨hj, hb, hlt0, hkeep0⟩ := hat.base
  exact ⟨t2, .next hj hb (by omega) (fun q hq => by rw [hkeep q (by omega), hkeep0 q hq]) (fun st => by rw [hgo, hgo2]),
    hlt, hkeep, hsz, hnn⟩

theorem skipUnknown_spec (hs : a.size < USize.size) {i0 : USize} {t0 : Array Nat} (cur : USize) (first : Bool) :
    ∀ {tk : Array Nat}, At a i0 t0 cur first tk → skipUnknown a names cur first ≠ cur →
      ∃ tk' : Array Nat, At a i0 t0 (skipUnknown a names cur first) false tk' ∧ tk.size ≤ tk'.size ∧
        (∀ q < tk.size, entryAt tk' q = entryAt tk q) ∧ Unknowns a names tk' tk.size tk'.size := by
  fun_induction skipUnknown a names cur first with
  | case1 cur first c h ih =>
    intro tk hat hne
    obtain ⟨t2, hat2, hlt, hkeep, hsz, hnn⟩ := unknownAt_spec hat h.1 hs
    have hu1 : Unknowns a names t2 tk.size t2.size := .step hlt (by rw [hsz]; omega) hnn
      (by rw [hsz, show tk.size + 1 + (t2.size - (tk.size + 1)) = t2.size by omega]; exact .refl _)
    by_cases hc : skipUnknown a names c false = c
    · rw [hc]; exact ⟨t2, hat2, by omega, hkeep, hu1⟩
    · obtain ⟨tk', hat', hle', hkeep', hu'⟩ := ih hat2 hc
      exact ⟨tk', hat', by omega, fun q hq => by rw [hkeep' q (by omega), hkeep q hq],
        unknowns_trans (unknowns_congr hu1 hle' fun r _ h2 => hkeep' r h2) hu'⟩
  | case2 cur first c h => exact fun _ hne => absurd rfl hne

/-! ### The parts of the law -/

/-- Unknown members skipped before the rest. -/
theorem result_skip {γ : Type} {o : ReadOptions} {i : Nat} {kr : {d : Doc} → d.Node → Array Nat → d.Decode γ} {i0 e : USize}
    {t0 tk tk' : Array Nat} {y : γ} (hsk : skip = true) (hu : Unknowns a names tk' tk.size tk'.size) (hle : tk.size ≤ tk'.size)
    (hlt0 : t0.size < tk.size) (hkeep : ∀ q < tk.size, entryAt tk' q = entryAt tk q)
    (h : Result o a names skip i kr i0 t0 tk' e y) : Result o a names skip i kr i0 t0 tk e y := by
  obtain ⟨t', ks, hle', hkeep', hcl, hm, hread⟩ := h
  have hu' := unknowns_congr hu hle' fun r h1 h2 => hkeep' r h2 (by omega)
  obtain ⟨ks', hm', hsl⟩ := unknowns_prepend hsk hu' hm
  exact ⟨t', ks', by omega, fun q h1 h2 => by rw [hkeep' q (by omega) h2, hkeep q h1], hcl, hm',
    fun d hd ho hh s hfit => hread d hd ho hh s fun k hk => by rw [hfit k hk, hsl k]⟩

theorem closeStep {γ : Type} {o : ReadOptions} {i : Nat} (x : γ) {c : USize} {first : Bool} {i0 : USize} {t0 tk : Array Nat}
    (hat : At a i0 t0 c first tk) (hc : closeAt a c ≠ 0) :
    Result o a names skip i (fun _ _ => Doc.Decode.done x) i0 t0 tk (closeAt a c) x := by
  have h := hc
  simp only [closeAt] at h
  split at h
  case isFalse => exact absurd rfl h
  next hj =>
  split at h
  case isFalse => exact absurd rfl h
  next hcb =>
  have hv : closeAt a c = skipWs a c + 1 := by simp only [closeAt]; rw [dite_eq_left hj, ite_eq_left hcb]
  rw [hv]
  obtain ⟨hj0, hb, hlt, hkeep⟩ := hat.base
  have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
  refine ⟨setRest tk t0.size (tk.size - t0.size), [], by simp, fun q h1 h2 => by rw [entryAt_setRest_ne (by omega)],
    closed_at hat hlt hk ?_, by simp [ReadMembers], fun _ _ _ _ _ _ => rfl⟩
  intro st
  cases hat with
  | first => exact go_objectEmpty rfl hj0 hb rfl hj hcb
  | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]

theorem closeLaw {γ : Type} {o : ReadOptions} {i : Nat} (x : γ) :
    RestLaw o a names skip i (closeText a names skip x) (fun _ _ => Doc.Decode.done x) := by
  refine ⟨fun {cur first y e} h hs {i0 t0 tk} hat => ?_⟩
  simp only [closeText] at h
  split at h
  · next hc => cases h; exact closeStep x hat hc
  split at h
  case isFalse => cases h
  next hsk =>
  split at h
  case isFalse => cases h
  next hc =>
  cases h
  by_cases hne : skipUnknown a names cur first = cur
  · rw [hne] at hc ⊢; exact closeStep x hat hc
  obtain ⟨tk', hat', hle, hkeep, hu⟩ := skipUnknown_spec hs cur first hat hne
  obtain ⟨-, -, hlt0, -⟩ := hat.base
  exact result_skip hsk hu hle hlt0 hkeep (closeStep x hat' hc)

theorem fieldStep_law {β γ : Type} [FromJson β] {o : ReadOptions} {i : Nat} {name : String} (hn : names[i]? = some name)
    {dflt : Option β} {k : β → Cont γ} {kr : β → {d : Doc} → d.Node → Array Nat → d.Decode γ}
    (hk : ∀ x, RestLaw o a names skip (i + 1) (k x) (kr x)) {c : USize} {first : Bool} {y : γ} {e : USize}
    (h : fieldStep o a (FromJson.fromText (α := β)).text dflt k (nameAt a c first name) c first = .ok y e) (hs : a.size < USize.size)
    {i0 : USize} {t0 tk : Array Nat} (hat : At a i0 t0 c first tk) :
    Result o a names skip i (fun n s => Doc.Decode.andThen (n.fieldAt β name (s.getD i 0) dflt) (fun x => kr x n s)) i0 t0 tk e y := by
  obtain ⟨hi, hni⟩ := Array.getElem?_eq_some_iff.1 hn
  obtain ⟨-, -, hlt0, hkeep0⟩ := hat.base
  simp only [fieldStep] at h
  split at h
  · next hv =>
    split at h
    case h_2 => cases h
    next x e1 hx =>
    obtain ⟨y0, hgo0, hname⟩ := nameAt_spec hat hv hs
    obtain ⟨t2, hg, hgo2, hr⟩ := (FromJson.fromText (α := β)).law.holds hx hs (tk.push y0)
    have l2 := hg.lt
    simp only [Array.size_push] at l2
    obtain ⟨hj, hb, -, -⟩ := hat.base
    have hat2 : At a i0 t0 e1 false t2 := .next hj hb (by omega)
      (fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep0 q hq])
      (fun st => by rw [hgo0, hgo2])
    obtain ⟨t', ks, hle, hkeep, hcl, hm, hread⟩ := (hk x).holds h hs hat2
    have hsz : sizeAt t' (tk.size + 1) = t2.size - (tk.size + 1) := by
      rw [sizeAt_congr (hkeep _ (by omega) (by omega)), show tk.size + 1 = (tk.push y0).size by simp, hg.size]
    have hnext : tk.size + 1 + sizeAt t' (tk.size + 1) = t2.size := by rw [hsz]; omega
    refine ⟨t', some i :: ks, by omega, fun q h1 h2 => by rw [hkeep q (by omega) h2, hg.keep q (by simp; omega),
      entryAt_push_lt h1], hcl, ⟨Nat.le_refl _, hi, by omega, fun d hd hp => ?_, by rw [hnext]; exact hm⟩,
      fun d hd ho hh s hfit => ?_⟩
    · rw [hkeep _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
      rw [hni]; exact hname d _ hd hp
    · have hs1 : s.getD i 0 = tk.size + 1 := by rw [hfit i (Nat.le_refl _), slotOf, ite_eq_left rfl]
      have hh2 : Holds d t2 (tk.size + 1) := holds_mono hh (by omega) (by omega) fun q h1 h2 => hkeep q (by omega) (by omega)
      have hx' : FromJson.read (node d (tk.push y0).size) = .ok x := hr d hd ho (by simpa using hh2)
      rw [Array.size_push] at hx'
      have hfit' : FitsSlots t' (i + 1) s t2.size ks := fun k hk => by
        rw [hfit k (by omega), slotOf, ite_eq_right (by omega), hnext]
      simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs1, Nat.add_one_ne_zero, ite_false, hx']
      exact hread d hd ho hh s hfit'
  · next hv =>
    split at h
    case h_2 => cases h
    next x =>
    obtain ⟨t', ks, hle, hkeep, hcl, hm, hread⟩ := (hk x).holds h hs hat
    refine ⟨t', ks, hle, hkeep, hcl, members_mono hm (Nat.le_succ i), fun d hd ho hh s hfit => ?_⟩
    have hs0 : s.getD i 0 = 0 := by rw [hfit i (Nat.le_refl _)]; exact slotOf_lt hm (Nat.lt_succ_self i)
    simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs0, ite_true]
    exact hread d hd ho hh s fun k hk => hfit k (by omega)

theorem fieldLaw {β γ : Type} [FromJson β] {o : ReadOptions} {i : Nat} {name : String} (hn : names[i]? = some name)
    {dflt : Option β} {k : β → Cont γ} {kr : β → {d : Doc} → d.Node → Array Nat → d.Decode γ}
    (hk : ∀ x, RestLaw o a names skip (i + 1) (k x) (kr x)) :
    RestLaw o a names skip i (fieldText o a names skip name (FromJson.fromText (α := β)).text dflt k)
      (fun n s => Doc.Decode.andThen (n.fieldAt β name (s.getD i 0) dflt) (fun x => kr x n s)) := by
  refine ⟨fun {cur first y e} h hs {i0 t0 tk} hat => ?_⟩
  simp only [fieldText] at h
  by_cases hc : (if nameAt a cur first name = 0 ∧ skip = true then skipUnknown a names cur first else cur) = cur
  · rw [hc] at h
    simp only [beq_self_eq_true, Bool.and_true, ite_true] at h
    exact fieldStep_law hn hk h hs hat
  · have hsk : nameAt a cur first name = 0 ∧ skip = true := by
      by_cases hsk : nameAt a cur first name = 0 ∧ skip = true
      · exact hsk
      · rw [ite_eq_right hsk] at hc; exact absurd rfl hc
    rw [ite_eq_left hsk] at hc h
    have hb : (skipUnknown a names cur first == cur) = false := by simp [hc]
    simp only [hb, Bool.and_false, Bool.false_eq_true, ite_false, nameAfter] at h
    obtain ⟨tk', hat', hle, hkeep, hu⟩ := skipUnknown_spec hs cur first hat hc
    obtain ⟨-, -, hlt0, -⟩ := hat.base
    exact result_skip hsk.2 hu hle hlt0 hkeep (fieldStep_law hn hk h hs hat')

theorem fold_members {d : Doc} {t : Array Nat} {q0 : Nat} (hd : d.bytes = a) (hh : Holds d t q0)
    {f : Array Nat → d.Node → d.Node → Except d.Error (Array Nat)}
    (hf : ∀ s p k, k < names.size → k < s.size → s.getD k 0 = 0 → (node d p).isString names[k]! = true →
      f s (node d p) (node d (p + 1)) = .ok (s.setIfInBounds k (p + 1)))
    (hn : skip = true → ∀ s p, s.size = names.size → (∀ k (h : k < names.size), (node d p).isString names[k] = false) →
      f s (node d p) (node d (p + 1)) = .ok s) :
    ∀ {p i : Nat} {ks : List (Option Nat)} {s : Array Nat}, q0 ≤ p → ReadMembers a names skip t p i ks → s.size = names.size →
      (∀ k, some k ∈ ks → s.getD k 0 = 0) →
      Doc.Node.foldMembersFrom d.packed (fun x p => f x (node d p) (node d (p + 1))) p (t.size - p) s = .ok (slots t p ks s)
  | p, _, [], s, _, hm, _, _ => by
    simp only [ReadMembers] at hm
    subst hm
    rw [Doc.Node.foldMembersFrom]; simp [slots]
  | p, _, some k :: ks, s, hp, ⟨_, hk, hlt, hname, hm⟩, hs, hz => by
    have hsz : sizeAt d.packed (p + 1) = sizeAt t (p + 1) := sizeAt_congr (hh.2 _ (by omega) hlt)
    have hle := members_le hm
    have hge := members_ge hm
    rw [Doc.Node.foldMembersFrom]
    simp only [show 0 < t.size - p by omega, ite_true, hsz, show p < d.packed.size by have := hh.1; omega, dite_true]
    rw [hf s p k hk (by omega) (hz k (by simp)) (by rw [getElem!_pos names k hk]; exact hname d hd (hh.2 p hp (by omega)))]
    simp only
    rw [show t.size - p - 1 - sizeAt t (p + 1) = t.size - (p + 1 + sizeAt t (p + 1)) by omega, slots]
    exact fold_members hd hh hf hn (by omega) hm (by simp [hs]) fun k' hk' => by
      have := hge k' hk'
      simp [show k ≠ k' by omega]
      simpa using hz k' (by simp [hk'])
  | p, _, none :: ks, s, hp, ⟨hsk, hlt, hnn, hm⟩, hs, hz => by
    have hsz : sizeAt d.packed (p + 1) = sizeAt t (p + 1) := sizeAt_congr (hh.2 _ (by omega) hlt)
    have hle := members_le hm
    rw [Doc.Node.foldMembersFrom]
    simp only [show 0 < t.size - p by omega, ite_true, hsz, show p < d.packed.size by have := hh.1; omega, dite_true]
    rw [hn hsk s p hs (hnn d hd (hh.2 p hp (by omega)))]
    simp only
    rw [show t.size - p - 1 - sizeAt t (p + 1) = t.size - (p + 1 + sizeAt t (p + 1)) by omega, slots]
    exact fold_members hd hh hf hn (by omega) hm hs fun k' hk' => hz k' (by simp [hk'])

theorem foldMembers_members {d : Doc} {t : Array Nat} {q0 : Nat} (hd : d.bytes = a) (hh : Holds d t q0)
    (hcode : (node d q0).code = kObject) (hin : (node d q0).entriesInside = t.size - (q0 + 1))
    {f : Array Nat → d.Node → d.Node → Except d.Error (Array Nat)}
    (hf : ∀ s p k, k < names.size → k < s.size → s.getD k 0 = 0 → (node d p).isString names[k]! = true →
      f s (node d p) (node d (p + 1)) = .ok (s.setIfInBounds k (p + 1)))
    (hn : skip = true → ∀ s p, s.size = names.size → (∀ k (h : k < names.size), (node d p).isString names[k] = false) →
      f s (node d p) (node d (p + 1)) = .ok s)
    {i : Nat} {ks : List (Option Nat)} (hm : ReadMembers a names skip t (q0 + 1) i ks) :
    (node d q0).foldMembers f (Array.replicate names.size 0) = .ok (slots t (q0 + 1) ks (Array.replicate names.size 0)) := by
  unfold Doc.Node.foldMembers
  simp only [hcode, ite_true, hin, node_slot]
  exact fold_members (s := Array.replicate names.size 0) hd hh hf hn (by omega) hm (by simp)
    fun k _ => by simp [Array.getElem?_replicate]; split <;> rfl

theorem entries_members {d : Doc} {t : Array Nat} {q0 : Nat} (hd : d.bytes = a) (hh : Holds d t q0)
    (hnd : names.toList.Nodup) (hcode : (node d q0).code = kObject)
    (hin : (node d q0).entriesInside = t.size - (q0 + 1)) {i : Nat} {ks : List (Option Nat)}
    (hm : ReadMembers a names skip t (q0 + 1) i ks) {unknown : Option (String → DecodeError.Kind)} (hu : skip = true → unknown = none) :
    (node d q0).entries names unknown = .ok (slots t (q0 + 1) ks (Array.replicate names.size 0)) := by
  unfold Doc.Node.entries
  refine foldMembers_members hd hh hcode hin (fun s p k hk hks hz hstr => ?_) (fun hsk s p hs hnot => ?_) hm
  · rw [getElem!_pos names k hk] at hstr
    have hpl : (node d p).place names = k := Doc.Node.place_eq hnd hk hstr (Nat.zero_le _)
    simp only [hpl, dite_eq_left hks]
    have hz' : s[k] = 0 := by simpa [hks] using hz
    simp only [Doc.Node.choose, hz', ite_true, node_slot, Array.setIfInBounds_def, dite_eq_left hks]
  · have hpl : (node d p).place names = names.size :=
      Doc.Node.place_none (fun l hl h => by rw [hnot l hl] at h; exact Bool.false_ne_true h) 0
    simp only [hpl, hs, Nat.lt_irrefl, dite_false, hu hsk]

theorem objectLaw {γ : Type} {unknown : Option (String → DecodeError.Kind)} {body : ReadOptions → ByteArray → Cont γ}
    {kr : {d : Doc} → d.Node → Array Nat → d.Decode γ} (hb : ∀ o a, RestLaw o a names skip 0 (body o a) kr)
    (hu : skip = true → unknown = none) :
    TextLaw (fun n => Doc.Decode.andThen (n.entries names unknown) (kr n)) (objectText names body) := by
  refine ⟨fun {o a i e x} h hs t => ?_⟩
  simp only [objectText] at h
  split at h
  case isFalse => cases h
  next hj =>
  split at h
  case isFalse => cases h
  next hbr =>
  split at h
  case isFalse => cases h
  next hdist =>
  obtain ⟨t', ks, hle, -, hcl, hm, hread⟩ := (hb o a).holds h hs (.first hj hbr)
  refine ⟨t', hcl.grows, hcl.go, fun d hd ho hh => ?_⟩
  have hnd : names.toList.Nodup := by simpa [Doc.Node.distinctNames] using hdist
  have e0 : entryAt d.packed t.size = entryAt t' t.size := hh.2 t.size (Nat.le_refl _) hcl.grows.lt
  have hcode : (node d t.size).code = kObject := by
    simp only [Doc.Node.code, node_slot, kindAt, e0]; have := hcl.kind; simp only [kindAt] at this; exact this
  have hin : (node d t.size).entriesInside = t'.size - (t.size + 1) := by
    simp only [Doc.Node.entriesInside, node_slot, e0, hcl.rest]; omega
  simp only [Array.size_push] at hm
  show Doc.Decode.andThen ((node d t.size).entries names unknown) (kr (node d t.size)) = _
  rw [entries_members hd hh hnd hcode hin hm hu]
  exact hread d hd ho hh _ (by simpa using fits_slots hm)

end

end JsonLib.Internal
