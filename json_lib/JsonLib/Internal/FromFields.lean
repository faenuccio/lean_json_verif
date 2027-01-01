/-
# Derived structures straight from the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

The reader from the text of a derived structure goes through the members in the order of the fields. It knows the next member: where
its value begins, and the place of its name in `names`, or that the object ends. If that is the field, the value is read with the
reader from the text of the field, and the member after it is found. Otherwise the field is absent and takes its default, or the
reader gives up; an absent field costs a comparison. The next member is found by `nextMember`, which skips the members with names,
without escapes, that are not of any field, values of every kind included (`skipFrom`), if the type has `json_allow_unknown`, and looks
for the place of the name from the field on. After a value, if the member has the name of the next field, or the object ends, the
reader does not search. A member that is out of order or repeated, or has an escape in its name, makes the reader give up, and the
text is read by way of the index, which also gives every error.

The law is composed field by field (`fieldLaw`, `closeLaw`), as the derived reader is: `RestLaw` says what the rest of the reader from
a field on does at the next member (`Next`). Where the reader reads the object, the members read are those of the object, unknown
ones (`none`) and those with names of increasing places in `names` (`ReadMembers`), so that `Doc.Node.entries` gives for each field
the entry of its value, or 0 if it is absent (`objectLaw`). The deriving handler generates the reader and the proof from these parts.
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

/-- Every byte of `s` stands for itself in a string (`isPlain`: ASCII, and no control character, `"` or `\`): the text
`"s"` is a string without escapes, and it is `s`. -/
def plainName (s : @& String) : Bool := s.toUTF8.data.all isPlain

/-- After the quote at `q`, the bytes of `s`, a quote, and a colon: the position after the colon; 0 if not. For a `plainName`
this is `nameFrom`, with no call of `stringEnd`: the quote ends the string, and the bytes between are those of `s`, without
escapes. The end is computed in `USize`: the size of `s` below that of `a` and `q < k` rule out that it wraps around where
`a.size < USize.size`, so that `k` is the end in `Nat` (`rawNameFrom_eq`). -/
@[inline] def rawNameFrom (a : @& ByteArray) (q : USize) (s : @& String) : USize :=
  let k := q + 1 + s.utf8ByteSize.toUSize
  if h : s.utf8ByteSize < a.size ∧ q < k ∧ k < a.usize then
    if a.uget k (lt_size h.2.2) = 0x22 ∧ equalFrom a (q + 1) s 0 then
      let c := skipWs a (k + 1)
      if hc : c < a.usize then
        if a.uget c (lt_size hc) = 0x3A then c + 1 else 0
      else 0
    else 0
  else 0

/-- `nameAt`, where it answers, for a name `s` without escapes in the text: the next member has the name `s`, and the position
of its value; 0 if not, or if the name in the text has escapes. After the `{` if `first`, else after a value, so that a `,`
comes first. A `plainName` is compared byte for byte (`rawNameFrom`), with no call of `stringEnd`; any other name as `nameAt`
compares it. Where it answers, it answers as `nameAt` does (`plainNameAt_eq`). -/
@[inline] def plainNameAt (a : @& ByteArray) (cur : USize) (first : Bool) (s : @& String) : USize :=
  if plainName s then
    let j := skipWs a cur
    if h : j < a.usize then
      if first || a.uget j (lt_size h) == 0x2C then
        let q := if first then j else skipWs a (j + 1)
        if hq : q < a.usize then
          if a.uget q (lt_size hq) = 0x22 then rawNameFrom a q s else 0
        else 0
      else 0
    else 0
  else nameAt a cur first s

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

/-! ## The next member -/

/-- The name of `l` bytes at `p`, without escapes, is `s`: its length first. -/
@[inline] def nameAtIs (a : @& ByteArray) (p : USize) (l : Nat) (s : @& String) : Bool := l == s.utf8ByteSize && equalFrom a p s 0

/-- The place of the name of `l` bytes at `p`, without escapes, among `names` from `k` to before `m`; `m` if there is none. -/
def fieldOf (a : @& ByteArray) (p : USize) (l : Nat) (names : @& Array String) (k m : Nat) : Nat :=
  if h : k < m ∧ k < names.size then
    if nameAtIs a p l names[k] then k else fieldOf a p l names (k + 1) m
  else m
termination_by m - k

/-- The position `c` and the place `k`, below `2 ^ 32`, in one number. From a text of 2 GB on, it is above the numbers that Lean keeps
without allocation, so that each member then costs an allocation; the result is the same. -/
@[inline] def packNext (c : USize) (k : Nat) : Nat := (c.toNat <<< 32) + k

/-- The next member from `cur`, which is after the `{` if `first` and else after a value, with the unknown members before it skipped
if `skip`: `packNext c k`, where `c` is the position of its value and `k` the place of its name in `names`, from `hint` on; or, at the
end of the object, `c` is the position after it and `k` is `names.size`. 0 if neither: a name with an escape, one before `hint`, an
unknown one if not `skip`, a value skipped with more than 1,023 arrays and objects inside each other, or no object. -/
def nextMember (a : @& ByteArray) (names : @& Array String) (skip : Bool) (hint : Nat) (cur : USize) (first : Bool) : Nat :=
  let j := skipWs a cur
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x7D then packNext (j + 1) names.size
    else if first || b == 0x2C then
      let i := if first then j else j + 1
      let q := skipWs a i
      if hq : q < a.usize then
        if a.uget q (lt_size hq) = 0x22 then
          let v := stringEnd a (q + 1) false
          let e := (v / 2).toUSize
          if i < e ∧ v % 2 = 0 then
            let c := skipWs a e
            if hc : c < a.usize then
              if a.uget c (lt_size hc) = 0x3A then
                let l := v / 2 - 1 - (q + 1).toNat
                let k := fieldOf a (q + 1) l names hint names.size
                if k < names.size then packNext (c + 1) k
                else if skip && fieldOf a (q + 1) l names 0 hint == hint then
                  let stop := skipFrom a (2 * a.size + 2) 1023 .value (c + 1)
                  if _h : stop ≠ 0 ∧ cur < stop then nextMember a names skip hint stop false else 0
                else 0
              else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  else 0
termination_by USize.size - cur.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.1 _h.2
  have h2 := USize.toNat_lt_size stop
  show USize.size - stop.toNat < USize.size - cur.toNat
  omega

/-! ## The reader -/

/-- Whether unknown members are skipped: if the type skips them, and the options do not refuse repeated names. A skipped member could
have the name of another member, or could contain an object with a repeated name, and neither is seen without the index. So with
`repeatedNames := .reject` a reader from the text gives up on an unknown member, and the reader from the index reads it. -/
@[inline] def skipFor (o : ReadOptions) (skip : Bool) : Bool :=
  skip && (match o.repeatedNames with | .reject => false | _ => true)

theorem skipFor_reject {o : ReadOptions} {skip : Bool} (h : o.repeatedNames = .reject) : skipFor o skip = false := by
  simp [skipFor, h]

theorem skip_of_skipFor {o : ReadOptions} {skip : Bool} (h : skipFor o skip = true) : skip = true := by
  simp only [skipFor, Bool.and_eq_true] at h; exact h.1

/-- The rest of a reader of an object, at the next member: its value at `v`, and the place `k` of its name; or, if `k` is
`names.size`, the end of the object before `v`. -/
abbrev Cont (γ : Type) : Type := USize → Nat → TextResult γ

/-- The rest `k` at the next member `p`, from `nextMember`. -/
@[inline] def withNext {γ : Type} (p : Nat) (k : Cont γ) : TextResult γ :=
  if p = 0 then .fail else k (p >>> 32).toUSize (p &&& 4294967295)

/-- The field `i`, read by `r` if it is the next member, or else absent with the default `dflt`; then `k`. `next` is the name of the
next field, none after the last: if the member after the value has that name, or the object ends, there is no search. An absent
field costs a comparison. -/
@[inline] def fieldText {β γ : Type} (o : ReadOptions) (a : @& ByteArray) (names : @& Array String) (skip : Bool) (i : Nat)
    (next : Option String) (r : TextReader β) (dflt : Option β) (k : β → Cont γ) : Cont γ := fun v n =>
  if n = i then
    match r o a v with
    | .ok x e =>
      let c := match next with
        | some s => plainNameAt a e false s
        | none => closeAt a e
      if c ≠ 0 then k x c (i + 1) else withNext (nextMember a names (skipFor o skip) (i + 1) e false) (k x)
    | .fail => .fail
  else
    match dflt with
    | some x => k x v n
    | none => .fail

/-- The end of the object, with the result `x`. -/
@[inline] def closeText {γ : Type} (names : @& Array String) (x : γ) : Cont γ := fun v n =>
  if n = names.size then .ok x v else .fail

/-- An object with the fields `names`, whose members `body` reads. `first` is the name of the first field, none if there is none: if
the first member has that name there is no search. An empty object gives `dflts`, the result with every field absent, which is
computed once. -/
@[inline] def objectText {γ : Type} (names : Array String) (skip : Bool) (first : Option String) (dflts : Option γ)
    (body : ReadOptions → ByteArray → Cont γ) : TextReader γ :=
  fun o a i =>
    let j := skipWs a i
    if h : j < a.usize then
      if a.uget j (lt_size h) = 0x7B then
        if Doc.Node.distinctNames names && names.size < 4294967296 then
          let c := match first with
            | some s => plainNameAt a (j + 1) true s
            | none => 0
          if c ≠ 0 then body o a c 0
          else
            let e := closeAt a (j + 1)
            if e ≠ 0 then
              match dflts with
              | some x => .ok x e
              | none => .fail
            else withNext (nextMember a names (skipFor o skip) 0 (j + 1) true) (body o a)
        else .fail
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

/-- The entry `p` of `t` is a name that is `s`, as `repeatedName?` reads it, with either treatment of lone surrogates. -/
def NameStr (a : ByteArray) (t : Array Nat) (p : Nat) (s : String) : Prop :=
  ∀ r, string? a r (startAt t p + 1).toUSize (stringAt t p) = some s

/-- `y` is the entry of a name that is `s`, wherever it stands. -/
def NameEntry (a : ByteArray) (y : Nat) (s : String) : Prop :=
  ∀ (T : Array Nat) (p : Nat), entryAt T p = y → kindAt T p = kString ∧ NameStr a T p s

/-- The entry `p` of `t` is a name that is `s`, in every document of the text `a` that has this entry, and for `repeatedName?`. -/
def NameIs (a : ByteArray) (t : Array Nat) (p : Nat) (s : String) : Prop :=
  (∀ d : Doc, d.bytes = a → entryAt d.packed p = entryAt t p → (node d p).isString s = true) ∧ NameStr a t p s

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
    (o.repeatedNames = .reject → skip = false → Fresh a (o.loneSurrogates == .replace) t' tk.size t'.size) ∧
    ∀ d : Doc, d.bytes = a → d.options = o → Holds d t' t0.size → ∀ s, FitsSlots t' i s tk.size ks → kr (node d t0.size) s = .ok y

/-- At the next member `k`, with its value at `v`, of the object that begins at `skipWs a i0`, after the entries `tk`: after unknown
members, with the entries `tu`, the object ends before `v` if `k` is `names.size`, and else the member has the name `names[k]`. -/
def Next (a : ByteArray) (names : Array String) (skip : Bool) (i0 : USize) (t0 tk : Array Nat) (v : USize) (k : Nat) : Prop :=
  ∃ tu : Array Nat, ∃ cur : USize, ∃ first : Bool, At a i0 t0 cur first tu ∧ t0.size < tk.size ∧ tk.size ≤ tu.size ∧
    (∀ q < tk.size, entryAt tu q = entryAt tk q) ∧ Unknowns a names tu tk.size tu.size ∧ (tk.size < tu.size → skip = true) ∧
    k ≤ names.size ∧ (k = names.size → Closed a i0 t0 v (setRest tu t0.size (tu.size - t0.size))) ∧
    ∀ h : k < names.size, ∃ y : Nat, (∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → (node d p).isString names[k] = true) ∧
      NameEntry a y names[k] ∧ ∀ st, go a .value i0 t0 st = go a .value v (tu.push y) (.object t0.size st)

/-- `next` is the name of the field `i`, or none if there are `i` fields. -/
def NameOrEnd (names : Array String) (i : Nat) : Option String → Prop
  | some s => names[i]? = some s
  | none => names.size = i

/-- What the rest `kt` of a reader from the text does, from the field `i` on, against the rest `kr` of the derived reader. -/
structure RestLaw {γ : Type} (o : ReadOptions) (a : ByteArray) (names : Array String) (skip : Bool) (i : Nat) (kt : Cont γ)
    (kr : {d : Doc} → d.Node → Array Nat → d.Decode γ) : Prop where
  holds : ∀ {v : USize} {k : Nat} {y : γ} {e : USize}, kt v k = .ok y e → a.size < USize.size → names.size < 4294967296 →
    ∀ {i0 : USize} {t0 tk : Array Nat}, i ≤ k → Next a names skip i0 t0 tk v k → Result o a names skip i kr i0 t0 tk e y

/-- Unknown members are ignored. -/
theorem ignoresUnknown {α : Type} : true = true → (none : Option α) = none := fun _ => rfl

/-- No member is skipped. -/
theorem skipsNone {α : Type} (u : Option α) : false = true → u = none := fun h => nomatch h

/-! ## Names compared byte for byte -/

namespace RawName

theorem uget_eq {a : ByteArray} {i : USize} (h : i < a.usize) : a.uget i (lt_size h) = a[i.toNat]'(lt_size h) := rfl

theorem usize_toNat_lt {a : ByteArray} (hs : a.size < USize.size) {n : Nat} (h : n < a.size) : n.toUSize.toNat = n :=
  USize.toNat_ofNat_of_lt' (by omega)

/-- `plainEnd` runs over plain bytes to the first byte that is not. -/
theorem plainEnd_run {a : ByteArray} : ∀ (n : Nat) {i k : USize}, k.toNat = i.toNat + n →
    (∀ m, i.toNat ≤ m → m < k.toNat → ∃ h : m < a.size, isPlain a[m] = true) →
    ∀ (hk : k < a.usize), isPlain (a.uget k (lt_size hk)) = false → plainEnd a i = k
  | 0, i, k, e, _, hk, hb => by
    have : k = i := USize.toNat_inj.1 (by omega)
    subst this
    rw [plainEnd, dite_eq_left hk, ite_eq_right (by simp [hb])]
  | n + 1, i, k, e, hp, hk, hb => by
    obtain ⟨hi, hbi⟩ := hp i.toNat (Nat.le_refl _) (by omega)
    have hiu : i < a.usize := by
      rw [USize.lt_iff_toNat_lt] at hk ⊢; omega
    rw [plainEnd, dite_eq_left hiu, ite_eq_left (by rw [uget_eq hiu]; exact hbi)]
    exact plainEnd_run n (by rw [toNat_succ hiu]; omega)
      (fun m h1 h2 => hp m (by rw [toNat_succ hiu] at h1; omega) h2) hk hb

/-- The bytes of `s` stand at `p`, where `equalFrom` says so. -/
theorem bytes_of_equalFrom {a : ByteArray} {s : String} {p : USize} (hs : a.size < USize.size) (h : equalFrom a p s 0 = true)
    (hn : p.toNat + s.utf8ByteSize ≤ a.size) :
    ∀ m (hm : m < s.utf8ByteSize), ∃ h : p.toNat + m < a.size, a[p.toNat + m] = s.toByteArray[m]'(by simpa using hm) := by
  intro m hm
  have hlt : p.toNat + m < a.size := by omega
  refine ⟨hlt, ?_⟩
  have := equalFrom_get h hs m (Nat.zero_le _) hm (by simpa using hlt)
  simp only [Nat.sub_zero] at this
  rw [getElem?_pos a _ hlt, getElem?_pos s.toByteArray _ (by simpa using hm)] at this
  exact Option.some.inj this

theorem plain_bytes {s : String} (hp : plainName s = true) :
    ∀ m (h : m < s.toByteArray.size), isPlain s.toByteArray[m] = true := by
  intro m h
  simp only [plainName, Array.all_eq_true] at hp
  exact hp m h

/-- A plain name `s` at `p`, followed by a quote at `n`: the string from `p` ends there, without escapes. -/
theorem stringEnd_plain {a : ByteArray} {s : String} {p : USize} {n : Nat} (hs : a.size < USize.size) (hp : plainName s = true)
    (hn : n = p.toNat + s.utf8ByteSize) (hlt : n < a.size) (hq : a[n] = 0x22) (he : equalFrom a p s 0 = true) :
    stringEnd a p false = 2 * (n + 1) := by
  have hnu : n.toUSize.toNat = n := usize_toNat_lt hs hlt
  have hk : n.toUSize < a.usize := by
    rw [USize.lt_iff_toNat_lt, hnu]; simpa [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs] using hlt
  have hb : a.uget n.toUSize (lt_size hk) = 0x22 := by rw [uget_eq hk]; simp only [hnu]; exact hq
  have hpl : plainEnd a p = n.toUSize := by
    refine plainEnd_run s.utf8ByteSize (by rw [hnu]; omega) (fun m h1 h2 => ?_) hk (by rw [hb]; decide)
    rw [hnu] at h2
    obtain ⟨hm, hv⟩ := bytes_of_equalFrom hs he (by omega) (m - p.toNat) (by omega)
    refine ⟨by omega, ?_⟩
    have e : p.toNat + (m - p.toNat) = m := by omega
    simp only [e] at hv
    rw [hv]; exact plain_bytes hp _ _
  rw [stringEnd, hpl, dite_eq_left hk, ite_eq_left hb, toNat_succ hk, hnu]
  simp

theorem toUSize_succ_nat {a : ByteArray} (hs : a.size < USize.size) {n : Nat} (h : n < a.size) :
    (n + 1).toUSize = n.toUSize + 1 := by
  apply USize.toNat_inj.1
  have h1 : (n + 1).toUSize.toNat = n + 1 := USize.toNat_ofNat_of_lt' (by omega)
  have hk : n.toUSize < a.usize := by
    rw [USize.lt_iff_toNat_lt, usize_toNat_lt hs h]; simpa [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs] using h
  rw [h1, toNat_succ hk, usize_toNat_lt hs h]

theorem add_mod_size {x y S : Nat} (hx : x < S) (hy : y < S) : (x + y) % S = if x + y < S then x + y else x + y - S := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The end `q + 1 + m` of a name computed in `USize`, as `rawNameFrom` and `rawStringFrom` do: where `a.size < USize.size`,
their test (`m` below the size of `a`, no wrap around, below the size of `a`) is that the end in `Nat` is below the size of `a`,
and then the two ends are the same. -/
theorem raw_end {a : ByteArray} (hs : a.size < USize.size) (q : USize) (m : Nat) :
    ((m < a.size ∧ q < q + 1 + m.toUSize ∧ q + 1 + m.toUSize < a.usize) ↔ q.toNat + 1 + m < a.size) ∧
    (q.toNat + 1 + m < a.size → q + 1 + m.toUSize = (q.toNat + 1 + m).toUSize) := by
  have hq := q.toNat_lt_size
  have ha : a.usize.toNat = a.size := by simp [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat_of_lt' hs]
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  have hk : ∀ hm : m < USize.size, (q + 1 + m.toUSize).toNat =
      if q.toNat + 1 < USize.size then
        (if q.toNat + 1 + m < USize.size then q.toNat + 1 + m else q.toNat + 1 + m - USize.size)
      else m := by
    intro hm
    rw [USize.toNat_add, USize.toNat_add, h1, Nat.toUSize, USize.toNat_ofNat_of_lt' hm]
    have e : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
    simp only [e]
    by_cases c1 : q.toNat + 1 < USize.size
    · simp only [c1, ↓reduceIte, Nat.mod_eq_of_lt c1, add_mod_size c1 hm]
    · rw [show q.toNat + 1 = USize.size by omega, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hm, ite_eq_right
        (Nat.lt_irrefl _)]
  constructor
  · constructor
    · rintro ⟨hm, hlt, hka⟩
      have hm' : m < USize.size := by omega
      rw [USize.lt_iff_toNat_lt, hk hm'] at hlt
      rw [USize.lt_iff_toNat_lt, hk hm', ha] at hka
      by_cases c1 : q.toNat + 1 < USize.size <;> by_cases c2 : q.toNat + 1 + m < USize.size <;>
        simp only [c1, c2, ↓reduceIte] at hlt hka <;> omega
    · intro h
      have hm' : m < USize.size := by omega
      have c1 : q.toNat + 1 < USize.size := by omega
      have c2 : q.toNat + 1 + m < USize.size := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [USize.lt_iff_toNat_lt, hk hm']; simp only [c1, c2, ↓reduceIte]; omega
      · rw [USize.lt_iff_toNat_lt, hk hm', ha]; simp only [c1, c2, ↓reduceIte]; omega
  · intro h
    have hm' : m < USize.size := by omega
    have c1 : q.toNat + 1 < USize.size := by omega
    have c2 : q.toNat + 1 + m < USize.size := by omega
    apply USize.toNat_inj.1
    rw [hk hm', Nat.toUSize, USize.toNat_ofNat_of_lt' c2]; simp only [c1, c2, ↓reduceIte]

theorem uget_of_toNat {a : ByteArray} {n : Nat} : ∀ (i : USize) (h : i.toNat < a.size), i.toNat = n →
    ∃ hn : n < a.size, a.uget i h = a[n] := by
  intro i h e; subst e; exact ⟨h, rfl⟩

/-- `rawNameFrom`, with its end in `Nat`. -/
theorem rawNameFrom_eq {a : ByteArray} (hs : a.size < USize.size) (q : USize) (s : String) :
    rawNameFrom a q s =
      if h : q.toNat + 1 + s.utf8ByteSize < a.size then
        if a[q.toNat + 1 + s.utf8ByteSize] = 0x22 ∧ equalFrom a (q + 1) s 0 then
          let c := skipWs a ((q.toNat + 1 + s.utf8ByteSize).toUSize + 1)
          if hc : c < a.usize then
            if a.uget c (lt_size hc) = 0x3A then c + 1 else 0
          else 0
        else 0
      else 0 := by
  obtain ⟨hiff, heq⟩ := raw_end hs q s.utf8ByteSize
  unfold rawNameFrom
  dsimp only
  by_cases hn : q.toNat + 1 + s.utf8ByteSize < a.size
  · rw [dite_eq_left (hiff.2 hn), dite_eq_left hn]
    have hu : (q.toNat + 1 + s.utf8ByteSize).toUSize.toNat = q.toNat + 1 + s.utf8ByteSize := usize_toNat_lt hs hn
    simp only [heq hn, (uget_of_toNat _ (by rw [hu]; exact hn) hu).2]
  · rw [dite_eq_right (mt hiff.1 hn), dite_eq_right hn]

/-- `rawNameFrom` is `nameFrom` for a plain name, where it answers. -/
theorem nameFrom_raw {a : ByteArray} {i : USize} {s : String} (hs : a.size < USize.size) (hp : plainName s = true)
    (hq : skipWs a i < a.usize) (hb : a.uget (skipWs a i) (lt_size hq) = 0x22) (h : rawNameFrom a (skipWs a i) s ≠ 0) :
    nameFrom a i s = rawNameFrom a (skipWs a i) s := by
  rw [rawNameFrom_eq hs] at h ⊢
  dsimp only at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hn =>
  split at h
  case isFalse => exact absurd rfl h
  next hc =>
  rw [dite_eq_left hn, ite_eq_left hc]
  have hv := stringEnd_plain hs hp (p := skipWs a i + 1) (n := (skipWs a i).toNat + 1 + s.utf8ByteSize)
    (by rw [toNat_succ hq]) hn hc.1 hc.2
  have he : (stringEnd a (skipWs a i + 1) false / 2).toUSize = ((skipWs a i).toNat + 1 + s.utf8ByteSize).toUSize + 1 := by
    rw [hv, show 2 * ((skipWs a i).toNat + 1 + s.utf8ByteSize + 1) / 2 = (skipWs a i).toNat + 1 + s.utf8ByteSize + 1 by omega,
      toUSize_succ_nat hs hn]
  have hlt : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize := by
    rw [he, USize.lt_iff_toNat_lt, ← toUSize_succ_nat hs hn, USize.toNat_ofNat_of_lt' (by omega)]
    have := le_skipWs a i; omega
  have hname : nameIs a (skipWs a i) (stringEnd a (skipWs a i + 1) false) s = true := by
    simp only [nameIs, hv, Bool.and_eq_true, beq_iff_eq, toNat_succ hq]
    refine ⟨⟨by omega, by omega⟩, hc.2⟩
  simp only [nameFrom, memberFrom]
  rw [dite_eq_left hq, ite_eq_left hb, ite_eq_left ⟨hlt, hname⟩, he]

/-- Where `plainNameAt` answers, it answers as `nameAt` does. -/
theorem plainNameAt_eq {a : ByteArray} {cur : USize} {first : Bool} {s : String} (hs : a.size < USize.size)
    (h : plainNameAt a cur first s ≠ 0) : plainNameAt a cur first s = nameAt a cur first s := by
  by_cases hp : plainName s = true
  case neg => simp only [plainNameAt, hp, Bool.false_eq_true, ite_false]
  simp only [plainNameAt, hp, ite_true] at h ⊢
  split at h
  case isFalse => exact absurd rfl h
  next hj =>
  simp only [nameAt, memberAt]
  rw [dite_eq_left hj]
  cases first with
  | true =>
    simp only [Bool.true_or, ite_true, dite_eq_left hj] at h ⊢
    by_cases hb : a.uget (skipWs a cur) (lt_size hj) = 0x22
    case neg => rw [ite_eq_right hb] at h; exact absurd rfl h
    rw [ite_eq_left hb] at h ⊢
    have hw : skipWs a (skipWs a cur) = skipWs a cur := by
      rw [skipWs, dite_eq_left hj, ite_eq_right (by rw [hb]; decide)]
    have hnb : ¬ a.uget (skipWs a cur) (lt_size hj) = 0x7D := by rw [hb]; decide
    rw [ite_eq_right hnb]
    have hq' : skipWs a (skipWs a cur) < a.usize := by rw [hw]; exact hj
    have hb' : a.uget (skipWs a (skipWs a cur)) (lt_size hq') = 0x22 := by simp only [hw]; exact hb
    have h' : rawNameFrom a (skipWs a (skipWs a cur)) s ≠ 0 := by simp only [hw]; exact h
    rw [nameFrom_raw hs hp hq' hb' h', hw]
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    case isFalse => exact absurd rfl h
    next hf =>
    split at h
    case isFalse => exact absurd rfl h
    next hq =>
    split at h
    case isFalse => exact absurd rfl h
    next hb =>
    rw [ite_eq_left hf, dite_eq_left hq, ite_eq_left hb, dite_eq_left hj,
      ite_eq_left (beq_iff_eq.mp hf), nameFrom_raw hs hp hq hb h]

end RawName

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

/-! ### Names and values skipped -/

theorem stringIs_even {r : Bool} {j : USize} {v : Nat} {s : String} (h : v % 2 = 0) :
    stringIs a r (j + 1) v s = nameIs a j v s := by
  simp [stringIs, nameIs, h]

theorem memberFrom_spec {i : USize} {ok : USize → Nat → Bool} (h : memberFrom a i ok ≠ 0) (hs : a.size < USize.size) :
    ∃ y : Nat, ∃ j : USize, ∃ v : Nat, ok j v = true ∧
      (∀ t st, go a .name i t st = go a .value (memberFrom a i ok) (t.push y) st) ∧
      (∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → ∀ s, (node d p).isString s = stringIs a d.replaces (j + 1) v s) ∧
      ∀ (T : Array Nat) (p : Nat), entryAt T p = y → kindAt T p = kString ∧ startAt T p = j.toNat ∧ stringAt T p = v ∧
        v / 2 ≤ a.size := by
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
  obtain ⟨he, hje, hle⟩ := string_end hs hj hm.1
  refine ⟨stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false),
    skipWs a i, stringEnd a (skipWs a i + 1) false, hm.2, fun t st => by rw [hv, go_name rfl hj hb rfl rfl hm.1 rfl hc hcb],
    fun d p hd hp s => ?_, fun T p hp => by
      have k := decode_string (T := T) (p := p) hp he hje
      exact ⟨k.1, k.2.1, k.2.2, hle⟩⟩
  have k := decode_string (T := d.packed) (p := p) hp he hje
  simp only [Doc.Node.isString, Doc.Node.start, Doc.Node.second, node_slot, k.2.1, k.2.2, toUSize_succ, hd]

theorem nameFrom_spec {i : USize} {s : String} (h : nameFrom a i s ≠ 0) (hs : a.size < USize.size) :
    ∃ y : Nat, (∀ t st, go a .name i t st = go a .value (nameFrom a i s) (t.push y) st) ∧
      (∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → (node d p).isString s = true) ∧ NameEntry a y s := by
  obtain ⟨y, j, v, hok, hgo, hstr, hT⟩ := memberFrom_spec h hs
  have hv : v % 2 = 0 := by simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.1
  refine ⟨y, hgo, fun d p hd hp => ?_, fun T p hp => ?_⟩
  · rw [hstr d p hd hp, stringIs_even hv]
    exact hok
  · obtain ⟨k0, k1, k2, hle⟩ := hT T p hp
    refine ⟨k0, fun r => ?_⟩
    rw [k1, k2, toUSize_succ]
    exact string?_of_stringIs (by rw [stringIs_even hv]; exact hok) hle hs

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
      (∀ (d : Doc) (p : Nat), d.bytes = a → entryAt d.packed p = y → (node d p).isString s = true) ∧ NameEntry a y s := by
  obtain ⟨i, hi, hgo⟩ := memberAt_spec (f := fun i => nameFrom a i s) hat h
  have hi' : nameAt a cur first s = nameFrom a i s := hi
  rw [hi'] at h ⊢
  obtain ⟨y, hgo1, hname, hent⟩ := nameFrom_spec h hs
  exact ⟨y, fun st => by rw [hgo, hgo1], hname, hent⟩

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
    obtain ⟨hg, hgo, -⟩ := number_step (o := {}) (t := t) hj (by simpa using hd) rfl hie
    exact ⟨_, hg.toGrows, hgo⟩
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

/-! ### The next member -/

theorem nameIs_eq {j : USize} {v : Nat} {s : String} (hv : v % 2 = 0) :
    nameIs a j v s = nameAtIs a (j + 1) (v / 2 - 1 - (j + 1).toNat) s := by
  simp [nameIs, nameAtIs, hv]

theorem fieldOf_spec (p : USize) (l : Nat) (k m : Nat) :
    (∀ h : fieldOf a p l names k m < names.size, fieldOf a p l names k m < m →
        nameAtIs a p l names[fieldOf a p l names k m] = true) ∧
      (k ≤ m → k ≤ fieldOf a p l names k m) ∧ fieldOf a p l names k m ≤ m ∧
      (fieldOf a p l names k m = m → ∀ r (h : r < names.size), k ≤ r → r < m → nameAtIs a p l names[r] = false) := by
  fun_induction fieldOf a p l names k m with
  | case1 k hk hn => exact ⟨fun _ _ => hn, fun _ => Nat.le_refl _, by omega, fun h => absurd h (by omega)⟩
  | case2 k hk hn ih =>
    refine ⟨ih.1, fun _ => Nat.le_trans (Nat.le_succ k) (ih.2.1 hk.1), ih.2.2.1, fun h r hr hkr hrm => ?_⟩
    rcases Nat.eq_or_lt_of_le hkr with rfl | hkr
    · simpa using hn
    · exact ih.2.2.2 h r hr hkr hrm
  | case3 k hk =>
    exact ⟨fun _ h => absurd h (Nat.lt_irrefl _), fun h => by omega, Nat.le_refl _, fun _ r hr hkr hrm => absurd hk (by omega)⟩

theorem withNext_pack {γ : Type} {c : USize} {k : Nat} {f : Cont γ} (hc : 0 < c.toNat) (hk : k < 4294967296) :
    withNext (packNext c k) f = f c k := by
  have h1 : packNext c k = c.toNat * 2 ^ 32 + k := by simp [packNext, Nat.shiftLeft_eq]
  have h2 : (c.toNat * 2 ^ 32 + k) >>> 32 = c.toNat := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h3 : (c.toNat * 2 ^ 32 + k) &&& 4294967295 = k := by
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hk]
  simp only [withNext, h1, h2, h3, USize.ofNat_toNat]
  rw [ite_eq_right (by have : 0 < c.toNat * 2 ^ 32 := Nat.mul_pos hc (by decide); omega)]

/-- From `cur`, before the name of a member, as `nextMember` has it. -/
theorem member_go {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} (hat : At a i0 t0 cur first tk) (h : skipWs a cur < a.usize)
    (hb : ¬ a.uget (skipWs a cur) (lt_size h) = 0x7D) (hf : (first || a.uget (skipWs a cur) (lt_size h) == 0x2C) = true) :
    ∀ st, go a .value i0 t0 st = go a .name (if first then skipWs a cur else skipWs a cur + 1) tk (.object t0.size st) := by
  cases hat with
  | first hj0 hb0 => exact fun st => go_objectOpen rfl hj0 hb0 rfl h hb
  | next _ _ _ _ hgo0 =>
    simp only [Bool.false_or, beq_iff_eq] at hf
    exact fun st => by rw [hgo0, go_objectNext rfl h hf]; rfl

/-- The name at `q`, as the indexer has it. -/
theorem name_entry (hs : a.size < USize.size) {i q : USize} (hq : q < a.usize)
    (hie : i < (stringEnd a (q + 1) false / 2).toUSize) (hv : stringEnd a (q + 1) false % 2 = 0) :
    ∀ (d : Doc) (p : Nat), d.bytes = a →
      entryAt d.packed p = stringEntry q (stringEnd a (q + 1) false / 2).toUSize (stringEnd a (q + 1) false) →
        ∀ s, (node d p).isString s = nameIs a q (stringEnd a (q + 1) false) s := by
  intro d p hd hp s
  obtain ⟨he, hje, -⟩ := string_end hs hq hie
  have k := decode_string (T := d.packed) (p := p) hp he hje
  rw [← stringIs_even (r := d.replaces) hv]
  simp only [Doc.Node.isString, Doc.Node.start, Doc.Node.second, node_slot, k.2.1, k.2.2, toUSize_succ, hd]

/-- The name at `q`, for `repeatedName?`, if it is `s` without escapes. -/
theorem name_entry_str (hs : a.size < USize.size) {i q : USize} (hq : q < a.usize)
    (hie : i < (stringEnd a (q + 1) false / 2).toUSize) (hv : stringEnd a (q + 1) false % 2 = 0) {s : String}
    (hn : nameIs a q (stringEnd a (q + 1) false) s = true) :
    NameEntry a (stringEntry q (stringEnd a (q + 1) false / 2).toUSize (stringEnd a (q + 1) false)) s := by
  intro T p hp
  obtain ⟨he, hje, hle⟩ := string_end hs hq hie
  have k := decode_string (T := T) (p := p) hp he hje
  refine ⟨k.1, fun r => ?_⟩
  rw [k.2.1, k.2.2, toUSize_succ]
  exact string?_of_stringIs (by rw [stringIs_even hv]; exact hn) hle hs

theorem close_next {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} (hat : At a i0 t0 cur first tk) (hc : closeAt a cur ≠ 0) :
    Next a names skip i0 t0 tk (closeAt a cur) names.size := by
  have h := hc
  simp only [closeAt] at h
  split at h
  case isFalse => exact absurd rfl h
  next hj =>
  split at h
  case isFalse => exact absurd rfl h
  next hcb =>
  have hv : closeAt a cur = skipWs a cur + 1 := by simp only [closeAt]; rw [dite_eq_left hj, ite_eq_left hcb]
  rw [hv]
  obtain ⟨hj0, hb, hlt0, hkeep0⟩ := hat.base
  have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep0 _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
  refine ⟨tk, cur, first, hat, hlt0, Nat.le_refl _, fun _ _ => rfl, .refl _, fun h => absurd h (by omega), Nat.le_refl _,
    fun _ => closed_at hat hlt0 hk ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
  intro st
  cases hat with
  | first => exact go_objectEmpty rfl hj0 hb rfl hj hcb
  | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]

theorem name_next {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} {i : Nat} {s : String} (hs : a.size < USize.size)
    (hat : At a i0 t0 cur first tk) (hn : names[i]? = some s) (hc : nameAt a cur first s ≠ 0) :
    Next a names skip i0 t0 tk (nameAt a cur first s) i := by
  obtain ⟨hi, hni⟩ := Array.getElem?_eq_some_iff.1 hn
  obtain ⟨y, hgo, hname, hent⟩ := nameAt_spec hat hc hs
  obtain ⟨-, -, hlt0, -⟩ := hat.base
  exact ⟨tk, cur, first, hat, hlt0, Nat.le_refl _, fun _ _ => rfl, .refl _, fun h => absurd h (by omega), Nat.le_of_lt hi,
    fun h => absurd h (by omega), fun _ => ⟨y, fun d p hd hp => by rw [hni]; exact hname d p hd hp, by rw [hni]; exact hent, hgo⟩⟩

theorem key_next {i0 cur : USize} {first : Bool} {t0 tk : Array Nat} {i : Nat} {s : String} (hs : a.size < USize.size)
    (hat : At a i0 t0 cur first tk) (hn : names[i]? = some s) (hc : plainNameAt a cur first s ≠ 0) :
    Next a names skip i0 t0 tk (plainNameAt a cur first s) i := by
  have e := RawName.plainNameAt_eq hs hc
  rw [e] at hc ⊢
  exact name_next hs hat hn hc

theorem nextMember_spec (hs : a.size < USize.size) {hint : Nat} (hh : hint ≤ names.size) {i0 : USize} {t0 : Array Nat}
    (cur : USize) (first : Bool) {tk : Array Nat} (hat : At a i0 t0 cur first tk)
    (hne : nextMember a names skip hint cur first ≠ 0) :
    ∃ c k, nextMember a names skip hint cur first = packNext c k ∧ 0 < c.toNat ∧ hint ≤ k ∧
      Next a names skip i0 t0 tk c k := by
  obtain ⟨hj0, hb0, hlt0, hkeep0⟩ := hat.base
  generalize hp : nextMember a names skip hint cur first = p at hne ⊢
  rw [nextMember] at hp
  dsimp only at hp
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at hp; exact absurd hp.symm hne
  rw [dite_eq_left hj] at hp
  have hj1 := toNat_succ hj
  by_cases hcb : a.uget (skipWs a cur) (lt_size hj) = 0x7D
  · rw [ite_eq_left hcb] at hp
    subst hp
    have hk : entryAt tk t0.size = openEntry (skipWs a i0) 3 := by rw [hkeep0 _ (Nat.le_refl _), entryAt_push, ite_eq_left rfl]
    refine ⟨_, _, rfl, by omega, hh, tk, cur, first, hat, hlt0, Nat.le_refl _, fun _ _ => rfl, .refl _,
      fun h => absurd h (by omega), Nat.le_refl _, fun _ => closed_at hat hlt0 hk ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
    intro st
    cases hat with
    | first => exact go_objectEmpty rfl hj0 hb0 rfl hj hcb
    | next _ _ _ _ hgo => rw [hgo, go_objectClose rfl hj hcb]
  rw [ite_eq_right hcb] at hp
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at hp; exact absurd hp.symm hne
  rw [ite_eq_left hf] at hp
  have hgoM := member_go hat hj hcb hf
  generalize hi : (if first = true then skipWs a cur else skipWs a cur + 1) = i at hp hgoM
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at hp; exact absurd hp.symm hne
  rw [dite_eq_left hq] at hp
  by_cases hqb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hqb] at hp; exact absurd hp.symm hne
  rw [ite_eq_left hqb] at hp
  by_cases hm : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧ stringEnd a (skipWs a i + 1) false % 2 = 0
  case neg => rw [ite_eq_right hm] at hp; exact absurd hp.symm hne
  rw [ite_eq_left hm] at hp
  by_cases hc : skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize < a.usize
  case neg => rw [dite_eq_right hc] at hp; exact absurd hp.symm hne
  rw [dite_eq_left hc] at hp
  by_cases hcc : a.uget (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize) (lt_size hc) = 0x3A
  case neg => rw [ite_eq_right hcc] at hp; exact absurd hp.symm hne
  rw [ite_eq_left hcc] at hp
  have hc1 := toNat_succ hc
  have hname := name_entry hs hq hm.1 hm.2
  have hgoN : ∀ (t : Array Nat) st, go a .name i t st = go a .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)
      (t.push (stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false))) st :=
    fun t st => go_name rfl hq hqb rfl rfl hm.1 rfl hc hcc
  have pk := fieldOf_spec (a := a) (names := names) (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) hint names.size
  by_cases hk : fieldOf a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names hint names.size < names.size
  · rw [ite_eq_left hk] at hp
    subst hp
    refine ⟨_, _, rfl, by omega, pk.2.1 hh, tk, cur, first, hat, hlt0, Nat.le_refl _, fun _ _ => rfl, .refl _,
      fun h => absurd h (Nat.lt_irrefl _), Nat.le_of_lt hk, fun h => absurd h (by omega), fun h => ⟨_, fun d p hd hp => ?_,
      name_entry_str hs hq hm.1 hm.2 (by rw [nameIs_eq hm.2]; exact pk.1 h h), fun st => by rw [hgoM, hgoN]⟩⟩
    rw [hname d p hd hp, nameIs_eq hm.2]; exact pk.1 h h
  rw [ite_eq_right hk] at hp
  by_cases hu : (skip && fieldOf a (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) names 0 hint == hint) = true
  case neg => rw [ite_eq_right hu] at hp; exact absurd hp.symm hne
  rw [ite_eq_left hu] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hu
  have p0 := fieldOf_spec (a := a) (names := names) (skipWs a i + 1) (stringEnd a (skipWs a i + 1) false / 2 - 1 - (skipWs a i + 1).toNat) 0 hint
  by_cases hst : skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1) ≠ 0 ∧
    cur < skipFrom a (2 * a.size + 2) 1023 .value (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)
  case neg => rw [dite_eq_right hst] at hp; exact absurd hp.symm hne
  rw [dite_eq_left hst] at hp
  subst hp
  obtain ⟨t2, hg, hgo⟩ := (skipFrom_spec hs _).1 rfl hst.1 (tk.push
    (stringEntry (skipWs a i) (stringEnd a (skipWs a i + 1) false / 2).toUSize (stringEnd a (skipWs a i + 1) false)))
  have l2 := hg.lt
  have s2 := hg.size
  simp only [Array.size_push] at l2 s2
  have hat2 : At a i0 t0 (skipFrom a (2 * a.size + 2) 1023 .value
      (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1)) false t2 :=
    .next hj0 hb0 (by omega) (fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep0 q hq])
      (fun st => by rw [hgoM, hgoN, hgo])
  have hnn : NotName a names t2 tk.size := fun d hd hp l hl => by
    rw [hg.keep _ (by simp), entryAt_push, ite_eq_left rfl] at hp
    rw [hname d _ hd hp, nameIs_eq hm.2]
    by_cases hlh : l < hint
    · exact p0.2.2.2 hu.2 l hl (Nat.zero_le _) hlh
    · exact pk.2.2.2 (by have := pk.2.2.1; omega) l hl (by omega) hl
  have hu1 : Unknowns a names t2 tk.size t2.size := .step (by omega) (by rw [s2]; omega) hnn
    (by rw [s2, show tk.size + 1 + (t2.size - (tk.size + 1)) = t2.size by omega]; exact .refl _)
  obtain ⟨c, k, heq, hc0, hhk, tu, cur', first', hat', -, hle, hkeep, hu', hsk, hkn, hcl, hnm⟩ :=
    nextMember_spec hs hh _ false hat2 hne
  exact ⟨c, k, heq, hc0, hhk, tu, cur', first', hat', hlt0, by omega,
    fun q hq => by rw [hkeep q (by omega), hg.keep q (by simp; omega), entryAt_push_lt hq],
    unknowns_trans (unknowns_congr hu1 hle fun r _ h2 => hkeep r h2) hu', fun _ => hu.1, hkn, hcl, hnm⟩
termination_by USize.size - cur.toNat
decreasing_by exact Nat.sub_lt_sub_left (USize.toNat_lt_size _) (USize.lt_iff_toNat_lt.1 hst.2)

/-! ### The parts of the law -/

/-- Unknown members skipped before the rest. -/
theorem result_unknowns {γ : Type} {o : ReadOptions} {i : Nat} {kr : {d : Doc} → d.Node → Array Nat → d.Decode γ} {i0 e : USize}
    {t0 tk tu : Array Nat} {y : γ} (hlt0 : t0.size < tk.size) (hsk : tk.size < tu.size → skip = true) (hu : Unknowns a names tu tk.size tu.size)
    (hle : tk.size ≤ tu.size) (hkeep : ∀ q < tk.size, entryAt tu q = entryAt tk q)
    (h : Result o a names skip i kr i0 t0 tu e y) : Result o a names skip i kr i0 t0 tk e y := by
  obtain ⟨t', ks, hle', hkeep', hcl, hm, hfr, hread⟩ := h
  rcases Nat.eq_or_lt_of_le hle with he | hlt
  · rw [← he] at hm hfr
    exact ⟨t', ks, by omega, fun q h1 h2 => by rw [hkeep' q (by omega) h2, hkeep q h1], hcl, hm, hfr, by rw [he]; exact hread⟩
  have hu' := unknowns_congr hu hle' fun r h1 h2 => hkeep' r h2 (by omega)
  obtain ⟨ks', hm', hsl⟩ := unknowns_prepend (hsk hlt) hu' hm
  exact ⟨t', ks', by omega, fun q h1 h2 => by rw [hkeep' q (by omega) h2, hkeep q h1], hcl, hm',
    fun _ hsf => absurd (hsk hlt) (by rw [hsf]; decide),
    fun d hd ho hh s hfit => hread d hd ho hh s fun k hk => by rw [hfit k hk, hsl k]⟩

theorem closeLaw {γ : Type} {o : ReadOptions} {i : Nat} (x : γ) :
    RestLaw o a names (skipFor o skip) i (closeText names x) (fun _ _ => Doc.Decode.done x) := by
  refine ⟨fun {v k y e} h hs _ {i0 t0 tk} _ hnx => ?_⟩
  simp only [closeText] at h
  split at h
  case isFalse => cases h
  next hk =>
  cases h
  obtain ⟨tu, cur, first, hat, hlt0, hle, hkeep, hu, hsk, -, hcl, -⟩ := hnx
  obtain ⟨-, -, hlt0', -⟩ := hat.base
  refine result_unknowns hlt0 hsk hu hle hkeep ⟨setRest tu t0.size (tu.size - t0.size), [], by simp,
    fun q h1 h2 => by rw [entryAt_setRest_ne (by omega)], hcl hk, by simp [ReadMembers],
    fun _ _ => by rw [size_setRest]; exact Fresh.empty, fun _ _ _ _ _ _ => rfl⟩

theorem fieldLaw {β γ : Type} [FromJson β] {o : ReadOptions} {i : Nat} {name : String} (hn : names[i]? = some name)
    {nx : Option String} (hnxt : NameOrEnd names (i + 1) nx)
    {dflt : Option β} {k : β → Cont γ} {kr : β → {d : Doc} → d.Node → Array Nat → d.Decode γ}
    (hk : ∀ x, RestLaw o a names (skipFor o skip) (i + 1) (k x) (kr x)) :
    RestLaw o a names (skipFor o skip) i (fieldText o a names skip i nx (FromJson.fromText (α := β)).text dflt k)
      (fun n s => Doc.Decode.andThen (n.fieldAt β name (s.getD i 0) dflt) (fun x => kr x n s)) := by
  refine ⟨fun {v n y e} h hs hn32 {i0 t0 tk} hin hnx => ?_⟩
  obtain ⟨hi, hni⟩ := Array.getElem?_eq_some_iff.1 hn
  simp only [fieldText] at h
  split at h
  · next hni' =>
    subst hni'
    split at h
    case h_2 => cases h
    next x e1 hx =>
    obtain ⟨tu, cur, first, hat, hlt0, hle, hkeep, hu, hsk, -, -, hnm⟩ := hnx
    obtain ⟨y0, hname, hent, hgo0⟩ := hnm hi
    obtain ⟨hj, hb, hlt0', hkeep0⟩ := hat.base
    obtain ⟨t2, hg, hgo2, hr⟩ := (FromJson.fromText (α := β)).law.holds hx hs (tu.push y0)
    have l2 := hg.lt
    simp only [Array.size_push] at l2
    have hat2 : At a i0 t0 e1 false t2 := .next hj hb (by omega)
      (fun q hq => by rw [hg.keep q (by simp; omega), entryAt_push_lt (by omega), hkeep0 q hq])
      (fun st => by rw [hgo0, hgo2])
    have hstep : ∃ c k', k x c k' = .ok y e ∧ n + 1 ≤ k' ∧ Next a names (skipFor o skip) i0 t0 t2 c k' := by
      cases nx with
      | some s =>
        simp only at h
        split at h
        · next hc => exact ⟨_, _, h, Nat.le_refl _, key_next hs hat2 hnxt hc⟩
        · next hc0 =>
          have hne : nextMember a names (skipFor o skip) (n + 1) e1 false ≠ 0 := by
            intro h0; simp only [withNext, h0, ite_true] at h; cases h
          obtain ⟨c, k', heq, hc0, hhk, hnx2⟩ := nextMember_spec hs hi e1 false hat2 hne
          have hkn : k' < 4294967296 := by
            obtain ⟨_, _, _, _, _, _, _, _, _, hkn, _⟩ := hnx2
            omega
          rw [heq, withNext_pack hc0 hkn] at h
          exact ⟨c, k', h, hhk, hnx2⟩
      | none =>
        simp only at h
        split at h
        · next hc =>
          have hnx' : n + 1 = names.size := hnxt.symm
          exact ⟨_, _, h, Nat.le_refl _, by rw [hnx']; exact close_next hat2 hc⟩
        · next hc0 =>
          have hne : nextMember a names (skipFor o skip) (n + 1) e1 false ≠ 0 := by
            intro h0; simp only [withNext, h0, ite_true] at h; cases h
          obtain ⟨c, k', heq, hc0, hhk, hnx2⟩ := nextMember_spec hs hi e1 false hat2 hne
          have hkn : k' < 4294967296 := by
            obtain ⟨_, _, _, _, _, _, _, _, _, hkn, _⟩ := hnx2
            omega
          rw [heq, withNext_pack hc0 hkn] at h
          exact ⟨c, k', h, hhk, hnx2⟩
    obtain ⟨c, k', h, hhk, hnx2⟩ := hstep
    obtain ⟨t', ks, hle', hkeep', hcl, hm, hfr, hread⟩ := (hk x).holds h hs hn32 hhk hnx2
    have hsz : sizeAt t' (tu.size + 1) = t2.size - (tu.size + 1) := by
      rw [sizeAt_congr (hkeep' _ (by omega) (by omega)), show tu.size + 1 = (tu.push y0).size by simp, hg.size]
    have hnext : tu.size + 1 + sizeAt t' (tu.size + 1) = t2.size := by rw [hsz]; omega
    have hy0 : entryAt t' tu.size = y0 := by
      rw [hkeep' _ (by omega) (by omega), hg.keep _ (by simp), entryAt_push, ite_eq_left rfl]
    refine result_unknowns hlt0 hsk hu hle hkeep ⟨t', some n :: ks, by omega, fun q h1 h2 => by
      rw [hkeep' q (by omega) h2, hg.keep q (by simp; omega), entryAt_push_lt h1], hcl,
      ⟨Nat.le_refl _, hi, by omega, ⟨fun d hd hp => ?_, (hent t' tu.size hy0).2⟩, by rw [hnext]; exact hm⟩,
      fun hr hsf => ?_, fun d hd ho hh s hfit => ?_⟩
    · rw [hy0] at hp
      exact hname d _ hd hp
    · refine Fresh.cons (by rw [(hent t' tu.size hy0).1]; decide) ?_
      have f2 := (hg.fresh hr).congr (t' := t') (Nat.le_refl _) (by omega) (fun q h1 h2 => hkeep' q h2 (by simp at h1; omega))
      simp only [Array.size_push] at f2
      exact f2.append (hfr hr hsf) (by omega)
    · have hs1 : s.getD n 0 = tu.size + 1 := by rw [hfit n (Nat.le_refl _), slotOf, ite_eq_left rfl]
      have hh2 : Holds d t2 (tu.size + 1) := holds_mono hh (by omega) (by omega) fun q h1 h2 => hkeep' q (by omega) (by omega)
      have hx' : FromJson.read (node d (tu.push y0).size) = .ok x := hr d hd ho (by simpa using hh2)
      rw [Array.size_push] at hx'
      have hfit' : FitsSlots t' (n + 1) s t2.size ks := fun k hk => by
        rw [hfit k (by omega), slotOf, ite_eq_right (by omega), hnext]
      simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs1, Nat.add_one_ne_zero, ite_false, hx']
      exact hread d hd ho hh s hfit'
  · next hni' =>
    split at h
    case h_2 => cases h
    next x =>
    obtain ⟨t', ks, hle, hkeep, hcl, hm, hfr, hread⟩ := (hk x).holds h hs hn32 (by omega) hnx
    refine ⟨t', ks, hle, hkeep, hcl, members_mono hm (Nat.le_succ i), hfr, fun d hd ho hh s hfit => ?_⟩
    have hs0 : s.getD i 0 = 0 := by rw [hfit i (Nat.le_refl _)]; exact slotOf_lt hm (Nat.lt_succ_self i)
    simp only [Doc.Decode.andThen, Doc.Node.fieldAt, hs0, ite_true]
    exact hread d hd ho hh s fun k hk => hfit k (by omega)

/-- With every field from `i` on absent, the rest of the reader gives the defaults `dk`, as `objectText` has them. -/
theorem closeAbsent {γ : Type} (x : γ) (v : USize) :
    closeText names x v names.size = match some x with | some y => .ok y v | none => .fail := by
  simp [closeText]

theorem fieldAbsent {β γ : Type} {o : ReadOptions} {i : Nat} (hi : i < names.size) {nx : Option String} {r : TextReader β}
    {dflt : Option β} {k : β → Cont γ} {dk : β → Option γ}
    (hk : ∀ x v, k x v names.size = match dk x with | some y => .ok y v | none => .fail) (v : USize) :
    fieldText o a names skip i nx r dflt k v names.size =
      match dflt.bind dk with | some y => .ok y v | none => .fail := by
  simp only [fieldText, ite_eq_right (Nat.ne_of_gt hi)]
  cases dflt with
  | none => rfl
  | some x => exact hk x v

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
    rw [hf s p k hk (by omega) (hz k (by simp)) (by rw [getElem!_pos names k hk]; exact hname.1 d hd (hh.2 p hp (by omega)))]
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

/-- The members that a strict reader reads have distinct names: `repeatedName?` finds none after those before them, which are
names of fields before the place `i`. -/
theorem members_fresh {t : Array Nat} (hnd : names.toList.Nodup) {r : Bool} :
    ∀ {p i : Nat} {ks : List (Option Nat)} {seen : NameSet}, ReadMembers a names false t p i ks →
      (∀ x ∈ seen.strings, ∃ j, ∃ h : j < names.size, j < i ∧ names[j] = x) →
      repeatedName? a r t p t.size seen = none
  | p, _, [], seen, hm, _ => by
    simp only [ReadMembers] at hm
    exact repeatedName?_past (by omega)
  | p, i, some k :: ks, seen, ⟨hik, hk, hlt, hname, hm⟩, hs => by
    unfold repeatedName?
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only
    rw [hname.2 r]
    simp only
    have hnot : names[k] ∉ seen.strings := fun hmem => by
      obtain ⟨j, hj, hji, hjk⟩ := hs _ hmem
      have := (List.Nodup.getElem_inj hnd (i := j) (j := k) (hi := by simpa using hj) (hj := by simpa using hk)).1
        (by simpa using hjk)
      omega
    rw [ite_eq_right hnot]
    have hq : p < after t (p + 1) := by simp only [after]; omega
    rw [dite_eq_left hq]
    exact members_fresh hnd hm fun x hx => by
      rw [Std.TreeSet.mem_insert] at hx
      rcases hx with hx | hx
      · exact ⟨k, hk, Nat.lt_succ_self k, (Std.LawfulEqCmp.eq_of_compare hx).symm ▸ rfl⟩
      · obtain ⟨j, hj, hji, hjx⟩ := hs x hx
        exact ⟨j, hj, by omega, hjx⟩
  | _, _, none :: _, _, ⟨hsk, _⟩, _ => nomatch hsk

theorem objectLaw {γ : Type} {unknown : Option (String → DecodeError.Kind)} {body : ReadOptions → ByteArray → Cont γ}
    {kr : {d : Doc} → d.Node → Array Nat → d.Decode γ} (hb : ∀ o a, RestLaw o a names (skipFor o skip) 0 (body o a) kr)
    (hu : skip = true → unknown = none) {first : Option String} (hfirst : NameOrEnd names 0 first) {dflts : Option γ}
    (hd : ∀ o a v, body o a v names.size = match dflts with | some x => .ok x v | none => .fail) :
    TextLaw (fun n => Doc.Decode.andThen (n.entries names unknown) (kr n)) (objectText names skip first dflts body) := by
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
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdist
  have hat := At.first (t0 := t) hj hbr
  have hstep : ∃ c k, body o a c k = .ok x e ∧ Next a names (skipFor o skip) i t (t.push (openEntry (skipWs a i) 3)) c k := by
    have hslow : withNext (nextMember a names (skipFor o skip) 0 (skipWs a i + 1) true) (body o a) = .ok x e →
        ∃ c k, body o a c k = .ok x e ∧ Next a names (skipFor o skip) i t (t.push (openEntry (skipWs a i) 3)) c k := fun h => by
      have hne : nextMember a names (skipFor o skip) 0 (skipWs a i + 1) true ≠ 0 := by
        intro h0; simp only [withNext, h0, ite_true] at h; cases h
      obtain ⟨c, k, heq, hc0, -, hnx⟩ := nextMember_spec hs (Nat.zero_le _) _ true hat hne
      have hkn : k < 4294967296 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hkn, _⟩ := hnx
        omega
      rw [heq, withNext_pack hc0 hkn] at h
      exact ⟨c, k, h, hnx⟩
    have hclose : (if closeAt a (skipWs a i + 1) ≠ 0 then
          (match dflts with | some x => TextResult.ok x (closeAt a (skipWs a i + 1)) | none => .fail)
        else withNext (nextMember a names (skipFor o skip) 0 (skipWs a i + 1) true) (body o a)) = .ok x e →
        ∃ c k, body o a c k = .ok x e ∧ Next a names (skipFor o skip) i t (t.push (openEntry (skipWs a i) 3)) c k := fun h => by
      split at h
      · next hc => exact ⟨_, _, by rw [hd]; exact h, close_next hat hc⟩
      · exact hslow h
    cases first with
    | some s =>
      simp only at h
      split at h
      · next hc => exact ⟨_, _, h, key_next hs hat hfirst hc⟩
      · exact hclose h
    | none =>
      simp only [ne_eq, not_true_eq_false, ite_false] at h
      exact hclose h
  obtain ⟨c, k, h, hnx⟩ := hstep
  obtain ⟨t', ks, hle, -, hcl, hm, hfr, hread⟩ := (hb o a).holds h hs hdist.2 (Nat.zero_le _) hnx
  have hnd : names.toList.Nodup := by simpa [Doc.Node.distinctNames] using hdist.1
  simp only [Array.size_push] at hm hfr
  refine ⟨t', ⟨hcl.grows, fun hr => fun q h1 h2 hk => ?_⟩, hcl.go, fun d hd ho hh => ?_⟩
  · have hlt := hcl.grows.lt
    by_cases hq : q = t.size
    · subst hq
      have hstop : stopAt t' t.size = t'.size := by simp only [stopAt, hcl.rest]; omega
      rw [hstop]
      have hm' : ReadMembers a names false t' (t.size + 1) 0 ks := by rw [skipFor_reject hr] at hm; exact hm
      exact ⟨Nat.le_refl _, members_fresh hnd hm' fun x hx => by simp at hx⟩
    · exact hfr hr (skipFor_reject hr) q (by omega) h2 hk
  have e0 : entryAt d.packed t.size = entryAt t' t.size := hh.2 t.size (Nat.le_refl _) hcl.grows.lt
  have hcode : (node d t.size).code = kObject := by
    simp only [Doc.Node.code, node_slot, kindAt, e0]; have := hcl.kind; simp only [kindAt] at this; exact this
  have hin : (node d t.size).entriesInside = t'.size - (t.size + 1) := by
    simp only [Doc.Node.entriesInside, node_slot, e0, hcl.rest]; omega
  show Doc.Decode.andThen ((node d t.size).entries names unknown) (kr (node d t.size)) = _
  rw [entries_members hd hh hnd hcode hin hm fun h => hu (skip_of_skipFor h)]
  exact hread d hd ho hh _ (by simpa using fits_slots hm)

end

end JsonLib.Internal
