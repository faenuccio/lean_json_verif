/-
# The tree straight from the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`direct` reads a text and builds its tree in one pass, without the index. It goes from token to token as the indexer `go` does,
with the same tests in the same order, and where `go` adds an entry to the index, `direct` adds a value to the tree. So the proof
that both give the same tree (`JsonLib.Internal.DirectProof`) can follow the two step by step.

`direct` gives `none` where the text is not JSON, and where the options refuse something in it; then the tree is read in the
ordinary way, which finds the error. It needs no stack of its own: the open arrays and objects are a list (`Open`), as in
`buildFrom`.

The names of an object are compared with those of an earlier object, in a table of 64 entries chosen by the first name, which is made
when the first object opens in a text of 512 bytes or more. Single names are kept in a second table, of 256 entries, made when the
first object opens in a text of 4096 bytes or more. In a text of 512 to 4095 bytes it is made at the first name that the first table
did not expect, with 64, 128 or 256 entries as the text is shorter than 1 KB, 2 KB or 4 KB (`stringsAt`): a table of 256 costs about as
much as reading a text of a few values. As long as the names agree with the expected ones, no array of names is made, and the object
shares the names of the earlier one.
Where they do not, the names are compared at the end with those of the last object with as many names modulo 16, as `buildFrom` does.
The values of an object get as much room as the earlier object has names, and those of an array as much as the last array that ended
had elements, but at most `cap`. `cap` is 16 after an array or object ends, and halves inside each one that opens: an array reserves at
most 16 and the values of an object at most 8 if they open right after an array or object ends, and half as much for each one opened
since. So a wrong guess wastes little: the arrays and objects opened one inside the other reserve together at most 16 + 8 + 4 + 2 + 1
places before one ends.
-/
module

public import JsonLib.Json
public import JsonLib.Internal.Valid

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- The arrays and objects around the innermost one, with what each contains so far. For an object also the names expected, whether
the names agree with them so far, and the place of the expected names in the table. -/
inductive Open where
  | nil
  | arr (values : Array Json) (rest : Open)
  | obj (names : Array String) (values : Array Json) (guess : Names) (agree : Bool) (slot : Nat) (rest : Open)

/-- The names of an object of which `n` are read: the first `n` of the expected names while they agree, otherwise `ks`. -/
@[inline] def namesOf (agree : Bool) (guess : Names) (ks : Array String) (n : Nat) : Array String :=
  if agree then guess.keys.extract 0 n else ks

/-- An array with room for `n` elements; no room is no array at all. -/
@[inline] def roomy (n : Nat) : Array Json := if n = 0 then #[] else Array.emptyWithCapacity n

/-- The object with these members, or `none` if a name is repeated and `rule` is 2. `rule`: 0 the last of repeated names counts,
1 the first. -/
@[inline] def mkObj (rule : UInt8) (ks : Array String) (vs : Array Json) : Option Json :=
  if h : ks.size ≤ 16 ∧ Internal.Names.distinctPairs ks ks.size (Nat.le_refl _) then
    some (.obj ⟨ks, Internal.Names.distinctKeys_spec (by rw [Internal.Names.distinctKeys, ite_eq_left h.1]; exact h.2)⟩ vs)
  else if rule = 2 then (Names.ofKeys? ks).map fun n => .obj n vs
  else
    let last := rule == 0
    let r := selectMembers last ks vs
    some (.obj ⟨r.1, selectMembers_nodup last ks vs⟩ r.2)

/-- `mkObj`, with the names `g` if they are those of the object. -/
@[inline] def mkObjLike (rule : UInt8) (g : Names) (ks : Array String) (vs : Array Json) : Option Json :=
  if g.keys == ks then some (.obj g vs) else mkObj rule ks vs

/-- The open arrays and objects, when one more opens inside the innermost, of the kind `kind`: 0 none, 1 an array, 2 an object. -/
@[inline] def Open.enter (kind : UInt8) (ks : Array String) (vs : Array Json) (g : Names) (agree : Bool) (slot : Nat) (fr : Open) : Open :=
  if kind = 1 then .arr vs fr else if kind = 2 then .obj ks vs g agree slot fr else .nil

/-- The string from `j`, at whose end `stringEnd` gives `v`, as a value. -/
@[inline] def stringValue (a : @& ByteArray) (replace : Bool) (j : USize) (v : Nat) : Option Json :=
  if v = 2 * (j.toNat + 2) then some jsonEmpty
  else match string? a replace (j + 1) v with
    | some s => some (.str s)
    | none => none

/-- `stringValue`, without a second check of a string without escapes. -/
@[inline] def stringValueOf (a : @& ByteArray) (replace : Bool) (j : USize) (v : Nat) (hv : stringEnd a (j + 1) false = v) :
    Option Json :=
  if v = 2 * (j.toNat + 2) then some jsonEmpty
  else match scanned? a replace (j + 1) v hv with
    | some s => some (.str s)
    | none => none

theorem stringValueOf_eq (a : ByteArray) (replace : Bool) (j : USize) (v : Nat) (hv : stringEnd a (j + 1) false = v) :
    stringValueOf a replace j v hv = stringValue a replace j v := by
  rw [stringValueOf, stringValue, scanned?_eq]

/-- The table of the names read lately, made with 256 entries when the first object opens in a text of at least 4096 bytes; see
also `stringsAt`. -/
@[inline] def stringsFor (a : @& ByteArray) (shared : Array Names) (strings : Array String) : Array String :=
  if shared.size = 0 ∧ 4096 ≤ a.size then Array.replicate 256 "" else strings

/-- The table of the names read lately, when a name comes that the names of earlier objects did not give. In a text of at least
512 bytes and less than 4096 it is made then, with 64 entries below 1024 bytes, 128 below 2048 and 256 above, so that its cost grows
with the text. Each entry holds a name read lately, at its `Cache.slot` cut to the size of the table (`s &&& (strings.size - 1)`). -/
@[inline] def stringsAt (a : @& ByteArray) (strings : Array String) : Array String :=
  if strings.size = 0 ∧ 512 ≤ a.size then
    Array.replicate (if a.size < 1024 then 64 else if a.size < 2048 then 128 else 256) ""
  else strings

/-- The table of the names of earlier objects, made when the first object opens in a text of at least 512 bytes: 64 entries
chosen by the first name, and 16 by the number of names. -/
@[inline] def sharedFor (a : @& ByteArray) (shared : Array Names) : Array Names :=
  if shared.size = 0 ∧ 512 ≤ a.size then Array.replicate 80 default else shared

/-- From token to token, as `go`. `m` says what is expected at `i`. The innermost array or object is of the kind `kind` (0 none,
1 an array, 2 an object); `ks` and `vs` are what it contains so far. For an object `g` are the names expected, `agree` says whether
they have agreed so far, and `slot` is their place in `shared`. `fr` are the arrays and objects around it. At the top `vs` holds the
value once it is read. `rule` is that of `mkObj`, `room` the size of the last array that ended, `cap` the most room to reserve,
`strings` the names read lately, each at its `Cache.slot` cut to the size of the table. -/
def direct (a : @& ByteArray) (rule : UInt8) (replace : Bool) (m : Mode) (i : USize) (kind : UInt8) (ks : Array String)
    (vs : Array Json) (g : Names) (agree : Bool) (slot : Nat) (fr : Open) (room cap : Nat) (strings : Array String)
    (shared : Array Names) : Option Json :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    match m with
    | .value =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          match stringValueOf a replace j v rfl with
          | some x => direct a rule replace .after e kind ks (vs.push x) g agree slot fr room cap strings shared
          | none => none
        else none
      else if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x5D then
            direct a rule replace .after (k + 1) kind ks (vs.push (.arr #[])) g agree slot fr room cap strings shared
          else
            direct a rule replace .value k 1 #[] (roomy (min room cap)) default false 0 (Open.enter kind ks vs g agree slot fr) room
              (cap / 2) strings shared
        else none
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          if a.uget k (lt_size h') = 0x7D then
            direct a rule replace .after (k + 1) kind ks (vs.push (.obj default #[])) g agree slot fr room cap strings shared
          else
            direct a rule replace .name k 2 #[] #[] default false 0 (Open.enter kind ks vs g agree slot fr) room (cap / 2)
              (stringsFor a shared strings) (sharedFor a shared)
        else none
      else if b = 0x2D ∨ isDigit b then
        let e := integerEnd a (if b = 0x2D then j + 1 else j)
        if i < e then direct a rule replace .after e kind ks (vs.push (numberJson a j e)) g agree slot fr room cap strings shared
        else none
      else if b = 0x6E then
        let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
        if i < e then direct a rule replace .after e kind ks (vs.push .null) g agree slot fr room cap strings shared else none
      else if b = 0x74 then
        let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
        if i < e then direct a rule replace .after e kind ks (vs.push jsonTrue) g agree slot fr room cap strings shared else none
      else if b = 0x66 then
        let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
        if i < e then direct a rule replace .after e kind ks (vs.push jsonFalse) g agree slot fr room cap strings shared else none
      else none
    | .name =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          let c := skipWs a e
          if h' : c < a.usize then
            if a.uget c (lt_size h') = 0x3A then
              let n := vs.size
              let s := Cache.slot a (j + 1) (e - 1 - (j + 1))
              -- the first name chooses the names expected, and the room for the values
              let (g, agree, slot, vs) :=
                if n = 0 then let g := shared.getD (s % 64) default; (g, g.keys.size != 0, s % 64, roomy (min g.keys.size cap))
                else (g, agree, slot, vs)
              if agree ∧ n < g.keys.size ∧ stringIs a replace (j + 1) v (g.keys.getD n "") then
                direct a rule replace .value (c + 1) kind ks vs g true slot fr room cap strings shared
              else
                let ks := namesOf agree g ks n
                let strings := stringsAt a strings
                let old := strings.getD (s &&& (strings.size - 1)) ""
                if stringIs a replace (j + 1) v old then
                  direct a rule replace .value (c + 1) kind (ks.push old) vs g false slot fr room cap strings shared
                else match scanned? a replace (j + 1) v rfl with
                  | some name =>
                    direct a rule replace .value (c + 1) kind (ks.push name) vs g false slot fr room cap
                      (strings.setIfInBounds (s &&& (strings.size - 1)) name) shared
                  | none => none
            else none
          else none
        else none
      else none
    | .after =>
      if kind = 1 then
        if b = 0x2C then direct a rule replace .value (j + 1) kind ks vs g agree slot fr room cap strings shared
        else if b = 0x5D then
          -- the array is given to the one around it here, so that all calls are tail calls
          let x := Json.arr vs
          match fr with
          | .nil => direct a rule replace .after (j + 1) 0 #[] #[x] default false 0 .nil vs.size 16 strings shared
          | .arr pvs r => direct a rule replace .after (j + 1) 1 #[] (pvs.push x) default false 0 r vs.size 16 strings shared
          | .obj pks pvs pg pa ps r => direct a rule replace .after (j + 1) 2 pks (pvs.push x) pg pa ps r vs.size 16 strings shared
        else none
      else if kind = 2 then
        if b = 0x2C then direct a rule replace .name (j + 1) kind ks vs g agree slot fr room cap strings shared
        else if b = 0x7D then
          let x := if agree ∧ vs.size = g.keys.size then some (.obj g vs)
            else mkObjLike rule (shared.getD (64 + vs.size % 16) default) (namesOf agree g ks vs.size) vs
          match x with
          | some x =>
            let shared := match x with
              | .obj names _ => (shared.setIfInBounds slot names).setIfInBounds (64 + names.keys.size % 16) names
              | _ => shared
            match fr with
            | .nil => direct a rule replace .after (j + 1) 0 #[] #[x] default false 0 .nil room 16 strings shared
            | .arr pvs r => direct a rule replace .after (j + 1) 1 #[] (pvs.push x) default false 0 r room 16 strings shared
            | .obj pks pvs pg pa ps r => direct a rule replace .after (j + 1) 2 pks (pvs.push x) pg pa ps r room 16 strings shared
          | none => none
        else none
      else none
  else
    match m with
    | .after => if kind = 0 then vs[0]? else none
    | _ => none
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have : i.toNat ≤ j.toNat := le_skipWs a i
    have := lt_size h
    have := toNat_succ h
    try have : (j + 1).toNat ≤ k.toNat := le_skipWs a (j + 1)
    try have := USize.lt_iff_toNat_lt.1 (by assumption : i < e)
    try have : e.toNat ≤ c.toNat := le_skipWs a e
    try have := lt_size h'
    try have := toNat_succ h'
    refine Nat.sub_lt_sub_left (by omega) ?_
    first
      | exact (by omega : i.toNat < (j + 1).toNat)
      | exact (by omega : i.toNat < e.toNat)
      | exact (by omega : i.toNat < k.toNat)
      | exact (by omega : i.toNat < (k + 1).toNat)
      | exact (by omega : i.toNat < (c + 1).toNat)

/-- `direct` for the whole text, with the rule for repeated names and lone surrogates of `o`. Name tables only where they pay,
see `stringsFor` and `sharedFor`. -/
def directOf (a : ByteArray) (o : ReadOptions) : Option Json :=
  let rule : UInt8 := if o.repeatedNames = .keepLast then 0 else if o.repeatedNames = .keepFirst then 1 else 2
  direct a rule (o.loneSurrogates == .replace) .value 0 0 #[] #[] default false 0 .nil 0 16 #[] #[]

/-- The options and texts for which `direct` is tried: no limits, nothing refused that `direct` does not check, no byte order mark
skipped. -/
def directFits (a : ByteArray) (o : ReadOptions) : Bool :=
  o.limits == {} && o.loneSurrogates != .reject && o.repeatedNames != .reject && !(o.skipBom && a.extract 0 3 == bom) &&
    decide (a.size < USize.size)

/-- `directFits`, as it is compiled: each field tested on its own, with no comparison of structures, as `Cursor.fits` does. -/
@[inline] def directFitsFast (a : ByteArray) (o : ReadOptions) : Bool :=
  o.limits.maxBytes.isNone && o.limits.maxDepth.isNone && o.limits.maxDigits.isNone && o.limits.maxStringLength.isNone &&
    (match o.loneSurrogates with | .reject => false | _ => true) &&
    (match o.repeatedNames with | .reject => false | _ => true) && !(o.skipBom && a.extract 0 3 == bom) &&
    decide (a.size < USize.size)

theorem limits_beq_default (l : Limits) :
    (l == {}) = (l.maxBytes.isNone && l.maxDepth.isNone && l.maxDigits.isNone && l.maxStringLength.isNone) := by
  rcases l with ⟨b, d, g, st⟩
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, Option.isNone_iff_eq_none]
  constructor
  · intro h
    cases h
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl

@[csimp] theorem directFits_fast : @directFits = @directFitsFast := by
  funext a o
  rcases o with ⟨rn, ls, l, sb⟩
  simp only [directFits, directFitsFast, limits_beq_default, Bool.and_assoc]
  cases rn <;> cases ls <;> rfl

/-- The options and texts for which the readers from the text of typed data are tried: as `directFits`, but repeated names may be
refused, since where one of these readers gives a value, it shows that no object in it has a repeated name
(`Internal.GrowsR`). -/
def textFits (a : ByteArray) (o : ReadOptions) : Bool :=
  o.limits == {} && o.loneSurrogates != .reject && !(o.skipBom && a.extract 0 3 == bom) && decide (a.size < USize.size)

/-- `textFits`, as it is compiled. -/
@[inline] def textFitsFast (a : ByteArray) (o : ReadOptions) : Bool :=
  o.limits.maxBytes.isNone && o.limits.maxDepth.isNone && o.limits.maxDigits.isNone && o.limits.maxStringLength.isNone &&
    (match o.loneSurrogates with | .reject => false | _ => true) && !(o.skipBom && a.extract 0 3 == bom) &&
    decide (a.size < USize.size)

@[csimp] theorem textFits_fast : @textFits = @textFitsFast := by
  funext a o
  rcases o with ⟨rn, ls, l, sb⟩
  simp only [textFits, textFitsFast, limits_beq_default, Bool.and_assoc]
  cases ls <;> rfl

end JsonLib.Internal
