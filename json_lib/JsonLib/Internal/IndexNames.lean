/-
# The index, with the names of each object compared as they are read

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`goNames` is `go` (`JsonLib.Internal.Index`), and besides the index it says whether it has seen that no object has a repeated name.
For the innermost open object it keeps a mask with the bit `nameSig` of each of its names. A name whose bit is not there yet is the
same as no earlier name; only a name whose bit is there is compared with the earlier names of its object (`earlierSameFast`). The
masks of the objects around it are kept in a list, for an array or object that opens inside an object. At a name with an escape, at
a name that is the same as an earlier one or cannot be compared, and when the mask is full, `goNames` gives up and goes on as `go`:
then the names are compared after the index is complete, as before (`refused?`).

Where `goNames` says `true`, no object of the index has a repeated name (`indexNames_fresh`), so that `objection?` has only the
limits to check (`objection_fused`). `Doc.parseBytes` reads so where only repeated names are refused (`parseFromFused`).
-/
module

public import JsonLib.Internal.Refuse

@[expose] public section

namespace JsonLib.Internal

set_option linter.missingDocs false

/-- The mask of the object around an array or object that opens: the current one if the innermost open one is an object. -/
@[inline] def saveMask (st : Stack) (mask : UInt64) (saved : List UInt64) : List UInt64 :=
  match st with
  | .object _ _ => mask :: saved
  | _ => saved

/-- The mask and the list after an array or object closes, with `st` the open ones around it. -/
@[inline] def restoreMask (st : Stack) (saved : List UInt64) : UInt64 × List UInt64 :=
  match st, saved with
  | .object _ _, m :: rest => (m, rest)
  | _, _ => (0, saved)

/-- A number below 64 for the name from `j + 1` to `e - 1`, the quotation marks at `j` and `e - 1`: from its length, and its first and
last bytes. -/
@[inline] def wordSig (a : @& ByteArray) (j e : USize) : UInt64 :=
  let n := e - j - 2
  if n = 0 then 0
  else (n.toUInt64 * 5 + (byteAt a (j + 1)).toUInt64 * 7 + (byteAt a (e - 2)).toUInt64 * 31) &&& 63

/-- The first entry of the innermost open object. -/
@[inline] def openFirstName (st : Stack) : Nat :=
  match st with
  | .object o _ => o + 1
  | _ => 0

/-- `go`, and whether no object has a repeated name (`true`), or this has not been seen. A name is compared with those before it
only within the first 256 entries of its object, so that each comparison is bounded: the numbers of names can repeat without end
(`"a0"` to `"a9999"` have 40), and beyond that an object is left to the check after the index (`objectionChecked?`). -/
def goNames (a : @& ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) (mask : UInt64) (saved : List UInt64) :
    Indexed × Bool :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    match m with
    | .value =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then goNames a .after e (t.push (stringEntry j e v)) st mask saved else (.stopped .value j t st, false)
      else if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 2)
          if a.uget k (lt_size h') = 0x5D then goNames a .after (k + 1) (let n := t.size - o; setRest t o n) st mask saved
          else goNames a .value k t (.array o st) 0 (saveMask st mask saved)
        else (.stopped .value j t st, false)
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 3)
          if a.uget k (lt_size h') = 0x7D then goNames a .after (k + 1) (let n := t.size - o; setRest t o n) st mask saved
          else goNames a .name k t (.object o st) 0 (saveMask st mask saved)
        else (.stopped .value j t st, false)
      else if b = 0x2D ∨ isDigit b then
        let e := integerEnd a (if b = 0x2D then j + 1 else j)
        if i < e then goNames a .after e (t.push (scalarEntry j e 0)) st mask saved else (.stopped .value j t st, false)
      else if b = 0x6E then
        let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
        if i < e then goNames a .after e (t.push (scalarEntry j e 4)) st mask saved else (.stopped .value j t st, false)
      else if b = 0x74 then
        let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
        if i < e then goNames a .after e (t.push (scalarEntry j e 5)) st mask saved else (.stopped .value j t st, false)
      else if b = 0x66 then
        let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
        if i < e then goNames a .after e (t.push (scalarEntry j e 6)) st mask saved else (.stopped .value j t st, false)
      else (.stopped .value j t st, false)
    | .name =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          let c := skipWs a e
          if h' : c < a.usize then
            if a.uget c (lt_size h') = 0x3A then
              let p := t.size
              let t := t.push (stringEntry j e v)
              if v % 2 = 0 ∧ mask != 0xFFFFFFFFFFFFFFFF ∧ p < openFirstName st + 256 then
                let s := wordSig a j e
                if (mask >>> s) &&& 1 != 0 then
                  if earlierSameFast a t p (openFirstName st) = 0 then goNames a .value (c + 1) t st mask saved
                  else (go a .value (c + 1) t st, false)
                else goNames a .value (c + 1) t st (mask ||| (1 <<< s)) saved
              else (go a .value (c + 1) t st, false)
            else (.stopped .name j t st, false)
          else (.stopped .name j t st, false)
        else (.stopped .name j t st, false)
      else (.stopped .name j t st, false)
    | .after =>
      match st with
      | .nil => (.stopped .after j t .nil, false)
      | .array o st' =>
        if b = 0x2C then goNames a .value (j + 1) t (.array o st') mask saved
        else if b = 0x5D then
          let r := restoreMask st' saved
          goNames a .after (j + 1) (let n := t.size - o; setRest t o n) st' r.1 r.2
        else (.stopped .after j t (.array o st'), false)
      | .object o st' =>
        if b = 0x2C then goNames a .name (j + 1) t (.object o st') mask saved
        else if b = 0x7D then
          let r := restoreMask st' saved
          goNames a .after (j + 1) (let n := t.size - o; setRest t o n) st' r.1 r.2
        else (.stopped .after j t (.object o st'), false)
  else
    match m, st with
    | .after, .nil => (.complete t, true)
    | m, st => (.stopped m j t st, false)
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

/-- `indexText`, and whether no object has a repeated name (`true`), or this has not been seen. -/
def indexNames (a : @& ByteArray) : Indexed × Bool :=
  match goNames a .value 0 (Array.mkEmpty (reserved a.size)) .nil 0 [] with
  | (.complete t, f) => (.complete (tight a.size t), f)
  | r => r

end JsonLib.Internal

namespace JsonLib.Internal

theorem goNames_fst (a : ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) (mask : UInt64) (saved : List UInt64) :
    (goNames a m i t st mask saved).1 = go a m i t st := by
  fun_induction goNames a m i t st mask saved <;> (conv => rhs; unfold go) <;>
    simp +zetaDelta only [*, dite_eq_ite, dite_true, dite_false, ite_true, ite_false] <;> (try simp_all) <;>
    (simp +zetaDelta only [dite_eq_ite] at *; try simp_all) <;>
    (intro hlt; exact absurd hlt (USize.not_lt.2 ‹_›))


namespace Fused

/-! ## That a name of no object is repeated where `goNames` says so -/

section
variable {a : ByteArray} {T : Array Nat}

/-- The bit `s` of `m`, as `goNames` tests it. -/
def Bit (m s : UInt64) : Prop := (m >>> s) &&& 1 ≠ 0

theorem bit_iff (m s : UInt64) : Bit m s ↔ m.toNat.testBit (s.toNat % 64) := by
  unfold Bit
  rw [ne_eq, ← UInt64.toNat_inj]
  simp [UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.testBit, Nat.one_and_eq_mod_two]

theorem bit_or_self (m s : UInt64) : Bit (m ||| 1 <<< s) s := by
  rw [bit_iff]
  simp [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or]
  right
  have h : s.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) h), Nat.one_shiftLeft,
    Nat.testBit_two_pow_self]

theorem bit_or (m s x : UInt64) (h : Bit m x) : Bit (m ||| 1 <<< s) x := by
  rw [bit_iff] at *
  simp [UInt64.toNat_or, Nat.testBit_or, h]

theorem bit_of_bne {m s : UInt64} (h : ((m >>> s) &&& 1 != 0) = true) : Bit m s := by simpa [Bit] using h
theorem not_bit_of_bne {m s : UInt64} (h : ¬ ((m >>> s) &&& 1 != 0) = true) : ¬ Bit m s := by simpa [Bit] using h

/-- The number `wordSig` of the name at the entry `x`. -/
def sigAt (a : ByteArray) (T : Array Nat) (x : Nat) : UInt64 :=
  wordSig a (startAt T x).toUSize (stringAt T x / 2).toUSize


theorem sigAt_eq (hs : StringsEnd a T) {p q : Nat} (hp : PlainName T p) (hq : PlainName T q)
    (rp : restOf (entryAt T p) ≠ 0) (rq : restOf (entryAt T q) ≠ 0)
    (e : nameBytes a T p = nameBytes a T q) : sigAt a T p = sigAt a T q := by
  obtain ⟨p1, p2, -⟩ := plainName_facts hs true hp
  obtain ⟨q1, q2, -⟩ := plainName_facts hs true hq
  have sp : stringAt T p = 2 * startAt T p + restOf (entryAt T p) := rfl
  have sq : stringAt T q = 2 * startAt T q + restOf (entryAt T q) := rfl
  have pp := hp.2.1
  have pq := hq.2.1
  have key := (nameBytes_eq_iff hs hp hq).1 e
  have hl := a.usize.toNat_lt_size
  have hU : USize.size = 2 ^ System.Platform.numBits := rfl
  have fp : (startAt T p + 1).toUSize.toNat = startAt T p + 1 := nameOfNat_toNat _ (by omega)
  have fq : (startAt T q + 1).toUSize.toNat = startAt T q + 1 := nameOfNat_toNat _ (by omega)
  rw [fp, fq] at key
  rw [fp] at p1
  rw [fq] at q1
  -- the parts of `wordSig`
  have part : ∀ x, PlainName T x → (startAt T x + 1).toUSize.toNat = startAt T x + 1 →
      startAt T x + 1 ≤ stringAt T x / 2 - 1 → stringAt T x / 2 ≤ a.usize.toNat →
      (stringAt T x / 2).toUSize - (startAt T x).toUSize - 2 = (stringAt T x / 2 - 1 - (startAt T x + 1)).toUSize ∧
        (startAt T x).toUSize + 1 = (startAt T x + 1).toUSize + (0 : Nat).toUSize ∧
        (stringAt T x / 2 - 1 - (startAt T x + 1) ≠ 0 → (stringAt T x / 2).toUSize - 2 = (startAt T x + 1).toUSize + (stringAt T x / 2 - 1 - (startAt T x + 1) - 1).toUSize) := by
    intro x _ f x1 x2
    have e1 : (stringAt T x / 2).toUSize.toNat = stringAt T x / 2 := nameOfNat_toNat _ (by omega)
    have e2 : (startAt T x).toUSize.toNat = startAt T x := nameOfNat_toNat _ (by omega)
    have l2 : (2 : USize).toNat = 2 := nameOfNat_toNat 2 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · apply USize.toNat_inj.1
      rw [nameOfNat_toNat _ (by omega), USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, l2,
        USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, e1, e2]; omega), e1, e2]; omega),
        USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, e1, e2]; omega), e1, e2, l2]
      omega
    · apply USize.toNat_inj.1
      rw [nameUAdd _ _ (by omega), f, USize.toNat_add, e2]
      have : (1 : USize).toNat = 1 := nameOfNat_toNat 1 (by omega)
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · intro hne
      apply USize.toNat_inj.1
      rw [nameUAdd _ _ (by omega), f, USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, e1, l2]; omega), e1, l2]
      omega
  obtain ⟨a1, a2, a3⟩ := part p hp (nameOfNat_toNat _ (by omega)) p1 p2
  obtain ⟨b1, b2, b3⟩ := part q hq (nameOfNat_toNat _ (by omega)) q1 q2
  unfold sigAt wordSig
  simp only [a1, a2, b1, b2, ← key.1]
  split
  · rfl
  · next hn =>
    have hn' : stringAt T p / 2 - 1 - (startAt T p + 1) ≠ 0 := fun h => hn (by rw [h]; rfl)
    rw [a3 hn', b3 (by omega), ← key.1, key.2 0 (by omega), key.2 _ (by omega)]

theorem pushed_name {p : Nat} {j e : USize} {v : Nat} (h : entryAt T p = stringEntry j e v) (hv : e.toNat = v / 2)
    (hje : j.toNat ≤ e.toNat) :
    kindAt T p = kString ∧ startAt T p = j.toNat ∧ stringAt T p = v ∧ restOf (entryAt T p) = v - 2 * j.toNat ∧
      wordSig a j e = sigAt a T p := by
  obtain ⟨hf, hr⟩ := stringEntry_parts hv hje
  have k : kindAt T p = kString := by
    rw [kindAt, kind_eq, h, hf]; simp [kString]
  have st : startAt T p = j.toNat := by
    rw [startAt, h, hf, Nat.shiftRight_eq_div_pow]; simp [kString]; omega
  have sv : stringAt T p = v := by
    simp only [stringAt, h, hf, hr, Nat.shiftRight_eq_div_pow]; simp [kString]; omega
  refine ⟨k, st, sv, by rw [h, hr], ?_⟩
  unfold sigAt
  rw [st, sv, ← hv]
  simp [Nat.toUSize]

theorem chain_mem {f q l : Nat} (hq : OnChain T f q) (hl : OnChain T f l) (hlt : q < l) : q ∈ chainList T l f := by
  induction hq generalizing l with
  | refl f => rw [chainList, ite_eq_left hlt]; exact List.mem_cons_self ..
  | @cons f q h ih =>
    have h1 := lt_nextName T f
    have h2 := h.le
    cases hl with
    | refl => omega
    | cons hl' =>
      rw [chainList, ite_eq_left (by omega)]
      exact List.mem_cons_of_mem _ (ih hl' hlt)

/-- The names of the object at `o` are all without escapes and distinct. -/
def Fresh (a : ByteArray) (T : Array Nat) (o : Nat) : Prop :=
  ∀ q, OnChain T (o + 1) q → q < stopAt T o →
    PlainName T q ∧ ∀ x ∈ chainList T q (o + 1), nameBytes a T x ≠ nameBytes a T q

theorem rn_none (hs : StringsEnd a T) (replace : Bool) (first stop p : Nat) (seen : NameSet)
    (hc : OnChain T first p) (hseen : SeenOk a replace T first p seen)
    (hf : ∀ q, OnChain T first q → q < stop → PlainName T q ∧ ∀ x ∈ chainList T q first, nameBytes a T x ≠ nameBytes a T q) :
    repeatedName? a replace T p stop seen = none := by
  by_cases hr : p < stop ∧ p < T.size
  · obtain ⟨hpl, hdis⟩ := hf p hc hr.1
    obtain ⟨-, -, hv, hsome⟩ := plainName_facts hs replace hpl
    obtain ⟨hall, hmem⟩ := hseen
    have hsnoc := chainList_snoc hc
    have hlt := lt_nextName T p
    have hnot : String.fromUTF8 (nameBytes a T p) hv ∉ seen.strings := fun hm => by
      obtain ⟨x, hx, ex⟩ := (hmem _).1 hm
      exact hdis x hx ((names_eq_iff hs replace (hall x hx) hpl).1 (by rw [ex, hsome]))
    have hseen' : SeenOk a replace T first (after T (p + 1))
        { seen with strings := seen.strings.insert (String.fromUTF8 (nameBytes a T p) hv) } := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hsnoc] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hall x hx
        · rw [List.mem_singleton.1 hx]; exact hpl
      · intro s'
        simp only [Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, hsnoc, List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact ⟨p, Or.inr rfl, hsome⟩
          · obtain ⟨x, hx, ex⟩ := (hmem _).1 h
            exact ⟨x, Or.inl hx, ex⟩
        · rintro ⟨x, hx | rfl, ex⟩
          · exact Or.inr ((hmem _).2 ⟨x, hx, ex⟩)
          · rw [hsome] at ex; exact Or.inl (Option.some.inj ex)
    rw [repeatedName?, dite_eq_left hr]
    simp only [hsome, hnot, ite_false, dite_eq_left hlt]
    exact rn_none hs replace first stop (after T (p + 1)) _ hc.snoc hseen' hf
  · rw [repeatedName?, dite_eq_right hr]
termination_by T.size - p
decreasing_by have := lt_nextName T p; omega

theorem fresh_none (hs : StringsEnd a T) (replace : Bool) {o : Nat} (h : Fresh a T o) :
    repeatedName? a replace T (o + 1) (stopAt T o) {} = none := by
  have hnil : chainList T (o + 1) (o + 1) = [] := by rw [chainList, ite_eq_right (Nat.lt_irrefl _)]
  exact rn_none hs replace (o + 1) (stopAt T o) (o + 1) {} (.refl _)
    ⟨by rw [hnil]; simp, fun s => by rw [hnil]; simp⟩ h

theorem refusedNamesFast?_none {o : ReadOptions} (hs : StringsEnd a T)
    (h : ∀ p < T.size, kindAt T p = kObject → Fresh a T p) (p : Nat) : refusedNamesFast? a o T hs p = none := by
  fun_induction refusedNamesFast? a o T hs p with
  | case1 p hp hk hn ih => exact ih
  | case2 p hp hk q hq =>
    rw [repeatedNameIn?_eq, fresh_none hs _ (h p hp hk)] at hq
    cases hq
  | case3 p hp hk ih => exact ih
  | case4 p hp => rfl

/-- The names before `lim` of the object whose first name is at `first` are without escapes, distinct, and not empty. -/
def ChainOk (a : ByteArray) (T : Array Nat) (first lim : Nat) : Prop :=
  ∀ q ∈ chainList T lim first, PlainName T q ∧ restOf (entryAt T q) ≠ 0 ∧
    ∀ x ∈ chainList T q first, nameBytes a T x ≠ nameBytes a T q

/-- The object at `o`, with its names before `lim` read, and `mask` for them. -/
def ObjOk (a : ByteArray) (T : Array Nat) (o lim : Nat) (mask : UInt64) : Prop :=
  OnChain T (o + 1) lim ∧ ChainOk a T (o + 1) lim ∧ ∀ x ∈ chainList T lim (o + 1), Bit mask (sigAt a T x)

/-- The open arrays and objects `st` around the one at `c`, with the masks `saved` of the objects. -/
def Outer (a : ByteArray) (T : Array Nat) : Stack → Nat → List UInt64 → Prop
  | .nil, _, _ => True
  | .array o st, _, saved => Outer a T st o saved
  | .object o st, c, m :: saved => ObjOk a T o (after T c) m ∧ Outer a T st o saved
  | .object _ _, _, [] => False

/-- The open arrays and objects, with the masks of the objects around the innermost. -/
def Frames (a : ByteArray) (T : Array Nat) : Stack → List UInt64 → Prop
  | .nil, _ => True
  | .array o st, saved => Outer a T st o saved
  | .object o st, saved => Outer a T st o saved

/-- What the innermost open object has read, in the mode `m`. -/
def TopOk (a : ByteArray) (T : Array Nat) (m : Mode) (t : Array Nat) (st : Stack) (mask : UInt64) : Prop :=
  match m, st with
  | .value, .object o _ => ∃ p, t.size = p + 1 ∧ ObjOk a T o (after T (p + 1)) mask
  | .value, _ => True
  | .name, .object o _ => ObjOk a T o t.size mask
  | .name, _ => False
  | .after, .object o _ => ObjOk a T o t.size mask
  | .after, _ => True

/-- The objects of `t` that are closed have no repeated name. -/
def ClosedOk (a : ByteArray) (T : Array Nat) (t : Array Nat) (st : Stack) : Prop :=
  ∀ o < t.size, kindAt T o = kObject → ¬ st.Has o → Fresh a T o

/-- The open arrays and objects have these kinds in `T`. -/
def KindsOk (T : Array Nat) : Stack → Prop
  | .nil => True
  | .array o st => kindAt T o = kArray ∧ KindsOk T st
  | .object o st => kindAt T o = kObject ∧ KindsOk T st

theorem kept_of {m : Mode} {i : USize} {t : Array Nat} {st : Stack} {mask : UInt64} {saved : List UInt64} {f : Bool}
    (h : goNames a m i t st mask saved = (.complete T, f)) (hb : st.Below t.size) : Kept t T st :=
  go_kept hb (by rw [← goNames_fst, h])

theorem kept_new {t : Array Nat} {st : Stack} {t' : Array Nat} (hK : Kept t' T st) (hb : st.Below t.size)
    (hs : t.size < t'.size) : entryAt T t.size = entryAt t' t.size :=
  hK.closed t.size hs (fun h => by have := hb.lt h; omega)

theorem sizeAt_one {q : Nat} (h : kindAt T q ≠ kArray ∧ kindAt T q ≠ kObject) : sizeAt T q = 1 := by
  unfold sizeAt; simp only [kindAt] at h; simp [h]

theorem sizeAt_open {q : Nat} (h : kindAt T q = kArray ∨ kindAt T q = kObject) : sizeAt T q = restOf (entryAt T q) := by
  unfold sizeAt; simp only [kindAt] at h; simp [h]

theorem closedOk_push {t : Array Nat} {st : Stack} (hcl : ClosedOk a T t st) (hk : kindAt T t.size ≠ kObject) (x : Nat) :
    ClosedOk a T (t.push x) st := fun o ho hko hn => by
  simp at ho
  by_cases e : o = t.size
  · subst e; exact absurd hko hk
  · exact hcl o (by omega) hko hn

theorem objOk_value {o p : Nat} {mask : UInt64} (h : ObjOk a T o (after T (p + 1)) mask)
    (hk : kindAt T (p + 1) ≠ kArray ∧ kindAt T (p + 1) ≠ kObject) : ObjOk a T o (p + 2) mask := by
  have : after T (p + 1) = p + 2 := by rw [after, sizeAt_one hk]
  rwa [this] at h

/-- A scalar or a string is read: `t` gets the entry `x`. -/
theorem push_step {t : Array Nat} {st : Stack} {mask : UInt64} {x : Nat} (hb : st.Below t.size) (hcl : ClosedOk a T t st)
    (htop : TopOk a T .value t st mask) (hK : Kept (t.push x) T st) (hk : x &&& 7 ≠ kArray ∧ x &&& 7 ≠ kObject) :
    st.Below (t.push x).size ∧ ClosedOk a T (t.push x) st ∧ TopOk a T .after (t.push x) st mask := by
  have he := kept_new hK hb (by simp)
  rw [entryAt_push, ite_eq_left rfl] at he
  have hkT : kindAt T t.size ≠ kArray ∧ kindAt T t.size ≠ kObject := by rw [kindAt, he]; exact hk
  refine ⟨hb.mono (by simp), closedOk_push hcl hkT.2 x, ?_⟩
  match st, htop with
  | .nil, _ => trivial
  | .array _ _, _ => trivial
  | .object o _, ⟨p, hp, hok⟩ =>
    show ObjOk a T o (t.push x).size mask
    rw [Array.size_push, hp]
    exact objOk_value hok (by rw [← hp]; exact hkT)

/-- An array or object without elements: `t` gets its entry, with 1 as its rest. -/
theorem empty_step {t t' : Array Nat} {st : Stack} {mask : UInt64} (hb : st.Below t.size) (hcl : ClosedOk a T t st)
    (htop : TopOk a T .value t st mask) (hK : Kept t' T st) (hs : t'.size = t.size + 1)
    (hk : kindAt t' t.size = kArray ∨ kindAt t' t.size = kObject) (hst : stopAt t' t.size = t.size + 1) :
    st.Below t'.size ∧ ClosedOk a T t' st ∧ TopOk a T .after t' st mask := by
  have he := kept_new hK hb (by omega)
  have hkT : kindAt T t.size = kArray ∨ kindAt T t.size = kObject := by rw [kindAt, he]; exact hk
  have hsz : sizeAt T t.size = 1 := by
    rw [sizeAt_open hkT, he]; unfold stopAt at hst; omega
  refine ⟨hb.mono (by omega), fun o ho hko hn => ?_, ?_⟩
  · by_cases e : o = t.size
    · subst e
      intro q hq hlt
      have := hq.le
      unfold stopAt at hlt
      rw [← sizeAt_open hkT, hsz] at hlt
      omega
    · exact hcl o (by omega) hko hn
  · match st, htop with
    | .nil, _ => trivial
    | .array _ _, _ => trivial
    | .object o _, ⟨p, hp, hok⟩ =>
      show ObjOk a T o t'.size mask
      have : after T (p + 1) = t'.size := by rw [after, ← hp, hsz]; omega
      rwa [this] at hok

theorem kind_of_first {t : Array Nat} {c : Nat} (h : firstOf (entryAt T c) = firstOf (entryAt t c)) :
    kindAt T c = kindAt t c := by
  simp only [kindAt, kind_eq, h]

theorem outer_enter {t : Array Nat} {st : Stack} {mask : UInt64} {saved : List UInt64} (hfr : Frames a T st saved)
    (htop : TopOk a T .value t st mask) : Outer a T st t.size (saveMask st mask saved) := by
  match st, htop with
  | .nil, _ => trivial
  | .array _ _, _ => exact hfr
  | .object o _, ⟨p, hp, hok⟩ => exact ⟨by rw [hp]; exact hok, hfr⟩

theorem closedOk_enter {t : Array Nat} {st st' : Stack} (hcl : ClosedOk a T t st) (x : Nat)
    (hs : ∀ o, st'.Has o ↔ o = t.size ∨ st.Has o) : ClosedOk a T (t.push x) st' := fun o ho hko hn => by
  simp at ho
  have e : o ≠ t.size := fun e => hn ((hs o).2 (.inl e))
  exact hcl o (by omega) hko (fun h => hn ((hs o).2 (.inr h)))

theorem objOk_start (o : Nat) (mask : UInt64) : ObjOk a T o (o + 1) mask := by
  have hnil : chainList T (o + 1) (o + 1) = [] := by rw [chainList, ite_eq_right (Nat.lt_irrefl _)]
  exact ⟨.refl _, by intro q hq; rw [hnil] at hq; simp at hq, by intro q hq; rw [hnil] at hq; simp at hq⟩

/-- The innermost array or object closes: the entry `c` gets its rest. -/
theorem close_facts {t : Array Nat} {st' : Stack} {c : Nat} (hc : c < t.size) (hb' : st'.Below c)
    (hK : Kept (setRest t c (t.size - c)) T st') (hk : kindAt T c = kArray ∨ kindAt T c = kObject) :
    stopAt T c = t.size ∧ after T c = t.size := by
  have hn : ¬ st'.Has c := fun h => by have := hb'.lt h; omega
  have he := hK.closed c (by unfold setRest; simp [hc]) hn
  have h1 : stopAt T c = t.size := by rw [stopAt, he, ← stopAt, stopAt_setRest hc]; omega
  refine ⟨h1, ?_⟩
  rw [after, sizeAt_open hk]
  unfold stopAt at h1
  exact h1

theorem fresh_close {c lim : Nat} {mask : UInt64} (h : ObjOk a T c lim mask) (hs : stopAt T c = lim) : Fresh a T c := by
  intro q hq hlt
  rw [hs] at hlt
  obtain ⟨p1, -, p2⟩ := (h.2.1) q (chain_mem hq h.1 hlt)
  exact ⟨p1, p2⟩

theorem earlierSameFast_congr {s t : Array Nat} (p q : Nat) (h : ∀ x, q ≤ x → x ≤ p → entryAt s x = entryAt t x) :
    earlierSameFast a s p q = earlierSameFast a t p q := by
  by_cases hq : q < p
  · have hp := h p (by omega) (Nat.le_refl _)
    have hq' := h q (Nat.le_refl _) (by omega)
    have ha : after s (q + 1) = after t (q + 1) := by simp only [after, sizeAt, h (q + 1) (by omega) (by omega)]
    have hc : compareNames a s p q = compareNames a t p q := by unfold compareNames startAt stringAt; rw [hp, hq']
    have ih := earlierSameFast_congr p (after t (q + 1)) (fun x h1 h2 => h x (by have := lt_nextName t q; omega) h2)
    rw [earlierSameFast.eq_def a s p q, earlierSameFast.eq_def a t p q, dite_eq_left hq, dite_eq_left hq]
    simp only [hp, hq', hc, ha, ih]
  · rw [earlierSameFast.eq_def a s p q, earlierSameFast.eq_def a t p q, dite_eq_right hq, dite_eq_right hq]
termination_by p - q
decreasing_by have := lt_nextName t q; omega

theorem objOk_name {o p : Nat} {mask mask' : UInt64} (h : ObjOk a T o p mask) (hp : PlainName T p)
    (hr : restOf (entryAt T p) ≠ 0) (hd : ∀ x ∈ chainList T p (o + 1), nameBytes a T x ≠ nameBytes a T p)
    (hbit : Bit mask' (sigAt a T p)) (hmono : ∀ x, Bit mask x → Bit mask' x) : ObjOk a T o (after T (p + 1)) mask' := by
  obtain ⟨hc, hok, hm⟩ := h
  have hs := chainList_snoc hc
  refine ⟨hc.snoc, fun q hq => ?_, fun x hx => ?_⟩
  · rw [hs] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hok q hq
    · rw [List.mem_singleton.1 hq]; exact ⟨hp, hr, hd⟩
  · rw [hs] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hmono _ (hm x hx)
    · rw [List.mem_singleton.1 hx]; exact hbit

/-- A name is read, at the entry `t.size` of the object at `o`. -/
theorem name_step {t : Array Nat} {o : Nat} {st : Stack} {mask mask' : UInt64} {j e : USize} {v : Nat}
    (hsT : StringsEnd a T) (hb : (Stack.object o st).Below t.size) (hcl : ClosedOk a T t (.object o st))
    (htop : ObjOk a T o t.size mask) (hK : Kept (t.push (stringEntry j e v)) T (.object o st))
    (hv : e.toNat = v / 2) (hje : j.toNat < e.toNat) (hv0 : v % 2 = 0)
    (hcheck : (Bit mask (wordSig a j e) ∧ earlierSameFast a (t.push (stringEntry j e v)) t.size (o + 1) = 0 ∧ mask' = mask) ∨
      (¬ Bit mask (wordSig a j e) ∧ mask' = mask ||| 1 <<< wordSig a j e)) :
    (Stack.object o st).Below (t.push (stringEntry j e v)).size ∧ ClosedOk a T (t.push (stringEntry j e v)) (.object o st) ∧
      TopOk a T .value (t.push (stringEntry j e v)) (.object o st) mask' := by
  have he := kept_new hK hb (by simp)
  rw [entryAt_push, ite_eq_left rfl] at he
  obtain ⟨k1, k2, k3, k4, k5⟩ := pushed_name (a := a) he hv (by omega)
  have hpl : PlainName T t.size := ⟨k1, by rw [k3]; exact hv0, by rw [k3]; omega⟩
  have hr : restOf (entryAt T t.size) ≠ 0 := by rw [k4]; omega
  have hkT : kindAt T t.size ≠ kArray ∧ kindAt T t.size ≠ kObject := by rw [k1]; decide
  refine ⟨hb.mono (by simp), closedOk_push hcl hkT.2 _, t.size, by simp, ?_⟩
  obtain ⟨hc, hok, hm⟩ := htop
  have hall : ∀ x ∈ chainList T t.size (o + 1), PlainName T x := fun x hx => (hok x hx).1
  rcases hcheck with ⟨hbit, hfast, rfl⟩ | ⟨hbit, rfl⟩
  · have agree : ∀ x, o + 1 ≤ x → x ≤ t.size → entryAt (t.push (stringEntry j e v)) x = entryAt T x := by
      intro x h1 h2
      refine (hK.closed x (by simp; omega) ?_).symm
      rintro (h | h)
      · omega
      · have := hb.2.lt h; omega
    rw [earlierSameFast_congr _ _ agree] at hfast
    have hd := (earlierSameFast_spec hsT hpl (o + 1) hall).1 hfast
    exact objOk_name ⟨hc, hok, hm⟩ hpl hr hd (by rw [← k5]; exact hbit) (fun _ h => h)
  · have hd : ∀ x ∈ chainList T t.size (o + 1), nameBytes a T x ≠ nameBytes a T t.size := fun x hx eq => by
      apply hbit
      rw [k5, ← sigAt_eq hsT (hall x hx) hpl (hok x hx).2.1 hr eq]
      exact hm x hx
    exact objOk_name ⟨hc, hok, hm⟩ hpl hr hd (by rw [← k5]; exact bit_or_self _ _) (fun x h => bit_or _ _ _ h)

theorem string_end2 (hs : a.size < USize.size) {i j : USize} (hj : j < a.usize)
    (hie : i < (stringEnd a (j + 1) false / 2).toUSize) :
    (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 ∧
      j.toNat < (stringEnd a (j + 1) false / 2).toUSize.toNat := by
  have h1 := toNat_succ hj
  rcases stringEnd_le (a := a) (j + 1) false with h | h
  · rw [h] at hie; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · have e : (stringEnd a (j + 1) false / 2).toUSize.toNat = stringEnd a (j + 1) false / 2 :=
      USize.toNat_ofNat_of_lt' (by omega)
    exact ⟨e, by omega⟩

theorem later_lt2 {s e i : USize} (hL : Later a s e) (hie : i < e) : s.toNat < e.toNat := by
  rcases hL with h | h
  · subst h; exact absurd hie (by simp [USize.lt_iff_toNat_lt])
  · exact h.1

theorem string_kind {j e : USize} {v : Nat} (hv : e.toNat = v / 2) (hje : j.toNat ≤ e.toNat) :
    stringEntry j e v &&& 7 ≠ kArray ∧ stringEntry j e v &&& 7 ≠ kObject := by
  rw [kind_eq, (stringEntry_parts hv hje).1]; simp [kString, kArray, kObject]

theorem scalar_kind {j e k : USize} (hk : k.toNat < 8) (hje : j.toNat ≤ e.toNat) (h2 : k.toNat ≠ kArray)
    (h3 : k.toNat ≠ kObject) : scalarEntry j e k &&& 7 ≠ kArray ∧ scalarEntry j e k &&& 7 ≠ kObject := by
  rw [kind_eq, (scalarEntry_parts hk hje).1]; omega


theorem close_frames {st' : Stack} {o : Nat} {saved : List UInt64} {t'' : Array Nat} (hfr : Outer a T st' o saved)
    (ha : after T o = t''.size) : Frames a T st' (restoreMask st' saved).2 ∧ TopOk a T .after t'' st' (restoreMask st' saved).1 := by
  match st', saved, hfr with
  | .nil, _, _ => exact ⟨trivial, trivial⟩
  | .array _ _, _, h => exact ⟨h, trivial⟩
  | .object _ _, _ :: _, ⟨h1, h2⟩ => exact ⟨h2, by show ObjOk a T _ t''.size _; rw [← ha]; exact h1⟩

theorem closedOk_close {t : Array Nat} {o : Nat} {st st' : Stack} (hcl : ClosedOk a T t st) (hst : ∀ x, st.Has x ↔ x = o ∨ st'.Has x)
    (hfo : kindAt T o = kObject → Fresh a T o) (n : Nat) : ClosedOk a T (setRest t o n) st' := fun x hx hk hn => by
  rw [size_setRest] at hx
  by_cases e : x = o
  · subst e; exact hfo hk
  · exact hcl x hx hk (fun h => by rcases (hst x).1 h with h | h <;> contradiction)

private theorem l0 : (0 : USize).toNat = 0 := toNat_kind (n := 0) (by decide)
private theorem l2 : (2 : USize).toNat = 2 := toNat_kind (n := 2) (by decide)
private theorem l3 : (3 : USize).toNat = 3 := toNat_kind (n := 3) (by decide)
private theorem l4 : (4 : USize).toNat = 4 := toNat_kind (n := 4) (by decide)
private theorem l5 : (5 : USize).toNat = 5 := toNat_kind (n := 5) (by decide)
private theorem l6 : (6 : USize).toNat = 6 := toNat_kind (n := 6) (by decide)

theorem goNames_fresh (hsz : a.size < USize.size) (hsT : StringsEnd a T) {m : Mode} {i : USize} {t : Array Nat} {st : Stack}
    {mask : UInt64} {saved : List UInt64} :
    st.Below t.size → KindsOk T st → ClosedOk a T t st → Frames a T st saved → TopOk a T m t st mask →
      goNames a m i t st mask saved = (.complete T, true) → ∀ o < T.size, kindAt T o = kObject → Fresh a T o := by
  fun_induction goNames a m i t st mask saved with
  | case1 i t st mask saved j h b _ v e hie ih =>
    intro hb hkd hcl hfr htop hg
    obtain ⟨h1, h2⟩ := string_end2 hsz h hie
    obtain ⟨B, C, D⟩ := push_step hb hcl htop (kept_of hg (hb.mono (by simp))) (string_kind h1 (Nat.le_of_lt h2))
    exact ih B hkd C hfr D hg
  | case3 i t st mask saved j h b _ _ k hk o t' _ ih =>
    intro hb hkd hcl hfr htop hg
    have hK := kept_of hg (hb.mono (by simp +zetaDelta [size_setRest]))
    obtain ⟨B, C, D⟩ := empty_step hb hcl htop hK (by simp +zetaDelta [size_setRest])
      (by rw [kindAt_setRest, kindAt_openEntry t (by rw [l2]; decide), l2]; exact .inl rfl)
      (by rw [stopAt_setRest (by simp +zetaDelta)] <;> simp +zetaDelta)
    exact ih B hkd C hfr D hg
  | case4 i t st mask saved j h b _ _ k hk o t' _ ih =>
    intro hb hkd hcl hfr htop hg
    have hb' : (Stack.array o st).Below t'.size := ⟨by simp +zetaDelta, hb⟩
    have hK := kept_of hg hb'
    have hkind : kindAt T o = kArray := by
      rw [kind_of_first (hK.opened o (.inl rfl)).1, kindAt_openEntry t (by rw [l2]; decide), l2]
    exact ih hb' ⟨hkind, hkd⟩ (closedOk_enter hcl _ (fun _ => Iff.rfl)) (outer_enter hfr htop) trivial hg
  | case6 i t st mask saved j h b _ _ _ k hk o t' _ ih =>
    intro hb hkd hcl hfr htop hg
    have hK := kept_of hg (hb.mono (by simp +zetaDelta [size_setRest]))
    obtain ⟨B, C, D⟩ := empty_step hb hcl htop hK (by simp +zetaDelta [size_setRest])
      (by rw [kindAt_setRest, kindAt_openEntry t (by rw [l3]; decide), l3]; exact .inr rfl)
      (by rw [stopAt_setRest (by simp +zetaDelta)] <;> simp +zetaDelta)
    exact ih B hkd C hfr D hg
  | case7 i t st mask saved j h b _ _ _ k hk o t' _ ih =>
    intro hb hkd hcl hfr htop hg
    have hb' : (Stack.object o st).Below t'.size := ⟨by simp +zetaDelta, hb⟩
    have hK := kept_of hg hb'
    have hkind : kindAt T o = kObject := by
      rw [kind_of_first (hK.opened o (.inl rfl)).1, kindAt_openEntry t (by rw [l3]; decide), l3]
    have hs : t'.size = o + 1 := by simp +zetaDelta
    exact ih hb' ⟨hkind, hkd⟩ (closedOk_enter hcl _ (fun _ => Iff.rfl)) (outer_enter hfr htop)
      (by show ObjOk a T o t'.size 0; rw [hs]; exact objOk_start o 0) hg
  | case9 i t st mask saved j h b _ _ _ _ e hie ih =>
    intro hb hkd hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 := later_lt2 (e := e) (later_integerEnd _) hie
      have h2 := toNat_succ h
      split at h1 <;> omega
    obtain ⟨B, C, D⟩ := push_step hb hcl htop (kept_of hg (hb.mono (by simp)))
      (scalar_kind (by rw [l0]; decide) hje (by rw [l0]; decide) (by rw [l0]; decide))
    exact ih B hkd C hfr D hg
  | case11 i t st mask saved j h b _ _ _ _ _ e hie ih =>
    intro hb hkd hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 := later_lt2 (e := e) (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    obtain ⟨B, C, D⟩ := push_step hb hcl htop (kept_of hg (hb.mono (by simp)))
      (scalar_kind (by rw [l4]; decide) hje (by rw [l4]; decide) (by rw [l4]; decide))
    exact ih B hkd C hfr D hg
  | case13 i t st mask saved j h b _ _ _ _ _ _ e hie ih =>
    intro hb hkd hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 := later_lt2 (e := e) (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    obtain ⟨B, C, D⟩ := push_step hb hcl htop (kept_of hg (hb.mono (by simp)))
      (scalar_kind (by rw [l5]; decide) hje (by rw [l5]; decide) (by rw [l5]; decide))
    exact ih B hkd C hfr D hg
  | case15 i t st mask saved j h b _ _ _ _ _ _ _ e hie ih =>
    intro hb hkd hcl hfr htop hg
    have hje : j.toNat ≤ e.toNat := by
      have h1 := later_lt2 (e := e) (later_literalEnd _ _ _) hie
      have h2 := toNat_succ h
      omega
    obtain ⟨B, C, D⟩ := push_step hb hcl htop (kept_of hg (hb.mono (by simp)))
      (scalar_kind (by rw [l6]; decide) hje (by rw [l6]; decide) (by rw [l6]; decide))
    exact ih B hkd C hfr D hg
  | case18 i t st mask saved j h b _ v e hie c hc _ p t' hcond s hbit hfast ih =>
    intro hb hkd hcl hfr htop hg
    obtain ⟨h1, h2⟩ := string_end2 hsz h hie
    have hK := kept_of hg (hb.mono (by simp +zetaDelta))
    match st, hb, hcl, htop, hK, hfast, hkd, hfr, ih, hg with
    | .object o st, hb, hcl, htop, hK, hfast, hkd, hfr, ih, hg =>
      obtain ⟨B, C, D⟩ := name_step hsT hb hcl htop hK h1 h2 hcond.1 (.inl ⟨bit_of_bne hbit, hfast, rfl⟩)
      exact ih B hkd C hfr D hg
  | case20 i t st mask saved j h b _ v e hie c hc _ p t' hcond s hbit ih =>
    intro hb hkd hcl hfr htop hg
    obtain ⟨h1, h2⟩ := string_end2 hsz h hie
    have hK := kept_of hg (hb.mono (by simp +zetaDelta))
    match st, hb, hcl, htop, hK, hkd, hfr, ih, hg with
    | .object o st, hb, hcl, htop, hK, hkd, hfr, ih, hg =>
      obtain ⟨B, C, D⟩ := name_step hsT hb hcl htop hK h1 h2 hcond.1 (.inr ⟨not_bit_of_bne hbit, rfl⟩)
      exact ih B hkd C hfr D hg
  | case27 i t mask saved j h b o st' _ ih =>
    intro hb hkd hcl hfr htop hg
    exact ih hb hkd hcl hfr trivial hg
  | case28 i t mask saved j h b o st' _ _ r ih =>
    intro hb hkd hcl hfr htop hg
    have hsz' : (setRest t o (t.size - o)).size = t.size := size_setRest ..
    have hK := kept_of hg (hb.2.mono (by rw [hsz']; exact Nat.le_of_lt hb.1))
    obtain ⟨-, ha⟩ := close_facts hb.1 hb.2 hK (.inl hkd.1)
    obtain ⟨F, D⟩ := close_frames (t'' := setRest t o (t.size - o)) hfr (by rw [hsz', ha])
    exact ih (hb.2.mono (by rw [hsz']; exact Nat.le_of_lt hb.1)) hkd.2
      (closedOk_close hcl (fun _ => Iff.rfl) (fun hk => absurd (hkd.1.symm.trans hk) (by decide)) _) F D hg
  | case30 i t mask saved j h b o st' _ ih =>
    intro hb hkd hcl hfr htop hg
    exact ih hb hkd hcl hfr htop hg
  | case31 i t mask saved j h b o st' _ _ r ih =>
    intro hb hkd hcl hfr htop hg
    have hsz' : (setRest t o (t.size - o)).size = t.size := size_setRest ..
    have hK := kept_of hg (hb.2.mono (by rw [hsz']; exact Nat.le_of_lt hb.1))
    obtain ⟨hs, ha⟩ := close_facts hb.1 hb.2 hK (.inr hkd.1)
    obtain ⟨F, D⟩ := close_frames (t'' := setRest t o (t.size - o)) hfr (by rw [hsz', ha])
    exact ih (hb.2.mono (by rw [hsz']; exact Nat.le_of_lt hb.1)) hkd.2
      (closedOk_close hcl (fun _ => Iff.rfl) (fun _ => fresh_close htop hs) _) F D hg
  | case33 i t mask saved j h =>
    intro hb hkd hcl hfr htop hg
    have ht : t = T := by injection hg with h1; injection h1
    subst ht
    exact fun o ho hk => hcl o ho hk (fun h => h)
  | _ =>
    intro hb hkd hcl hfr htop hg
    simp at hg


end
end Fused

section
variable {a : ByteArray}
open Fused

theorem indexNames_fst (a : ByteArray) : (indexNames a).1 = indexText a := by
  unfold indexNames indexText
  rw [← goNames_fst a .value 0 _ .nil 0 []]
  rcases goNames a .value 0 (Array.mkEmpty (reserved a.size)) .nil 0 [] with ⟨r, f⟩
  cases r <;> rfl

/-- Where `indexNames` says `true`, no object of the index has a repeated name. -/
theorem indexNames_fresh (hsz : a.size < USize.size) {t : Array Nat} (h : indexNames a = (.complete t, true)) :
    StringsEnd a t ∧ ∀ o < t.size, kindAt t o = kObject → Fresh a t o := by
  have hi : indexText a = .complete t := by rw [← indexNames_fst, h]
  have hs := index_strings hsz (by rw [index, hi])
  refine ⟨hs, ?_⟩
  have hg : goNames a .value 0 (Array.mkEmpty (reserved a.size)) .nil 0 [] = (.complete t, true) := by
    unfold indexNames at h
    split at h
    · next t' f e => simp at h; obtain ⟨rfl, rfl⟩ := h; rw [e]
    · next r e => rw [h] at e; exact absurd rfl (e t true)
  refine goNames_fresh hsz hs (st := .nil) (m := .value) (t := Array.mkEmpty (reserved a.size)) trivial trivial
    (fun o ho => ?_) trivial trivial hg
  simp at ho

/-- Where only repeated names are refused and `indexNames` says `true`, the options have nothing against the text but its
limits. -/
theorem objection_fused (hsz : a.size < USize.size) {o : ReadOptions} {t : Array Nat} (h : indexNames a = (.complete t, true))
    (hl : o.loneSurrogates ≠ .reject) (hr : o.repeatedNames = .reject) : objection? a o t = overLimit? a o.limits t := by
  obtain ⟨hs, hf⟩ := indexNames_fresh hsz h
  rw [← objectionChecked?_eq hs]
  unfold objectionChecked?
  have hc : (o.loneSurrogates != .reject && o.repeatedNames == .reject) = true := by simp [hl, hr]
  split
  · next x e => rw [e]
  · next e => rw [e, ite_eq_left hc, refusedNamesFast?_none hs hf]

end

end JsonLib.Internal
