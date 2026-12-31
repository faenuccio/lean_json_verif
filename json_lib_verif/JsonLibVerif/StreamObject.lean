/-
# One array, element by element: the reader on an object whose member holds the array

The side of the reader in the converse of `StreamMember`. For a text in one piece that is white space, an object and white
space, where the members are laid out as `MItem` says (white space, the name, white space, `:`, white space, the value, white
space), the reader reads the object to its end without an error, and hands over the elements of the array in the member with the
target name (`object_run`), when the text is in the form of `ObjForm` (`read_of_objform`): each name is read by `fromBytes?` as
a string, each other member by `fromBytes?` as a tree, each element as `ElemOk` says, the target name occurs once, the names are
distinct with `repeatedNames := .reject`, and the names and values of the other members are within `maxOtherBytes` together.

A name is found by `strScan`, which stops at the quotation mark that closes it (`strScan_name`, from `stringEnd_eq`), and is read
by `nameValue` and `named` (`name_run`). Another member is found by the scan, as an element is (`other_run`, from `scan_elem`),
and kept by `addOther`; the array in the member is read by `elems_run`, which leaves found, the names seen and the bytes counted
as they were (`target_run`). The reader keeps the names seen among those of the other members before (`seen` in `member_run`).
-/
module

public import JsonLibVerif.StreamObjForm

public section

namespace JsonLib.StreamObject
open Internal Internal.Stream Internal.Machine StreamTrace StreamMachine ArrayReader JsonSpec StreamAccept StreamRun
  StreamConverse

/-! ## A name -/

/-- `strScan` stops just after the quotation mark that closes a string, from the byte after the one that opens it. -/
theorem strScan_name {a : ByteArray} (ha : a.size < USize.size) {i : Nat} {B : List Char} {us : List UInt16}
    (hB : CharsText B us) {R : List UInt8} (hd : a.data.toList.drop i = utf8String B ++ 0x22 :: R) {e : Nat}
    (he : i + (utf8String B).length + 1 ≤ e) (he' : e < USize.size) :
    strScan a e.toUSize i.toUSize false = ((i + (utf8String B).length + 1).toUSize, false, true) := by
  have hsz : a.size = i + ((utf8String B).length + 1 + R.length) := by
    have := congrArg List.length hd
    simp only [List.length_drop, Array.length_toList, ByteArray.size_data, List.length_append, List.length_cons] at this
    omega
  have hi : i.toUSize.toNat = i := toNat_toUSize (by omega)
  have hr : Rest a i.toUSize (utf8String B ++ 0x22 :: R) := ⟨ha, by rw [hi]; exact hd, by rw [hi]; omega⟩
  have h2 := stringEnd_eq (esc := false) hB hr
  rw [hi] at h2
  have h0 : stringEnd a i.toUSize false ≠ 0 := fun h => by rw [h] at h2; omega
  rw [stringEnd_strScan ha h0 (by rw [h2, toNat_toUSize he']; exact he), h2]

theorem named_ok {r : ArrayReader} {at' : Unit → Position} {n : String}
    (hT : ¬ (isTargetName r.options n = true ∧ r.found = true))
    (hrep : r.options.read.repeatedNames = .reject → r.seen.contains n = false) :
    r.named at' n = .ok ({ r with
      phase := .colon
      isTarget := isTargetName r.options n
      found := r.found || isTargetName r.options n
      current := n
      buf := .empty } : ArrayReader) := by
  unfold ArrayReader.named
  have h2 : (decide (r.options.read.repeatedNames = .reject) && r.seen.contains n) = false := by
    by_cases hr : r.options.read.repeatedNames = .reject
    · simp only [hr, hrep hr, decide_true, Bool.true_and]
    · simp only [hr, decide_false, Bool.false_and]
  cases ht : r.options.target with
  | root => simp only [isTargetName, ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h2, Bool.or_false]
  | member t =>
    simp only [isTargetName, ht] at hT
    have h1 : (n == t && r.found) = false := by
      cases h : (n == t) <;> cases hf : r.found <;> simp_all only [Bool.and_self, Bool.and_false, Bool.false_and,
        and_self, not_true_eq_false]
    simp only [isTargetName, ht, h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- **A name.** In the phase before a name, the reader takes the name `x`, reads it as the string `n`, which is the target name
at most once, and not a name seen before with `reject`, and counts it with the other members unless it is the target name. -/
theorem name_run {α : Type} [FromJson α] {a A x R : ByteArray} (hs : a.size < USize.size) (ha : a = A ++ x ++ R) {i : Nat}
    (hi : A.size = i) {base : Nat} {r : ArrayReader} (acc : Array α) (hph : r.phase = .objOpen ∨ r.phase = .objNext)
    {B : List Char} {us : List UInt16} (hB : CharsText B us) (hx : x.data.toList = 0x22 :: (utf8String B ++ [0x22]))
    {n : String} (hn : fromBytes? String x (valueOptions r.options 1) = .ok n)
    (hT : ¬ (isTargetName r.options n = true ∧ r.found = true))
    (hrep : r.options.read.repeatedNames = .reject → r.seen.contains n = false)
    (hroom : isTargetName r.options n = false → r.otherBytes + x.size ≤ r.options.maxOtherBytes)
    (hroomT : x.size ≤ r.options.maxOtherBytes - r.otherBytes + targetSlack r.options) :
    ∃ r2 : ArrayReader, r2.phase = .colon ∧ r2.options = r.options ∧ r2.found = (r.found || isTargetName r.options n) ∧
      r2.isTarget = isTargetName r.options n ∧ r2.seen = r.seen ∧ r2.current = n ∧ r2.buf.size = 0 ∧
      r2.otherBytes = (if isTargetName r.options n then r.otherBytes else r.otherBytes + x.size) ∧
      feedFrom (pushF α) a base i r acc = feedFrom (pushF α) a base (i + x.size) r2 acc := by
  subst hi
  have hxs : x.size = (utf8String B).length + 2 := by
    have := congrArg List.length hx
    simp only [Array.length_toList, ByteArray.size_data, List.length_cons, List.length_append] at this
    omega
  -- the opening quotation mark
  have hx1 : x = ByteArray.empty.push 0x22 ++ ⟨⟨utf8String B ++ [0x22]⟩⟩ := bytes_toList_inj (by
    rw [ByteArray.toList_data_append, hx]; rfl)
  have hstep : stepByte r 0x22 (r.posIn a base r.pos) = .ok (r.openValue 0x22 (.name false)) := by
    have h1 : isWs 0x22 = false := by decide
    have h2 : ¬ ((0x22 : UInt8) = 0x7D) := by decide
    rcases hph with hp | hp <;> simp only [stepByte, hp, h1, h2, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
  rw [byte_run (pushF α) (A := A) (b := 0x22) (R := ⟨⟨utf8String B ++ [0x22]⟩⟩ ++ R)
    (by rw [ha, hx1]; simp only [ByteArray.append_assoc]) rfl acc
    (by rcases hph with hp | hp <;> (rw [hp]; rfl)) hstep]
  generalize hr1 : r.openValue 0x22 (.name false) = r1
  have hp1 : r1.phase = .name false := by subst hr1; rfl
  have hb1 : r1.buf = ByteArray.empty.push 0x22 := by subst hr1; rfl
  have ho1 : r1.options = r.options := by subst hr1; rfl
  have hO1 : r1.otherBytes = r.otherBytes := by subst hr1; rfl
  -- the rest of the name
  have hroom1 : r1.nameRoom = r.options.maxOtherBytes - r.otherBytes + targetSlack r.options - 1 := by
    simp only [nameRoom, ho1, hO1, hb1, ByteArray.size_push, ByteArray.size_empty]
  have hd : a.data.toList.drop (A.size + 1) = utf8String B ++ 0x22 :: R.data.toList := by
    rw [ha, ByteArray.toList_data_append, ByteArray.toList_data_append, hx, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by simp only [Array.length_toList, ByteArray.size_data]; omega), List.nil_append,
      show A.size + 1 - A.data.toList.length = 1 by simp only [Array.length_toList, ByteArray.size_data]; omega,
      List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc, List.singleton_append]
  have hsa : a.size = A.size + x.size + R.size := by rw [ha]; simp only [ByteArray.size_append]
  have hscan := strScan_name hs hB hd (e := min a.size (A.size + 1 + r1.nameRoom + 1)) (by omega) (by omega)
  have hj : max (A.size + 1 + (utf8String B).length + 1).toUSize.toNat (A.size + 1 + 1) = A.size + x.size := by
    rw [toNat_toUSize (by omega)]; omega
  rw [feedFrom_name (pushF α) (by omega) hp1 hscan hj]
  have hno : ¬ (A.size + x.size - (A.size + 1) > r1.nameRoom) := by omega
  have hbuf : (r1.take a (A.size + 1) (A.size + x.size)).buf = x := by
    rw [take_buf, hb1]
    apply bytes_toList_inj
    rw [ByteArray.toList_data_append, toList_extract, hd, hx,
      show A.size + x.size - (A.size + 1) = (utf8String B ++ [0x22]).length by
        simp only [List.length_append, List.length_singleton]; omega,
      show utf8String B ++ 0x22 :: R.data.toList = (utf8String B ++ [0x22]) ++ R.data.toList by
        simp only [List.append_assoc, List.singleton_append],
      List.take_left]
    rfl
  have hnv : (r1.take a (A.size + 1) (A.size + x.size)).nameValue (fun _ => r1.bufAt a base) = .ok n := by
    simp only [ArrayReader.nameValue, hbuf, take_options, ho1, hn]
  have hT' : ¬ (isTargetName (r1.take a (A.size + 1) (A.size + x.size)).options n = true ∧
      (r1.take a (A.size + 1) (A.size + x.size)).found = true) := by
    rw [take_options, ho1]; subst hr1; exact hT
  have hrep' : (r1.take a (A.size + 1) (A.size + x.size)).options.read.repeatedNames = .reject →
      (r1.take a (A.size + 1) (A.size + x.size)).seen.contains n = false := by
    rw [take_options, ho1]; subst hr1; exact hrep
  simp only [hno, ↓reduceIte, hnv]
  rw [named_ok hT' hrep']
  have hover : ¬ ((r1.take a (A.size + 1) (A.size + x.size)).otherBytes +
      (r1.take a (A.size + 1) (A.size + x.size)).buf.size > r.options.maxOtherBytes &&
      !isTargetName (r1.take a (A.size + 1) (A.size + x.size)).options n) = true := by
    rw [hbuf, take_options, ho1, show (r1.take a (A.size + 1) (A.size + x.size)).otherBytes = r.otherBytes from hO1]
    cases ht : isTargetName r.options n with
    | true => simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
    | false =>
      have := hroom ht
      simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]
      omega
  rw [ho1]
  simp only [hover]
  have hbs : (r1.take a (A.size + 1) (A.size + x.size)).buf.size = x.size := by rw [hbuf]
  subst hr1
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> simp only [closeName] <;> split
  all_goals first
    | rfl
    | (next h =>
        rw [show isTargetName ((r.openValue 0x22 (.name false)).take a (A.size + 1) (A.size + x.size)).options n =
          isTargetName r.options n from rfl] at h
        first
          | (simp only [h, ↓reduceIte]; rfl)
          | (simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [hbs]; rfl))

/-! ## Another member -/

/-- **The value of another member.** In the phase before a value, not that of the target, the reader takes the value `y`,
which the machine accepts alone, which is followed by a byte that cannot stand in a number, and which is within
`maxOtherBytes` with the other members before it, reads it as the tree `v`, and keeps it. -/
theorem other_run {α : Type} [FromJson α] {a A y R : ByteArray} (hs : a.size < USize.size) (ha : a = A ++ y ++ R) {i : Nat}
    (hi : A.size = i) {c : UInt8} (hc0 : R[0]? = some c) (hc : isScalarByte c = false) {base : Nat} {r : ArrayReader}
    (acc : Array α) {v : Json} (hph : r.phase = .value) (hnt : r.isTarget = false) (hb0 : r.buf.size = 0) (ht : Tight y)
    (hrun : arun y.data.toList (.value, []) = true) (hsz : r.otherBytes + y.size ≤ r.options.maxOtherBytes)
    (hv : fromBytes? Json y (valueOptions r.options 1) = .ok v) :
    ∃ y0, feedFrom (pushF α) a base i r acc =
      feedFrom (pushF α) a base (i + y.size) (closeOther ((r.openValue y0 (.other (firstScan y0))).take a (i + 1) (i + y.size)) v)
        acc := by
  subst hi
  obtain ⟨h0, hw0, hwl⟩ := ht
  have hR : 0 < R.size := Nat.pos_of_ne_zero fun h => by
    rw [getElem?_neg R 0 (by omega)] at hc0
    cases hc0
  have hR0 : R.data.toList = c :: R.data.toList.tail := by
    have := toList_cons hR
    rw [getElem?_pos R 0 hR, Option.some.injEq] at hc0
    rw [hc0] at this
    exact this
  have hsa : a.size = A.size + y.size + R.size := by subst ha; simp only [ByteArray.size_append]
  have hi : A.size < a.size := by omega
  have hay : a[A.size] = y[0] := by
    subst ha
    rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self]
  have hyl := toList_cons h0
  obtain ⟨q0, hq0, -⟩ := arun_cons (hyl ▸ hrun)
  have hst : isStart y[0] = true := by
    simp only [astep, hw0, Bool.false_eq_true, ↓reduceIte] at hq0
    exact isStart_of_aValue hq0
  have hroom : r.otherRoom ≠ 0 := by rw [otherRoom_eq, hb0]; omega
  have hstep : stepByte r y[0] (r.posIn a base r.pos) = .ok (r.openValue y[0] (.other (firstScan y[0]))) := by
    simp only [stepByte, hph, hw0, hnt, hst, hroom, Bool.false_eq_true, ↓reduceIte]
  rw [feedFrom_byte (pushF α) hi (by rw [hph]; rfl), hay, hstep]
  dsimp only
  refine ⟨y[0], ?_⟩
  generalize hr1 : r.openValue y[0] (.other (firstScan y[0])) = r1
  have hb1 : r1.buf.size = 1 := by subst hr1; rfl
  have ho1 : r1.options = r.options := by subst hr1; rfl
  have hO1 : r1.otherBytes = r.otherBytes := by subst hr1; rfl
  have hd : a.data.toList.drop (A.size + 1) = y.data.toList.tail ++ c :: R.data.toList.tail := by
    subst ha
    rw [ByteArray.toList_data_append, ByteArray.toList_data_append, List.append_assoc, List.drop_append,
      List.drop_of_length_le (by simp only [Array.length_toList, ByteArray.size_data]; omega),
      List.nil_append, show A.size + 1 - A.data.toList.length = 1 by simp only [Array.length_toList, ByteArray.size_data]; omega,
      List.drop_append]
    have hys : y.data.toList.length = y.size := by simp only [Array.length_toList, ByteArray.size_data]
    rw [show 1 - y.data.toList.length = 0 by omega, List.drop_zero, List.drop_one]
    exact congrArg _ hR0
  have hlen : y.data.toList.tail.length = y.size - 1 := by simp only [List.length_tail, Array.length_toList, ByteArray.size_data]
  have hroom1 : r1.otherRoom = r.options.maxOtherBytes - (r.otherBytes + 1) := by rw [otherRoom_eq, ho1, hO1, hb1]
  have hsc := scan_elem hs (p := A.size) (L := r1.otherRoom) hd hc hw0
    (by rw [← hyl, getLast_toList h0]; intro b hb; cases hb; exact hwl) (hyl ▸ hrun) (by rw [hlen, hroom1]; omega)
  rw [hlen] at hsc
  have hj : max (scan a (min a.size (A.size + 1 + r1.otherRoom + 1)) (firstScan y[0]) (A.size + 1)).i (A.size + 1) =
      A.size + y.size := by rw [hsc.1]; omega
  have hph1 : r1.phase = .other (firstScan y[0]) := by subst hr1; rfl
  rw [feedFrom_other (pushF α) (by omega) hph1 rfl hj, hsc.2]
  have hbuf : (r1.take a (A.size + 1) (A.size + y.size)).buf = y := by
    rw [take_buf]
    subst hr1 ha
    apply bytes_toList_inj
    rw [ByteArray.toList_data_append, toList_extract, hd,
      show A.size + y.size - (A.size + 1) = y.data.toList.tail.length by rw [hlen]; omega, List.take_left]
    exact Eq.trans rfl hyl.symm
  have hv' : ∀ nx, (r1.take a (A.size + 1) (A.size + y.size)).otherValue (fun _ => r1.bufAt a base) nx = .ok v := by
    intro nx
    simp only [ArrayReader.otherValue, hbuf, take_options, ho1, hv]
  have hno : ¬ (A.size + y.size - (A.size + 1) > r1.otherRoom) := by rw [hroom1]; omega
  simp only [hno, decide_false, Bool.false_or, reduceCtorEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hv']

theorem keepOther_seen (rule : RepeatedNames) (os : Array (Option (String × Json))) (s : Std.TreeMap String Nat)
    (n : String) (v : Json) {k : String} (h : (keepOther rule os s n v).2.contains k = true) : s.contains k = true ∨ k = n := by
  unfold keepOther at h
  split at h
  · exact .inl h
  all_goals
    rw [Std.TreeMap.contains_insert] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact .inr (Std.LawfulEqCmp.compare_eq_iff_eq.1 h).symm
    · exact .inl h

/-! ## A member -/

/-- The phases before a member, and around its `:`. -/
theorem wsPhase_objOpen : WsPhase .objOpen := .inr (.inl rfl)
theorem wsPhase_objNext : WsPhase .objNext := .inr (.inr (.inl rfl))
theorem wsPhase_colon : WsPhase .colon := .inr (.inr (.inr (.inl rfl)))
theorem wsPhase_value : WsPhase .value := .inr (.inr (.inr (.inr (.inl rfl))))
theorem wsPhase_objAfter : WsPhase .objAfter := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))

theorem step_colon {r : ArrayReader} {at' : Position} (hp : r.phase = .colon) :
    stepByte r 0x3A at' = .ok { r.skip with phase := .value } := by
  have h1 : isWs 0x3A = false := by decide
  simp only [stepByte, hp, h1, Bool.false_eq_true, ↓reduceIte]

theorem step_objComma {r : ArrayReader} {at' : Position} (hp : r.phase = .objAfter) :
    stepByte r 0x2C at' = .ok { r.skip with phase := .objNext } := by
  have h1 : isWs 0x2C = false := by decide
  simp only [stepByte, hp, h1, Bool.false_eq_true, ↓reduceIte]

theorem step_objClose {r : ArrayReader} {at' : Position} {t : String} (hp : r.phase = .objAfter)
    (ht : r.options.target = .member t) (hf : r.found = true) :
    stepByte r 0x7D at' = .ok { r.skip with phase := .after } := by
  have h1 : isWs 0x7D = false := by decide
  have h2 : ¬ ((0x7D : UInt8) = 0x2C) := by decide
  simp only [stepByte, hp, h1, h2, ht, hf, Bool.false_eq_true, ↓reduceIte]

theorem step_openTarget {r : ArrayReader} {at' : Position} (hp : r.phase = .value) (ht : r.isTarget = true)
    (hd : tooDeep r.options 2 = false) : stepByte r 0x5B at' = .ok { r.skip with phase := .arrOpen } := by
  have h1 : isWs 0x5B = false := by decide
  simp only [stepByte, hp, h1, ht, hd, Bool.false_eq_true, ↓reduceIte]

theorem step_openObject {r : ArrayReader} {at' : Position} {t : String} (hp : r.phase = .start)
    (ht : r.options.target = .member t) (hd : tooDeep r.options 1 = false) :
    stepByte r 0x7B at' = .ok { r.skip with phase := .objOpen } := by
  have h1 : isWs 0x7B = false := by decide
  have h2 : ¬ ((0x7B : UInt8) = 0xEF) := by decide
  simp only [stepByte, hp, ht, hd, h1, h2, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem afterArray_member {o : StreamOptions} {t : String} (h : o.target = .member t) : afterArray o = .objAfter := by
  simp only [afterArray, h]

/-- **The array in the member with the target name.** In the phase before its value, the reader reads the tokens of the array
and is after it, in the object; it leaves found, the names seen and the bytes counted as they were. -/
theorem target_run {α : Type} [FromJson α] {a A Rest : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions}
    {t : String} (ht : o.target = .member t) (hdeep : tooDeep o 2 = false) {vpre wk : ByteArray} {is : List (Item α)}
    (ha : a = A ++ render (arrToks vpre wk is) ++ Rest) (hvpre : AllWs vpre) (hwk : AllWs wk)
    (hws : ∀ j ∈ is, AllWs j.pre ∧ AllWs j.post) (hok : ∀ e ∈ is.map Item.elem, ElemOk o e)
    {r : ArrayReader} (acc : Array α) (hp : r.phase = .value) (hT : r.isTarget = true) (ho : r.options = o) :
    ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = .objAfter ∧ r'.options = o ∧ Kept r r' ∧
      acc'.toList = acc.toList ++ is.map Item.v ∧
      feedFrom (pushF α) a base A.size r acc =
        feedFrom (pushF α) a base (A.size + (render (arrToks vpre wk is)).size) r' acc' := by
  obtain ⟨ts1, hts, hts1⟩ := arrToks_cons vpre wk is
  have hrender : render (arrToks vpre wk is) = vpre ++ ByteArray.empty.push 0x5B ++ render ts1 := by
    rw [hts]; simp only [render, Tok.bytes]
  rw [hrender] at ha ⊢
  rw [ws_run (pushF α) (A := A) (w := vpre) (R := ByteArray.empty.push 0x5B ++ render ts1 ++ Rest)
    (by rw [ha]; simp only [ByteArray.append_assoc]) rfl hvpre acc (hp ▸ wsPhase_value),
    byte_run (pushF α) (A := A ++ vpre) (b := 0x5B) (R := render ts1 ++ Rest)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp]; rfl)
    (step_openTarget (r := { r with pos := r.pos + vpre.size }) hp hT (by rw [← hdeep, ← ho]))]
  generalize hr1 : ({ { r with pos := r.pos + vpre.size }.skip with phase := .arrOpen } : ArrayReader) = r1
  have hp1 : r1.phase = .arrOpen := by subst hr1; rfl
  have ho1 : r1.options = o := by subst hr1; exact ho
  have hk1 : Kept r r1 := by subst hr1; exact ⟨rfl, rfl, rfl⟩
  rw [show A.size + (vpre ++ ByteArray.empty.push 0x5B ++ render ts1).size = A.size + vpre.size + 1 + (render ts1).size by
    sizes]
  cases is with
  | nil =>
    rw [arrToks] at hts
    have hts1' : ts1 = [(wk, (.punct 0x5D : Tok α))] := (List.cons.inj hts).2.symm
    subst hts1'
    have hr : render [(wk, (.punct 0x5D : Tok α))] = wk ++ ByteArray.empty.push 0x5D := by
      simp only [render, Tok.bytes, ByteArray.append_empty]
    rw [hr] at ha ⊢
    rw [ws_run (pushF α) (A := A ++ vpre ++ ByteArray.empty.push 0x5B) (w := wk) (R := ByteArray.empty.push 0x5D ++ Rest)
        (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hwk acc (hp1 ▸ wsPhase_arrOpen),
      byte_run (pushF α) (A := A ++ vpre ++ ByteArray.empty.push 0x5B ++ wk) (b := 0x5D) (R := Rest)
        (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp1]; rfl)
        (step_closeOpen (r := { r1 with pos := r1.pos + wk.size }) hp1),
      show A.size + vpre.size + 1 + wk.size + 1 = A.size + vpre.size + 1 + (wk ++ ByteArray.empty.push 0x5D).size by sizes]
    refine ⟨_, _, ?_, ?_, ?_, by simp only [List.map_nil, List.append_nil], rfl⟩
    · show afterArray r1.options = .objAfter
      rw [ho1, afterArray_member ht]
    · exact ho1
    · exact hk1.trans ⟨rfl, rfl, rfl⟩
  | cons i is =>
    rw [arrToks] at hts
    have hts1' : ts1 = itemToks i is := (List.cons.inj hts).2.symm
    subst hts1'
    obtain ⟨r2, acc2, hp2, ho2, hk2, hacc2, hrun2⟩ := elems_run hs (base := base) (is.map Item.elem) i.elem
      (A ++ vpre ++ ByteArray.empty.push 0x5B) Rest (itemToks i is) r1 acc (A.size + vpre.size + 1)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) (itemToks_snd i is) (itemToks_ws i is hws) (.inl hp1) ho1
      (by rw [← List.map_cons]; exact hok)
    refine ⟨r2, acc2, by rw [hp2, afterArray_member ht], ho2, hk1.trans hk2, ?_, hrun2⟩
    rw [hacc2]
    simp only [List.map_cons, List.map_map]
    rfl

variable {α : Type}

/-- **A member and the `,` or `}` after it.** -/
theorem member_run [FromJson α] {a : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions} {t : String}
    (ht : o.target = .member t) (hdeep : tooDeep o 2 = false) (m : MItem α) (n : String) (sep : UInt8)
    (hsep : sep = 0x2C ∨ sep = 0x7D) (A Rest : ByteArray) (r : ArrayReader) (acc : Array α)
    (ha : a = A ++ m.bytes ++ ByteArray.empty.push sep ++ Rest) (hph : r.phase = .objOpen ∨ r.phase = .objNext)
    (ho : r.options = o) (hm : m.Ok o n) (hT : ¬ (m.isT = true ∧ r.found = true))
    (hrep : o.read.repeatedNames = .reject → r.seen.contains n = false)
    (hroom : r.otherBytes + m.otherSize ≤ o.maxOtherBytes)
    (hfound : sep = 0x7D → (r.found || m.isT) = true) :
    ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = (if sep = 0x2C then .objNext else .after) ∧ r'.options = o ∧
      r'.found = (r.found || m.isT) ∧ r'.otherBytes = r.otherBytes + m.otherSize ∧
      (∀ k, r'.seen.contains k = true → r.seen.contains k = true ∨ (m.isT = false ∧ k = n)) ∧
      acc'.toList = acc.toList ++ m.values ∧
      feedFrom (pushF α) a base A.size r acc = feedFrom (pushF α) a base (A.size + m.bytes.size + 1) r' acc' := by
  obtain ⟨hpre, hmid, hvpre, hpost, ⟨B, us, hB, hx⟩, hn, hisT, hval⟩ := hm
  have hb : m.bytes = m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post := rfl
  rw [hb] at ha ⊢
  -- white space, the name, white space and `:`
  rw [ws_run (pushF α) (A := A) (w := m.pre)
    (R := m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post ++ ByteArray.empty.push sep ++ Rest)
    (by rw [ha]; simp only [ByteArray.append_assoc]) rfl hpre acc
    (by rcases hph with h | h <;> rw [h] <;> first | exact wsPhase_objOpen | exact wsPhase_objNext)]
  have hT' : ¬ (isTargetName ({ r with pos := r.pos + m.pre.size } : ArrayReader).options n = true ∧
      ({ r with pos := r.pos + m.pre.size } : ArrayReader).found = true) := by
    show ¬ (isTargetName r.options n = true ∧ r.found = true)
    rw [ho, hisT]; exact hT
  have hroomT : m.x.size ≤ o.maxOtherBytes - r.otherBytes + targetSlack o := by
    revert hval hroom
    unfold MItem.otherSize
    split
    · intro h1 h2; omega
    · intro h1 h2
      first
        | exact Nat.le_trans h1.2.2.2 (Nat.le_add_left _ _)
        | exact Nat.le_trans h2.2.2.2 (Nat.le_add_left _ _)
  obtain ⟨r2, hp2, ho2, hf2, hi2, hs2, hc2, hb2, hO2, hrun2⟩ := name_run (B := B) (us := us) hs
    (A := A ++ m.pre) (x := m.x)
    (R := m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post ++ ByteArray.empty.push sep ++ Rest)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (i := A.size + m.pre.size) (by sizes) (base := base)
    (r := { r with pos := r.pos + m.pre.size }) acc (by simpa only using hph) hB hx (by rw [← ho] at hn; exact hn) hT'
    (fun h => by
      show r.seen.contains n = false
      have h' : r.options.read.repeatedNames = .reject := h
      rw [ho] at h'
      exact hrep h')
    (fun h => by
      show r.otherBytes + m.x.size ≤ r.options.maxOtherBytes
      replace h : isTargetName r.options n = false := h
      rw [ho] at h ⊢
      revert hval hroom
      unfold MItem.otherSize
      rw [hisT] at h
      split
      · intro _ h'; omega
      · next heq => simp only [MItem.isT, heq] at h; cases h)
    (by show m.x.size ≤ r.options.maxOtherBytes - r.otherBytes + targetSlack r.options; rw [ho]; exact hroomT)
  have ho2' : r2.options = o := ho2.trans ho
  have hisT2 : isTargetName ({ r with pos := r.pos + m.pre.size } : ArrayReader).options n = m.isT := by
    show isTargetName r.options n = m.isT
    rw [ho, hisT]
  rw [hisT2] at hf2 hi2 hO2
  rw [hrun2, ws_run (pushF α) (A := A ++ m.pre ++ m.x) (w := m.mid)
    (R := ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post ++ ByteArray.empty.push sep ++ Rest)
    (i := A.size + m.pre.size + m.x.size) (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hmid acc
    (hp2 ▸ wsPhase_colon),
    byte_run (pushF α) (A := A ++ m.pre ++ m.x ++ m.mid) (b := 0x3A)
    (R := m.val.bytes m.vpre ++ m.post ++ ByteArray.empty.push sep ++ Rest) (i := A.size + m.pre.size + m.x.size + m.mid.size)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp2]; rfl)
    (step_colon (r := { r2 with pos := r2.pos + m.mid.size }) hp2)]
  generalize hr3 : ({ { r2 with pos := r2.pos + m.mid.size }.skip with phase := .value } : ArrayReader) = r3
  have hp3 : r3.phase = .value := by subst hr3; rfl
  have ho3 : r3.options = o := by subst hr3; exact ho2'
  have hf3 : r3.found = (r.found || m.isT) := by subst hr3; exact hf2
  have hi3 : r3.isTarget = m.isT := by subst hr3; exact hi2
  have hs3 : r3.seen = r.seen := by subst hr3; exact hs2
  have hc3 : r3.current = n := by subst hr3; exact hc2
  have hb3 : r3.buf.size = 0 := by subst hr3; exact hb2
  have hO3 : r3.otherBytes = (if m.isT then r.otherBytes else r.otherBytes + m.x.size) := by subst hr3; exact hO2
  obtain ⟨r4, acc4, hp4, ho4, hf4, hO4, hseen4, hacc4, hrun4⟩ : ∃ (r4 : ArrayReader) (acc4 : Array α),
      r4.phase = .objAfter ∧ r4.options = o ∧ r4.found = (r.found || m.isT) ∧ r4.otherBytes = r.otherBytes + m.otherSize ∧
      (∀ k, r4.seen.contains k = true → r.seen.contains k = true ∨ (m.isT = false ∧ k = n)) ∧
      acc4.toList = acc.toList ++ m.values ∧
      feedFrom (pushF α) a base (A.size + m.pre.size + m.x.size + m.mid.size + 1) r3 acc =
        feedFrom (pushF α) a base (A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.val.bytes m.vpre).size) r4 acc4 := by
    cases hv : m.val with
    | other y =>
      have hisF : m.isT = false := by simp only [MItem.isT, hv]
      have hos : m.otherSize = m.x.size + y.size := by simp only [MItem.otherSize, hv]
      have hvs : m.values = [] := by simp only [MItem.values, hv]
      have hbv : m.val.bytes m.vpre = m.vpre ++ y := by rw [hv]; rfl
      rw [hv] at hval
      obtain ⟨hty, hruny, v, hvy⟩ := hval
      rw [hbv] at ha
      simp only [MVal.bytes]
      rw [hisF] at hO3 hi3
      simp only [Bool.false_eq_true, ↓reduceIte] at hO3
      rw [ws_run (pushF α) (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A) (w := m.vpre)
        (R := y ++ m.post ++ ByteArray.empty.push sep ++ Rest) (i := A.size + m.pre.size + m.x.size + m.mid.size + 1)
        (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hvpre acc (hp3 ▸ wsPhase_value)]
      obtain ⟨c, hc0, hc⟩ := next_byte (Rest := Rest) hpost (b := sep) (by rcases hsep with rfl | rfl <;> decide)
      have hy0 : 0 < y.size := hty.1
      have hj : A.size + m.pre.size + m.x.size + m.mid.size + 1 + m.vpre.size + y.size ≤ a.size := by rw [ha]; sizes
      obtain ⟨y0, hy⟩ := other_run hs (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.vpre) (y := y)
        (R := m.post ++ ByteArray.empty.push sep ++ Rest) (i := A.size + m.pre.size + m.x.size + m.mid.size + 1 + m.vpre.size)
        (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hc0 hc (base := base)
        (r := { r3 with pos := r3.pos + m.vpre.size }) acc hp3 hi3 hb3 hty hruny
        (by show r3.otherBytes + y.size ≤ r3.options.maxOtherBytes; rw [hO3, ho3]; rw [hos] at hroom; omega)
        (by show fromBytes? Json y (valueOptions r3.options 1) = .ok v; rw [ho3]; exact hvy)
      rw [hy]
      generalize hrt : (({ r3 with pos := r3.pos + m.vpre.size } : ArrayReader).openValue y0 (.other (firstScan y0))).take a
        (A.size + m.pre.size + m.x.size + m.mid.size + 1 + m.vpre.size + 1)
        (A.size + m.pre.size + m.x.size + m.mid.size + 1 + m.vpre.size + y.size) = rt
      have hbs : rt.buf.size = y.size := by
        subst hrt
        rw [take_buf_size _ hj]
        show (ByteArray.empty.push y0).size + _ = y.size
        simp only [ByteArray.size_push, ByteArray.size_empty]
        omega
      have hos' : rt.otherBytes = r3.otherBytes := by subst hrt; rfl
      have hss : rt.seen = r3.seen := by subst hrt; rfl
      have hcs : rt.current = r3.current := by subst hrt; rfl
      refine ⟨closeOther rt v, acc, rfl, by subst hrt; exact ho3, by subst hrt; exact hf3, ?_, ?_, ?_, ?_⟩
      · show rt.otherBytes + rt.buf.size = _
        rw [hos', hbs, hO3, hos, Nat.add_assoc]
      · intro k hk
        rcases keepOther_seen rt.options.read.repeatedNames rt.others rt.seen rt.current v hk with h | h
        · rw [hss, hs3] at h
          exact .inl h
        · rw [hcs, hc3] at h
          exact .inr ⟨hisF, h⟩
      · rw [hvs, List.append_nil]
      · rw [show A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.vpre ++ y).size =
          A.size + m.pre.size + m.x.size + m.mid.size + 1 + m.vpre.size + y.size by sizes]
    | target wk is =>
      have hisT' : m.isT = true := by simp only [MItem.isT, hv]
      have hos : m.otherSize = 0 := by simp only [MItem.otherSize, hv]
      have hvs : m.values = is.map Item.v := by simp only [MItem.values, hv]
      have hbv : m.val.bytes m.vpre = render (arrToks m.vpre wk is) := by rw [hv]; rfl
      rw [hv] at hval
      obtain ⟨hwk, hws, hok, -⟩ := hval
      rw [hbv] at ha
      simp only [MVal.bytes]
      rw [hisT'] at hO3 hi3
      simp only [↓reduceIte] at hO3
      obtain ⟨r4, acc4, hp4, ho4, hk4, hacc4, hrun4⟩ := target_run hs
        (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A) (Rest := m.post ++ ByteArray.empty.push sep ++ Rest)
        (base := base) ht hdeep (by rw [ha]; simp only [ByteArray.append_assoc]) hvpre hwk hws hok acc hp3 hi3 ho3
      refine ⟨r4, acc4, hp4, ho4, by rw [hk4.1, hf3], by rw [hk4.2.2, hO3, hos, Nat.add_zero], ?_, by rw [hacc4, hvs], ?_⟩
      · intro k hk
        rw [hk4.2.1, hs3] at hk
        exact .inl hk
      · rw [show A.size + m.pre.size + m.x.size + m.mid.size + 1 =
          (A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A).size by sizes, hrun4]
  rw [hrun4, ws_run (pushF α) (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre)
    (w := m.post) (R := ByteArray.empty.push sep ++ Rest)
    (i := A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.val.bytes m.vpre).size)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) hpost acc4 (hp4 ▸ wsPhase_objAfter)]
  have hidx : A.size + (m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post).size + 1 =
      A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.val.bytes m.vpre).size + m.post.size + 1 := by sizes
  rw [hidx]
  rcases hsep with rfl | rfl
  · rw [byte_run (pushF α) (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post)
      (b := 0x2C) (R := Rest) (i := A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.val.bytes m.vpre).size + m.post.size)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp4]; rfl)
      (step_objComma (r := { r4 with pos := r4.pos + m.post.size }) hp4)]
    refine ⟨_, acc4, ?_, ?_, ?_, ?_, ?_, hacc4, rfl⟩
    · rfl
    · exact ho4
    · exact hf4
    · exact hO4
    · exact hseen4
  · have hf : r4.found = true := by rw [hf4]; exact hfound rfl
    rw [byte_run (pushF α) (A := A ++ m.pre ++ m.x ++ m.mid ++ ByteArray.empty.push 0x3A ++ m.val.bytes m.vpre ++ m.post)
      (b := 0x7D) (R := Rest) (i := A.size + m.pre.size + m.x.size + m.mid.size + 1 + (m.val.bytes m.vpre).size + m.post.size)
      (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp4]; rfl)
      (step_objClose (r := { r4 with pos := r4.pos + m.post.size }) hp4 (by rw [show r4.options = o by exact ho4]; exact ht) hf)]
    refine ⟨_, acc4, ?_, ?_, ?_, ?_, ?_, hacc4, rfl⟩
    · simp only [show ¬ ((0x7D : UInt8) = 0x2C) by decide, ↓reduceIte]
    · exact ho4
    · exact hf4
    · exact hO4
    · exact hseen4

/-! ## The members and the object -/

theorem countT_cons (p : MItem α × String) (ps : List (MItem α × String)) :
    countT (p :: ps) = countT ps + (if p.1.isT then 1 else 0) := by
  simp only [countT, List.countP_cons]

theorem one_of_count {f b : Bool} {c : Nat} (h : (if f then 1 else 0) + (c + (if b then 1 else 0)) = 1) :
    ¬ (b = true ∧ f = true) := by
  intro ⟨hb, hf⟩
  rw [hb, hf] at h
  simp only [↓reduceIte] at h
  omega

/-- **The members and the `}` after them.** -/
theorem members_run [FromJson α] {a : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions} {t : String}
    (ht : o.target = .member t) (hdeep : tooDeep o 2 = false) :
    ∀ (ps : List (MItem α × String)) (p : MItem α × String) (A Rest : ByteArray) (r : ArrayReader) (acc : Array α),
      a = A ++ mbytes p ps ++ Rest → (r.phase = .objOpen ∨ r.phase = .objNext) → r.options = o →
      (∀ q ∈ p :: ps, q.1.Ok o q.2) → (if r.found then 1 else 0) + countT (p :: ps) = 1 →
      (o.read.repeatedNames = .reject → ((p :: ps).map (·.2)).Nodup ∧ ∀ q ∈ p :: ps, r.seen.contains q.2 = false) →
      r.otherBytes + ((p :: ps).map (·.1.otherSize)).sum ≤ o.maxOtherBytes →
      ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = .after ∧ r'.options = o ∧ r'.found = true ∧
        acc'.toList = acc.toList ++ ((p :: ps).map (·.1.values)).flatten ∧
        feedFrom (pushF α) a base A.size r acc = feedFrom (pushF α) a base (A.size + (mbytes p ps).size) r' acc'
  | [], p, A, Rest, r, acc, ha, hph, ho, hok, hcnt, hrep, hroom => by
    rw [countT_cons] at hcnt
    have hnil : countT ([] : List (MItem α × String)) = 0 := rfl
    rw [hnil] at hcnt
    have hfound : (r.found || p.1.isT) = true := by
      cases hf : r.found <;> cases hb : p.1.isT <;> rw [hf, hb] at hcnt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
        <;> first | rfl | omega
    obtain ⟨r', acc', hp', ho', hf', -, -, hacc', hrun'⟩ := member_run hs ht hdeep p.1 p.2 0x7D (.inr rfl) A Rest r acc
      (by rw [ha]; simp only [mbytes, ByteArray.append_assoc]) hph ho (hok p List.mem_cons_self) (one_of_count hcnt)
      (fun h => (hrep h).2 p List.mem_cons_self)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hroom; exact hroom)
      (fun _ => hfound)
    refine ⟨r', acc', ?_, ho', by rw [hf']; exact hfound, ?_, ?_⟩
    · rw [hp']
      simp only [show ¬ ((0x7D : UInt8) = 0x2C) by decide, ↓reduceIte]
    · rw [hacc']
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    · rw [hrun', show A.size + (mbytes p []).size = A.size + p.1.bytes.size + 1 by simp only [mbytes]; sizes]
  | q :: qs, p, A, Rest, r, acc, ha, hph, ho, hok, hcnt, hrep, hroom => by
    have hb : mbytes p (q :: qs) = p.1.bytes ++ ByteArray.empty.push 0x2C ++ mbytes q qs := rfl
    rw [hb] at ha ⊢
    rw [countT_cons] at hcnt
    obtain ⟨r', acc', hp', ho', hf', hO', hseen', hacc', hrun'⟩ := member_run hs ht hdeep p.1 p.2 0x2C (.inl rfl) A
      (mbytes q qs ++ Rest) r acc (by rw [ha]; simp only [ByteArray.append_assoc]) hph ho (hok p List.mem_cons_self)
      (one_of_count hcnt) (fun h => (hrep h).2 p List.mem_cons_self)
      (by simp only [List.map_cons, List.sum_cons] at hroom; omega) (fun h => by cases h)
    replace hp' : r'.phase = .objNext := hp'
    obtain ⟨r'', acc'', hp'', ho'', hf'', hacc'', hrun''⟩ := members_run hs ht hdeep qs q
      (A ++ p.1.bytes ++ ByteArray.empty.push 0x2C) Rest r' acc' (by rw [ha]; simp only [ByteArray.append_assoc])
      (.inr hp') ho' (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (by
        rw [hf']
        cases hf : r.found <;> cases hb : p.1.isT <;> rw [hf, hb] at hcnt <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.or_false] at hcnt ⊢ <;> omega)
      (fun h => by
        obtain ⟨hnd, hns⟩ := hrep h
        rw [List.map_cons, List.nodup_cons] at hnd
        refine ⟨hnd.2, fun x hx => ?_⟩
        cases hc : r'.seen.contains x.2 with
        | false => rfl
        | true =>
          rcases hseen' x.2 hc with h1 | ⟨-, h1⟩
          · rw [hns x (List.mem_cons_of_mem _ hx)] at h1; cases h1
          · exact absurd (h1 ▸ List.mem_map_of_mem hx) hnd.1)
      (by rw [hO']; simp only [List.map_cons, List.sum_cons] at hroom ⊢; omega)
    refine ⟨r'', acc'', hp'', ho'', hf'', ?_, ?_⟩
    · rw [hacc'', hacc']
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    · rw [hrun', show A.size + p.1.bytes.size + 1 = (A ++ p.1.bytes ++ ByteArray.empty.push 0x2C).size by sizes, hrun'']
      congr 1
      sizes

/-- **The object, from the start.** The reader reads white space, `{`, the members and `}`, and white space to the end of the
piece, and hands over the elements of the array in the member with the target name. -/
theorem object_run [FromJson α] {a A w0 w : ByteArray} (hs : a.size < USize.size) {base : Nat} {o : StreamOptions}
    {t : String} (ht : o.target = .member t) (hdeep1 : tooDeep o 1 = false) (hdeep : tooDeep o 2 = false)
    {p : MItem α × String} {ps : List (MItem α × String)}
    (ha : a = A ++ w0 ++ ByteArray.empty.push 0x7B ++ mbytes p ps ++ w) (hw0 : AllWs w0) (hw : AllWs w)
    (hok : ∀ q ∈ p :: ps, q.1.Ok o q.2) (hcnt : countT (p :: ps) = 1)
    (hrep : o.read.repeatedNames = .reject → ((p :: ps).map (·.2)).Nodup)
    (hroom : ((p :: ps).map (·.1.otherSize)).sum ≤ o.maxOtherBytes)
    {r : ArrayReader} (acc : Array α) (hp : r.phase = .start) (ho : r.options = o) (hf : r.found = false)
    (hO : r.otherBytes = 0) (hseen : r.seen = {}) :
    ∃ (r' : ArrayReader) (acc' : Array α), r'.phase = .after ∧ r'.options = o ∧ r'.found = true ∧
      acc'.toList = acc.toList ++ ((p :: ps).map (·.1.values)).flatten ∧
      feedFrom (pushF α) a base A.size r acc = pure (.ok (.more (r'.leave a base) acc')) := by
  rw [ws_run (pushF α) (A := A) (w := w0) (R := ByteArray.empty.push 0x7B ++ mbytes p ps ++ w)
    (by rw [ha]; simp only [ByteArray.append_assoc]) rfl hw0 acc (hp ▸ wsPhase_start),
    byte_run (pushF α) (A := A ++ w0) (b := 0x7B) (R := mbytes p ps ++ w) (i := A.size + w0.size)
    (by rw [ha]; simp only [ByteArray.append_assoc]) (by sizes) _ (by simp only [hp]; rfl)
    (step_openObject (r := { r with pos := r.pos + w0.size }) hp (by rw [show r.options = o by exact ho]; exact ht)
      (by rw [show r.options = o by exact ho]; exact hdeep1))]
  obtain ⟨r2, acc2, hp2, ho2, hf2, hacc2, hrun2⟩ := members_run hs ht hdeep ps p (A ++ w0 ++ ByteArray.empty.push 0x7B) w
    { { r with pos := r.pos + w0.size }.skip with phase := .objOpen } acc (by rw [ha]) (.inl rfl) ho hok
    (by show (if r.found then 1 else 0) + _ = 1; rw [hf, hcnt]; rfl)
    (fun h => ⟨hrep h, fun q _ => by show r.seen.contains q.2 = false; rw [hseen]; exact Std.TreeMap.contains_emptyc⟩)
    (by show r.otherBytes + _ ≤ _; rw [hO, Nat.zero_add]; exact hroom)
  rw [show A.size + w0.size + 1 = (A ++ w0 ++ ByteArray.empty.push 0x7B).size by sizes, hrun2,
    ws_run (pushF α) (A := A ++ w0 ++ ByteArray.empty.push 0x7B ++ mbytes p ps) (w := w) (R := ByteArray.empty)
    (i := (A ++ w0 ++ ByteArray.empty.push 0x7B).size + (mbytes p ps).size)
    (by rw [ha, ByteArray.append_empty]) (by sizes) hw acc2 (hp2 ▸ wsPhase_after),
    feedFrom_end (pushF α) (by rw [ha]; simp only [ByteArray.size_append, ByteArray.size_push, ByteArray.size_empty]; omega)]
  exact ⟨_, acc2, by simp only [hp2], by simp only [ho2], by simp only [hf2], hacc2, rfl⟩

/-- **The reader on a text in the form of `ObjForm`** reads it to its end and returns the values of the elements of the array
in the member with the target name. -/
theorem read_of_objform [FromJson α] {o : StreamOptions} {t : ByteArray} {name : String} {B : Nat} {w0 w : ByteArray}
    {p : MItem α × String} {ps : List (MItem α × String)} (hs : t.size < USize.size) (ht : o.target = .member name)
    (F : ObjForm o t B w0 w p ps) :
    ∃ others, ArrayReader.read α [t] o = .ok ((mvalues p ps).toArray, others) := by
  generalize hXd : w0 ++ ByteArray.empty.push 0x7B ++ mbytes p ps ++ w = X
  have ht' : t = t.extract 0 B ++ X := by rw [← hXd]; have := F.text; simp only [ByteArray.append_assoc] at this ⊢; exact this
  have hX0 : X[0]? ≠ some 0xEF := by
    have hhd : X.data.toList.head? ≠ some 0xEF := by
      rw [← hXd]
      have := head_ne (b := 0x7B) (ts := ([] : List (ByteArray × Tok α))) (w := mbytes p ps ++ w) F.ws0 (by decide)
      simp only [render, Tok.bytes, ByteArray.append_assoc] at this ⊢
      exact this
    rw [show X[0]? = X.data.toList.head? by
      by_cases h : 0 < X.size
      · rw [getElem?_pos X 0 h, List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp only [Array.length_toList, ByteArray.size_data]; exact h)]
        rfl
      · rw [getElem?_neg X 0 h, List.head?_eq_getElem?, List.getElem?_eq_none (by simp only [Array.length_toList, ByteArray.size_data]; omega)]]
    exact hhd
  have hXsz : X.size ≤ t.size := by
    have := congrArg ByteArray.size ht'
    rw [ByteArray.size_append] at this
    omega
  obtain ⟨others, h, -⟩ := read_of_body (L := mvalues p ps) hs F.bom ht' hX0 F.limit fun r hp ho hf hO hseen base => by
    obtain ⟨r', acc', hp', ho', hf', hacc, hrun⟩ := object_run (A := ByteArray.empty) (a := X) (w0 := w0) (w := w)
      (by omega) (base := base) ht F.depth1 F.depth2 (p := p) (ps := ps) (by rw [ByteArray.empty_append, hXd]) F.ws0 F.ws
      F.ok F.once F.distinct F.room #[] hp ho hf hO hseen
    rw [ByteArray.size_empty] at hrun
    exact ⟨r', acc', hp', ho', .inr hf', by rw [hacc]; rfl, hrun⟩
  exact ⟨others, h⟩

end JsonLib.StreamObject
