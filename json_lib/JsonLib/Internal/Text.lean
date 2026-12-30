/-
# Strings of the text

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

A string lies between the positions `i` and `e` of its first byte and of its closing quotation mark.
Without escapes it is copied as a whole. With escapes the pieces between them are copied and each escape
is decoded. A text that has been indexed is correct, so no function here reports an error in it; what they
return for another text does not matter.
-/
module

public import JsonLib.Internal.Scan
import JsonLib.Internal.CRoutine

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- The byte at `i`, 0 after the end. -/
@[inline] def byteAt (a : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < a.usize then a.uget i (lt_size h) else 0

theorem byteAt_of_lt {a : ByteArray} {k : USize} (h : k < a.usize) : byteAt a k = a.uget k (lt_size h) := by
  rw [byteAt, dite_eq_left h]

/-- The bytes from `i` on and `acc`, joined by "or". The C compiler joins many bytes at a time. -/
def joinBits (b : @& ByteArray) (i : USize) (acc : UInt8) : UInt8 :=
  if h : i < b.usize then joinBits b (i + 1) (acc ||| b.uget i (lt_size h)) else acc
termination_by b.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The bytes are valid UTF-8. -/
def isUTF8 (b : @& ByteArray) : Bool := b.validateUTF8

/-- `isUTF8`, as it is compiled. If all bytes are below 0x80, the text is ASCII (a byte for each character) and so valid; otherwise it
is checked. The test of the size is always true in a running program. Not `@[inline]`: copied into every caller, it made other code slower. -/
def isUTF8Fast (b : @& ByteArray) : Bool :=
  (b.usize.toNat == b.size && joinBits b 0 0 < 0x80) || b.validateUTF8

theorem lt_of_or_lt {x y : UInt8} (h : x ||| y < 0x80) : x < 0x80 ∧ y < 0x80 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or] at *
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

theorem lt_of_joinBits_lt {b : ByteArray} {i : USize} {acc : UInt8} (h : joinBits b i acc < 0x80) :
    acc < 0x80 ∧ ∀ j, i.toNat ≤ j → j < b.usize.toNat → ∀ hj : j < b.size, b[j] < 0x80 := by
  fun_induction joinBits b i acc with
  | case1 i acc hi ih =>
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨(lt_of_or_lt h1).1, fun j hij hj hs => ?_⟩
    by_cases e : i.toNat = j
    · subst e; exact (lt_of_or_lt h1).2
    · exact h2 j (by rw [toNat_succ hi]; omega) hj hs
  | case2 i acc hi =>
    exact ⟨h, fun j hij hj _ => absurd (USize.lt_iff_toNat_lt.2 (Nat.lt_of_le_of_lt hij hj)) hi⟩

/-- Bytes below 0x80 are the encoding of the characters with these numbers. -/
theorem encode_ascii : ∀ {l : List UInt8}, (∀ x ∈ l, x < 0x80) → (l.map Char.ofUInt8).flatMap String.utf8EncodeChar = l
  | [], _ => rfl
  | x :: l, h => by
    have hx : x.toNat < 128 := UInt8.lt_iff_toNat_lt.1 (h x (by simp))
    have hs : (Char.ofUInt8 x).utf8Size = 1 := Char.utf8Size_eq_one_iff.2 (by
      rw [UInt32.le_iff_toNat_le]; simp [Char.ofUInt8]; omega)
    have hc : (Char.ofUInt8 x).val.toUInt8 = x := by simp [Char.ofUInt8]
    rw [List.map_cons, List.flatMap_cons, String.utf8EncodeChar_eq_singleton hs, hc,
      encode_ascii fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

@[csimp] theorem isUTF8_fast : @isUTF8 = @isUTF8Fast := by
  funext b
  rw [isUTF8, isUTF8Fast, Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_iff]
  refine ⟨.inr, fun h => h.elim (fun ⟨hs, h⟩ => ?_) id⟩
  have hb : ∀ x ∈ b.data.toList, x < 0x80 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (lt_of_joinBits_lt h).2 j (by simp) (by rw [hs]; exact hj) hj
  rw [ByteArray.validateUTF8_eq_true_iff]
  exact ⟨_, ByteArray.ext (Array.toList_inj.1 (by rw [List.utf8Encode_eq_toByteArray, encode_ascii hb]; simp))⟩

/-- Bytes as a string; empty if they are not valid UTF-8. -/
@[inline] def ofBytes (b : ByteArray) : String :=
  if h : isUTF8 b then String.fromUTF8 b (by simpa [isUTF8] using h) else ""

/-- The bytes from `i` to `j` as a string. -/
@[inline] def slice (a : @& ByteArray) (i j : USize) : String := ofBytes (a.extract i.toNat j.toNat)

/-- The bytes from `i` to `j`, which are UTF-8, as a string. -/
@[inline] def extractString (a : @& ByteArray) (i j : Nat) (h : (a.extract i j).IsValidUTF8) : String :=
  String.fromUTF8 (a.extract i j) h

-- The two in C (`c/routines.c`): one allocation and one copy, where core makes two of each and counts the characters one byte at a
-- time; `slice` checks the bytes eight or sixteen at a time.
c_routine @[extern "json_lib_slice"] def sliceC (a : @& ByteArray) (i j : USize) : String := slice a i j
c_routine @[csimp] theorem slice_c : @slice = @sliceC := rfl
c_routine @[extern "json_lib_extract"] def extractStringC (a : @& ByteArray) (i j : @& Nat) (h : (a.extract i j).IsValidUTF8) :
  String := extractString a i j h
c_routine @[csimp] theorem extractString_c : @extractString = @extractStringC := rfl
c_routine @[extern "json_lib_of_bytes"] def ofBytesC (b : @& ByteArray) : String := ofBytes b
c_routine @[csimp] theorem ofBytes_c : @ofBytes = @ofBytesC := rfl

/-- The first `\` from `i`, or `e`. -/
def escapeStart (a : @& ByteArray) (i e : USize) : USize :=
  if h : i < a.usize then
    if i < e then if a.uget i (lt_size h) = 0x5C then i else escapeStart a (i + 1) e else e
  else e
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

@[inline] def hexValue (b : UInt8) : UInt16 :=
  if b ≤ 0x39 then (b - 0x30).toUInt16 else ((b ||| 0x20) - 0x57).toUInt16

/-- Four hexadecimal digits. -/
@[inline] def hex4 (a : @& ByteArray) (i : USize) : UInt16 :=
  ((hexValue (byteAt a i) * 16 + hexValue (byteAt a (i + 1))) * 16 + hexValue (byteAt a (i + 2))) * 16 +
    hexValue (byteAt a (i + 3))

/-- The character for `\b`, where `b` is not `u`. -/
@[inline] def simpleEscape (b : UInt8) : Char :=
  if b = 0x6E then '\n' else if b = 0x74 then '\t' else if b = 0x72 then '\r'
  else if b = 0x62 then '\x08' else if b = 0x66 then '\x0c' else Char.ofUInt8 b

@[inline] def isHigh (u : UInt16) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF
@[inline] def isLow (u : UInt16) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- What an escape stands for. -/
inductive Escaped where
  | char (c : Char)
  | lone (u : UInt16)

/-- The escape at `i`, where `\` stands, and the position after it. A pair of surrogates is one
escape. -/
@[inline] def escapeAt (a : @& ByteArray) (i : USize) : Escaped × USize :=
  let b := byteAt a (i + 1)
  if b = 0x75 then
    let u := hex4 a (i + 2)
    if isHigh u then
      if byteAt a (i + 6) = 0x5C ∧ byteAt a (i + 7) = 0x75 ∧ isLow (hex4 a (i + 8)) then
        let v := hex4 a (i + 8)
        (.char (Char.ofNat (0x10000 + (u.toNat - 0xD800) * 0x400 + (v.toNat - 0xDC00))), i + 12)
      else (.lone u, i + 6)
    else if isLow u then (.lone u, i + 6)
    else (.char (Char.ofNat u.toNat), i + 6)
  else (.char (simpleEscape b), i + 2)

/-- Append the UTF-8 encoding of a character. -/
@[inline] def pushChar (acc : ByteArray) (c : Char) : ByteArray :=
  let n := c.val
  let tail (m : UInt32) : UInt8 := (0x80 + m % 64).toUInt8
  if n < 0x80 then acc.push n.toUInt8
  else if n < 0x800 then (acc.push (0xC0 + n / 0x40).toUInt8).push (tail n)
  else if n < 0x10000 then ((acc.push (0xE0 + n / 0x1000).toUInt8).push (tail (n / 0x40))).push (tail n)
  else (((acc.push (0xF0 + n / 0x40000).toUInt8).push (tail (n / 0x1000))).push (tail (n / 0x40))).push (tail n)

/-- Decode from `i` to `e`, after `acc`, byte by byte. A lone surrogate is replaced by U+FFFD or gives
`none`. -/
def decodeFrom (a : @& ByteArray) (replace : Bool) (i e : USize) (acc : ByteArray) : Option String :=
  if _ : i < a.usize ∧ i < e then
    let b := byteAt a i
    if b = 0x5C then
      let (x, k) := escapeAt a i
      if _ : i < k then
        match x with
        | .char c => decodeFrom a replace k e (pushChar acc c)
        | .lone _ => if replace then decodeFrom a replace k e (pushChar acc '\uFFFD') else none
      else none
    else decodeFrom a replace (i + 1) e (acc.push b)
  else some (ofBytes acc)
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < a.usize ∧ i < e := by assumption
    first
      | exact Nat.sub_lt_sub_left (lt_size h.1) (USize.lt_iff_toNat_lt.1 (by assumption : i < k))
      | (have := lt_size h.1; have := toNat_succ h.1; omega)

/-- If `escapeStart` stops before `e`, it is at a `\`, not before `i`. -/
theorem escapeStart_le {a : ByteArray} {e : USize} :
    ∀ {i : USize}, escapeStart a i e < e →
      i ≤ escapeStart a i e ∧ escapeStart a i e < a.usize ∧ byteAt a (escapeStart a i e) = 0x5C := by
  intro i
  fun_induction escapeStart a i e with
  | case1 i h hie hb =>
    intro _
    refine ⟨USize.le_refl _, h, ?_⟩
    rw [byteAt, dite_eq_left h]; exact hb
  | case2 i h hie hb ih =>
    intro hlt
    obtain ⟨h1, h2, h3⟩ := ih hlt
    refine ⟨?_, h2, h3⟩
    rw [USize.le_iff_toNat_le] at *
    rw [toNat_succ h] at h1
    omega
  | case3 i h hie => intro hlt; exact absurd hlt (USize.lt_irrefl _)
  | case4 i h => intro hlt; exact absurd hlt (USize.lt_irrefl _)

/-- `escapeStart` is not before `i`, if `i` is not beyond `e`. -/
theorem escapeStart_ge {a : ByteArray} {e : USize} :
    ∀ {i : USize}, i ≤ e → i.toNat ≤ (escapeStart a i e).toNat := by
  intro i
  fun_induction escapeStart a i e with
  | case1 i h hie hb => intro _; exact Nat.le_refl _
  | case2 i h hie hb ih =>
    intro _
    have := ih (by rw [USize.le_iff_toNat_le, toNat_succ h]; have := USize.lt_iff_toNat_lt.1 hie; omega)
    rw [toNat_succ h] at this; omega
  | case3 i h hie => intro hle; exact USize.le_iff_toNat_le.1 hle
  | case4 i h => intro hle; exact USize.le_iff_toNat_le.1 hle

theorem push_eq (acc : ByteArray) (x : UInt8) : acc.push x = acc ++ [x].toByteArray := by
  apply ByteArray.ext
  simp

/-- `acc` and the bytes from `i` to `j`, in one copy. -/
@[inline] def appendRange (a : @& ByteArray) (i j : USize) (acc : ByteArray) : ByteArray :=
  if i < j then a.copySlice i.toNat acc acc.size (j - i).toNat false else acc

/-- `j`, but not beyond the end of the array. -/
@[inline] def clampTo (a : @& ByteArray) (j : USize) : USize := if j < a.usize then j else a.usize

theorem toNat_clampTo (a : ByteArray) (j : USize) : (clampTo a j).toNat = min j.toNat a.usize.toNat := by
  unfold clampTo
  split
  · rename_i h; have := USize.lt_iff_toNat_lt.1 h; omega
  · rename_i h; have := USize.le_iff_toNat_le.1 (USize.not_lt.1 h); omega

theorem appendRange_eq (a : ByteArray) (i j : USize) (acc : ByteArray) :
    appendRange a i j acc = acc ++ a.extract i.toNat j.toNat := by
  apply ByteArray.ext
  rw [ByteArray.data_append, ByteArray.data_extract]
  unfold appendRange
  split
  · rename_i h
    have := USize.lt_iff_toNat_lt.1 h
    rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt h)]
    show acc.data.extract 0 acc.size ++ a.data.extract i.toNat (i.toNat + (j.toNat - i.toNat)) ++
      acc.data.extract (acc.size + min (j.toNat - i.toNat) (a.data.size - i.toNat)) acc.data.size = _
    have h1 : acc.data.extract 0 acc.size = acc.data := by rw [← ByteArray.size_data]; exact Array.extract_size
    have h2 : acc.data.extract (acc.size + min (j.toNat - i.toNat) (a.data.size - i.toNat)) acc.data.size = #[] :=
      Array.extract_eq_empty_of_le (by rw [ByteArray.size_data]; omega)
    rw [show i.toNat + (j.toNat - i.toNat) = j.toNat by omega, h1, h2, Array.append_empty]
  · rename_i h
    have := USize.le_iff_toNat_le.1 (USize.not_lt.1 h)
    rw [Array.extract_eq_empty_of_le (by omega), Array.append_empty]

/-- Where the bytes that are pushed one by one end after an escape that ends at `k`: `8` bytes further, or at `e`. -/
@[inline] def limAfter (k e : USize) : USize := if k + 8 < e then k + 8 else e

theorem limAfter_le (k e : USize) : limAfter k e ≤ e := by
  unfold limAfter
  split
  · rename_i h; exact USize.le_of_lt h
  · exact USize.le_refl _

/-- Like `decodeFrom`. The bytes before the position `lim` (never beyond `e`) are pushed one by one, as in `decodeFrom`, which is quick
for the short pieces of a string that is full of escapes. From there on the piece up to the next `\` is copied as a whole, which is
quick for a long one; the bytes after an escape are pushed one by one again. -/
def decodeWith (a : @& ByteArray) (replace : Bool) (i e : USize) (acc : ByteArray) (lim : USize) : Option String :=
  if h : i < a.usize ∧ i < lim then
    let b := byteAt a i
    if b = 0x5C then
      let (x, k) := escapeAt a i
      if _ : i < k then
        match x with
        | .char c => decodeWith a replace k e (pushChar acc c) (limAfter k e)
        | .lone _ => if replace then decodeWith a replace k e (pushChar acc '\uFFFD') (limAfter k e) else none
      else none
    else decodeWith a replace (i + 1) e (acc.push b) lim
  else
    let j := escapeStart a i e
    let acc := appendRange a i (clampTo a j) acc
    if h : j < e then
      have _hj := escapeStart_le (a := a) (i := i) h
      let (x, k) := escapeAt a j
      if _ : j < k then
        match x with
        | .char c => decodeWith a replace k e (pushChar acc c) (limAfter k e)
        | .lone _ => if replace then decodeWith a replace k e (pushChar acc '\uFFFD') (limAfter k e) else none
      else none
    else some (ofBytes acc)
termination_by a.size - i.toNat
decreasing_by
  all_goals
    first
      | (have h : i < a.usize ∧ i < lim := by assumption
         first
           | exact Nat.sub_lt_sub_left (lt_size h.1) (USize.lt_iff_toNat_lt.1 (by assumption : i < k))
           | (have := lt_size h.1; have := toNat_succ h.1; omega))
      | (have hj := escapeStart_le (a := a) (i := i) h
         have hjd : j = escapeStart a i e := rfl
         rw [← hjd] at hj
         have := lt_size hj.2.1
         have h' : j < k := by assumption
         have := USize.lt_iff_toNat_lt.1 h'
         have := USize.le_iff_toNat_le.1 hj.1
         omega)

/-- `decodeFrom`, as it is compiled. -/
def decodeFast (a : @& ByteArray) (replace : Bool) (i e : USize) (acc : ByteArray) : Option String :=
  decodeWith a replace i e acc (limAfter i e)

/-- The bytes up to the next `\` are appended to `acc` as they are (as far as the array goes). -/
theorem decodeFrom_skip (r : Bool) (e : USize) (a : ByteArray) :
    ∀ (i : USize) (acc : ByteArray),
      decodeFrom a r i e acc = decodeFrom a r (escapeStart a i e) e (acc ++ a.extract i.toNat (min (escapeStart a i e).toNat a.usize.toNat)) := by
  intro i
  fun_induction escapeStart a i e with
  | case1 i h hie hb =>
    intro acc
    rw [Nat.min_eq_left (Nat.le_of_lt (USize.lt_iff_toNat_lt.1 h)), ByteArray.extract_same, ByteArray.append_empty]
  | case2 i h hie hb ih =>
    intro acc
    have hb' : byteAt a i = a.uget i (lt_size h) := by rw [byteAt, dite_eq_left h]
    rw [decodeFrom, dite_eq_left ⟨h, hie⟩]
    simp only [hb', hb, ite_false]
    rw [ih]
    have hj := escapeStart_ge (a := a) (e := e) (i := i + 1) (by
      have := USize.lt_iff_toNat_lt.1 hie; rw [USize.le_iff_toNat_le, toNat_succ h]; omega)
    have hu := USize.lt_iff_toNat_lt.1 h
    rw [toNat_succ h] at hj ⊢
    rw [ByteArray.extract_eq_extract_append_extract (a := a) (i := i.toNat) (k := min (escapeStart a (i + 1) e).toNat a.usize.toNat)
      (i.toNat + 1) (by omega) (by omega),
      ByteArray.extract_add_one (lt_size h), ← ByteArray.append_assoc, ← push_eq]
    rfl
  | case3 i h hie =>
    intro acc
    rw [decodeFrom, dite_eq_right (fun h' => hie h'.2), decodeFrom, dite_eq_right (fun h' => USize.lt_irrefl _ h'.2)]
    rw [ByteArray.extract_eq_empty_iff.2, ByteArray.append_empty]
    have := USize.le_iff_toNat_le.1 (USize.not_lt.1 hie); omega
  | case4 i h =>
    intro acc
    rw [decodeFrom, dite_eq_right (fun h' => h h'.1), decodeFrom, dite_eq_right (fun h' => USize.lt_irrefl _ h'.2)]
    rw [ByteArray.extract_eq_empty_iff.2, ByteArray.append_empty]
    have := USize.le_iff_toNat_le.1 (USize.not_lt.1 h)
    have := a.usize.toNat_lt_size
    omega

/-- `decodeWith` is `decodeFrom`, for every `lim` that is not beyond `e`. -/
theorem decodeFrom_eq_with (r : Bool) (e : USize) (a : ByteArray) :
    ∀ (n : Nat) (i : USize) (acc : ByteArray) (lim : USize), lim ≤ e → a.size - i.toNat = n →
      decodeFrom a r i e acc = decodeWith a r i e acc lim := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i acc lim hle hn
    by_cases hs : i < a.usize ∧ i < lim
    · have hie : i < e := by
        have := USize.lt_iff_toNat_lt.1 hs.2
        have := USize.le_iff_toNat_le.1 hle
        exact USize.lt_iff_toNat_lt.2 (by omega)
      rw [decodeFrom, decodeWith, dite_eq_left ⟨hs.1, hie⟩, dite_eq_left hs]
      have hlt : ∀ k : USize, i < k → a.size - k.toNat < n := fun k hk => by
        have := USize.lt_iff_toNat_lt.1 hk
        have := lt_size hs.1
        omega
      by_cases h5 : byteAt a i = 0x5C
      · simp only [h5, ite_true]
        by_cases hk : i < (escapeAt a i).snd
        · simp only [hk, dite_true]
          rcases hx : (escapeAt a i).fst with c | u
          · exact ih _ (hlt _ hk) _ _ _ (limAfter_le _ _) rfl
          · cases r
            · rfl
            · exact ih _ (hlt _ hk) _ _ _ (limAfter_le _ _) rfl
        · simp only [hk, dite_false]
      · simp only [h5, ite_false]
        have := lt_size hs.1
        have := toNat_succ hs.1
        exact ih _ (by omega) _ _ _ hle rfl
    · rw [decodeFrom_skip, decodeWith, dite_eq_right hs]
      obtain ⟨j, hjd⟩ : ∃ j, j = escapeStart a i e := ⟨_, rfl⟩
      rw [← hjd]
      simp only [appendRange_eq, toNat_clampTo]
      by_cases hj : j < e
      · obtain ⟨h1, h2, h3⟩ := escapeStart_le (a := a) (i := i) (hjd ▸ hj)
        rw [← hjd] at h1 h2 h3
        have hlt : ∀ k : USize, j < k → a.size - k.toNat < n := fun k hk => by
          have := USize.lt_iff_toNat_lt.1 hk
          have := lt_size h2
          have := USize.le_iff_toNat_le.1 h1
          omega
        rw [decodeFrom, dite_eq_left ⟨h2, hj⟩]
        simp only [h3, hj, ite_true, dite_true]
        by_cases hk : j < (escapeAt a j).snd
        · simp only [hk, dite_true]
          rcases hx : (escapeAt a j).fst with c | u
          · exact ih _ (hlt _ hk) _ _ _ (limAfter_le _ _) rfl
          · cases r
            · rfl
            · exact ih _ (hlt _ hk) _ _ _ (limAfter_le _ _) rfl
        · simp only [hk, dite_false]
      · rw [decodeFrom, dite_eq_right (fun h' => hj h'.2)]
        simp only [hj, dite_false]

/-- The compiled code takes `decodeFast`; `decodeFrom` is the definition that the proofs are about. -/
@[csimp] theorem decodeFrom_fast : @decodeFrom = @decodeFast := by
  funext a r i e acc
  exact decodeFrom_eq_with r e a _ i acc _ (limAfter_le _ _) rfl

/-- A string with escapes. -/
def decode (a : @& ByteArray) (replace : Bool) (i e : USize) : Option String :=
  decodeFrom a replace i e (ByteArray.emptyWithCapacity (e - i).toNat)

/-- The string with the second number `v` of its entry, from position `i`. -/
@[inline] def string? (a : @& ByteArray) (replace : Bool) (i : USize) (v : Nat) : Option String :=
  let e := (v / 2 - 1).toUSize
  if v % 2 = 0 then some (slice a i e) else decode a replace i e

/-- Append the code units of a character. -/
@[inline] def pushUnits (acc : Array UInt16) (c : Char) : Array UInt16 :=
  let n := c.toNat
  if n < 0x10000 then acc.push n.toUInt16
  else (acc.push (0xD800 + (n - 0x10000) / 0x400).toUInt16).push (0xDC00 + (n - 0x10000) % 0x400).toUInt16

/-- The code units from `i` to `e`, after `acc`. -/
def unitsFrom (a : @& ByteArray) (i e : USize) (acc : Array UInt16) : Array UInt16 :=
  let j := escapeStart a i e
  let acc := (slice a i j).foldl pushUnits acc
  if j < e then
    let (x, k) := escapeAt a j
    if _ : i < k ∧ i < a.usize then
      match x with
      | .char c => unitsFrom a k e (pushUnits acc c)
      | .lone u => unitsFrom a k e (acc.push u)
    else acc
  else acc
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < k ∧ i < a.usize := by assumption
    exact Nat.sub_lt_sub_left (lt_size h.2) (USize.lt_iff_toNat_lt.1 h.1)

/-- `count` and the number of code units from `i` to `e`, or a number above `stop` as soon as it is certain that there are
more. Nothing is decoded: in UTF-8 a character has one byte that is not `10xxxxxx`, and it has two code units if that byte is
0xF0 or more; `\uXXXX` is one code unit, also in a pair. -/
def countUnits (a : @& ByteArray) (i e : USize) (stop count : Nat) : Nat :=
  if _ : i < a.usize ∧ i < e then
    if stop < count then count
    else
      let b := byteAt a i
      let k := if b = 0x5C then if byteAt a (i + 1) = 0x75 then i + 6 else i + 2 else i + 1
      let count := if b &&& 0xC0 = 0x80 then count else if b < 0xF0 then count + 1 else count + 2
      if _ : i < k then countUnits a k e stop count else count
  else count
termination_by a.size - i.toNat
decreasing_by
  have h : i < a.usize ∧ i < e := by assumption
  exact Nat.sub_lt_sub_left (lt_size h.1) (USize.lt_iff_toNat_lt.1 (by assumption : i < k))

/-- The code units from `i` to `e`, in an array of just this size. -/
def units (a : @& ByteArray) (i e : USize) : Array UInt16 :=
  unitsFrom a i e (Array.emptyWithCapacity (countUnits a i e (e - i).toNat 0))

/-- The first lone surrogate from `i` to `e`, with the position of its escape. -/
def loneFrom (a : @& ByteArray) (i e : USize) : Option (USize × UInt16) :=
  let j := escapeStart a i e
  if j < e then
    let (x, k) := escapeAt a j
    if _ : i < k ∧ i < a.usize then
      match x with
      | .char _ => loneFrom a k e
      | .lone u => some (j, u)
    else none
  else none
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have h : i < k ∧ i < a.usize := by assumption
    exact Nat.sub_lt_sub_left (lt_size h.2) (USize.lt_iff_toNat_lt.1 h.1)

/-- The bytes from `i` are those of `s` from `j`. -/
def equalFrom (a : @& ByteArray) (i : USize) (s : @& String) (j : Nat) : Bool :=
  if h : j < s.utf8ByteSize then
    byteAt a i == s.getUTF8Byte ⟨j⟩ h && equalFrom a (i + 1) s (j + 1)
  else true
termination_by s.utf8ByteSize - j

-- In C (`c/routines.c`): the length is known, so the bytes are compared at once, as yyjson compares names: two loads of 4 or 8
-- bytes up to 16 bytes, `memcmp` beyond.
c_routine @[extern "json_lib_equal_from"] def equalFromC (a : @& ByteArray) (i : USize) (s : @& String) (j : @& Nat) : Bool :=
  equalFrom a i s j
c_routine @[csimp] theorem equalFrom_c : @equalFrom = @equalFromC := rfl

/-- The string at `i` with the second number `v` is `s`. Without escapes it is compared in place. -/
@[inline] def stringIs (a : @& ByteArray) (replace : Bool) (i : USize) (v : Nat) (s : @& String) : Bool :=
  if v % 2 = 0 then v / 2 - 1 - i.toNat == s.utf8ByteSize && equalFrom a i s 0
  else decode a replace i (v / 2 - 1).toUSize == some s

end JsonLib.Internal
