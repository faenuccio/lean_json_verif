/-
# Writing a tree

Everything is appended to one string. `writeFrom` goes through the tree with a stack of the open arrays and
objects, so nesting is limited by memory only. The whitespace between the parts is a parameter (`Space`).

Several functions have a faster version, which the compiled program runs (`pushFixedFast`, `pushNatFast`, `writeValueFast`, …). A
`csimp` theorem proves each equal to the plain one, and all other theorems are about the plain ones.
-/
module

public import JsonLib.Internal.Digits
public import JsonLib.Types
import all Init.Data.Repr

@[expose] public section

namespace JsonLib.Internal

/-! ## Strings -/

/-- A byte of a string that is copied. From 0x80 on it belongs to a longer character. -/
@[inline] def isCopied (ascii : Bool) (b : UInt8) : Bool :=
  0x20 ≤ b && b != 0x22 && b != 0x5C && (!ascii || b < 0x80)

/-- All bytes from `i` on are copied. -/
def allCopied (ascii : Bool) (s : @& String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then isCopied ascii (s.getUTF8Byte ⟨i⟩ h) && allCopied ascii s (i + 1) else true
termination_by s.utf8ByteSize - i

theorem index_lt {s : String} {i : USize} (h : i < s.utf8ByteSize.toUSize) : i.toNat < s.utf8ByteSize :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) (by rw [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_le _ _)

theorem index_succ {s : String} {i : USize} (h : i < s.utf8ByteSize.toUSize) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.1 h
  have := s.utf8ByteSize.toUSize.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)

/-- 0 if the byte is copied. `m` is 0x80 if bytes from 0x80 on are not, and otherwise 0. -/
@[inline] def escapeFlag (m b : UInt8) : UInt8 :=
  (b &&& m) ||| ((decide (b < 0x20)).toUInt8 ||| ((b == 0x22).toUInt8 ||| (b == 0x5C).toUInt8))

/-- The flags of the bytes from `i` on and `acc`, joined by "or".

The C compiler joins 32 bytes at a time, but only if there is one test in each round. So the end is computed from the size of the string
here in the loop, where it also proves that the position is inside the string. With a second test for that, each byte is looked at by
itself, which takes about twelve times as long. No theorem shows this; `lake test` compares the time. -/
def joinFlags (m : UInt8) (s : @& String) (i : USize) (acc : UInt8) : UInt8 :=
  if h : i < s.utf8ByteSize.toUSize then
    joinFlags m s (i + 1) (acc ||| escapeFlag m (s.getUTF8Byte ⟨i.toNat⟩ (index_lt h)))
  else acc
termination_by s.utf8ByteSize - i.toNat
decreasing_by have := index_lt h; have := index_succ h; omega

/-- `allCopied`, as it is compiled, for a whole string. It is not left at the first byte that needs an escape: to go on costs less
than to look. The size is always that of a machine word in a running program. Not `@[inline]`, so that the callers stay small. -/
def allCopiedFast (ascii : Bool) (s : @& String) (i : Nat) : Bool :=
  if i == 0 && s.utf8ByteSize.toUSize.toNat == s.utf8ByteSize then joinFlags (if ascii then 0x80 else 0) s 0 0 == 0
  else allCopied ascii s i

theorem escapeFlag_eq_zero (ascii : Bool) (b : UInt8) :
    escapeFlag (if ascii then 0x80 else 0) b = 0 ↔ isCopied ascii b = true := by
  have : ∀ a : Bool, ∀ n < 256, escapeFlag (if a then 0x80 else 0) (.ofNat n) = 0 ↔ isCopied a (.ofNat n) = true := by decide +kernel
  simpa using this ascii b.toNat b.toNat_lt

theorem joinFlags_eq_zero {ascii : Bool} {s : String} {i : USize} {acc : UInt8} :
    joinFlags (if ascii then 0x80 else 0) s i acc = 0 ↔ acc = 0 ∧
      ∀ j, i.toNat ≤ j → j < s.utf8ByteSize.toUSize.toNat → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  fun_induction joinFlags (if ascii then 0x80 else 0) s i acc with
  | case1 i acc h ih =>
    rw [ih, UInt8.or_eq_zero_iff, escapeFlag_eq_zero, index_succ h, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ j hij hj hs => ?_, fun h2 => ⟨?_, fun j hij => h2 j (by omega)⟩⟩
    · by_cases e : i.toNat = j
      · subst e; exact h1
      · exact h2 j (by omega) hj hs
    · exact h2 _ (Nat.le_refl _) (USize.lt_iff_toNat_lt.1 h) (index_lt h)
  | case2 i acc h =>
    exact ⟨fun ha => ⟨ha, fun j hij hj _ => absurd (USize.lt_iff_toNat_lt.2 (Nat.lt_of_le_of_lt hij hj)) h⟩, fun ha => ha.1⟩

theorem allCopied_iff {ascii : Bool} {s : String} {i : Nat} :
    allCopied ascii s i = true ↔ ∀ j, i ≤ j → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  fun_induction allCopied ascii s i with
  | case1 i h ih =>
    rw [Bool.and_eq_true, ih]
    refine ⟨fun ⟨h1, h2⟩ j hij hj => ?_, fun h2 => ⟨h2 i (Nat.le_refl _) h, fun j hij => h2 j (by omega)⟩⟩
    by_cases e : i = j
    · subst e; exact h1
    · exact h2 j (by omega) hj
  | case2 i h => exact ⟨fun _ j hij hj => absurd (Nat.lt_of_le_of_lt hij hj) h, fun _ => rfl⟩

@[csimp] theorem allCopied_fast : @allCopied = @allCopiedFast := by
  funext ascii s i
  unfold allCopiedFast
  split
  · next h =>
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    rw [Bool.eq_iff_iff, allCopied_iff, beq_iff_eq, joinFlags_eq_zero, h.1, h.2]
    simp only [Nat.zero_le, true_implies, USize.toNat_zero, true_and]
    exact ⟨fun h j _ => h j, fun h j hj => h j hj hj⟩
  · rfl

/-- The escape `\uXXXX` of a code unit. -/
def pushUnit (out : String) (n : Nat) : String :=
  ((((out ++ "\\u").push (Nat.digitChar (n / 4096))).push (Nat.digitChar (n / 256 % 16))).push
    (Nat.digitChar (n / 16 % 16))).push (Nat.digitChar (n % 16))

/-- One character of a string. -/
def pushEscaped (ascii : Bool) (out : String) (c : Char) : String :=
  let n := c.toNat
  if c = '"' then out ++ "\\\""
  else if c = '\\' then out ++ "\\\\"
  else if 0x20 ≤ n then
    if ascii && 0x80 ≤ n then
      if n < 0x10000 then pushUnit out n
      else pushUnit (pushUnit out (0xD800 + (n - 0x10000) / 0x400)) (0xDC00 + (n - 0x10000) % 0x400)
    else out.push c
  else if c = '\n' then out ++ "\\n"
  else if c = '\t' then out ++ "\\t"
  else if c = '\r' then out ++ "\\r"
  else if c = '\x08' then out ++ "\\b"
  else if c = '\x0c' then out ++ "\\f"
  else pushUnit out n

/-- A string with its quotation marks; it is copied as a whole if nothing in it needs an escape. -/
def pushString (ascii : Bool) (out : String) (s : @& String) : String :=
  let out := out.push '"'
  let out := if allCopied ascii s 0 then out ++ s else s.foldl (pushEscaped ascii) out
  out.push '"'

/-! In the compiled program, the text between two escapes is copied as a whole if the string has few of them. A copy costs more than a
few characters one by one, so it pays only if there is less than about one escape in 64 bytes. Ordinary text in lines of 40 or 50
characters has more. No theorem is about this choice; the output is the same either way. -/

/-- `e`, but at most the size of the string. -/
@[inline] def endIn (s : @& String) (e : USize) : USize :=
  let n := s.utf8ByteSize.toUSize
  if e < n then e else n

theorem lt_endIn {s : String} {i e : USize} : i < endIn s e ↔ i.toNat < e.toNat ∧ i < s.utf8ByteSize.toUSize := by
  simp only [endIn, USize.lt_iff_toNat_lt]
  split <;> omega

/-- The number of bytes from `i` to `e` that are not copied, and `acc`; right up to 255. As in `joinFlags`, the C compiler takes many
bytes at a time, and only because there is one test in each round. -/
def addFlags (m : UInt8) (s : @& String) (i e : USize) (acc : UInt8) : UInt8 :=
  if h : i < endIn s e then
    addFlags m s (i + 1) e (acc + (escapeFlag m (s.getUTF8Byte ⟨i.toNat⟩ (index_lt (lt_endIn.1 h).2)) != 0).toUInt8)
  else acc
termination_by s.utf8ByteSize - i.toNat
decreasing_by have := index_lt (lt_endIn.1 h).2; have := index_succ (lt_endIn.1 h).2; omega

theorem addFlags_eq_zero {ascii : Bool} {s : String} {i e : USize} {acc : UInt8} (hs : acc.toNat + (e.toNat - i.toNat) < 256)
    (h0 : addFlags (if ascii then 0x80 else 0) s i e acc = 0) : acc = 0 ∧ ∀ j, i.toNat ≤ j → j < e.toNat →
      j < s.utf8ByteSize.toUSize.toNat → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  fun_induction addFlags (if ascii then 0x80 else 0) s i e acc with
  | case1 i acc h ih =>
    have he := lt_endIn.1 h
    have hn := index_succ he.2
    have hf : ∀ f : Bool, f.toUInt8.toNat = f.toNat := by decide
    generalize hb : (escapeFlag _ _ != 0) = f at ih h0
    have hf1 := f.toNat_le
    have e1 : (acc + f.toUInt8).toNat = acc.toNat + f.toNat := by
      rw [UInt8.toNat_add, hf]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨h1, h2⟩ := ih (by omega) h0
    have h1 := congrArg UInt8.toNat h1
    rw [e1] at h1
    have h1 : acc.toNat + f.toNat = 0 := h1
    have hf0 : f = false := by cases f with | false => rfl | true => simp at h1
    refine ⟨UInt8.toNat_inj.1 (by show acc.toNat = 0; omega), fun j hij hj hw hs => ?_⟩
    by_cases c : i.toNat = j
    · subst c
      rw [hf0, bne_eq_false_iff_eq, escapeFlag_eq_zero] at hb
      exact hb
    · exact h2 j (by omega) hj hw hs
  | case2 i acc h =>
    exact ⟨h0, fun j hij hj hw _ => absurd (lt_endIn.2 ⟨by omega, USize.lt_iff_toNat_lt.2 (by omega)⟩) h⟩

/-- `n` and the number of bytes from `i` on that are not copied. They are added in blocks of 128, whose number fits into a byte. -/
def countEscapes (m : UInt8) (s : @& String) (i n : Nat) : Nat :=
  if i < s.utf8ByteSize then countEscapes m s (i + 128) (n + (addFlags m s i.toUSize (i + 128).toUSize 0).toNat) else n
termination_by s.utf8ByteSize - i
decreasing_by omega

/-- The string has more than 96 bytes, and less than one in 64 needs an escape. In a shorter one to count takes up to a tenth of the time
of writing, and is in vain if there are two. -/
@[inline] def isSparse (ascii : Bool) (s : @& String) : Bool :=
  96 < s.utf8ByteSize && countEscapes (if ascii then 0x80 else 0) s 0 0 * 64 < s.utf8ByteSize

theorem toUSize_le (n : Nat) : n.toUSize.toNat ≤ n := by
  rw [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_le _ _

/-- Go on from `i` in steps of 64 bytes, as long as all of them are copied and the string does not end there. -/
def copiedBlocks (ascii : Bool) (s : @& String) (i : Nat) : Nat :=
  if i + 64 < s.utf8ByteSize.toUSize.toNat ∧ addFlags (if ascii then 0x80 else 0) s i.toUSize (i + 64).toUSize 0 = 0 then
    copiedBlocks ascii s (i + 64)
  else i
termination_by s.utf8ByteSize - i
decreasing_by have : s.utf8ByteSize.toUSize.toNat ≤ _ := toUSize_le s.utf8ByteSize; omega

/-- The first byte from `i` on that is not copied, or the end. -/
def copiedEnd (ascii : Bool) (s : @& String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then if isCopied ascii (s.getUTF8Byte ⟨i⟩ h) then copiedEnd ascii s (i + 1) else i else i
termination_by s.utf8ByteSize - i

theorem copiedBlocks_spec (ascii : Bool) (s : String) (i : Nat) : i ≤ copiedBlocks ascii s i ∧
    ∀ j, i ≤ j → j < copiedBlocks ascii s i → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  fun_induction copiedBlocks ascii s i with
  | case1 i h ih =>
    have hw := s.utf8ByteSize.toUSize.toNat_lt_size
    have e : ∀ k < USize.size, k.toUSize.toNat = k := fun k hk => USize.toNat_ofNat_of_lt' hk
    have ei := e i (by omega)
    have ej := e (i + 64) (by omega)
    have h2 := (addFlags_eq_zero (by rw [ei, ej, UInt8.toNat_zero]; omega) h.2).2
    rw [ei, ej] at h2
    refine ⟨by omega, fun j hij hj hs => ?_⟩
    by_cases c : j < i + 64
    · exact h2 j hij c (by omega) hs
    · exact ih.2 j (by omega) hj hs
  | case2 i h => exact ⟨Nat.le_refl _, fun j _ _ => by omega⟩

theorem copiedEnd_spec (ascii : Bool) (s : String) (i : Nat) : i ≤ copiedEnd ascii s i ∧
    ∀ j, i ≤ j → j < copiedEnd ascii s i → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  fun_induction copiedEnd ascii s i with
  | case1 i h hc ih =>
    refine ⟨by omega, fun j hij hj hs => ?_⟩
    by_cases c : i = j
    · subst c; exact hc
    · exact ih.2 j (by omega) hj hs
  | case2 | case3 => exact ⟨Nat.le_refl _, fun j _ _ => by omega⟩

/-- The first byte from `i` on that is not copied, or the end: `copiedEnd`, but in blocks of 64 bytes as long as they are copied. -/
def runEnd (ascii : Bool) (s : @& String) (i : Nat) : Nat := copiedEnd ascii s (copiedBlocks ascii s i)

theorem runEnd_spec (ascii : Bool) (s : String) (i : Nat) : i ≤ runEnd ascii s i ∧
    ∀ j, i ≤ j → j < runEnd ascii s i → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
  have h1 := copiedBlocks_spec ascii s i
  have h2 := copiedEnd_spec ascii s (copiedBlocks ascii s i)
  refine ⟨Nat.le_trans h1.1 h2.1, fun j hij hj hs => ?_⟩
  by_cases c : j < copiedBlocks ascii s i
  · exact h1.2 j hij c hs
  · exact h2.2 j (by omega) hj hs

theorem le_runEnd (ascii : Bool) {s : String} (p : s.Pos) :
    p ≤ if hk : (⟨runEnd ascii s p.offset.byteIdx⟩ : String.Pos.Raw).IsValid s then s.pos _ hk else p := by
  split
  · exact (runEnd_spec ascii s p.offset.byteIdx).1
  · exact String.Pos.le_refl _

/-- Append the characters from `p` on: the text up to the next escape is copied as a whole, then comes the escape.

The text always ends between two characters, since the bytes of one character are all copied or begin with one that is not. This is
tested and not proved: the branch `else p` is never expected to run. It would be right too, and then one character is written. -/
def pushRuns (ascii : Bool) (s : @& String) (p : s.Pos) (out : String) : String :=
  let k := runEnd ascii s p.offset.byteIdx
  let q := if hk : (⟨k⟩ : String.Pos.Raw).IsValid s then s.pos ⟨k⟩ hk else p
  let out := out ++ s.extract p q
  if h : q = s.endPos then out else pushRuns ascii s (q.next h) (pushEscaped ascii out (q.get h))
termination_by p.remainingBytes
decreasing_by
  exact Nat.lt_of_lt_of_le ((String.Pos.lt_iff_remainingBytes_lt _ _).1 String.Pos.lt_next)
    ((String.Pos.le_iff_remainingBytes_le _ _).1 (le_runEnd ascii p))

/-- `pushString`, as it is compiled. -/
def pushStringFast (ascii : Bool) (out : String) (s : @& String) : String :=
  let out := out.push '"'
  let out := if allCopied ascii s 0 then out ++ s
    else if isSparse ascii s then pushRuns ascii s s.startPos out
    else s.foldl (pushEscaped ascii) out
  out.push '"'

/-- A character whose bytes are all copied is copied. -/
theorem pushEscaped_copied {ascii : Bool} {c : Char} (h : ∀ b ∈ String.utf8EncodeChar c, isCopied ascii b = true) (out : String) :
    pushEscaped ascii out c = out.push c := by
  have hc : 0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' ∧ (ascii = true → c.toNat < 0x80) := by
    by_cases h1 : c.toNat < 0x80
    · have hn : ∀ n < 0x80, ∀ a, isCopied a (.ofNat n) = true →
          0x20 ≤ n ∧ Char.ofNat n ≠ '"' ∧ Char.ofNat n ≠ '\\' ∧ (a = true → n < 0x80) := by decide +kernel
      have := hn c.toNat h1 ascii (h _ (by
        have h1 : c.val.toNat ≤ 0x7f := Nat.le_of_lt_succ h1
        rw [String.utf8EncodeChar, ite_eq_left h1]; exact List.mem_singleton.2 rfl))
      rwa [Char.ofNat_toNat] at this
    · refine ⟨by omega, by rintro rfl; exact h1 (by decide), by rintro rfl; exact h1 (by decide), ?_⟩
      rintro rfl
      have hb : ∀ b : UInt8, 0x80 ≤ b.toNat → isCopied true b = false := fun b hb => by
        simp [isCopied, UInt8.lt_iff_toNat_lt]; omega
      have h1 : ¬ c.val.toNat ≤ 0x7f := fun h => h1 (Nat.lt_succ_of_le h)
      simp only [String.utf8EncodeChar, h1, ite_false] at h
      repeat' split at h
      all_goals
        have := h _ List.mem_cons_self
        rw [hb _ (by rw [UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)]; omega)] at this
        cases this
  have h4 : (ascii && decide (0x80 ≤ c.toNat)) = false := by
    rw [Bool.and_eq_false_imp]
    exact fun ha => decide_eq_false (Nat.not_le.2 (hc.2.2.2 ha))
  simp [pushEscaped, hc.1, hc.2.1, hc.2.2.1, h4]

theorem foldl_copied {ascii : Bool} : ∀ {l : List Char}, (∀ c ∈ l, ∀ b ∈ String.utf8EncodeChar c, isCopied ascii b = true) →
    ∀ out, l.foldl (pushEscaped ascii) out = out ++ .ofList l
  | [], _, out => by simp
  | c :: l, h, out => by
    rw [List.foldl_cons, pushEscaped_copied (h c List.mem_cons_self),
      foldl_copied fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [← String.toList_inj]

/-- If all bytes from `p` to `q` are copied, the text from `p` on is written by copying it up to `q` and writing the rest. -/
theorem extract_copied {ascii : Bool} {s : String} {p q : s.Pos} {A B : String} (h : p.Splits A B) (hpq : p ≤ q)
    (hc : ∀ j, p.offset.byteIdx ≤ j → j < q.offset.byteIdx → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true)
    (out : String) : ∃ A' B', q.Splits A' B' ∧
      B.toList.foldl (pushEscaped ascii) out = B'.toList.foldl (pushEscaped ascii) (out ++ s.extract p q) := by
  refine ⟨_, _, q.splits, ?_⟩
  obtain ⟨T, hA, rfl⟩ := (h.le_iff_exists_eq_append q.splits).1 hpq
  have hT : (s.extract p q).toByteArray = T.toByteArray := by
    have hq := q.splits.offset_eq_rawEndPos
    rw [hA] at hq
    rw [String.toByteArray_extract, h.offset_eq_rawEndPos, hq]
    have e := congrArg String.toByteArray h.eq_append
    rw [String.toByteArray_append, String.toByteArray_append] at e
    rw [e, String.byteIdx_rawEndPos, String.byteIdx_rawEndPos, String.utf8ByteSize_append]
    exact (ByteArray.extract_append_size_add (i := 0)).trans (ByteArray.extract_append_eq_left rfl)
  rw [String.toByteArray_inj.1 hT, String.toList_append, List.foldl_append, foldl_copied (l := T.toList), String.ofList_toList]
  intro c hcT b hb
  have hm : b ∈ T.toByteArray.data.toList := by
    rw [← String.ofList_toList (s := T), String.toByteArray_ofList]
    simp [List.utf8Encode]
    exact ⟨c, hcT, hb⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hs : j < (s.extract p q).toByteArray.size := by rw [hT]; exact hj
  have e : T.toByteArray.data.toList[j] = (s.extract p q).toByteArray[j] := by simp only [hT]; rfl
  simp only [e, String.toByteArray_extract, ByteArray.getElem_extract]
  rw [String.toByteArray_extract] at hs
  have h1 := ByteArray.getElem_extract_aux hs
  rw [ByteArray.size_extract] at hs
  exact hc (p.offset.byteIdx + j) (by omega) (by omega) (by simpa using h1)

theorem pushRuns_eq {ascii : Bool} {s : String} {p : s.Pos} {out A B : String} (h : p.Splits A B) :
    pushRuns ascii s p out = B.toList.foldl (pushEscaped ascii) out := by
  have hc : ∀ p : s.Pos, let q := if hk : (⟨runEnd ascii s p.offset.byteIdx⟩ : String.Pos.Raw).IsValid s then s.pos _ hk else p
      ∀ j, p.offset.byteIdx ≤ j → j < q.offset.byteIdx → ∀ hj : j < s.utf8ByteSize, isCopied ascii (s.getUTF8Byte ⟨j⟩ hj) = true := by
    intro p q j hj hq
    by_cases hk : (⟨runEnd ascii s p.offset.byteIdx⟩ : String.Pos.Raw).IsValid s
    · simp only [q, dite_eq_left hk] at hq
      exact (runEnd_spec ascii s p.offset.byteIdx).2 j hj hq
    · simp only [q, dite_eq_right hk] at hq
      omega
  fun_induction pushRuns ascii s p out generalizing A B with
  | case1 p out k q out' he =>
    obtain ⟨_, B', h', e⟩ := extract_copied h (le_runEnd ascii p) (hc p) out
    rw [e, h'.eq_endPos_iff.1 he]; rfl
  | case2 p out k q out' he ih =>
    obtain ⟨_, B', h', e⟩ := extract_copied h (le_runEnd ascii p) (hc p) out
    obtain ⟨B, rfl⟩ := h'.exists_eq_singleton_append he
    rw [e, ih h'.next, String.toList_append, String.toList_singleton, List.singleton_append, List.foldl_cons]

@[csimp] theorem pushString_fast : @pushString = @pushStringFast := by
  funext ascii out s
  simp only [pushString, pushStringFast, String.foldl_eq_foldl_toList, pushRuns_eq s.splits_startPos, ite_self]

/-! ## Numbers -/

/-- Append `n` times `c`. -/
def pushMany (c : Char) : (n : Nat) → (out : String) → String
  | 0, out => out
  | n + 1, out => pushMany c n (out.push c)

/-- `n` with exactly `w` digits, where `n < 10^w`, and `ps` are the powers `10^(w/2)`, …, `10^18`. -/
def pushPadded (out : String) (n : Nat) : List Nat → String
  | [] => let s := n.repr; pushMany '0' (18 - s.utf8ByteSize) out ++ s
  | p :: ps => pushPadded (pushPadded out (n / p) ps) (n % p) ps

/-- `n` without leading zeros; `ps` as in `pushPadded`. -/
def pushHalves (out : String) (n : Nat) : List Nat → String
  | [] => out ++ n.repr
  | p :: ps => if n < p then pushHalves out n ps else pushPadded (pushHalves out (n / p) ps) (n % p) ps

/-- The decimal digits of `n`, by halves from 2^64 on. `n` has at most `n.log2 / 3 + 1`. -/
def decimalDigits (n : Nat) : String :=
  if isWord n then n.repr
  else pushHalves "" n (powers (log2 n / 3 + 1) 18 (10 ^ 18) [] (log2 n)).1

/-! The compiled program pushes the digits of a machine word straight into the output: `Nat.repr` makes a string for them, which is
appended and dropped. -/

@[inline] def digitOf (u : UInt64) : Char := .ofUInt8 (48 + u.toUInt8)

theorem digitOf_eq {u : UInt64} (h : u.toNat < 10) : digitOf u = u.toNat.digitChar := by
  have : ∀ n < 10, digitOf (.ofNat n) = n.digitChar := by decide +kernel
  simpa using this _ h

/-- Append the digits of `u`. -/
def pushWord (out : String) (u : UInt64) : String :=
  if u < 10 then out.push (digitOf u) else (pushWord out (u / 10)).push (digitOf (u % 10))
termination_by u.toNat
decreasing_by
  rename_i h
  rw [UInt64.lt_iff_toNat_lt] at h
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self (by simp at h; omega) (by decide)

/-- Append `u · 10^(-f)`, with `f` digits after the point. -/
def pushPoint (out : String) (u : UInt64) : (f : Nat) → String
  | 0 => (pushWord out u).push '.'
  | f + 1 => (pushPoint out (u / 10) f).push (digitOf (u % 10))

theorem pushWord_toList (out : String) (u : UInt64) : (pushWord out u).toList = out.toList ++ Nat.toDigits 10 u.toNat := by
  fun_induction pushWord out u with
  | case1 u h =>
    have h : u.toNat < 10 := by simpa [UInt64.lt_iff_toNat_lt] using h
    rw [String.toList_push, digitOf_eq h, Nat.toDigits_of_lt_base h]
  | case2 u h ih =>
    have h : ¬ u.toNat < 10 := by simpa [UInt64.lt_iff_toNat_lt] using h
    have hm : (u % 10).toNat < 10 := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
    rw [String.toList_push, ih, digitOf_eq hm, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ u.toNat), List.append_assoc]
    rfl

/-- `pushWord`, but from 16 digits on by `Nat.repr`, which needs less time for each digit, unless `u.toNat` is a large integer. -/
def pushInteger (out : String) (u : UInt64) : String :=
  if u < 1000000000000000 || 0x7FFFFFFFFFFFFFFF < u then pushWord out u else out ++ u.toNat.repr

theorem pushInteger_eq (out : String) (u : UInt64) : pushInteger out u = pushWord out u := by
  unfold pushInteger
  split
  · rfl
  · rw [← String.toList_inj, pushWord_toList, String.toList_append, Nat.toList_repr]

/-- The last `f` digits of `n`. -/
def lastDigits (n : Nat) : (f : Nat) → List Char
  | 0 => []
  | f + 1 => lastDigits (n / 10) f ++ [(n % 10).digitChar]

theorem pushPoint_toList (out : String) : ∀ (f : Nat) (u : UInt64), (pushPoint out u f).toList =
    out.toList ++ Nat.toDigits 10 (u.toNat / 10 ^ f) ++ '.' :: lastDigits u.toNat f
  | 0, u => by simp [pushPoint, pushWord_toList, lastDigits]
  | f + 1, u => by
    have hm : (u % 10).toNat < 10 := by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
    have e : (u / 10).toNat = u.toNat / 10 := by rw [UInt64.toNat_div]; rfl
    rw [pushPoint, String.toList_push, pushPoint_toList out f, digitOf_eq hm, e, Nat.div_div_eq_div_mul, lastDigits,
      Nat.pow_succ, Nat.mul_comm 10]
    simp [UInt64.toNat_mod]

theorem lastDigits_zero : ∀ f, lastDigits 0 f = List.replicate f '0'
  | 0 => rfl
  | f + 1 => by rw [lastDigits, Nat.zero_div, lastDigits_zero f, List.replicate_succ', Nat.zero_mod,
    show Nat.digitChar 0 = '0' by decide +kernel]

theorem lastDigits_eq : ∀ {f n : Nat}, 0 < f → n < 10 ^ f →
    lastDigits n f = List.replicate (f - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n
  | f + 1, n, _, h => by
    rw [lastDigits]
    by_cases hn : n < 10
    · rw [Nat.div_eq_of_lt hn, lastDigits_zero, Nat.toDigits_of_lt_base hn, Nat.mod_eq_of_lt hn]; simp
    · have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
      rw [lastDigits_eq hf (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← Nat.pow_succ])),
        Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ n)]
      simp

theorem lastDigits_mod : ∀ (f n : Nat), lastDigits (n % 10 ^ f) f = lastDigits n f
  | 0, _ => rfl
  | f + 1, n => by
    rw [lastDigits, lastDigits, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self, lastDigits_mod f,
      Nat.mod_mul_right_mod]

theorem pushMany_list (c : Char) : ∀ (n : Nat) (out : String), (pushMany c n out).toList = out.toList ++ List.replicate n c
  | 0, out => by simp [pushMany]
  | n + 1, out => by rw [pushMany, pushMany_list c n]; simp [List.replicate_succ]

theorem repr_size (n : Nat) : n.repr.utf8ByteSize = (Nat.toDigits 10 n).length := by
  have : ∀ l : List Char, (∀ c ∈ l, c.isDigit) → (String.ofList l).utf8ByteSize = l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro h
      have hc : c.utf8Size = 1 := by
        have := h c (by simp)
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
        have h2 : c.val ≤ 0x7f := UInt32.le_trans this.2 (by decide)
        simp [Char.utf8Size, h2]
      rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hc, ih fun c h' => h c (by simp [h'])]
      simp; omega
  rw [Nat.repr_eq_ofList_toDigits]
  exact this _ fun c h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem toNat_word {n : Nat} (h : n ≤ 0x7FFFFFFFFFFFFFFF) : n.toUInt64.toNat = n := by
  show (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat']; omega

theorem decimalDigits_word {n : Nat} (h : n ≤ 0x7FFFFFFFFFFFFFFF) : decimalDigits n = n.repr :=
  ite_eq_left (isWord_iff.2 (by omega))

/-- Append the digits of `n`. -/
@[reducible] def pushDigits (out : String) (n : Nat) : String := out ++ decimalDigits n
/-- `pushDigits` in the compiled program. -/
@[inline] def pushDigitsFast (out : String) (n : Nat) : String :=
  if n ≤ 0x7FFFFFFFFFFFFFFF then pushInteger out n.toUInt64 else out ++ decimalDigits n
@[csimp] theorem pushDigits_fast : @pushDigits = @pushDigitsFast := by
  funext out n
  unfold pushDigitsFast
  split
  · next h => rw [pushInteger_eq, ← String.toList_inj, pushWord_toList, toNat_word h, pushDigits, decimalDigits_word h,
      String.toList_append, Nat.toList_repr]
  · rfl

/-- `c · 10^(-f)`, with exactly `f` digits after the point; `c` alone if `f` is 0. -/
def pushFixed (out : String) (c f : Nat) : String :=
  if f = 0 then pushDigits out c
  else
    let p := pow10 f
    let s := decimalDigits (c % p)
    pushMany '0' (f - s.utf8ByteSize) ((out ++ decimalDigits (c / p)).push '.') ++ s

/-- `pushFixed` in the compiled program. -/
def pushFixedFast (out : String) (c f : Nat) : String :=
  if f ≠ 0 ∧ c ≤ 0x7FFFFFFFFFFFFFFF then pushPoint out c.toUInt64 f else pushFixed out c f

@[csimp] theorem pushFixed_fast : @pushFixed = @pushFixedFast := by
  funext out c f
  unfold pushFixedFast
  split
  · next h =>
    obtain ⟨hf, h⟩ := h
    have h1 : c / 10 ^ f ≤ c := Nat.div_le_self _ _
    have h2 : c % 10 ^ f ≤ c := Nat.mod_le _ _
    rw [← String.toList_inj, pushPoint_toList, toNat_word h, ← lastDigits_mod,
      lastDigits_eq (Nat.pos_of_ne_zero hf) (Nat.mod_lt _ (Nat.pow_pos (by decide))), pushFixed, ite_eq_right hf]
    simp only [pow10_eq, decimalDigits_word (Nat.le_trans h1 h), decimalDigits_word (Nat.le_trans h2 h), String.toList_append,
      pushMany_list, String.toList_push, Nat.toList_repr, repr_size, List.append_assoc, List.cons_append, List.nil_append]
  · rfl

/-- `c · 10^x` with one digit before the point: `d.ddde±y`. -/
def pushScientific (out : String) (c : Nat) (x : Int) : String :=
  let k := (decimalDigits c).utf8ByteSize - 1
  let y := x + k
  ((pushFixed out c k) ++ (if y < 0 then "e-" else "e+")) ++ decimalDigits y.natAbs

/-- The number `c · 10^(-f)` is less than `10^(-6)`. No large power is computed. -/
def isTiny (c f : Nat) : Bool :=
  6 < f && if f ≤ 256 then c < pow10 (f - 6) else log2 c < f - 6 || c < 10 ^ (f - 6)

/-- A number, in a form that depends on the number only: with all its digits, unless this takes more than 20
zeros at the end or it is less than `10^(-6)`. If `js`, then as ECMAScript writes it: with an exponent also if there are
more than 21 digits before the point. -/
def pushNumber (out : String) (n : @& JsonNumber) (js : Bool := false) : String :=
  let out := if n.neg then out.push '-' else out
  if 0 ≤ n.exp then
    if n.exp ≤ 20 ∧ (js = false ∨ (decimalDigits n.coeff).utf8ByteSize + n.exp.toNat ≤ 21) then
      pushMany '0' n.exp.toNat (pushDigits out n.coeff)
    else pushScientific out n.coeff n.exp
  else if isTiny n.coeff n.exp.natAbs then pushScientific out n.coeff n.exp
  else pushFixed out n.coeff n.exp.natAbs

/-! An integer is written without its `JsonNumber`, for which zeros at the end would be removed and then written again. -/

theorem toDigits_zeros {c : Nat} (hc : c ≠ 0) : ∀ k, Nat.toDigits 10 (c * 10 ^ k) = Nat.toDigits 10 c ++ List.replicate k '0'
  | 0 => by simp
  | k + 1 => by
    have : 0 < c * 10 ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.toDigits_of_base_le (by decide) (by omega), Nat.mul_div_cancel _ (by decide),
      Nat.mul_mod_left, toDigits_zeros hc k, List.replicate_succ', List.append_assoc, show Nat.digitChar 0 = '0' by decide +kernel]

theorem pushNumber_stripOne (out : String) (neg : Bool) (c : Nat) (x : Int) (h : c ≠ 0) (e : Nat) (hx : x = e)
    (hw : c * 10 ^ e < 2 ^ 64) : (pushNumber out (JsonNumber.stripOne neg c x h)).toList =
      (if neg then out.push '-' else out).toList ++ Nat.toDigits 10 (c * 10 ^ e) := by
  fun_induction JsonNumber.stripOne neg c x h generalizing e with
  | case1 c x h h' =>
    subst hx
    have he : e ≤ 20 := by
      refine Nat.le_of_not_lt fun h20 => ?_
      have h1 : 10 ^ 21 ≤ 10 ^ e := Nat.pow_le_pow_right (by decide) h20
      have h2 : 10 ^ e ≤ c * 10 ^ e := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
      omega
    have hc : c ≤ c * 10 ^ e := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have hc : isWord c = true := isWord_iff.2 (by omega)
    simp only [pushNumber, toDigits_zeros h, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    rw [ite_eq_left ⟨by omega, .inl trivial⟩, pushMany_list, String.toList_append, decimalDigits, ite_eq_left hc, Nat.toList_repr,
      List.append_assoc]
  | case2 c x h h' ih =>
    have hd : c / 10 * 10 = c := by omega
    have he : c / 10 * 10 ^ (e + 1) = c * 10 ^ e := by rw [Nat.pow_succ, Nat.mul_comm (10 ^ e), ← Nat.mul_assoc, hd]
    rw [ih (e + 1) (by omega) (by rw [he]; exact hw), he]

theorem pushNumber_make (out : String) (neg : Bool) (u : UInt64) : pushNumber out (.make neg u.toNat 0) =
    pushWord (if neg && u.toNat ≠ 0 then out.push '-' else out) u := by
  have hu := u.toNat_lt
  rw [← String.toList_inj, pushWord_toList]
  by_cases h0 : u.toNat = 0
  · rw [h0]; simp [JsonNumber.make, JsonNumber.makeSlow, JsonNumber.zero, pushNumber, decimalDigits, isWord, pushMany]
  · have e := pushNumber_stripOne out neg u.toNat 0 h0 0 rfl (by omega)
    rw [Nat.pow_zero, Nat.mul_one] at e
    have : JsonNumber.make neg u.toNat 0 = JsonNumber.stripOne neg u.toNat 0 h0 := by
      rw [JsonNumber.make]
      split
      · next h => rw [JsonNumber.stripOne, dite_eq_left h]
      · rw [JsonNumber.makeSlow, dite_eq_right h0, ite_eq_left (isWord_iff.2 (by omega))]
    rw [this, e]; simp [h0]

def pushNat (out : String) (n : Nat) : String := pushNumber out (.ofNat n)
/-- `pushNat` in the compiled program. -/
def pushNatFast (out : String) (n : Nat) : String :=
  if n ≤ 0x7FFFFFFFFFFFFFFF then pushInteger out n.toUInt64 else pushNumber out (.ofNat n)
@[csimp] theorem pushNat_fast : @pushNat = @pushNatFast := by
  funext out n
  unfold pushNat pushNatFast
  split
  · next h =>
    have e := pushNumber_make out false n.toUInt64
    rw [toNat_word h] at e
    rw [JsonNumber.ofNat_fast, JsonNumber.ofNatFast, e, pushInteger_eq]; simp
  · rfl

def pushInt (out : String) (i : Int) : String := pushNumber out (.ofInt i)
/-- `pushInt` in the compiled program. -/
def pushIntFast (out : String) (i : Int) : String :=
  let n := i.natAbs
  if n ≤ 0x7FFFFFFFFFFFFFFF then pushInteger (if i < 0 then out.push '-' else out) n.toUInt64
  else pushNumber out (.make (decide (i < 0)) n 0)
@[csimp] theorem pushInt_fast : @pushInt = @pushIntFast := by
  funext out i
  simp only [pushInt, pushIntFast]
  split
  · next h =>
    have e := pushNumber_make out (decide (i < 0)) i.natAbs.toUInt64
    rw [toNat_word h] at e
    rw [JsonNumber.ofInt, e, pushInteger_eq]
    congr 1
    by_cases hi : i < 0
    · simp [hi, show i ≠ 0 by omega]
    · simp [hi]
  · rfl

def pushUInt64 (out : String) (n : UInt64) : String := pushNumber out (.ofNat n.toNat)
@[csimp] theorem pushUInt64_fast : @pushUInt64 = @pushInteger := by
  funext out n
  rw [pushUInt64, JsonNumber.ofNat_fast, JsonNumber.ofNatFast, pushNumber_make, pushInteger_eq]; simp

def pushInt64 (out : String) (n : Int64) : String := pushNumber out (.ofInt64 n)
/-- `pushInt64` in the compiled program. -/
def pushInt64Fast (out : String) (n : Int64) : String := pushInteger (if n < 0 then out.push '-' else out) (magnitude n)
@[csimp] theorem pushInt64_fast : @pushInt64 = @pushInt64Fast := by
  funext out n
  simp only [pushInt64, pushInt64Fast]
  rw [JsonNumber.ofInt64_fast, JsonNumber.ofInt64Fast, pushNumber_make, pushInteger_eq]
  congr 1
  by_cases h : n < 0
  · have : (magnitude n).toNat ≠ 0 := by
      rw [magnitude_toNat]; rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h; omega
    simp [h, this]
  · simp [h]

/-- Append `±c · 10^(-f)`. -/
def pushDecimal (out : String) (neg : Bool) (c f : UInt64) : String := pushNumber out (.make neg c.toNat (-(f.toNat : Int)))
/-- `pushDecimal` in the compiled program. The call of `pushNumber` is for `c` with a zero at the end or above 2^63, which
`shortestWord` does not give. -/
def pushDecimalFast (out : String) (neg : Bool) (c f : UInt64) : String :=
  if f = 0 then pushInteger (if neg && c ≠ 0 then out.push '-' else out) c
  else if c % 10 = 0 || 0x7FFFFFFFFFFFFFFF < c then pushNumber out (.make neg c.toNat (-(f.toNat : Int)))
  else
    let out := if neg then out.push '-' else out
    if isTiny c.toNat f.toNat then pushScientific out c.toNat (-(f.toNat : Int)) else pushPoint out c f.toNat
@[csimp] theorem pushDecimal_fast : @pushDecimal = @pushDecimalFast := by
  funext out neg c f
  unfold pushDecimal pushDecimalFast
  split
  · next h =>
    subst h
    have : c ≠ 0 ↔ c.toNat ≠ 0 := not_congr UInt64.toNat_inj.symm
    simp only [this, pushInteger_eq]
    exact pushNumber_make out neg c
  split
  · rfl
  · next h0 h =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    have hf : f.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.1 h)
    have hc : c.toNat % 10 ≠ 0 := fun h' => h.1 (UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod]; exact h'))
    have hw : c.toNat ≤ 0x7FFFFFFFFFFFFFFF := Nat.le_of_not_lt fun h' => h.2 (UInt64.lt_iff_toNat_lt.2 h')
    rw [JsonNumber.make, dite_eq_left hc]
    have he : ¬ (0 : Int) ≤ -(f.toNat : Int) := by omega
    simp only [pushNumber, ite_eq_right he, Int.natAbs_neg, Int.natAbs_natCast]
    split
    · rfl
    · rw [pushFixed_fast, pushFixedFast, ite_eq_left ⟨hf, hw⟩]; simp

/-! ## Arrays and objects -/

/-- The whitespace that is inserted, and the form of numbers. The numbers are depths: that of the elements for `first`, `next`, and that of
the array or object itself for `last`. An array or object without elements is written as `[]` or `{}`. -/
structure Space where
  /-- before the first element or member -/
  first : Nat → String
  /-- after each comma -/
  next : Nat → String
  /-- before the closing bracket -/
  last : Nat → String
  /-- after a colon -/
  colon : String
  /-- Numbers are written as by ECMAScript (`pushNumber`). -/
  js : Bool := false

/-- The arrays and objects around the innermost one, and how many of their elements are written. -/
inductive Around where
  | nil
  | cons (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (rest : Around)

/-- What remains to be written. -/
noncomputable def Around.remaining : Around → Nat
  | .nil => 0
  | .cons _ _ vs i rest => sizeOf (vs.toList.drop i) + 1 + rest.remaining

/-- A value that is not an array or object. -/
@[inline] def pushScalar (ascii js : Bool) (out : String) : Json → String
  | .null => out ++ "null"
  | .bool true => out ++ "true"
  | .bool false => out ++ "false"
  | .num n => pushNumber out n js
  | .str s => pushString ascii out s
  | _ => out

theorem sizeOf_drop {vs : Array Json} {i : Nat} (h : i < vs.size) :
    sizeOf (vs.toList.drop i) = 1 + sizeOf vs[i] + sizeOf (vs.toList.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

/-- Write the elements `i`, `i + 1`, … of the array, or the members of the object, then what is around it. Members are
the pairs of names and values at equal positions. `flush` may take the text written so far away. -/
@[specialize] def writeFrom {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (isObject : Bool) (names : Array String) (values : Array Json) (i : Nat) (depth : Nat) (rest : Around)
    (out : String) : m String := do
  let out ← flush out
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    let out := if i = 0 then out ++ sp.first depth else out.push ',' ++ sp.next depth
    let out := if isObject then (pushString ascii out (names.getD i "")).push ':' ++ sp.colon else out
    match _ : values[i] with
    | .arr es =>
      writeFrom flush sp ascii false #[] es 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '[')
    | .obj ns vs =>
      writeFrom flush sp ascii true ns.keys vs 0 (depth + 1) (.cons isObject names values (i + 1) rest) (out.push '{')
    | v => writeFrom flush sp ascii isObject names values (i + 1) depth rest (pushScalar ascii sp.js out v)
  else
    let out := if i = 0 then out else out ++ sp.last (depth - 1)
    let out := out.push (if isObject then '}' else ']')
    match rest with
    | .nil => return out
    | .cons o ns vs i rest => writeFrom flush sp ascii o ns vs i (depth - 1) rest out
termination_by sizeOf (values.toList.drop i) + rest.remaining
decreasing_by
  all_goals try simp only [Around.remaining, List.drop_zero]
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨es⟩ := es
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    rename_i e'
    rw [e'] at e
    obtain ⟨vs⟩ := vs
    simp at e ⊢; omega
  · have e := sizeOf_drop h.1
    omega
  · omega

/-- Append a value. -/
@[specialize] def writeValue {m : Type → Type} [Monad m] (flush : String → m String) (sp : Space) (ascii : Bool)
    (j : Json) (out : String) : m String :=
  match j with
  | .arr es => writeFrom flush sp ascii false #[] es 0 1 .nil (out.push '[')
  | .obj ns vs => writeFrom flush sp ascii true ns.keys vs 0 1 .nil (out.push '{')
  | j => pure (pushScalar ascii sp.js out j)

/-! ## The writer of the compiled program

`writeFrom` holds its place in the tree in a stack, and so counts one more reference to each array and object on its way, and to
each name. The functions here follow the tree by recursion and count nothing, which matters if several threads write one tree. They go
`room` levels down; for what is deeper they call `writeFrom`, so nesting is still limited by memory only. If there is no whitespace
(`plain`), they do not ask for it. -/

/-- `writeFrom` for what is at most `room` levels below. -/
@[specialize] def writeNear {m : Type → Type} [Monad m] (flush : String → m String) (sp : @& Space) (plain ascii : Bool)
    (room : Nat) (isObject : Bool) (names : @& Array String) (values : @& Array Json) (i : Nat) (depth : Nat) (out : String) :
    m String := do
  let out ← flush out
  if h : i < values.size ∧ (isObject = false ∨ i < names.size) then
    let out := if i = 0 then (if plain then out else out ++ sp.first depth)
      else if plain then out.push ',' else out.push ',' ++ sp.next depth
    let out :=
      if o : isObject then
        let out := (pushString ascii out (names[i]'(h.2.resolve_left (by simp [o])))).push ':'
        if plain then out else out ++ sp.colon
      else out
    match _ : values[i] with
    | .arr es =>
      let out ← match room with
        | 0 => writeFrom flush sp ascii false #[] es 0 (depth + 1) .nil (out.push '[')
        | room + 1 => writeNear flush sp plain ascii room false #[] es 0 (depth + 1) (out.push '[')
      writeNear flush sp plain ascii room isObject names values (i + 1) depth out
    | .obj ns vs =>
      let out ← match room with
        | 0 => writeFrom flush sp ascii true ns.keys vs 0 (depth + 1) .nil (out.push '{')
        | room + 1 => writeNear flush sp plain ascii room true ns.keys vs 0 (depth + 1) (out.push '{')
      writeNear flush sp plain ascii room isObject names values (i + 1) depth out
    | v => writeNear flush sp plain ascii room isObject names values (i + 1) depth (pushScalar ascii sp.js out v)
  else
    let out := if i = 0 || plain then out else out ++ sp.last (depth - 1)
    return out.push (if isObject then '}' else ']')
termination_by sizeOf (values.toList.drop i)
decreasing_by
  all_goals
    have e := sizeOf_drop h.1
    try rw [‹values[i] = Json.arr _›] at e
    try rw [‹values[i] = Json.obj _ _›] at e
    try (obtain ⟨vs⟩ := vs)
    try (obtain ⟨es⟩ := es)
    simp at e ⊢; omega

/-- How many levels are written by recursion. -/
def nearRoom : Nat := 100

/-- `writeValue`. -/
@[specialize] def writeValueFast {m : Type → Type} [Monad m] (flush : String → m String) (sp : @& Space) (plain ascii : Bool)
    (j : @& Json) (out : String) : m String :=
  match j with
  | .arr es => writeNear flush sp plain ascii nearRoom false #[] es 0 1 (out.push '[')
  | .obj ns vs => writeNear flush sp plain ascii nearRoom true ns.keys vs 0 1 (out.push '{')
  | j => pure (pushScalar ascii sp.js out j)

/-- There is no whitespace. -/
def Space.IsPlain (sp : Space) : Prop := (∀ d, sp.first d = "" ∧ sp.next d = "" ∧ sp.last d = "") ∧ sp.colon = ""

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] {flush : String → m String} {sp : Space} {plain ascii : Bool}

/-- What is around an array or object is written after it. -/
theorem writeFrom_rest : ∀ (k : Nat) {o : Bool} {ns : Array String} {vs : Array Json} {i d : Nat} {rest : Around}
    {out : String}, sizeOf (vs.toList.drop i) ≤ k →
    writeFrom flush sp ascii o ns vs i d rest out =
      writeFrom flush sp ascii o ns vs i d .nil out >>= fun out =>
        match rest with
        | .nil => pure out
        | .cons o' ns' vs' i' rest' => writeFrom flush sp ascii o' ns' vs' i' (d - 1) rest' out := by
  intro k
  induction k with
  | zero =>
    intro o ns vs i d rest out h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro o ns vs i d rest out hk
    rw [writeFrom, writeFrom.eq_def flush sp ascii o ns vs i d .nil, bind_assoc]
    refine bind_congr fun out => ?_
    split
    · next h =>
      have hs := sizeOf_drop h.1
      dsimp only
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [ih (by omega), ih (rest := .cons o ns vs (i + 1) .nil) (by omega), bind_assoc]
        exact bind_congr fun out => ih (by omega)
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [ih (by omega), ih (rest := .cons o ns vs (i + 1) .nil) (by omega), bind_assoc]
        exact bind_congr fun out => ih (by omega)
      · exact ih (by omega)
    · rw [pure_bind]

theorem writeNear_eq (hp : plain = true → sp.IsPlain) : ∀ (k : Nat) {room : Nat} {o : Bool} {ns : Array String}
    {vs : Array Json} {i d : Nat} {out : String}, sizeOf (vs.toList.drop i) ≤ k →
    writeNear flush sp plain ascii room o ns vs i d out = writeFrom flush sp ascii o ns vs i d .nil out := by
  have e1 : ∀ d (s : String), (if plain then s else s ++ sp.first d) = s ++ sp.first d := fun d s => by
    split
    · next h => rw [((hp h).1 d).1, String.append_empty]
    · rfl
  have e2 : ∀ d (s : String), (if plain then s else s ++ sp.next d) = s ++ sp.next d := fun d s => by
    split
    · next h => rw [((hp h).1 d).2.1, String.append_empty]
    · rfl
  have e3 : ∀ (s : String), (if plain then s else s ++ sp.colon) = s ++ sp.colon := fun s => by
    split
    · next h => rw [(hp h).2, String.append_empty]
    · rfl
  have e4 : ∀ i d (s : String), (if (decide (i = 0) || plain) = true then s else s ++ sp.last d) =
      if i = 0 then s else s ++ sp.last d := fun i d s => by
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h : plain
      · simp [h, ((hp h).1 d).2.2]
      · simp [h0, h]
  intro k
  induction k with
  | zero =>
    intro room o ns vs i d out h
    have : 0 < sizeOf (vs.toList.drop i) := by cases vs.toList.drop i <;> simp <;> omega
    omega
  | succ k ih =>
    intro room o ns vs i d out hk
    rw [writeNear, writeFrom]
    refine bind_congr fun out => ?_
    simp only [e1, e2, e3, e4]
    split
    · next h =>
      have hs := sizeOf_drop h.1
      have en : ∀ s : String, (if ho : o = true then
            (pushString ascii s (ns[i]'(h.2.resolve_left (by simp [ho])))).push ':' ++ sp.colon else s) =
          if o = true then (pushString ascii s (ns.getD i "")).push ':' ++ sp.colon else s := fun s => by
        split
        · next ho => simp [Array.getD, h.2.resolve_left (by simp [ho])]
        · rfl
      rw [en]
      generalize (if o = true then _ else _ : String) = out'
      split
      · next es hes =>
        rw [hes] at hs
        have he : sizeOf (es.toList.drop 0) + 1 ≤ sizeOf (Json.arr es) := by obtain ⟨es⟩ := es; simp; omega
        rw [writeFrom_rest _ (rest := .cons o ns vs (i + 1) .nil) (Nat.le_refl _)]
        refine Eq.trans ?_ (bind_congr fun out => ih (room := room) (o := o) (ns := ns) (vs := vs) (i := i + 1) (by omega))
        cases room with
        | zero => rfl
        | succ room => exact congrArg (· >>= _) (ih (vs := es) (i := 0) (by omega))
      · next ns' vs' hes =>
        rw [hes] at hs
        have he : sizeOf (vs'.toList.drop 0) + 1 ≤ sizeOf (Json.obj ns' vs') := by obtain ⟨es⟩ := vs'; simp; omega
        rw [writeFrom_rest _ (rest := .cons o ns vs (i + 1) .nil) (Nat.le_refl _)]
        refine Eq.trans ?_ (bind_congr fun out => ih (room := room) (o := o) (ns := ns) (vs := vs) (i := i + 1) (by omega))
        cases room with
        | zero => rfl
        | succ room => exact congrArg (· >>= _) (ih (vs := vs') (i := 0) (by omega))
      · exact ih (by omega)
    · rfl

theorem writeValueFast_eq (hp : plain = true → sp.IsPlain) (j : Json) (out : String) :
    writeValueFast flush sp plain ascii j out = writeValue flush sp ascii j out := by
  unfold writeValueFast writeValue
  split
  · exact writeNear_eq hp _ (Nat.le_refl _)
  · exact writeNear_eq hp _ (Nat.le_refl _)
  · rfl

end

end JsonLib.Internal
