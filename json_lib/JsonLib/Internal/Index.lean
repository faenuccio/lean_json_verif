/-
# The fast indexer

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`go` goes from token to token and computes the index with one number for each entry (`JsonLib.Internal.Packed`). It is that of the
machine (`JsonLib.Internal.Machine`), which is proved in `JsonLibVerif.Index` for texts shorter than `USize.size`. Where a
text is wrong, it says how far it has come, and the machine goes on from there
(`JsonLib.Internal.Resume`).

The functions that find the end of a token return 0 if the token is not correct. Positions after a token
are never 0.
-/
module

public import JsonLib.Internal.Scan
import JsonLib.Internal.CRoutine

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-! ## Numbers -/

/-- The end of one or more digits. -/
@[inline] def digits1 (a : @& ByteArray) (i : USize) : USize :=
  let j := digitsEnd a i
  if i < j then j else 0

/-- After `e` or `E`. -/
def exponentEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x2B ∨ b = 0x2D then digits1 a (i + 1) else digits1 a i
  else 0

/-- Where an exponent may begin. -/
@[inline] def exponent? (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x65 ∨ b = 0x45 then exponentEnd a (i + 1) else i
  else i

/-- After the digits of the integer. -/
def fraction? (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x2E then
      let j := digits1 a (i + 1)
      if j = 0 then 0 else exponent? a j
    else exponent? a i
  else i

/-- After the minus sign. -/
def integerEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x30 then fraction? a (i + 1)
    else if isDigit b then fraction? a (digitsEnd a (i + 1))
    else 0
  else 0

/-- `fraction?`, inline where the byte after the digits is not `.`, `e` or `E`, as in most numbers. -/
@[inline] def fractionFast? (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x2E ∨ b = 0x65 ∨ b = 0x45 then fraction? a i else i
  else i

theorem fractionFast?_eq (a : ByteArray) (i : USize) : fractionFast? a i = fraction? a i := by
  by_cases h : i < a.usize
  · by_cases hc : a.uget i (lt_size h) = 0x2E ∨ a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45
    · simp only [fractionFast?, dite_eq_left h, ite_eq_left hc]
    · have h1 : ¬ a.uget i (lt_size h) = 0x2E := fun e => hc (.inl e)
      have h2 : ¬ (a.uget i (lt_size h) = 0x65 ∨ a.uget i (lt_size h) = 0x45) := fun e => hc (.inr e)
      rw [fractionFast?, dite_eq_left h]
      dsimp only
      rw [ite_eq_right hc, fraction?, dite_eq_left h]
      dsimp only
      rw [ite_eq_right h1, exponent?, dite_eq_left h]
      dsimp only
      rw [ite_eq_right h2]
  · rw [fractionFast?, fraction?, dite_eq_right h, dite_eq_right h]

/-- `integerEnd`, as it is compiled: inline, with a call only for a fraction or an exponent. -/
@[inline] def integerEndFast (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if b = 0x30 then fractionFast? a (i + 1)
    else if isDigit b then fractionFast? a (digitsEnd a (i + 1))
    else 0
  else 0

@[csimp] theorem integerEnd_fast : @integerEnd = @integerEndFast := by
  funext a i
  simp only [integerEnd, integerEndFast, fractionFast?_eq]

/-! ## Strings -/

/-- `n` hexadecimal digits. -/
def hexEnd (a : @& ByteArray) (i : USize) : Nat → USize
  | 0 => i
  | n + 1 =>
    if h : i < a.usize then if isHex (a.uget i (lt_size h)) then hexEnd a (i + 1) n else 0 else 0

/-- After `\`. -/
def escapeEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if isSimpleEscape b then i + 1
    else if b = 0x75 then hexEnd a (i + 1) 4
    else 0
  else 0

/-- The rest of a UTF-8 sequence: `n + 1` bytes, the first between `lo` and `hi`. -/
def utf8Rest (a : @& ByteArray) (i : USize) (lo hi : UInt8) (n : Nat) : USize :=
  if h : i < a.usize then
    let b := a.uget i (lt_size h)
    if lo ≤ b ∧ b ≤ hi then
      if n = 0 then i + 1 else utf8Rest a (i + 1) 0x80 0xBF (n - 1)
    else 0
  else 0
termination_by n

/-- After the first byte `b` of a longer UTF-8 sequence. -/
@[inline] def utf8End (a : @& ByteArray) (i : USize) (b : UInt8) : USize :=
  match utf8Lead b with
  | some (.utf8 n lo hi) => utf8Rest a i lo hi n
  | _ => 0

/-- A byte from 0x80 to 0xBF at `i`. -/
@[inline] def follows1 (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if a.uget i (lt_size h) ^^^ 0x80 < 0x40 then i + 1 else 0 else 0

/-- Two bytes from 0x80 to 0xBF at `i`. -/
@[inline] def follows2 (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if a.uget i (lt_size h) ^^^ 0x80 < 0x40 then follows1 a (i + 1) else 0 else 0

/-- `utf8End`, as it is compiled: without a loop, and the most common lead bytes tested first. -/
@[inline] def utf8EndFast (a : @& ByteArray) (i : USize) (b : UInt8) : USize :=
  if b - 0xC2 < 0x1E then follows1 a i
  else if h : (b - 0xE1 < 0x0F ∧ b ≠ 0xED) ∧ i < a.usize ∧ .ofNat 2 ≤ a.usize - i then
    if (a.uget i (lt_size h.2.1) ^^^ 0x80) ||| (a.uget (i + 1) (add_lt_size (m := 2) (by decide) h.2 1 (by decide)) ^^^ 0x80) < 0x40
    then i + 1 + 1 else 0
  else if b - 0xE0 < 0x10 then
    if h : i < a.usize then
      let c := a.uget i (lt_size h)
      if (if b = 0xE0 then 0xA0 else 0x80) ≤ c ∧ c ≤ (if b = 0xED then 0x9F else 0xBF) then follows1 a (i + 1) else 0
    else 0
  else if b - 0xF0 < 5 then
    if h : i < a.usize then
      let c := a.uget i (lt_size h)
      if (if b = 0xF0 then 0x90 else 0x80) ≤ c ∧ c ≤ (if b = 0xF4 then 0x8F else 0xBF) then follows2 a (i + 1) else 0
    else 0
  else utf8End a i b

theorem utf8Lead_two (b : UInt8) : b - 0xC2 < 0x1E → utf8Lead b = some (.utf8 0 0x80 0xBF) := by
  revert b; exact forall_byte (by decide +kernel)

theorem utf8Lead_common (b : UInt8) : b - 0xE1 < 0x0F ∧ b ≠ 0xED → utf8Lead b = some (.utf8 1 0x80 0xBF) := by
  revert b; exact forall_byte (by decide +kernel)

theorem utf8Lead_three (b : UInt8) : b - 0xE0 < 0x10 →
    utf8Lead b = some (.utf8 1 (if b = 0xE0 then 0xA0 else 0x80) (if b = 0xED then 0x9F else 0xBF)) := by
  revert b; exact forall_byte (by decide +kernel)

theorem utf8Lead_four (b : UInt8) : ¬ b - 0xC2 < 0x1E → ¬ b - 0xE0 < 0x10 → b - 0xF0 < 5 →
    utf8Lead b = some (.utf8 2 (if b = 0xF0 then 0x90 else 0x80) (if b = 0xF4 then 0x8F else 0xBF)) := by
  revert b; exact forall_byte (by decide +kernel)

theorem following (b : UInt8) : b ^^^ 0x80 < 0x40 ↔ 0x80 ≤ b ∧ b ≤ 0xBF := by
  revert b; exact forall_byte (by decide +kernel)

theorem or_lt_0x40 (x y : UInt8) : x ||| y < 0x40 ↔ x < 0x40 ∧ y < 0x40 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or]
  exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
    fun h => Nat.or_lt_two_pow (n := 6) h.1 h.2⟩

theorem utf8Rest_follows1 (a : ByteArray) (i : USize) : utf8Rest a i 0x80 0xBF 0 = follows1 a i := by
  unfold utf8Rest follows1; simp only [following, ite_true]

theorem utf8Rest_follows2 (a : ByteArray) (i : USize) : utf8Rest a i 0x80 0xBF 1 = follows2 a i := by
  unfold utf8Rest follows2; simp only [following, Nat.one_ne_zero, ite_false, Nat.sub_self, utf8Rest_follows1]

theorem utf8Rest_succ (a : ByteArray) (i : USize) (lo hi : UInt8) (n : Nat) : utf8Rest a i lo hi (n + 1) =
    if h : i < a.usize then if lo ≤ a.uget i (lt_size h) ∧ a.uget i (lt_size h) ≤ hi then utf8Rest a (i + 1) 0x80 0xBF n else 0 else 0 := by
  rw [utf8Rest]; simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]

@[csimp] theorem utf8End_fast : @utf8End = @utf8EndFast := by
  funext a i b
  unfold utf8EndFast
  split
  · next h2 => rw [utf8End, utf8Lead_two b h2, ← utf8Rest_follows1]
  · next h2 =>
    split
    · next h =>
      have h1 : i + 1 < a.usize := USize.lt_iff_toNat_lt.2 (by
        have := toNat_add (m := 2) (by decide) h.2 (n := 2) (by decide); have := toNat_succ h.2.1; omega)
      rw [utf8End, utf8Lead_common b h.1]; dsimp only
      rw [utf8Rest_succ, utf8Rest_follows1, dite_eq_left h.2.1]; unfold follows1; rw [dite_eq_left h1]
      simp only [or_lt_0x40, following]
      by_cases p : 0x80 ≤ a.uget i (lt_size h.2.1) ∧ a.uget i (lt_size h.2.1) ≤ 0xBF
      · simp only [p, true_and, ite_true]
      · simp only [p, false_and, ite_false]
    · split
      · next h3 => rw [utf8End, utf8Lead_three b h3]; dsimp only; rw [utf8Rest_succ, utf8Rest_follows1]
      · next h3 =>
        split
        · next h4 => rw [utf8End, utf8Lead_four b h2 h3 h4]; dsimp only; rw [utf8Rest_succ, utf8Rest_follows2]
        · rfl

/-! ## Progress -/

section
variable {a : ByteArray}

/-- `e` is 0 or a later position. -/
def Later (a : ByteArray) (i e : USize) : Prop := e = 0 ∨ i.toNat < e.toNat ∧ e.toNat ≤ a.size

theorem Later.trans {i j e : USize} (h : i.toNat ≤ j.toNat) (h' : Later a j e) : Later a i e :=
  h'.imp id (fun h' => ⟨by omega, h'.2⟩)
theorem Later.succ {i : USize} (h : i < a.usize) : Later a i (i + 1) := by
  have := toNat_succ h; have := lt_size h; exact .inr (by omega)
theorem Later.next {i e : USize} (h : i < a.usize) (h' : Later a (i + 1) e) : Later a i e :=
  h'.trans (by have := toNat_succ h; omega)
theorem Later.zero (i : USize) : Later a i 0 := .inl rfl

theorem later_hexEnd : ∀ (n : Nat) {i : USize}, Later a i (hexEnd a i (n + 1))
  | 0, i => by
    simp only [hexEnd]
    split
    · next h => split <;> first | exact .succ h | exact .zero _
    · exact .zero _
  | n + 1, i => by
    rw [hexEnd]
    split
    · next h => split <;> first | exact .next h (later_hexEnd n) | exact .zero _
    · exact .zero _
theorem later_escapeEnd (i : USize) : Later a i (escapeEnd a i) := by
  unfold escapeEnd
  split
  · next h =>
    dsimp only; split
    · exact .succ h
    · split <;> first | exact .next h (later_hexEnd 3) | exact .zero _
  · exact .zero _
theorem later_utf8Rest (n : Nat) {i : USize} (lo hi : UInt8) : Later a i (utf8Rest a i lo hi n) := by
  induction n generalizing i lo hi with
  | zero =>
    rw [utf8Rest]; split
    · next h => dsimp only; split <;> first | exact .succ h | exact .zero _
    · exact .zero _
  | succ n ih =>
    rw [utf8Rest]; split
    · next h => dsimp only; split <;> first | exact .next h (ih _ _) | exact .zero _
    · exact .zero _
theorem later_utf8End (i : USize) (b : UInt8) : Later a i (utf8End a i b) := by
  unfold utf8End; split
  · exact later_utf8Rest _ _ _
  · exact .zero _

theorem ite_later {α : Type} {i j e : USize} (hj : i.toNat ≤ j.toNat) (h : Later a j e) (x : α) (f : α) :
    (if i < e then x else f) = if e = 0 then f else x := by
  rcases h with rfl | h
  · simp [USize.not_lt_zero]
  · have : i < e := USize.lt_iff_toNat_lt.2 (by omega)
    simp only [this, ite_true, show e ≠ 0 from fun h0 => by simp [h0] at this, ite_false]

end

/-- Inside a string. The result is the second number of its entry, or 0. -/
def stringEnd (a : @& ByteArray) (i : USize) (esc : Bool) : Nat :=
  let j := plainEnd a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if b = 0x22 then 2 * (j + 1).toNat + esc.toNat
    else if b = 0x5C then
      let k := escapeEnd a (j + 1)
      if i < k then stringEnd a k true else 0
    else if b < 0x20 then 0
    else
      let k := utf8End a (j + 1) b
      if i < k then stringEnd a k esc else 0
  else 0
termination_by a.size - i.toNat
decreasing_by
  all_goals
    have : i.toNat ≤ j.toNat := le_plainEnd a i
    have := lt_size h
    exact Nat.sub_lt_sub_left (by omega) (USize.lt_iff_toNat_lt.1 (by assumption : i < k))

/-- `stringEnd`, as it is compiled: the first 16 bytes are marked at once, without a call of `plainEnd`, since most strings end there.
The byte found is handled here, so that `plainEnd` does not start again from it. `Bool.toNat` would be a call.
Inlined into the loop of the index, it made that loop 1.3 to 1.9 times as slow: the C compiler then no longer compares the 16 bytes at once. -/
@[noinline] def stringEndFast (a : @& ByteArray) (i : USize) (esc : Bool) : Nat :=
  if h : i < a.usize ∧ 16 ≤ a.usize - i then
    let m := mark16 notPlain a i h
    if m = 0 then stringEnd a (i + 16) esc
    else
      let z := i + (lowestBit m.toUInt64).toUSize
      if hz : z < a.usize then
        let b := a.uget z (lt_size hz)
        if b = 0x22 then 2 * (z + 1).toNat + (if esc then 1 else 0)
        else if b = 0x5C then
          let k := escapeEnd a (z + 1)
          if i < k then stringEnd a k true else 0
        else if b < 0x20 then 0
        else
          let k := utf8End a (z + 1) b
          if i < k then stringEnd a k esc else 0
      else stringEnd a z esc
  else stringEnd a i esc

theorem plainEnd_of_le {a : ByteArray} : ∀ (n : Nat) {i j : USize}, j.toNat = i.toNat + n → j.toNat ≤ (plainEnd a i).toNat →
    plainEnd a j = plainEnd a i
  | 0, i, j, e, _ => by rw [show j = i from USize.toNat_inj.1 (by omega)]
  | n + 1, i, j, e, h => by
    have hp : plainEnd a i = if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainEnd a (i + 1) else i else i := by
      rw [plainEnd]
    by_cases hi : i < a.usize
    · by_cases hb : isPlain (a.uget i (lt_size hi))
      · rw [hp, dite_eq_left hi, ite_eq_left hb] at h ⊢
        exact plainEnd_of_le n (by rw [toNat_succ hi]; omega) h
      · rw [hp, dite_eq_left hi, ite_eq_right hb] at h; omega
    · rw [hp, dite_eq_right hi] at h; omega

theorem stringEnd_of_le {a : ByteArray} {i j : USize} (esc : Bool) (h1 : i.toNat ≤ j.toNat) (h2 : j.toNat ≤ (plainEnd a i).toNat) :
    stringEnd a j esc = stringEnd a i esc := by
  have e := plainEnd_of_le (j.toNat - i.toNat) (by omega) h2
  have hj := le_plainEnd a i
  rw [stringEnd.eq_1 a j, stringEnd.eq_1 a i, e]
  dsimp only
  split
  · next h =>
    have hs : (plainEnd a i).toNat ≤ (plainEnd a i + 1).toNat := by rw [toNat_succ h]; omega
    split
    · rfl
    · split
      · rw [ite_later (by omega) (later_escapeEnd _), ite_later (by omega) (later_escapeEnd _)]
      · split
        · rfl
        · rw [ite_later (by omega) (later_utf8End _ _), ite_later (by omega) (later_utf8End _ _)]
  · rfl

@[csimp] theorem stringEnd_fast : @stringEnd = @stringEndFast := by
  funext a i esc
  unfold stringEndFast
  split
  · next h =>
    have e := plainBlocks_eq a i
    rw [plainBlocks, blocks, dite_eq_left h] at e
    dsimp only at e ⊢
    have hi := le_plainEnd a i
    split
    · next hm =>
      rw [ite_eq_left hm] at e
      have e' : plainEnd a (i + 16) = plainEnd a i := by rw [← e, ← plainBlocks, plainBlocks_eq]
      have := le_plainEnd a (i + 16)
      have h16 : (i + 16).toNat = i.toNat + 16 := (toNat_add (m := 16) (by decide) h (n := 16) (by decide)).1
      have := congrArg USize.toNat e'
      exact (stringEnd_of_le esc (by omega) (by omega)).symm
    · next hm =>
      rw [ite_eq_right hm] at e
      split
      · next hz => rw [stringEnd.eq_1, ← e]; dsimp only; rw [dite_eq_left hz]; cases esc <;> rfl
      · exact (stringEnd_of_le esc (by rw [e]; exact hi) (by rw [e]; exact Nat.le_refl _)).symm
  · rfl

-- In C (`c/routines.c`): 32 bytes at a time where the processor has AVX2, UTF-8 included, otherwise 16 plain bytes at a time (byte
-- by byte on processors other than x86-64).
-- The first 16 bytes are still looked at by `stringEndFast` in Lean, which is quicker for short strings than the call; only what comes
-- after goes to the routine (`stringEndWithC`, a copy of `stringEndFast` with `stringEndC` in place of `stringEnd`).
c_routine @[extern "json_lib_string_end"] def stringEndC (a : @& ByteArray) (i : USize) (esc : Bool) : Nat := stringEnd a i esc
c_routine @[noinline] def stringEndWithC (a : @& ByteArray) (i : USize) (esc : Bool) : Nat :=
  if h : i < a.usize ∧ 16 ≤ a.usize - i then
    let m := mark16 notPlain a i h
    if m = 0 then stringEndC a (i + 16) esc
    else
      let z := i + (lowestBit m.toUInt64).toUSize
      if hz : z < a.usize then
        let b := a.uget z (lt_size hz)
        if b = 0x22 then 2 * (z + 1).toNat + (if esc then 1 else 0)
        else if b = 0x5C then
          let k := escapeEnd a (z + 1)
          if i < k then stringEndC a k true else 0
        else if b < 0x20 then 0
        else
          let k := utf8End a (z + 1) b
          if i < k then stringEndC a k esc else 0
      else stringEndC a z esc
  else stringEndC a i esc
c_routine @[csimp] theorem stringEnd_c : @stringEnd = @stringEndWithC := stringEnd_fast

/-! ## Literals -/

/-- The bytes `r`. -/
def literalEnd (a : @& ByteArray) (i : USize) : List UInt8 → USize
  | [] => i
  | x :: r =>
    if h : i < a.usize then if a.uget i (lt_size h) = x then literalEnd a (i + 1) r else 0 else 0

/-- Three bytes, compared at once. -/
@[inline] def threeEnd (a : @& ByteArray) (i : USize) (x y z : UInt8) : USize :=
  if h : i < a.usize ∧ 3 ≤ a.usize - i then
    have at3 := add_lt_size (m := 3) (by decide) h
    if (a.uget i (lt_size h.1) ^^^ x) ||| (a.uget (i + 1) (at3 1 (by decide)) ^^^ y) ||| (a.uget (i + 2) (at3 2 (by decide)) ^^^ z) = 0
    then i + 3 else 0
  else 0

theorem threeEnd_eq (a : ByteArray) (i : USize) (x y z : UInt8) : threeEnd a i x y z = literalEnd a i [x, y, z] := by
  have e2 : i + 1 + 1 = i + 2 := by rw [USize.add_assoc]; exact congrArg _ (USize.ofNat_add 1 1).symm
  have e3 : i + 2 + 1 = i + 3 := by rw [USize.add_assoc]; exact congrArg _ (USize.ofNat_add 2 1).symm
  have s {k : USize} (h : k < a.usize) : k.toNat < a.usize.toNat ∧ (k + 1).toNat = k.toNat + 1 := ⟨USize.lt_iff_toNat_lt.1 h, toNat_succ h⟩
  symm
  unfold threeEnd
  simp only [literalEnd, UInt8.or_eq_zero_iff, UInt8.xor_eq_zero_iff, e2, e3]
  by_cases h : i < a.usize ∧ 3 ≤ a.usize - i
  · rw [dite_eq_left h]
    have h3 := toNat_add (m := 3) (n := 3) (by decide) h (Nat.le_refl _)
    have h1 : i + 1 < a.usize := USize.lt_iff_toNat_lt.2 (by have := s h.1; omega)
    have h2 : i + 2 < a.usize := USize.lt_iff_toNat_lt.2 (by have := s h.1; have := s h1; rw [e2] at this; omega)
    simp only [h.1, h1, h2, dite_true]
    repeat' split
    all_goals simp_all
  · rw [dite_eq_right h]
    repeat' split
    all_goals first | rfl | skip
    rename_i h0 _ h1 _ h2 _
    refine absurd ⟨h0, ?_⟩ h
    have hi := s h0; have h1 := s h1; have h2 := s h2
    rw [e2] at h1
    rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le _ _ (USize.le_of_lt h0)]
    have : (3 : USize).toNat = 3 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
    omega

/-- `literalEnd`, as it is compiled. -/
@[inline] def literalEndFast (a : @& ByteArray) (i : USize) : List UInt8 → USize
  | [x, y, z] => threeEnd a i x y z
  | [w, x, y, z] => if h : i < a.usize then if a.uget i (lt_size h) = w then threeEnd a (i + 1) x y z else 0 else 0
  | r => literalEnd a i r

@[csimp] theorem literalEnd_fast : @literalEnd = @literalEndFast := by
  funext a i r
  unfold literalEndFast
  split <;> simp only [threeEnd_eq]
  rw [literalEnd]

/-! ## Entries in words -/

/-- The entry of a number or literal from `i` to `e`. -/
@[inline] def scalarEntry (i e k : USize) : Nat :=
  if i < 0x4000000000 ∧ e - i < 0x400000 then let r : USize := e - i; let f : USize := 8 * i + k; (f + r <<< 41).toNat
  else packLarge (8 * i.toNat + k.toNat) (e.toNat - i.toNat)

/-- The entry of a string from `i` to `e`, where `v = 2 * e + esc`. -/
@[inline] def stringEntry (i e : USize) (v : Nat) : Nat :=
  if i < 0x4000000000 ∧ e - i < 0x200000 then
    let r : USize := 2 * (e - i) + (v % 2).toUSize
    let f : USize := 8 * i + 1
    (f + r <<< 41).toNat
  else packLarge (8 * i.toNat + kString) (v - 2 * i.toNat)

/-- The entry of an array or object that is still open. -/
@[inline] def openEntry (i k : USize) : Nat :=
  if i < 0x4000000000 then (8 * i + k).toNat else packLarge (8 * i.toNat + k.toNat) 0

/-! ## The text -/

/-- What is expected at a position, whitespace aside. -/
inductive Mode where
  | value | after | name

/-- What `go` comes to. -/
inductive Indexed where
  /-- the text is JSON, with this index -/
  | complete (index : Array Nat)
  /-- The text is not JSON. Up to the position `i` all is right; from there the machine has to say what is wrong. `index` is
  its index at `i`, with one number for each entry. `stack` holds the arrays and objects that are open, each by the number of
  entries before it, and `mode` says what is expected there. -/
  | stopped (mode : Mode) (i : USize) (index : Array Nat) (stack : Stack)

/-- From token to token. All calls are tail calls; `st` holds the open arrays and objects. Where a token is wrong, the index is
returned as it was before the token. So nothing is pushed before the token is known to be right: if the old index were still
needed after `push`, Lean would copy it. -/
def go (a : @& ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) : Indexed :=
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    match m with
    | .value =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then go a .after e (t.push (stringEntry j e v)) st else .stopped .value j t st
      else if b = 0x5B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 2)
          if a.uget k (lt_size h') = 0x5D then go a .after (k + 1) (let n := t.size - o; setRest t o n) st
          else go a .value k t (.array o st)
        else .stopped .value j t st
      else if b = 0x7B then
        let k := skipWs a (j + 1)
        if h' : k < a.usize then
          let o := t.size
          let t := t.push (openEntry j 3)
          if a.uget k (lt_size h') = 0x7D then go a .after (k + 1) (let n := t.size - o; setRest t o n) st
          else go a .name k t (.object o st)
        else .stopped .value j t st
      else if b = 0x2D ∨ isDigit b then
        let e := integerEnd a (if b = 0x2D then j + 1 else j)
        if i < e then go a .after e (t.push (scalarEntry j e 0)) st else .stopped .value j t st
      else if b = 0x6E then
        let e := literalEnd a (j + 1) [0x75, 0x6C, 0x6C]
        if i < e then go a .after e (t.push (scalarEntry j e 4)) st else .stopped .value j t st
      else if b = 0x74 then
        let e := literalEnd a (j + 1) [0x72, 0x75, 0x65]
        if i < e then go a .after e (t.push (scalarEntry j e 5)) st else .stopped .value j t st
      else if b = 0x66 then
        let e := literalEnd a (j + 1) [0x61, 0x6C, 0x73, 0x65]
        if i < e then go a .after e (t.push (scalarEntry j e 6)) st else .stopped .value j t st
      else .stopped .value j t st
    | .name =>
      if b = 0x22 then
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e then
          let c := skipWs a e
          if h' : c < a.usize then
            if a.uget c (lt_size h') = 0x3A then
              go a .value (c + 1) (t.push (stringEntry j e v)) st
            else .stopped .name j t st
          else .stopped .name j t st
        else .stopped .name j t st
      else .stopped .name j t st
    | .after =>
      match st with
      | .nil => .stopped .after j t .nil
      | .array o st' =>
        if b = 0x2C then go a .value (j + 1) t (.array o st')
        else if b = 0x5D then go a .after (j + 1) (let n := t.size - o; setRest t o n) st'
        else .stopped .after j t (.array o st')
      | .object o st' =>
        if b = 0x2C then go a .name (j + 1) t (.object o st')
        else if b = 0x7D then go a .after (j + 1) (let n := t.size - o; setRest t o n) st'
        else .stopped .after j t (.object o st')
  else
    match m, st with
    | .after, .nil => .complete t
    | m, st => .stopped m j t st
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

/-- The same array, copied if it is so small for a text of `n` bytes that most of the space reserved for it is unused. -/
@[inline] def tight (n : Nat) (t : Array Nat) : Array Nat := if 16 * t.size < n then t.extract else t

@[simp] theorem tight_eq (n : Nat) (t : Array Nat) : tight n t = t := by
  unfold tight; split
  · exact Array.extract_size
  · rfl

/-- For how many numbers space is reserved at first, for a text of `n` bytes. In a short text one number for eight bytes, and the
array grows if there are more; many short documents may be kept. In a long text the most that can be needed: the array never
grows, and space that is not used costs nothing, since the operating system provides it at the first use. -/
@[inline] def reserved (n : Nat) : Nat := if n < 1048576 then n / 8 + 1 else n + 2

/-- The indexer reads `a`. -/
def indexText (a : @& ByteArray) : Indexed :=
  match go a .value 0 (Array.mkEmpty (reserved a.size)) .nil with
  | .complete t => .complete (tight a.size t)
  | o => o

/-! `indexFrom` is `go` from a point between two tokens, as `indexText` ends: where the routine in C stops (`c/routines.c`), at a
token that is not right or whose entry would not fit in a word, `go` takes over with the index and the open arrays and objects up to
there. A string of 2^21 bytes or more is not scanned again: the routine makes its entry with `stringEntryOf`, and `go` goes on after
it. -/

c_routine @[export json_lib_string_entry] def stringEntryOf (j e v : USize) : Nat := stringEntry j e v.toNat

c_routine @[export json_lib_index_from] def indexFrom (a : ByteArray) (m : Mode) (i : USize) (t : Array Nat) (st : Stack) :
    Indexed :=
  match go a m i t st with
  | .complete t => .complete (tight a.size t)
  | o => o

-- In C (`c/routines.c`): `go` token after token, with the ends of strings, whitespace and digits found 32 or 16 bytes at a time; for
-- a text that is not JSON, or whose entries would not fit in a word, `go` goes on from there (`indexFrom`).
c_routine @[extern "json_lib_index_text"] def indexTextC (a : @& ByteArray) : Indexed := indexText a
c_routine @[csimp] theorem indexText_c : @indexText = @indexTextC := rfl

/-- The index of `a`, or `none` if `a` is not JSON. -/
def index (a : @& ByteArray) : Option (Array Nat) :=
  match indexText a with
  | .complete t => some t
  | .stopped .. => none

end JsonLib.Internal
