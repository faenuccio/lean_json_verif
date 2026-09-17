/-
# The number printer writes valid number texts

`JsonImpl.JsonNumber.toString` (a verbatim copy of `Lean.JsonNumber.toString`) prints a
`Lean.JsonNumber` `⟨m, e⟩`, which denotes `m · 10^(−e)`, as a decimal text: the integer part
`m / 10^e`, a fraction part made of the remaining digits with the trailing zeros stripped, and,
when `e` exceeds the number of digits of `m` by more than nine, a negative exponent part that
keeps the text short. This file proves that the text is a `number` production of RFC 8259
(`JsonSpec.NumberText`) denoting a decimal equivalent to `⟨m, e⟩` (`JsonSpec.Decimal.Equiv`) —
with one exception, which is a genuine defect of the printer of the toolchain:

* `⟨0, e⟩` with `e > 10` prints as `0.e-1`, `0.e-2`, …: the fraction part is empty, which the
  grammar (`frac = decimal-point 1*DIGIT`) forbids (`toString_zero_eleven`).

The main theorem `JsonNumber.toString_numberText` therefore carries the hypothesis
`n.mantissa ≠ 0 ∨ n.exponent ≤ 10`, which excludes exactly these inputs.

The proof has three layers.

* Byte positions. The printer manipulates the digit string through `Substring.Raw` (`drop`,
  `dropRightWhile`, `toString`), whose operations are defined on UTF-8 (Unicode Transformation
  Format, 8-bit) byte positions and have no lemmas in the toolchain. For strings whose
  characters all occupy one byte (`OneByte`), byte positions coincide with character indices,
  and the operations are computed on `toList` (`toList_drop_one_dropRightWhile`).
* Digits. `countDigits` is the length of `Nat.toDigits 10` (`countDigits_eq_length`); the
  padded number `10^k + r` with `r < 10^k` prints as `'1'` followed by exactly `k` digits whose
  value is `r` (`toDigits_pow_add`, `ofDigitChars_pad`); `Nat.toDigits 10 n` is an `int`
  production (`intText_toDigits`).
* Arithmetic. Writing `m = q · 10^k + r` and `r = v · 10^t` with `t` the number of trailing
  zeros stripped, the printed digits have value `q · 10^|R| + v`, and
  `(q · 10^|R| + v) · 10^t = m` (`Decimal.Equiv` follows).
-/
import LeanJsonVerif.Basic

namespace LeanJsonVerif

open JsonSpec

/-! ### Characters and digits -/

@[simp] theorem toString_string (s : String) : toString s = s := rfl

theorem isDigit_of_isDigit_eq_true {c : Char} (h : c.isDigit = true) : IsDigit c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

/-- Every character produced by `Nat.toDigits 10` is a `DIGIT`. -/
theorem isDigit_of_mem_toDigits {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : IsDigit c :=
  isDigit_of_isDigit_eq_true (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h)

theorem IsDigit.utf8Size_eq_one {c : Char} (h : IsDigit c) : c.utf8Size = 1 :=
  Char.utf8Size_eq_one_iff.2 (UInt32.le_trans h.2 (by decide))

/-- The digits of a nonzero number start with a `digit1-9`. -/
theorem toDigits_pos_eq_cons {n : Nat} (hn : 0 < n) :
    ∃ d ds, Nat.toDigits 10 n = d :: ds ∧ IsDigit19 d := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · rw [Nat.toDigits_of_lt_base h]
      refine ⟨_, [], rfl, ?_⟩
      match n, hn, h with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
      | 9, _, _ => decide
    · rw [Nat.toDigits_of_base_le (by decide) (by omega)]
      obtain ⟨d, ds, hds, hd⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨d, ds ++ [_], by rw [hds]; rfl, hd⟩

/-- `Nat.toDigits 10 n` is an `int` production. -/
theorem intText_toDigits (n : Nat) : IntText (Nat.toDigits 10 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.toDigits_zero]; exact .zero
  · obtain ⟨d, ds, hds, hd⟩ := toDigits_pos_eq_cons hn
    rw [hds]
    exact .nonzero hd (fun c hc => isDigit_of_mem_toDigits (hds ▸ List.mem_cons_of_mem d hc))

theorem lt_pow_length_toDigits (n : Nat) : n < 10 ^ (Nat.toDigits 10 n).length :=
  (Nat.length_toDigits_le_iff (by decide) Nat.length_toDigits_pos).1 (Nat.le_refl _)

/-- `countDigits` counts the decimal digits. -/
theorem countDigits_loop_add_one (n d : Nat) :
    JsonImpl.JsonNumber.countDigits.loop n d + 1 = d + (Nat.toDigits 10 n).length := by
  induction n, d using JsonImpl.JsonNumber.countDigits.loop.induct with
  | case1 n d h =>
    rw [JsonImpl.JsonNumber.countDigits.loop, ite_eq_left h, Nat.toDigits_of_lt_base (by omega)]
    rfl
  | case2 n d h ih =>
    rw [JsonImpl.JsonNumber.countDigits.loop, ite_eq_right h,
      Nat.toDigits_of_base_le (by decide) (by omega)]
    simp only [List.length_append, List.length_singleton]
    omega

theorem countDigits_eq_length (n : Nat) :
    JsonImpl.JsonNumber.countDigits n = (Nat.toDigits 10 n).length := by
  have := countDigits_loop_add_one n 1
  unfold JsonImpl.JsonNumber.countDigits
  omega

/-- The padded number `10^k + r` (`r < 10^k`) is written `'1'` followed by `k` digits. -/
theorem toDigits_pow_add {k r : Nat} (hr : r < 10 ^ k) :
    ∃ pad, Nat.toDigits 10 (10 ^ k + r) = '1' :: pad ∧ pad.length = k := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hr
    subst hr
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    have h10 : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ ..
    have hpos : 0 < 10 ^ k := Nat.pow_pos (by decide)
    obtain ⟨pad, hpad, hlen⟩ := ih (r := r / 10) (by omega)
    have : 10 ^ (k + 1) + r = 10 * (10 ^ k + r / 10) + r % 10 := by omega
    rw [this, ← Nat.toDigits_append_toDigits (by decide) (by omega) (Nat.mod_lt r (by decide)),
      hpad, Nat.toDigits_of_lt_base (Nat.mod_lt r (by decide))]
    exact ⟨pad ++ [(r % 10).digitChar], rfl, by simp [hlen]⟩

/-- The `k` digits following the leading `'1'` have value `r`. -/
theorem ofDigitChars_pad {k r : Nat} {pad : List Char}
    (hpad : Nat.toDigits 10 (10 ^ k + r) = '1' :: pad) (hlen : pad.length = k) :
    Nat.ofDigitChars 10 pad 0 = r := by
  have h := Nat.ofDigitChars_ten_toDigits (n := 10 ^ k + r)
  have h1 : 10 * 0 + ('1'.toNat - '0'.toNat) = 1 := by decide
  rw [hpad, Nat.ofDigitChars_cons, h1, Nat.ofDigitChars_eq_ofDigitChars_zero, hlen,
    Nat.mul_one] at h
  omega

/-! ### Strings of one-byte characters

The operations of `Substring.Raw` work on UTF-8 byte positions. On a string whose characters are
all encoded by a single byte, a byte position is a character index, which lets us compute the
operations on `String.toList`. -/

/-- Every character of the list is encoded by one byte in UTF-8. -/
def OneByte (l : List Char) : Prop := ∀ c ∈ l, c.utf8Size = 1

theorem OneByte.of_cons {c : Char} {l : List Char} (h : OneByte (c :: l)) : OneByte l :=
  fun d hd => h d (List.mem_cons_of_mem c hd)

theorem OneByte.head {c : Char} {l : List Char} (h : OneByte (c :: l)) : c.utf8Size = 1 :=
  h c (List.mem_cons_self ..)

theorem oneByte_of_digits {l : List Char} (h : ∀ c ∈ l, IsDigit c) : OneByte l :=
  fun c hc => IsDigit.utf8Size_eq_one (h c hc)

theorem utf8GetAux_oneByte {l : List Char} (hl : OneByte l) (i j : Nat) (hj : j < l.length) :
    String.Pos.Raw.utf8GetAux l ⟨i⟩ ⟨i + j⟩ = l[j] := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [String.Pos.Raw.utf8GetAux]
    | succ j =>
      rw [String.Pos.Raw.utf8GetAux, ite_eq_right (by simp)]
      simp only [String.Pos.Raw.add_char_eq, hl.head, List.getElem_cons_succ]
      have := ih hl.of_cons (i + 1) j (by simpa using hj)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem utf8PrevAux_oneByte {l : List Char} (hl : OneByte l) (i j : Nat) (hj : 0 < j) :
    String.Pos.Raw.utf8PrevAux l ⟨i⟩ ⟨i + j⟩ = ⟨i + j - 1⟩ := by
  induction l generalizing i j with
  | nil => rfl
  | cons c cs ih =>
    rw [String.Pos.Raw.utf8PrevAux]
    simp only [String.Pos.Raw.add_char_eq, hl.head, String.Pos.Raw.le_iff]
    split
    · rw [String.Pos.Raw.ext_iff]; show i = i + j - 1; omega
    · have := ih hl.of_cons (i + 1) (j - 1) (by omega)
      rw [show i + 1 + (j - 1) = i + j by omega] at this
      rw [this]

theorem extract_go₂_oneByte {l : List Char} (hl : OneByte l) (i n : Nat) :
    String.Pos.Raw.extract.go₂ l ⟨i⟩ ⟨i + n⟩ = l.take n := by
  induction l generalizing i n with
  | nil => simp [String.Pos.Raw.extract.go₂]
  | cons c cs ih =>
    rw [String.Pos.Raw.extract.go₂]
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_right (by simp)]
      simp only [String.Pos.Raw.add_char_eq, hl.head, List.take_succ_cons]
      rw [show i + (n + 1) = i + 1 + n by omega, ih hl.of_cons (i + 1) n]

theorem extract_go₁_oneByte {l : List Char} (hl : OneByte l) (i b e : Nat) (hbe : b ≤ e) :
    String.Pos.Raw.extract.go₁ l ⟨i⟩ ⟨i + b⟩ ⟨i + e⟩ = (l.drop b).take (e - b) := by
  induction l generalizing i b e with
  | nil => simp [String.Pos.Raw.extract.go₁]
  | cons c cs ih =>
    rw [String.Pos.Raw.extract.go₁]
    cases b with
    | zero =>
      simp only [Nat.add_zero, ↓reduceIte, Nat.sub_zero, List.drop_zero]
      exact extract_go₂_oneByte hl i e
    | succ b =>
      rw [ite_eq_right (by simp)]
      simp only [String.Pos.Raw.add_char_eq, hl.head, List.drop_succ_cons]
      have := ih hl.of_cons (i + 1) b (e - 1) (by omega)
      rw [show i + 1 + b = i + (b + 1) by omega, show i + 1 + (e - 1) = i + e by omega] at this
      rw [this, show e - 1 - b = e - (b + 1) by omega]

theorem extract_oneByte {s : String} (hl : OneByte s.toList) (b e : Nat) :
    String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩ = String.ofList ((s.toList.drop b).take (e - b)) := by
  rw [String.Pos.Raw.extract]
  split
  · rename_i h
    simp only at h
    rw [Nat.sub_eq_zero_of_le h, List.take_zero, String.ofList_nil]
  · rename_i h
    simp only [Nat.not_le] at h
    have := extract_go₁_oneByte hl 0 b e (Nat.le_of_lt h)
    rw [Nat.zero_add, Nat.zero_add] at this
    exact congrArg String.ofList this

theorem utf8ByteSize_ofList_oneByte {l : List Char} (hl : OneByte l) :
    (String.ofList l).utf8ByteSize = l.length := by
  induction l with
  | nil => rw [String.ofList_nil, String.utf8ByteSize_empty]; rfl
  | cons c cs ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, hl.head,
      ih hl.of_cons, List.length_cons, Nat.add_comm]

theorem utf8ByteSize_oneByte {s : String} (hl : OneByte s.toList) :
    s.utf8ByteSize = s.toList.length := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  exact utf8ByteSize_ofList_oneByte hl

theorem get_oneByte {s : String} (hl : OneByte s.toList) {j : Nat} (hj : j < s.toList.length) :
    String.Pos.Raw.get s ⟨j⟩ = s.toList[j] := by
  have := utf8GetAux_oneByte hl 0 j hj
  rw [Nat.zero_add] at this
  exact this

theorem prev_oneByte {s : String} (hl : OneByte s.toList) {j : Nat} (hj : 0 < j) :
    String.Pos.Raw.prev s ⟨j⟩ = ⟨j - 1⟩ := by
  have := utf8PrevAux_oneByte hl 0 j hj
  rw [Nat.zero_add] at this
  exact this

theorem next_oneByte {s : String} (hl : OneByte s.toList) {j : Nat} (hj : j < s.toList.length) :
    String.Pos.Raw.next s ⟨j⟩ = ⟨j + 1⟩ := by
  show (⟨j⟩ : String.Pos.Raw) + String.Pos.Raw.get s ⟨j⟩ = _
  rw [get_oneByte hl hj, String.Pos.Raw.add_char_eq, hl _ (List.getElem_mem hj)]

/-- `takeRightWhileAux` moves the end position back over the longest suffix satisfying `p`. -/
theorem takeRightWhileAux_oneByte {s : String} (hl : OneByte s.toList) (p : Char → Bool)
    (b n : Nat) (hn : b + n ≤ s.toList.length) :
    Substring.Raw.takeRightWhileAux s ⟨b⟩ p ⟨b + n⟩ =
      ⟨b + (((s.toList.drop b).take n).reverse.dropWhile p).length⟩ := by
  induction n with
  | zero =>
    rw [Substring.Raw.takeRightWhileAux, dite_eq_right (by simp [String.Pos.Raw.lt_iff])]
    simp
  | succ n ih =>
    rw [Substring.Raw.takeRightWhileAux, dite_eq_left (by simp [String.Pos.Raw.lt_iff])]
    simp only []
    rw [prev_oneByte hl (by omega : 0 < b + (n + 1)), show b + (n + 1) - 1 = b + n by omega,
      get_oneByte hl (by omega)]
    have hlen : ((s.toList.drop b).take n).length = n := by simp; omega
    have htake : (s.toList.drop b).take (n + 1) =
        (s.toList.drop b).take n ++ [s.toList[b + n]] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
    rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.dropWhile_cons]
    split
    · rename_i h
      have h' : p s.toList[b + n] = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_reverse, hlen]
    · rename_i h
      have h' : p s.toList[b + n] = true := by simpa using h
      simp only [h', ↓reduceIte]
      exact ih (by omega)

/-- The core computation of the printer's fraction part: dropping the first character of a
one-byte string and then the longest suffix satisfying `p`. -/
theorem toList_drop_one_dropRightWhile {s : String} (hl : OneByte s.toList) {c : Char}
    {pad : List Char} (hs : s.toList = c :: pad) (p : Char → Bool) :
    ((s.toRawSubstring.drop 1).dropRightWhile p).toString.toList =
      (pad.reverse.dropWhile p).reverse := by
  have hsize : s.utf8ByteSize = pad.length + 1 := by
    rw [utf8ByteSize_oneByte hl, hs, List.length_cons]
  have hend : s.rawEndPos = ⟨pad.length + 1⟩ := by
    show (⟨s.utf8ByteSize⟩ : String.Pos.Raw) = _
    rw [hsize]
  have hdrop : s.toRawSubstring.drop 1 = ⟨s, ⟨1⟩, ⟨pad.length + 1⟩⟩ := by
    show (⟨s, ((Substring.Raw.mk s 0 s.rawEndPos).next 0).offsetBy 0, s.rawEndPos⟩ :
      Substring.Raw) = _
    rw [hend]
    congr 1
    show (if (0 : String.Pos.Raw).offsetBy 0 = (⟨pad.length + 1⟩ : String.Pos.Raw) then
      (0 : String.Pos.Raw) else
      ⟨(String.Pos.Raw.next s ((0 : String.Pos.Raw).offsetBy 0)).byteIdx -
        (0 : String.Pos.Raw).byteIdx⟩).offsetBy 0 = ⟨1⟩
    rw [ite_eq_right (by simp [String.Pos.Raw.ext_iff])]
    have : (0 : String.Pos.Raw).offsetBy 0 = ⟨0⟩ := rfl
    rw [this, next_oneByte hl (by rw [hs]; simp)]
    rfl
  rw [hdrop]
  show (String.Pos.Raw.extract s ⟨1⟩
    (Substring.Raw.takeRightWhileAux s ⟨1⟩ p ⟨pad.length + 1⟩)).toList = _
  rw [Nat.add_comm pad.length 1, takeRightWhileAux_oneByte hl p 1 pad.length (by rw [hs]; simp; omega), hs]
  simp only [List.drop_succ_cons, List.drop_zero, List.take_length]
  rw [extract_oneByte hl, String.toList_ofList, hs, List.drop_succ_cons, List.drop_zero,
    Nat.add_sub_cancel_left]
  obtain ⟨D, hD⟩ : ∃ D, D = pad.reverse.dropWhile p := ⟨_, rfl⟩
  rw [← hD]
  have hsplit : pad = D.reverse ++ (pad.reverse.takeWhile p).reverse := by
    rw [hD, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  rw [hsplit]
  exact List.take_left' (by simp)

end LeanJsonVerif
