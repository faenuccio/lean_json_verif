/-
# The number printer writes valid number texts

`JsonLib.JsonNumber.toString` prints a `JsonLib.JsonNumber` `⟨m, e⟩`, which denotes `m · 10^(−e)`, as a decimal text: the integer part
`m / 10^e`, a fraction part made of the remaining digits with the trailing zeros stripped, and,
when `e` exceeds the number of digits of `m` by more than nine, a negative exponent part that
keeps the text short. This file proves that the text is a `number` production of RFC 8259
(`JsonGrammar.NumberText`) denoting a decimal equivalent to `⟨m, e⟩` (`JsonGrammar.Decimal.Equiv`) —
with one exception, which is a genuine defect of the printer, inherited from Lean core:

* `⟨0, e⟩` with `e > 10` prints as `0.e-1`, `0.e-2`, …: the fraction part is empty, which the
  grammar (`frac = decimal-point 1*DIGIT`) forbids (`toString_zero_eleven`,
  `toString_zero_of_ten_lt`, `toString_zero_not_numberText`).

The main theorem `JsonNumber.toString_numberText` therefore carries the hypothesis
`n.mantissa ≠ 0 ∨ n.exponent ≤ 10`, which excludes exactly these inputs. Its corollaries
`JsonNumber.toString_head` (the text starts with `-` or a digit) and `JsonNumber.mem_toString`
(the text contains neither whitespace nor `,`, `]`, `}`) are what the printer of values needs to
place a number in context.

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
module

public import JsonVerif.Basic
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr
import all Init.Data.String.Substring
import all Init.Data.Int.Repr

@[expose] public section

namespace JsonVerif

open JsonGrammar

/-! `countDigits` and its inner loop, under their short names. -/
open JsonLib.JsonNumber (countDigits countDigits.loop)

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
    countDigits.loop n d + 1 = d + (Nat.toDigits 10 n).length := by
  -- `countDigits.loop` is private to `JsonLib.Basic`, so its induction principle is not
  -- available here; strong induction on `n` with its unfolding equation takes its place.
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    rw [countDigits.loop.eq_def]
    by_cases h : n ≤ 9
    · rw [ite_eq_left h, Nat.toDigits_of_lt_base (by omega)]
      rfl
    · rw [ite_eq_right h, Nat.toDigits_of_base_le (by decide) (by omega)]
      simp only [List.length_append, List.length_singleton]
      have := ih (n / 10) (by omega) (d + 1)
      omega

theorem countDigits_eq_length (n : Nat) :
    countDigits n = (Nat.toDigits 10 n).length := by
  have := countDigits_loop_add_one n 1
  unfold countDigits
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

/-! ### The pieces of the text -/

/-- The sign written by the printer. -/
theorem toList_sign (m : Int) :
    (if m ≥ 0 then "" else "-").toList = if decide (m < 0) then ['-'] else [] := by
  by_cases h : m ≥ 0 <;> simp [h]

/-- `Int.repr` writes an optional minus sign followed by the digits of the absolute value. -/
theorem toList_int_repr (m : Int) :
    m.repr.toList = (if decide (m < 0) then ['-'] else []) ++ Nat.toDigits 10 m.natAbs := by
  cases m with
  | ofNat a => simp [Int.repr, Nat.toList_repr]
  | negSucc a => simp [Int.repr, String.toList_append, Nat.toList_repr]

/-- The exponent part written by the printer (the exponent is never positive). -/
theorem toList_exp (X : Int) (hX : X ≤ 0) :
    (if X = 0 then "" else "e" ++ X.repr).toList =
      if X = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 (-X).toNat := by
  by_cases h : X = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, Int.repr_eq_ite, ite_eq_right (by omega)]
    simp [String.toList_append, Nat.toList_repr]

/-- Stripping the trailing zeros of a digit list: the list is the stripped list followed by
zeros, and the value is unchanged up to the power of ten. -/
theorem strip_zeros (pad : List Char) :
    ∃ t, pad = (pad.reverse.dropWhile (fun c => decide (c = '0'))).reverse ++
      List.replicate t '0' := by
  refine ⟨(pad.reverse.takeWhile (fun c => decide (c = '0'))).length, ?_⟩
  have hT : (pad.reverse.takeWhile (fun c => decide (c = '0'))).reverse =
      List.replicate (pad.reverse.takeWhile (fun c => decide (c = '0'))).length '0' := by
    rw [List.eq_replicate_iff, List.length_reverse]
    refine ⟨rfl, fun b hb => ?_⟩
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun c => decide (c = '0'))
      (l := pad.reverse)) b (List.mem_reverse.1 hb)
    simpa using this
  rw [← hT, ← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

/-- The equivalence behind the printer: if `N · 10^t = |m|` then `±N · 10^(−s)` with
`s + t = e` denotes `m · 10^(−e)`. -/
theorem equiv_of_natAbs (m : Int) (N t s e : Nat) (hN : N * 10 ^ t = m.natAbs)
    (hs : s + t = e) :
    Decimal.Equiv ⟨if decide (m < 0) then -(N : Int) else N, s⟩ ⟨m, e⟩ := by
  subst hs
  have hcast : (N : Int) * 10 ^ t = (m.natAbs : Int) := by
    rw [← hN]; push_cast; rfl
  have hpow : (10 : Int) ^ (s + t) = 10 ^ t * 10 ^ s := by
    have := congrArg (fun n : Nat => (n : Int)) (Nat.pow_add 10 s t)
    push_cast at this
    rw [this, Int.mul_comm]
  unfold Decimal.Equiv
  simp only []
  rw [hpow]
  by_cases h : m < 0
  · rw [decide_eq_true h]
    simp only [↓reduceIte]
    rw [Int.neg_mul, ← Int.mul_assoc, hcast, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h),
      Int.neg_mul, Int.neg_neg]
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Int.mul_assoc, hcast, Int.natAbs_of_nonneg (Int.not_lt.1 h)]

/-- The fraction limit of the main theorem: the fraction is part of the text. -/
theorem within_length {s : String} {pre frac post : List Char} {c : Char}
    (h : s.toList = pre ++ c :: frac ++ post) : Limits.within (some s.length) frac.length := by
  rw [Limits.within_some, ← String.length_toList, h]
  simp only [List.length_append, List.length_cons]
  omega

/-- A text made of an optional minus sign and an `int`, denoting `±q`. -/
theorem numberText_int (m : Int) (e q : Nat) (hq : q * 10 ^ e = m.natAbs) (s : String)
    (hs : s.toList = (if decide (m < 0) then ['-'] else []) ++ Nat.toDigits 10 q) :
    ∃ d, NumberText ⟨some 0, some s.length⟩ s.toList d ∧ Decimal.Equiv d ⟨m, e⟩ := by
  refine ⟨Decimal.ofParts (decide (m < 0)) (Nat.toDigits 10 q) [] 0, ?_, ?_⟩
  · have h := NumberText.mk (L := ⟨some 0, some s.length⟩) (decide (m < 0)) (Nat.toDigits 10 q)
      [] [] [] 0 (intText_toDigits q) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (Limits.within_some.2 (Nat.zero_le _)) (fun _ => Limits.within_some.2 (Nat.le_refl _))
    simp only [List.append_nil] at h
    rwa [hs]
  · unfold Decimal.ofParts digitsVal
    simp only [List.append_nil, Nat.ofDigitChars_ten_toDigits, Int.le_refl, ↓reduceIte,
      List.length_nil, Int.neg_zero, Int.toNat_zero, Nat.add_zero]
    exact equiv_of_natAbs m q e 0 e hq (Nat.zero_add e)

/-- A text made of an optional minus sign, the `int` `|m| / 10^k`, the fraction made of the
remaining `k` digits with the trailing zeros stripped, and the optional exponent `X ≤ 0`, with
`k + |X| = e`; the fraction is nonempty because `|m| % 10^k ≠ 0`. -/
theorem numberText_frac (m : Int) (e k : Nat) (X : Int) (hX : X ≤ 0) (hk : k + X.natAbs = e)
    (hr : m.natAbs % 10 ^ k ≠ 0) (s : String)
    (hs : s.toList = (if decide (m < 0) then ['-'] else []) ++
      Nat.toDigits 10 (m.natAbs / 10 ^ k) ++
      '.' :: (((10 ^ k + m.natAbs % 10 ^ k).repr.toRawSubstring.drop 1).dropRightWhile
        (fun c => decide (c = '0'))).toString.toList ++
      (if X = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 (-X).toNat)) :
    ∃ d, NumberText ⟨some 0, some s.length⟩ s.toList d ∧ Decimal.Equiv d ⟨m, e⟩ := by
  -- the padded remainder and its digits
  have hpos : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have hlt : m.natAbs % 10 ^ k < 10 ^ k := Nat.mod_lt _ hpos
  obtain ⟨pad, hpad, hlen⟩ := toDigits_pow_add hlt
  have hval : Nat.ofDigitChars 10 pad 0 = m.natAbs % 10 ^ k := ofDigitChars_pad hpad hlen
  have hpadDigits : ∀ c ∈ pad, IsDigit c := fun c hc =>
    isDigit_of_mem_toDigits (hpad ▸ List.mem_cons_of_mem _ hc)
  -- the fraction part
  have hright : (((10 ^ k + m.natAbs % 10 ^ k).repr.toRawSubstring.drop 1).dropRightWhile
      (fun c => decide (c = '0'))).toString.toList =
      (pad.reverse.dropWhile (fun c => decide (c = '0'))).reverse := by
    refine toList_drop_one_dropRightWhile ?_ (c := '1') (by rw [Nat.toList_repr, hpad]) _
    rw [Nat.toList_repr, hpad]
    exact oneByte_of_digits (fun c hc => isDigit_of_mem_toDigits (hpad ▸ hc))
  obtain ⟨t, hsplit⟩ := strip_zeros pad
  rw [hright] at hs
  generalize hR : (pad.reverse.dropWhile (fun c => decide (c = '0'))).reverse = R at hs hsplit
  have hRdigits : ∀ c ∈ R, IsDigit c := fun c hc =>
    hpadDigits c (hsplit ▸ List.mem_append_left _ hc)
  have hRval : Nat.ofDigitChars 10 pad 0 = 10 ^ t * Nat.ofDigitChars 10 R 0 := by
    rw [hsplit, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero]
  have hRne : R ≠ [] := by
    rintro rfl
    rw [hsplit, List.nil_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero] at hval
    exact hr hval.symm
  have hRlen : R.length + t = k := by
    rw [← hlen, hsplit]; simp
  -- the value of the digits
  have hN : (10 ^ R.length * (m.natAbs / 10 ^ k) + Nat.ofDigitChars 10 R 0) * 10 ^ t =
      m.natAbs := by
    calc (10 ^ R.length * (m.natAbs / 10 ^ k) + Nat.ofDigitChars 10 R 0) * 10 ^ t
        = 10 ^ R.length * 10 ^ t * (m.natAbs / 10 ^ k) + 10 ^ t * Nat.ofDigitChars 10 R 0 := by
          rw [Nat.add_mul]; ac_rfl
      _ = 10 ^ k * (m.natAbs / 10 ^ k) + m.natAbs % 10 ^ k := by
          rw [← Nat.pow_add, hRlen, ← hRval, hval]
      _ = m.natAbs := Nat.div_add_mod _ _
  -- the exponent part
  have hXv : -(digitsVal (Nat.toDigits 10 (-X).toNat) : Int) = X := by
    unfold digitsVal; rw [Nat.ofDigitChars_ten_toDigits]; omega
  have hexp : ((if X = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 (-X).toNat) = [] ∧ X = 0) ∨
      ExpText (if X = 0 then [] else 'e' :: '-' :: Nat.toDigits 10 (-X).toNat) X := by
    by_cases h : X = 0
    · exact .inl ⟨by simp [h], h⟩
    · rw [ite_eq_right h]
      have := ExpText.minus (e := 'e') (ds := Nat.toDigits 10 (-X).toNat) (.inl rfl)
        Nat.toDigits_ne_nil (fun c hc => isDigit_of_mem_toDigits hc)
      rw [hXv] at this
      exact .inr this
  refine ⟨Decimal.ofParts (decide (m < 0)) (Nat.toDigits 10 (m.natAbs / 10 ^ k)) R X, ?_, ?_⟩
  · rw [hs]
    exact NumberText.mk (decide (m < 0)) (Nat.toDigits 10 (m.natAbs / 10 ^ k)) ('.' :: R) R _ X
      (intText_toDigits _) (.inr ⟨rfl, hRne, hRdigits⟩) hexp (within_length hs)
      (fun _ => Limits.within_some.2 (by omega))
  · unfold Decimal.ofParts digitsVal
    rw [Nat.ofDigitChars_append, Nat.ofDigitChars_ten_toDigits,
      Nat.ofDigitChars_eq_ofDigitChars_zero]
    simp only [hX, ↓reduceIte]
    exact equiv_of_natAbs m _ t (R.length + (-X).toNat) e hN (by omega)

/-! ### The main theorem -/

/-- The defect of the printer: a zero with an exponent above ten prints with an empty fraction
part, which the grammar of RFC 8259 forbids (`frac = decimal-point 1*DIGIT`). Lean core's
`Lean.JsonNumber.toString` prints the same. -/
theorem toString_zero_eleven : JsonLib.JsonNumber.toString ⟨0, 11⟩ = "0.e-1" := by
  rw [JsonLib.JsonNumber.toString.eq_2 0 11 (by decide)]
  have hcd : countDigits (Int.natAbs 0) = 1 := by
    rw [countDigits_eq_length]; rfl
  rw [hcd]
  simp
  apply String.ext
  have hpad : (Nat.repr 10000000000).toList = '1' :: List.replicate 10 '0' := by
    rw [Nat.toList_repr]; decide
  have hright := toList_drop_one_dropRightWhile (oneByte_of_digits (fun c hc =>
    isDigit_of_mem_toDigits (Nat.toList_repr ▸ hc))) hpad (fun c => decide (c = '0'))
  simp only [String.toList_append, hright]
  decide

/-- The general form of the defect: a zero with an exponent `e > 10` prints as `0.e-(e−10)`,
with an empty fraction part. -/
theorem toString_zero_of_ten_lt {e : Nat} (he : 10 < e) :
    JsonLib.JsonNumber.toString ⟨0, e⟩ = "0.e-" ++ (e - 10).repr := by
  rw [JsonLib.JsonNumber.toString.eq_2 0 e (by omega)]
  have hcd : countDigits (Int.natAbs 0) = 1 := by
    rw [countDigits_eq_length]; rfl
  rw [hcd]
  have hneg : (9 : Int) + ((1 : Nat) : Int) - (e : Int) < 0 := by omega
  have hne : ¬ ((9 : Int) + ((1 : Nat) : Int) - (e : Int) = 0) := by omega
  have hk : e - ((9 : Int) + ((1 : Nat) : Int) - (e : Int)).natAbs = 10 := by omega
  have hrepr : ((9 : Int) + ((1 : Nat) : Int) - (e : Int)).repr = "-" ++ (e - 10).repr := by
    rw [Int.repr_eq_ite, ite_eq_right (by omega)]
    congr 2
    omega
  simp only [hneg, ↓reduceIte, hk, hne, Bool.and_eq_true, decide_eq_true_eq, and_false,
    Int.natAbs_zero, Nat.zero_mod, Nat.zero_div, Nat.add_zero, hrepr, toString_string]
  apply String.ext
  have hpad : (Nat.repr (10 ^ 10)).toList = '1' :: List.replicate 10 '0' := by
    rw [Nat.toList_repr]; decide
  have hright := toList_drop_one_dropRightWhile (oneByte_of_digits (fun c hc =>
    isDigit_of_mem_toDigits (Nat.toList_repr ▸ hc))) hpad (fun c => decide (c = '0'))
  simp only [String.toList_append, hright, Nat.toList_repr]
  simp

/-- No text of the form `0.e…` is a `number` production: after the `int` `0`, a fraction part
needs a digit, and an exponent part cannot start with `.`. -/
theorem not_numberText_zero_dot_e {L : Limits} {rest : List Char} {d : Decimal} :
    ¬ NumberText L ('0' :: '.' :: 'e' :: rest) d := by
  intro h
  generalize hcs : '0' :: '.' :: 'e' :: rest = cs at h
  cases h with
  | mk neg int fracPart frac expPart exp hint hfrac hexp _ _ =>
    cases neg with
    | true => simp at hcs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hcs
      cases hint with
      | zero =>
        simp only [List.singleton_append] at hcs
        rcases hfrac with ⟨rfl, -⟩ | ⟨rfl, hne, hds⟩
        · rcases hexp with ⟨rfl, -⟩ | hexp
          · simp at hcs
          · cases hexp with
            | plain he _ _ | plus he _ _ | minus he _ _ => rcases he with rfl | rfl <;> simp at hcs
        · simp only [List.cons_append, List.cons.injEq, true_and] at hcs
          cases frac with
          | nil => exact hne rfl
          | cons d ds =>
            rw [List.cons_append, List.cons.injEq] at hcs
            have := hds d (List.mem_cons_self ..)
            rw [← hcs.1] at this
            exact absurd this (by decide)
      | nonzero hd _ =>
        rw [List.cons_append, List.cons_append, List.cons.injEq] at hcs
        rw [← hcs.1] at hd
        exact absurd hd (by decide)

/-- The hypothesis of the main theorem is exactly necessary: for a zero with an exponent above
ten the output is not a `number` production, under any limits. -/
theorem toString_zero_not_numberText {e : Nat} (he : 10 < e) (L : Limits) (d : Decimal) :
    ¬ NumberText L (JsonLib.JsonNumber.toString ⟨0, e⟩).toList d := by
  rw [toString_zero_of_ten_lt he]
  simp only [String.toList_append]
  simp only [show "0.e-".toList = ['0', '.', 'e', '-'] from rfl, List.cons_append,
    List.nil_append]
  exact not_numberText_zero_dot_e

/-- The number printer writes a `number` production denoting an equivalent decimal, provided the
input is not a zero with an exponent above ten (see `toString_zero_eleven`); the text has no
exponent part without minus sign, and no more fraction digits than characters. -/
theorem JsonNumber.toString_numberText (n : JsonLib.JsonNumber)
    (hn : n.mantissa ≠ 0 ∨ n.exponent ≤ 10) :
    ∃ d, NumberText ⟨some 0, some (JsonLib.JsonNumber.toString n).length⟩
        (JsonLib.JsonNumber.toString n).toList d ∧ Decimal.Equiv d ⟨n.mantissa, n.exponent⟩ := by
  obtain ⟨m, e⟩ := n
  simp only at hn
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [JsonLib.JsonNumber.toString.eq_1]
    exact numberText_int m 0 m.natAbs (Nat.mul_one _) _ (toList_int_repr m)
  · rw [JsonLib.JsonNumber.toString.eq_2 m e (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, toString_string]
    have hcd := countDigits_eq_length m.natAbs
    have hlt := lt_pow_length_toDigits m.natAbs
    generalize hX : (if 9 + (countDigits m.natAbs : Int) - (e : Int) < 0 then
      9 + (countDigits m.natAbs : Int) - (e : Int) else 0) = X
    have hXcases : (X = 0 ∧ 0 ≤ 9 + (countDigits m.natAbs : Int) - e) ∨
        (X = 9 + (countDigits m.natAbs : Int) - e ∧ X < 0) := by
      rw [← hX]; split <;> omega
    have hXle : X ≤ 0 := by omega
    have hXabs : X.natAbs ≤ e := by omega
    split
    · rename_i h
      obtain ⟨hr, hX0⟩ := h
      subst hX0
      simp only [Int.natAbs_zero, Nat.sub_zero] at hr ⊢
      refine numberText_int m e (m.natAbs / 10 ^ e) ?_ _ ?_
      · have := Nat.div_add_mod m.natAbs (10 ^ e)
        rw [hr, Nat.add_zero] at this
        rw [Nat.mul_comm]; exact this
      · simp only [String.toList_append, toList_sign, Nat.toList_repr]
    · rename_i h
      refine numberText_frac m e (e - X.natAbs) X hXle (by omega) ?_ _ ?_
      · intro hr
        apply h
        refine ⟨hr, ?_⟩
        rcases hXcases with ⟨hX0, -⟩ | ⟨hXeq, hXneg⟩
        · exact hX0
        · exfalso
          have hk : e - X.natAbs = 9 + countDigits m.natAbs := by omega
          rw [hk, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt
            (Nat.pow_le_pow_right (by decide) (by omega)))] at hr
          rcases hn with hm | hm
          · exact hm (Int.natAbs_eq_zero.1 hr)
          · rw [hr] at hcd hXeq
            rw [Nat.toDigits_zero] at hcd; simp at hcd
            omega
      · simp only [String.toList_append, toList_sign, Nat.toList_repr, toList_exp X hXle]
        simp

/-- The first character of the output is a minus sign or a digit. -/
theorem JsonNumber.toString_head (n : JsonLib.JsonNumber) (hn : n.mantissa ≠ 0 ∨ n.exponent ≤ 10) :
    ∃ c cs, (JsonLib.JsonNumber.toString n).toList = c :: cs ∧ (c = '-' ∨ IsDigit c) := by
  obtain ⟨d, h, -⟩ := JsonNumber.toString_numberText n hn
  generalize hcs : (JsonLib.JsonNumber.toString n).toList = cs at h
  cases h with
  | mk neg int fracPart frac expPart exp hint _ _ _ _ =>
    cases neg with
    | true => exact ⟨'-', _, rfl, .inl rfl⟩
    | false =>
      cases hint with
      | zero => exact ⟨'0', _, rfl, .inr (by decide)⟩
      | nonzero hd _ => exact ⟨_, _, rfl, .inr ⟨UInt32.le_trans (by decide) hd.1, hd.2⟩⟩

/-- The output contains only minus signs, digits, `.`, `e`, `E`, and `+`: in particular no
whitespace and none of `,`, `]`, `}`. -/
theorem JsonNumber.mem_toString (n : JsonLib.JsonNumber) (hn : n.mantissa ≠ 0 ∨ n.exponent ≤ 10)
    {c : Char} (hc : c ∈ (JsonLib.JsonNumber.toString n).toList) :
    c = '-' ∨ IsDigit c ∨ c = '.' ∨ c = 'e' ∨ c = 'E' ∨ c = '+' := by
  obtain ⟨d, h, -⟩ := JsonNumber.toString_numberText n hn
  generalize hcs : (JsonLib.JsonNumber.toString n).toList = cs at h hc
  cases h with
  | mk neg int fracPart frac expPart exp hint hfrac hexp _ _ =>
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · cases neg <;> simp at hc; exact .inl hc
    · cases hint with
      | zero => simp at hc; exact .inr (.inl (hc ▸ by decide))
      | nonzero hd hds =>
        rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr (.inl ⟨UInt32.le_trans (by decide) hd.1, hd.2⟩)
        · exact .inr (.inl (hds c hc))
    · rcases hfrac with ⟨rfl, -⟩ | ⟨rfl, -, hds⟩
      · simp at hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inl (hds c hc))
    · rcases hexp with ⟨rfl, -⟩ | hexp
      · simp at hc
      · cases hexp with
        | plain he _ hds =>
          rcases List.mem_cons.1 hc with rfl | hc
          · rcases he with rfl | rfl
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · exact .inr (.inl (hds c hc))
        | plus he _ hds =>
          rcases List.mem_cons.1 hc with rfl | hc
          · rcases he with rfl | rfl
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · rcases List.mem_cons.1 hc with rfl | hc
            · exact .inr (.inr (.inr (.inr (.inr rfl))))
            · exact .inr (.inl (hds c hc))
        | minus he _ hds =>
          rcases List.mem_cons.1 hc with rfl | hc
          · rcases he with rfl | rfl
            · exact .inr (.inr (.inr (.inl rfl)))
            · exact .inr (.inr (.inr (.inr (.inl rfl))))
          · rcases List.mem_cons.1 hc with rfl | hc
            · exact .inl rfl
            · exact .inr (.inl (hds c hc))

end JsonVerif
