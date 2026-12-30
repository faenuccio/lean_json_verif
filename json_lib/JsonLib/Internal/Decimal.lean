/-
# Decimal digits

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Lemmas about the decimal digits of natural numbers (`Nat.toDigits`, `Nat.repr`), the last `f` of them with zeros in front
(`lastDigits`), and strings of digits, whose characters take one byte each. They do not depend on the writer
(`JsonLib.Internal.Write`), whose proofs use them.
-/
module

import all Init.Data.Repr

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

theorem toDigits_two {n : Nat} (h1 : 10 ≤ n) (h2 : n < 100) : Nat.toDigits 10 n = [(n / 10).digitChar, (n % 10).digitChar] := by
  rw [Nat.toDigits_of_base_le (by decide) h1, Nat.toDigits_of_lt_base (by omega : n / 10 < 10)]; rfl

theorem toDigits_hundred {n : Nat} (h : 100 ≤ n) :
    Nat.toDigits 10 n = Nat.toDigits 10 (n / 100) ++ [(n / 10 % 10).digitChar, (n % 10).digitChar] := by
  rw [Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ n), Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ n / 10),
    Nat.div_div_eq_div_mul]
  simp

theorem toDigits_zeros {c : Nat} (hc : c ≠ 0) : ∀ k, Nat.toDigits 10 (c * 10 ^ k) = Nat.toDigits 10 c ++ List.replicate k '0'
  | 0 => by simp
  | k + 1 => by
    have : 0 < c * 10 ^ k := Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.toDigits_of_base_le (by decide) (by omega), Nat.mul_div_cancel _ (by decide),
      Nat.mul_mod_left, toDigits_zeros hc k, List.replicate_succ', List.append_assoc,
      show Nat.digitChar 0 = '0' by decide +kernel]

/-- The last `f` digits of `n`. -/
def lastDigits (n : Nat) : (f : Nat) → List Char
  | 0 => []
  | f + 1 => lastDigits (n / 10) f ++ [(n % 10).digitChar]

theorem lastDigits_mod : ∀ (f n : Nat), lastDigits (n % 10 ^ f) f = lastDigits n f
  | 0, _ => rfl
  | f + 1, n => by
    rw [lastDigits, lastDigits, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self, lastDigits_mod f,
      Nat.mod_mul_right_mod]

theorem lastDigits_add (a : Nat) : ∀ (b n : Nat), lastDigits n (a + b) = lastDigits (n / 10 ^ b) a ++ lastDigits n b
  | 0, n => by simp [lastDigits]
  | b + 1, n => by
    rw [← Nat.add_assoc, lastDigits, lastDigits_add a b, lastDigits, Nat.div_div_eq_div_mul, ← Nat.pow_succ', List.append_assoc]

theorem toDigits_lastDigits : ∀ (f n : Nat), 10 ^ f ≤ n → Nat.toDigits 10 n = Nat.toDigits 10 (n / 10 ^ f) ++ lastDigits n f
  | 0, n, _ => by simp [lastDigits]
  | f + 1, n, h => by
    have hp : 0 < 10 ^ f := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h
    rw [Nat.toDigits_of_base_le (by decide) (by omega), toDigits_lastDigits f (n / 10) ((Nat.le_div_iff_mul_le (by decide)).2 h),
      Nat.div_div_eq_div_mul, ← Nat.pow_succ', lastDigits, List.append_assoc]

theorem lastDigits_two (n : Nat) : lastDigits n 2 = [(n / 10 % 10).digitChar, (n % 10).digitChar] := by
  simp [lastDigits]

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

theorem lastDigits_length : ∀ (f n : Nat), (lastDigits n f).length = f
  | 0, _ => rfl
  | f + 1, n => by rw [lastDigits, List.length_append, lastDigits_length f]; rfl

theorem digit_size {c : Char} (h : c.isDigit) : c.utf8Size = 1 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : c.val ≤ 0x7f := UInt32.le_trans h.2 (by decide)
  simp [Char.utf8Size, h2]

theorem digits_size : ∀ {l : List Char}, (∀ c ∈ l, c.isDigit) → (String.ofList l).utf8ByteSize = l.length
  | [], _ => rfl
  | c :: l, h => by
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton, digit_size (h c (by simp)),
      digits_size fun c h' => h c (by simp [h'])]
    simp; omega

theorem repr_digits (n : Nat) : ∀ c ∈ n.repr.toList, c.isDigit := by
  rw [Nat.toList_repr]; exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem repr_size (n : Nat) : n.repr.utf8ByteSize = (Nat.toDigits 10 n).length := by
  rw [← String.ofList_toList (s := n.repr), digits_size (repr_digits n), Nat.toList_repr]

theorem extract_splits {s : String} {p : s.Pos} {T U : String} (h : p.Splits T U) :
    s.extract s.startPos p = T ∧ s.extract p s.endPos = U := by
  constructor <;> rw [← String.toByteArray_inj, String.toByteArray_extract]
  · rw [h.toByteArray_left_eq]; rfl
  · rw [h.toByteArray_right_eq]; rfl

/-- Every byte position of a string of digits is valid. -/
theorem digits_isValid {s : String} (h : ∀ c ∈ s.toList, c.isDigit) {k : Nat} (hk : k ≤ s.utf8ByteSize) :
    (⟨k⟩ : String.Pos.Raw).IsValid s := by
  have hl : s.toList.length = s.utf8ByteSize := by rw [← digits_size h, String.ofList_toList]
  refine String.Pos.Raw.isValid_iff_exists_take_toList.2 ⟨k, ?_⟩
  rw [digits_size fun c hc => h c (List.mem_of_mem_take hc), List.length_take]
  dsimp only
  omega

theorem digits_splits {s : String} (h : ∀ c ∈ s.toList, c.isDigit) {k : Nat} (hk : (⟨k⟩ : String.Pos.Raw).IsValid s) :
    (s.pos ⟨k⟩ hk).Splits (.ofList (s.toList.take k)) (.ofList (s.toList.drop k)) where
  eq_append := by rw [← String.ofList_append, List.take_append_drop, String.ofList_toList]
  offset_eq_rawEndPos := by
    have hl : s.toList.length = s.utf8ByteSize := by rw [← digits_size h, String.ofList_toList]
    have : k ≤ s.utf8ByteSize := hk.le_utf8ByteSize
    refine String.Pos.Raw.ext ?_
    rw [String.byteIdx_rawEndPos, digits_size fun c hc => h c (List.mem_of_mem_take hc), List.length_take]
    simp only [String.offset_pos]
    omega

end JsonLib.Internal
