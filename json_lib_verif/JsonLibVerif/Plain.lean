/-
# Integers in plain digits

`PlainNumeral t`: the number text `t` is written in plain digits, `-?(0|[1-9][0-9]*)` and not `-0`. With the option
`integers := .plain`, the default, the readers of integers take only such numbers. `plainAt_number`: the test of the library,
`Internal.plainAt`, finds exactly these, and the value of the digits is that of the number.
-/
module

public import JsonLibVerif.Doc
public import JsonLibVerif.Digits
import all JsonLib.Doc

public section

namespace JsonLib

open JsonSpec

/-- The number text `t` is written in plain digits: a minus sign or none, then the digits of an integer with no zero in front of
another digit, and not `-0`. -/
@[expose] def PlainNumeral (t : List Char) : Prop :=
  ∃ neg int, t = (if neg then ['-'] else []) ++ int ∧ IntText int ∧ ¬ (neg = true ∧ int = ['0'])

namespace Internal

variable {a : ByteArray} {i j : USize}

theorem isDigit_code {c : Char} (h : c.toNat < 128) : isDigit (code c) = true ↔ IsDigit c := by
  have e := code_toNat h
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, e, IsDigit, Char.le_def]
  simp only [UInt8.reduceToNat, Char.toNat, UInt32.le_iff_toNat_le] at *
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simpa using h1, by simpa using h2⟩

/-- `allDigits` of a piece of ASCII text. -/
theorem allDigits_eq : ∀ (cs : List Char) {i : USize}, Piece a i j cs → (∀ c ∈ cs, c.toNat < 128) →
    (allDigits a i j = true ↔ ∀ c ∈ cs, IsDigit c)
  | [], i, h, _ => by rw [allDigits, ite_eq_right h.not_lt]; simp
  | c :: cs, i, h, ha => by
    rw [allDigits, ite_eq_left h.lt, dite_eq_left h.lt_size, h.uget, Bool.and_eq_true,
      isDigit_code (ha c List.mem_cons_self), allDigits_eq cs h.tail fun c hc => ha c (List.mem_cons_of_mem _ hc)]
    simp

theorem numberChar_ascii {c : Char} (h : IsNumberChar c) : c.toNat < 128 := by
  rcases h with h | h | h | h | h | h
  · exact digit_ascii h
  all_goals subst h; decide

theorem digitsVal_pos {int : List Char} (h : IntText int) (h0 : int ≠ ['0']) : 0 < digitsVal int := by
  cases h with
  | zero => exact absurd rfl h0
  | nonzero hd _ =>
    rw [digitsVal_cons, digit_val]
    have : 49 ≤ _ := hd.1
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
    exact Nat.mul_pos (by simp [Char.le_def] at this ⊢; omega) (Nat.pow_pos (by decide))

theorem plainSign_inj {n n' : Bool} {u v : List Char} (hu : ∀ r, u ≠ '-' :: r) (hv : ∀ r, v ≠ '-' :: r)
    (e : (if n then ['-'] else []) ++ u = (if n' then ['-'] else []) ++ v) : n = n' ∧ u = v := by
  cases n <;> cases n' <;> simp at e
  · exact ⟨rfl, e⟩
  · exact absurd e (hu _)
  · exact absurd e.symm (hv _)
  · exact ⟨rfl, e⟩

theorem plainNoMinus {u w : List Char} (hne : u ≠ []) (hd : ∀ c ∈ u, IsDigit c) : ∀ r, u ++ w ≠ '-' :: r := by
  intro r e
  obtain ⟨c, u', rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [List.cons_append, List.cons.injEq] at e
  exact absurd (e.1 ▸ hd c List.mem_cons_self) (by decide)

/-- **The test of plain digits** of the library is right for the text of a number, and the value of the digits is that of the
number: `digits` after the sign, with the sign at the byte `i`. -/
theorem plainAt_number {L : NumberLimits} {t : List Char} {x : Decimal} (h : Piece a i j t) (ht : NumberText L t x) :
    (plainAt a i j = true → PlainNumeral t ∧
      (byteAt a i = 0x2D → x.toRat = -(digits a (i + 1) j : Int) ∧ 0 < digits a (i + 1) j) ∧
      (byteAt a i ≠ 0x2D → x.toRat = (digits a i j : Int))) ∧
    (PlainNumeral t → plainAt a i j = true) := by
  have hasc := fun c hc => numberChar_ascii (ht.numberChars.1 c hc)
  obtain ⟨neg, int, fracPart, frac, expPart, exp, _, hint, hfrac, hexp, _, _, hv⟩ := ht
  obtain ⟨hne, hi⟩ := hint.digits
  have hs : (byteAt a i == 0x2D) = neg ∧
      Piece a (if neg then i + 1 else i) j (int ++ (fracPart ++ expPart)) := by
    cases neg with
    | true =>
      have h : Piece a i j ('-' :: (int ++ (fracPart ++ expPart))) := by simpa using h
      exact ⟨by rw [h.byteAt]; decide, h.tail⟩
    | false =>
      have h : Piece a i j (int ++ (fracPart ++ expPart)) := by simpa using h
      refine ⟨?_, h⟩
      cases int with
      | nil => exact absurd rfl hne
      | cons c int =>
        have h : Piece a i j (c :: (int ++ (fracPart ++ expPart))) := h
        rw [h.byteAt, beq_eq_false_iff_ne]
        exact digit_ne (hi c List.mem_cons_self) (c' := '-') (by decide)
  have hb : byteAt a i = 0x2D ↔ neg = true := by rw [← hs.1]; simp
  have hasc' : ∀ c ∈ int ++ (fracPart ++ expPart), c.toNat < 128 := fun c hc => hasc c (by cases neg <;> simp_all)
  -- the rest is all digits exactly if there is no fraction and no exponent
  have hall : (∀ c ∈ int ++ (fracPart ++ expPart), IsDigit c) ↔ fracPart = [] ∧ expPart = [] := by
    constructor
    · intro hd
      refine ⟨?_, ?_⟩
      · rcases hfrac with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
        · rfl
        · exact absurd (hd '.' (by simp)) (by decide)
      · rcases hexp with ⟨rfl, _⟩ | he
        · rfl
        · obtain ⟨e, r, rfl, he'⟩ : ∃ e r, expPart = e :: r ∧ (e = 'e' ∨ e = 'E') := by
            cases he <;> exact ⟨_, _, rfl, by assumption⟩
          rcases he' with rfl | rfl
          · exact absurd (hd 'e' (by simp)) (by decide)
          · exact absurd (hd 'E' (by simp)) (by decide)
    · rintro ⟨rfl, rfl⟩; simpa using hi
  have hlen := hs.2.stop
  unfold plainAt
  dsimp only
  rw [hs.1]
  generalize hk : (if neg = true then i + 1 else i) = k at hs hlen
  have hsm := h.small
  have hle := hs.2.le
  have hkj : k < j := by
    rw [USize.lt_iff_toNat_lt, hlen]; simp only [List.length_append]; have := List.length_pos_iff.mpr hne; omega
  simp only [decide_eq_true hkj, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  rw [allDigits_eq _ hs.2 hasc', hall]
  constructor
  · rintro ⟨⟨hf, hx⟩, h0⟩
    subst hf; subst hx
    have hf' : frac = [] := by rcases hfrac with ⟨_, h⟩ | ⟨h, _⟩; exact h; cases h
    have hx' : exp = 0 := by rcases hexp with ⟨_, h⟩ | h; exact h; cases h
    subst hf'; subst hx'
    simp only [List.append_nil] at hs hlen
    have hval : x.toRat = (if neg then -1 else 1) * (digitsVal int : Rat) := by
      rw [hv, numeralValue]; simp [show digitsVal [] = 0 from rfl, Rat.div_def]; rw [Rat.add_zero]
    have hz : ¬ (neg = true ∧ int = ['0']) := by
      rintro ⟨rfl, rfl⟩
      rcases h0 with (h0 | h0) | h0
      · exact absurd h0 (by decide)
      · apply h0
        rw [← USize.toNat_inj, USize.toNat_sub_of_le _ _ (USize.le_of_lt hkj), hlen]; simp
      · apply h0
        exact (show Piece a k j ['0'] from hs.2).byteAt.trans (by decide)
    refine ⟨⟨neg, int, by simp, hint, hz⟩, fun hn => ?_, fun hn => ?_⟩
    · have hn' := hb.1 hn
      subst hn'
      simp only [ite_true] at hk
      rw [hval, hk, digits_eq hs.2 hi]
      refine ⟨by simp [Rat.intCast_natCast]; try grind, digitsVal_pos hint fun e => hz ⟨rfl, e⟩⟩
    · have hn' : neg = false := by cases neg <;> simp_all
      subst hn'
      simp only [Bool.false_eq_true, ite_false] at hk
      rw [hval, hk, digits_eq hs.2 hi]; simp [Rat.intCast_natCast]; try grind
  · rintro ⟨neg', int', e, hint', h0⟩
    -- the text is a sign and digits only
    have e2 : (if neg then ['-'] else []) ++ (int ++ (fracPart ++ expPart)) = (if neg' then ['-'] else []) ++ (int' ++ []) := by
      simpa [List.append_assoc] using e
    obtain ⟨rfl, e3⟩ := plainSign_inj (plainNoMinus hne hi) (plainNoMinus hint'.digits.1 hint'.digits.2) e2
    rw [List.append_nil] at e3
    have hd : ∀ c ∈ int ++ (fracPart ++ expPart), IsDigit c := e3 ▸ hint'.digits.2
    obtain ⟨hf, hx⟩ := hall.1 hd
    refine ⟨⟨hf, hx⟩, ?_⟩
    subst hf; subst hx
    simp only [List.append_nil] at hs hlen e3 hasc'
    subst e3
    by_cases hn : neg = true
    · by_cases h1 : int = ['0']
      · exact absurd ⟨hn, h1⟩ h0
      · by_cases hl : int.length = 1
        · obtain ⟨c, rfl⟩ : ∃ c, int = [c] := by match int, hl with | [c], _ => exact ⟨c, rfl⟩
          refine .inr fun e1 => h1 ?_
          rw [(show Piece a k j [c] from hs.2).byteAt] at e1
          rw [code_inj (c := c) (c' := '0') (hasc' c (by simp)) (by decide) (e1.trans (by decide))]
        · refine .inl (.inr fun e1 => hl ?_)
          rw [← USize.toNat_inj, USize.toNat_sub_of_le _ _ (USize.le_of_lt hkj), hlen] at e1; simpa using e1
    · exact .inl (.inl (by simpa using hn))

/-- The piece of a text of ASCII characters. -/
theorem piece_of {A x B : List Char} (hs : a.size < USize.size) (hT : utf8String (A ++ x ++ B) = a.data.toList)
    (hx : ∀ c ∈ x, c.toNat < 128) : Piece a (pos A).toUSize (pos (A ++ x)).toUSize x := by
  have hl : pos (A ++ x) + (utf8String B).length = a.size := by
    rw [show a.size = a.data.toList.length from Array.length_toList.symm, ← hT, JsonSpec.utf8String_append,
      List.length_append, pos]
  have hx' : utf8String x = x.map code := utf8String_ascii hx
  have hp : pos (A ++ x) = pos A + x.length := by rw [pos_append, pos, pos, hx', List.length_map]
  have e1 : (pos A).toUSize.toNat = pos A := USize.toNat_ofNat_of_lt' (by omega)
  have e2 : (pos (A ++ x)).toUSize.toNat = pos (A ++ x) := USize.toNat_ofNat_of_lt' (by omega)
  refine ⟨⟨utf8String B, hs, ?_, by omega⟩, by omega⟩
  rw [e1, ← hT, List.append_assoc, JsonSpec.utf8String_append, JsonSpec.utf8String_append, hx', pos, List.drop_left]

end Internal

namespace Doc.Node

open Internal

variable {d : Doc} {n : d.Node}

/-- The node stands for the piece `t` of the text. -/
@[expose] def TextIs (n : d.Node) (t : List Char) : Prop :=
  ∃ T A B, d.HasText T ∧ T = A ++ t ++ B ∧ n.start = pos A ∧ n.endOf = pos (A ++ t)

/-- The node is a number written in plain digits (`PlainNumeral`). -/
@[expose] def WrittenPlain (n : d.Node) : Prop := ∃ t, n.TextIs t ∧ PlainNumeral t

/-- The text of a number node, as the grammar reads it. -/
theorem Says.numberText {x : Decimal} (h : n.Says (.number x)) :
    ∃ t, n.TextIs t ∧ NumberText .none t x ∧ Piece d.bytes n.start.toUSize n.endOf.toUSize t := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨A, t, B, rfl, hx, rfl⟩ := h.number_inv
  have h0 := (entryAt_prefix hl (i := 0) (by simp)).2
  have h1 := (entryAt_prefix hl (i := 1) (by simp)).2
  simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
  have e : n.start = pos A := by rw [n.start_eq, h0]; omega
  have e' : n.endOf = pos (A ++ t) := (Node.endOf_eq (n.code_eq.symm.trans hc)).trans h1
  refine ⟨t, ⟨_, A, B, hT, rfl, e, e'⟩, hx, ?_⟩
  rw [e, e']
  exact piece_of d.small hT fun c hc => numberChar_ascii (hx.numberChars.1 c hc)

/-- The text of a number node is one of the numbers of the text of the document (`numerals`). -/
theorem Says.numerals_mem {x : Decimal} (h : n.Says (.number x)) :
    ∃ t T, n.TextIs t ∧ NumberText .none t x ∧ d.HasText T ∧ t ∈ numerals T := by
  have hc := h.code
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨A, t, B, rfl, hx, rfl, hm⟩ := h.number_numerals
  have h0 := (entryAt_prefix hl (i := 0) (by simp)).2
  have h1 := (entryAt_prefix hl (i := 1) (by simp)).2
  simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
  have e : n.start = pos A := by rw [n.start_eq, h0]; omega
  have e' : n.endOf = pos (A ++ t) := (Node.endOf_eq (n.code_eq.symm.trans hc)).trans h1
  exact ⟨t, _, ⟨_, A, B, hT, rfl, e, e'⟩, hx, hT, hm⟩

theorem TextIs.unique {t t' : List Char} (h : n.TextIs t) (h' : n.TextIs t') : t = t' := by
  obtain ⟨T, A, B, hT, hTe, e1, e2⟩ := h
  obtain ⟨T', A', B', hT', hTe', e1', e2'⟩ := h'
  have : T = T' := utf8String_inj.1 (hT.trans hT'.symm)
  subst this
  rw [hTe] at hTe'
  exact piece_unique hTe' (by omega) (by omega)

/-- **The test of plain digits at a number node**, and the value of the digits. -/
theorem Says.plainAt {x : Decimal} (h : n.Says (.number x)) :
    (plainAt d.bytes n.start.toUSize n.endOf.toUSize = true ↔ n.WrittenPlain) ∧
    (plainAt d.bytes n.start.toUSize n.endOf.toUSize = true →
      (byteAt d.bytes n.start.toUSize = 0x2D → x.toRat = -(digits d.bytes (n.start.toUSize + 1) n.endOf.toUSize : Int) ∧
        0 < digits d.bytes (n.start.toUSize + 1) n.endOf.toUSize) ∧
      (byteAt d.bytes n.start.toUSize ≠ 0x2D → x.toRat = (digits d.bytes n.start.toUSize n.endOf.toUSize : Int))) := by
  obtain ⟨t, ht, hx, hp⟩ := h.numberText
  obtain ⟨k1, k2⟩ := plainAt_number hp hx
  refine ⟨⟨fun h => ⟨t, ht, (k1 h).1⟩, ?_⟩, fun h => (k1 h).2⟩
  rintro ⟨t', ht', h1⟩; cases ht.unique ht'; exact k2 h1

end Doc.Node

end JsonLib
