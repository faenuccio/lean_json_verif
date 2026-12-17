/-
# Line and column

`Internal.position a offset i` is the place of byte `i` of `a`. A line ends with the byte 0x0A and with nothing
else: a carriage return (0x0D) is a character like others. The column counts characters from 1, whatever their
width.

* `position_text`: before a character of a text, line and column are the numbers of line ends in the text before it
  and of characters after the last of them, plus one;
* `position_inside`: at a later byte of a character they are those of the place behind this character;
* `position_bytes`: the same for any bytes, also such that are not UTF-8: then every byte is counted that is not of
  the form 10xxxxxx, with which no character begins;
* `position_eq`: the library counts in machine words, with the same result as the plain count `positionFrom`.
-/
module

public import JsonLibVerif.Limit
public import JsonLib.Doc

public section

namespace JsonLib

open JsonSpec Internal

/-- What stands after the last `e` in `l`; all of `l` if there is none. -/
@[expose] def lastLine {α : Type} [BEq α] (e : α) (l : List α) : List α :=
  (l.reverse.takeWhile (· != e)).reverse

theorem lastLine_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {e : α} {l : List α} (h : e ∉ l) : lastLine e l = l := by
  have h' : ∀ x ∈ l.reverse, (x != e) = true := by
    intro x hx
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact h (List.mem_reverse.1 hx)
  have := List.takeWhile_append_of_pos (l₂ := []) h'
  rw [List.append_nil, List.takeWhile_nil, List.append_nil] at this
  rw [lastLine, this, List.reverse_reverse]

theorem lastLine_append {α : Type} [BEq α] [LawfulBEq α] {e : α} {l l' : List α} (h : e ∉ l') :
    lastLine e (l ++ e :: l') = l' := by
  have h' : ∀ x ∈ l'.reverse, (x != e) = true := by
    intro x hx
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    exact h (List.mem_reverse.1 hx)
  rw [lastLine, List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos h']
  simp

theorem lastLine_snoc {α : Type} [DecidableEq α] {e x : α} {l : List α} :
    lastLine e (l ++ [x]) = if x = e then [] else lastLine e l ++ [x] := by
  rw [lastLine, List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons]
  by_cases h : x = e <;> simp [h, lastLine]

/-- A byte with which a character may begin: not of the form 10xxxxxx. -/
@[expose] def beginsCharacter (b : UInt8) : Bool := b &&& 0xC0 != 0x80

namespace Internal

/-- One byte further. -/
@[expose] def countByte (p : Nat × Nat) (b : UInt8) : Nat × Nat :=
  if b = 0x0A then (p.1 + 1, 1) else (p.1, if beginsCharacter b then p.2 + 1 else p.2)

theorem positionFrom_eq {a : ByteArray} {i : Nat} : ∀ (n : Nat) {j line column : Nat}, a.size - j ≤ n →
    positionFrom a i j line column = ((a.data.toList.take i).drop j).foldl countByte (line, column) := by
  intro n
  have stop : ∀ {j : Nat}, ¬ (j < a.size ∧ j < i) → (a.data.toList.take i).drop j = [] := by
    intro j h
    apply List.drop_eq_nil_of_le
    rw [List.length_take, Array.length_toList]
    change min i a.size ≤ j
    omega
  induction n with
  | zero =>
    intro j line column h
    rw [positionFrom, dite_eq_right (by omega), stop (by omega)]; rfl
  | succ n ih =>
    intro j line column h
    rw [positionFrom]
    split
    · next hj =>
      split
      · next hi =>
        have hl : j < (a.data.toList.take i).length := by
          rw [List.length_take, Array.length_toList]
          change j < min i a.size
          omega
        have e : (a.data.toList.take i)[j] = a[j] := by rw [List.getElem_take]; exact Array.getElem_toList _
        rw [List.drop_eq_getElem_cons hl, List.foldl_cons, e]
        simp only [countByte, beginsCharacter, bne_iff_ne, ne_eq]
        split
        · exact ih (by omega)
        · rw [ih (by omega)]
          by_cases hc : a[j] &&& 0xC0 = 0x80 <;> simp [hc]
      · rw [stop (by omega)]; rfl
    · rw [stop (by omega)]; rfl

/-- Behind the end there is nothing to count. -/
theorem positionFrom_min (a : ByteArray) (i j line column : Nat) :
    positionFrom a (min i a.size) j line column = positionFrom a i j line column := by
  rw [positionFrom_eq _ (Nat.le_refl _), positionFrom_eq _ (Nat.le_refl _)]
  have h : a.data.toList.length = a.size := Array.length_toList
  rw [← h, ← List.take_eq_take_min]

/-- Line and column in words, counted from 0, are those of `positionFrom`. -/
theorem placeFrom_eq {a : ByteArray} (ha : a.size < USize.size) (i j line column : USize)
    (hl : line.toNat + (a.size - j.toNat) < USize.size) (hc : column.toNat + (a.size - j.toNat) < USize.size) :
    ((placeFrom a i j line column).1.toNat + 1, (placeFrom a i j line column).2.toNat + 1) =
      positionFrom a i.toNat j.toNat (line.toNat + 1) (column.toNat + 1) := by
  have succ : ∀ x : USize, x.toNat + 1 < USize.size → (x + 1).toNat = x.toNat + 1 := by
    intro x h; rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt h
  fun_induction placeFrom a i j line column with
  | case1 j line column h hi b hb ih =>
    have h1 := toNat_succ h
    have h2 := lt_size h
    have h3 := succ line (by omega)
    rw [ih (by omega) (by rw [USize.toNat_zero]; omega), h1, h3]
    conv => rhs; rw [positionFrom, dite_eq_left h2, ite_eq_left (USize.lt_iff_toNat_lt.1 hi)]
    exact (ite_eq_left hb).symm
  | case2 j line column h hi b hb ih =>
    have h1 := toNat_succ h
    have h2 := lt_size h
    have h3 := succ column (by omega)
    have ih := ih (by omega) (by split <;> omega)
    refine ih.trans ?_
    conv => rhs; rw [positionFrom, dite_eq_left h2, ite_eq_left (USize.lt_iff_toNat_lt.1 hi)]
    refine Eq.trans ?_ (ite_eq_right hb).symm
    have e : (if b &&& 0xC0 = 0x80 then column else column + 1).toNat + 1 =
        if b &&& 0xC0 = 0x80 then column.toNat + 1 else column.toNat + 1 + 1 := by split <;> simp only [h3]
    rw [h1]; exact congrArg (positionFrom a i.toNat (j.toNat + 1) (line.toNat + 1)) e
  | case3 j line column h hi =>
    rw [positionFrom, dite_eq_left (lt_size h), ite_eq_right (fun h' => hi (USize.lt_iff_toNat_lt.2 h'))]
  | case4 j line column h =>
    rw [positionFrom, dite_eq_right (Nat.not_lt.2 (size_le ha h))]

/-- Counting in words changes nothing. -/
theorem position_eq (a : ByteArray) (offset i : Nat) : position a offset i =
    ⟨offset + i, (positionFrom a i 0 1 1).1, (positionFrom a i 0 1 1).2⟩ := by
  have h : (if a.size < USize.size then
        let (line, column) := placeFrom a (min i a.size).toUSize 0 0 0
        (line.toNat + 1, column.toNat + 1)
      else positionFrom a i 0 1 1) = positionFrom a i 0 1 1 := by
    split
    · next ha =>
      have e : (min i a.size).toUSize.toNat = min i a.size := by
        simp only [Nat.toUSize, USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right ..) ha)
      have p := placeFrom_eq ha (min i a.size).toUSize 0 0 0 (by simpa using ha) (by simpa using ha)
      rw [e, USize.toNat_zero, Nat.zero_add, positionFrom_min] at p
      exact p
    · rfl
  unfold position
  rw [h]

theorem foldl_countByte (bs : List UInt8) : bs.foldl countByte (1, 1) =
    (bs.count 0x0A + 1, ((lastLine 0x0A bs).countP beginsCharacter) + 1) := by
  rw [← List.reverse_reverse bs]
  induction bs.reverse with
  | nil => rfl
  | cons b r ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, lastLine_snoc, List.count_append,
      countByte]
    by_cases hb : b = 0x0A
    · subst hb; simp
    · by_cases hc : beginsCharacter b = true <;> simp [hb, hc, List.countP_append]

/-- The place in any bytes: the line is the number of bytes 0x0A before it, plus one; the column is the number of
bytes after the last of them, continuation bytes not counted, plus one. -/
theorem position_bytes (a : ByteArray) (offset i : Nat) : position a offset i =
    ⟨offset + i, (a.data.toList.take i).count 0x0A + 1,
      (lastLine 0x0A (a.data.toList.take i)).countP beginsCharacter + 1⟩ := by
  have := positionFrom_eq (a := a) (i := i) _ (j := 0) (line := 1) (column := 1) (Nat.le_refl _)
  rw [List.drop_zero, foldl_countByte] at this
  rw [position_eq, this]

/-- The encoding of a character is one byte with which a character may begin, and continuation bytes. -/
theorem utf8_begins (c : Char) : ∃ b r, utf8 c = b :: r ∧ beginsCharacter b = true ∧ (b = 0x0A ↔ c = '\n') ∧
    ∀ x ∈ r, beginsCharacter x = false ∧ x ≠ 0x0A := by
  have hr := (JsonSpec.toNat_range c).2
  have lead : ∀ n : Fin 256, n.val < 128 ∨ 192 ≤ n.val → beginsCharacter (UInt8.ofNat n.val) = true := by decide +kernel
  have tail : ∀ n : Fin 256, 128 ≤ n.val → n.val < 192 →
      beginsCharacter (UInt8.ofNat n.val) = false ∧ UInt8.ofNat n.val ≠ 0x0A := by decide +kernel
  have lead' : ∀ n : Nat, n < 256 → (n < 128 ∨ 192 ≤ n) → beginsCharacter (UInt8.ofNat n) = true :=
    fun n h => lead ⟨n, h⟩
  have tail' : ∀ n : Nat, 128 ≤ n → n < 192 → beginsCharacter (UInt8.ofNat n) = false ∧ UInt8.ofNat n ≠ 0x0A :=
    fun n h h' => tail ⟨n, by omega⟩ h h'
  have nl : ∀ n : Nat, n < 256 → (UInt8.ofNat n = 0x0A ↔ n = 10) := by
    intro n h
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat_of_lt' h]; rfl
  have nc : c = '\n' ↔ c.toNat = 10 := by rw [← Char.toNat_inj]; rfl
  unfold utf8
  simp only
  repeat' split
  all_goals
    refine ⟨_, _, rfl, lead' _ (by omega) (by omega), by rw [nl _ (by omega), nc] <;> omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true]
  all_goals repeat' apply And.intro
  all_goals first | exact (tail' _ (by omega) (by omega)).1 | exact (tail' _ (by omega) (by omega)).2

theorem count_tail {r : List UInt8} (h : ∀ x ∈ r, beginsCharacter x = false ∧ x ≠ 0x0A) (p : Nat × Nat) :
    r.foldl countByte p = p := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    have hx := h x (by simp)
    rw [List.foldl_cons, countByte, ite_eq_right hx.2, hx.1]
    exact ih fun y hy => h y (by simp [hy])

/-- One character further, also when only a part of its bytes is counted. -/
theorem count_char {c : Char} {k : Nat} (hk : 0 < k) (p : Nat × Nat) : ((utf8 c).take k).foldl countByte p =
    if c = '\n' then (p.1 + 1, 1) else (p.1, p.2 + 1) := by
  obtain ⟨b, r, e, hb, hn, hr⟩ := utf8_begins c
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [e, List.take_succ_cons, List.foldl_cons, count_tail fun x hx => hr x (List.mem_of_mem_take hx), countByte, hb]
  simp only [hn, ite_true]

theorem count_text (A : List Char) : (utf8String A).foldl countByte (1, 1) =
    (A.count '\n' + 1, (lastLine '\n' A).length + 1) := by
  rw [← List.reverse_reverse A]
  induction A.reverse with
  | nil => rfl
  | cons c r ih =>
    have := count_char (c := c) (k := (utf8 c).length) (by
      obtain ⟨b, r, e, _⟩ := utf8_begins c; rw [e]; simp) (r.reverse.count '\n' + 1, (lastLine '\n' r.reverse).length + 1)
    rw [List.take_length] at this
    rw [List.reverse_cons, utf8String_snoc, List.foldl_append, ih, this, lastLine_snoc, List.count_append]
    by_cases hc : c = '\n' <;> simp [hc]

theorem position_take (a : ByteArray) (offset i : Nat) : position a offset i =
    ⟨offset + i, ((a.data.toList.take i).foldl countByte (1, 1)).1, ((a.data.toList.take i).foldl countByte (1, 1)).2⟩ := by
  rw [position_bytes, foldl_countByte]

/-- Line and column of the place after the characters `A`: the number of line ends in `A`, plus one, and the number of
characters of `A` after the last of them, plus one. What follows may be any bytes. -/
theorem position_text {a : ByteArray} {A : List Char} {R : List UInt8} (h : a.data.toList = utf8String A ++ R)
    (offset : Nat) : position a offset (pos A) =
      ⟨offset + pos A, A.count '\n' + 1, (lastLine '\n' A).length + 1⟩ := by
  rw [position_take, h, pos, List.take_left, count_text]

/-- At a byte inside the character `c`, which is not its first, line and column are those of the place behind `c`. -/
theorem position_inside {a : ByteArray} {A : List Char} {c : Char} {R : List UInt8}
    (h : a.data.toList = utf8String A ++ utf8 c ++ R) (offset : Nat) {k : Nat} (hk : 0 < k) (hk' : k < (utf8 c).length) :
    position a offset (pos A + k) =
      ⟨offset + (pos A + k), (A ++ [c]).count '\n' + 1, (lastLine '\n' (A ++ [c])).length + 1⟩ := by
  have e : (utf8String A ++ utf8 c ++ R).take (pos A + k) = utf8String A ++ (utf8 c).take k := by
    rw [List.append_assoc, pos, List.take_length_add_append, List.take_append_of_le_length (Nat.le_of_lt hk')]
  have e' := count_text (A ++ [c])
  have hc := count_char (c := c) (k := (utf8 c).length) (by omega) ((utf8String A).foldl countByte (1, 1))
  rw [List.take_length] at hc
  rw [utf8String_snoc, List.foldl_append, hc, ← count_char hk, ← List.foldl_append] at e'
  rw [position_take, h, e, e']

/-- Behind the end nothing more is counted. -/
theorem position_end {a : ByteArray} {i : Nat} (h : a.size ≤ i) (offset : Nat) : position a offset i =
    { position a offset a.size with offset := offset + i } := by
  have e : a.data.toList.length = a.size := Array.length_toList
  rw [position_bytes, position_bytes, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

end Internal

end JsonLib
