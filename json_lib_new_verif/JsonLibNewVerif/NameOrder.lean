/-
# The order of names in the canonical text

RFC 8785 demands the order of the UTF-16 code units. `notAfter_iff`: the writer, which compares the bytes of UTF-8, follows
it.
-/
module
public import JsonLibNewVerif.Equal
public import JsonLibNew.Canonical
public section
namespace JsonLib
open JsonSpec Internal
namespace Internal

/-- `rank` for numbers. -/
def rankNat (b : Nat) : Nat := if b = 0xEE ∨ b = 0xEF then b + 0x10 else b

/-- Comparing two ranks, for `omega`. -/
theorem rankNat_le {b c : Nat} {P : Prop} (h : ∀ x y, x = b ∧ (b < 0xEE ∨ 0xEF < b) ∨ x = b + 0x10 ∧ 0xEE ≤ b ∧ b ≤ 0xEF →
    y = c ∧ (c < 0xEE ∨ 0xEF < c) ∨ y = c + 0x10 ∧ 0xEE ≤ c ∧ c ≤ 0xEF → (x ≤ y ↔ P)) : rankNat b ≤ rankNat c ↔ P :=
  h _ _ (by unfold rankNat; split <;> omega) (by unfold rankNat; split <;> omega)

/-- `notAfter` for lists of bytes, here numbers. -/
def bytesLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | b :: bs, c :: cs =>
    if b = c then bytesLe bs cs
    else decide (rankNat b ≤ rankNat c)

theorem rank_toNat (b : UInt8) : (rank b).toNat = rankNat b.toNat := by
  have : ∀ m < 256, (rank (.ofNat m)).toNat = rankNat m := by decide +kernel
  simpa using this b.toNat b.toNat_lt

theorem notAfter_eq (s t : String) : ∀ (n i : Nat), s.utf8ByteSize - i ≤ n →
    notAfter s t i = bytesLe ((s.toByteArray.data.toList.drop i).map UInt8.toNat)
      ((t.toByteArray.data.toList.drop i).map UInt8.toNat) := by
  have ls : ∀ s : String, s.toByteArray.data.toList.length = s.utf8ByteSize := fun s => by
    rw [Array.length_toList]; rfl
  have get : ∀ (s : String) (i : Nat) (h : i < s.utf8ByteSize), s.toByteArray.data.toList.drop i =
      s.getUTF8Byte ⟨i⟩ h :: s.toByteArray.data.toList.drop (i + 1) := fun s i h => by
    rw [List.drop_eq_getElem_cons (by rw [ls]; exact h)]; rfl
  intro n
  induction n with
  | zero =>
    intro i h
    rw [notAfter, dite_eq_right (by omega), List.drop_eq_nil_of_le (by rw [ls]; omega)]; rfl
  | succ n ih =>
    intro i h
    rw [notAfter]
    split
    · next h1 =>
      rw [get s i h1]
      split
      · next h2 =>
        rw [get t i h2]
        simp only [List.map_cons, bytesLe, UInt8.toNat_inj]
        split
        · exact ih _ (by omega)
        · simp only [UInt8.le_iff_toNat_le, rank_toNat]
      · next h2 => rw [List.drop_eq_nil_of_le (as := t.toByteArray.data.toList) (by rw [ls]; omega)]; rfl
    · next h1 => rw [List.drop_eq_nil_of_le (by rw [ls]; omega)]; rfl

/-- The place of a character in the order of the code units: U+E000 to U+FFFF come last. -/
def place (c : Char) : Nat := if 0xE000 ≤ c.toNat ∧ c.toNat < 0x10000 then c.toNat + 0x110000 else c.toNat

theorem place_cases (c : Char) : place c = c.toNat ∧ (c.toNat < 0xE000 ∨ 0x10000 ≤ c.toNat) ∨
    place c = c.toNat + 0x110000 ∧ 0xE000 ≤ c.toNat ∧ c.toNat < 0x10000 := by
  unfold place; split <;> omega

theorem bytesLe_prefix (p xs ys : List Nat) : bytesLe (p ++ xs) (p ++ ys) = bytesLe xs ys := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [bytesLe, ih]

/-- The bytes of a character as numbers. -/
def bytesOf (n : Nat) : List Nat :=
  if n ≤ 0x7F then [n] else if n ≤ 0x7FF then [0b11000000 + n / 2 ^ 6, 0b10000000 + n % 2 ^ 6]
  else if n ≤ 0xFFFF then [0b11100000 + n / 2 ^ 12, 0b10000000 + n / 2 ^ 6 % 2 ^ 6, 0b10000000 + n % 2 ^ 6]
  else [0b11110000 + n / 2 ^ 18, 0b10000000 + n / 2 ^ 12 % 2 ^ 6, 0b10000000 + n / 2 ^ 6 % 2 ^ 6, 0b10000000 + n % 2 ^ 6]

theorem utf8_toNat (c : Char) : (utf8 c).map UInt8.toNat = bytesOf c.toNat := by
  have := toNat_range c
  unfold utf8 bytesOf
  simp only
  repeat' split
  all_goals simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  all_goals repeat' constructor
  all_goals exact UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)

theorem bytesLe_char {c d : Char} (h : c ≠ d) (xs ys : List Nat) :
    bytesLe ((utf8 c).map UInt8.toNat ++ xs) ((utf8 d).map UInt8.toNat ++ ys) = decide (place c < place d) := by
  rw [utf8_toNat, utf8_toNat]
  have hc := toNat_range c
  have hd := toNat_range d
  have hn : c.toNat ≠ d.toNat := fun e => h (Char.toNat_inj.1 e)
  have pc := place_cases c
  have pd := place_cases d
  generalize place c = p at *
  generalize place d = q at *
  generalize c.toNat = m at *
  generalize d.toNat = n at *
  clear h
  unfold bytesOf
  repeat' split
  all_goals simp only [List.cons_append, List.nil_append, bytesLe]
  all_goals repeat' split
  all_goals first
    | (exfalso; omega)
    | exact decide_eq_decide.2 (rankNat_le fun _ _ _ _ => by omega)

theorem unitsLe_char {c d : Char} (h : c ≠ d) (us vs : List UInt16) :
    utf16 c ++ us ≤ utf16 d ++ vs ↔ place c < place d := by
  have hc : c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 := c.valid
  have hd : d.toNat < 0xD800 ∨ 0xDFFF < d.toNat ∧ d.toNat < 0x110000 := d.valid
  have hn : c.toNat ≠ d.toNat := fun e => h (Char.toNat_inj.1 e)
  unfold place utf16
  generalize c.toNat = m at *
  generalize d.toNat = n at *
  have e : ∀ k < 0x10000, (UInt16.ofNat k).toNat = k := fun k h => UInt16.toNat_ofNat_of_lt' h
  split <;> split <;> simp only [List.cons_append, List.nil_append, List.cons_le_cons_iff, UInt16.lt_iff_toNat_lt, ← UInt16.toNat_inj]
  all_goals rw [e _ (by omega), e _ (by omega)]
  all_goals try rw [e _ (by omega), e _ (by omega)]
  all_goals repeat' split
  all_goals omega

theorem bytesLe_eq : ∀ S T : List Char, bytesLe ((utf8String S).map UInt8.toNat) ((utf8String T).map UInt8.toNat) =
    decide (utf16String S ≤ utf16String T)
  | [], T => by simp [utf8String, utf16String, bytesLe]
  | c :: S, [] => by
    have h1 : utf8 c ≠ [] := utf8_ne_nil c
    have h2 : utf16 c ≠ [] := by unfold utf16; split <;> simp
    simp only [utf8String, utf16String, List.flatMap_cons, List.flatMap_nil, List.map_append, List.map_nil]
    obtain ⟨x, xs, e1⟩ := List.exists_cons_of_ne_nil h1
    obtain ⟨y, ys, e2⟩ := List.exists_cons_of_ne_nil h2
    rw [e1, e2]; simp [bytesLe]
  | c :: S, d :: T => by
    simp only [utf8String, utf16String, List.flatMap_cons, List.map_append]
    by_cases h : c = d
    · subst h
      rw [bytesLe_prefix]
      refine (bytesLe_eq S T).trans ?_
      simp only [utf16String]
      exact decide_eq_decide.2 (List.append_left_le_iff _).symm
    · rw [bytesLe_char h, decide_eq_decide, unitsLe_char h]

theorem notAfter_iff {s t : String} : notAfter s t 0 = true ↔ utf16String s.toList ≤ utf16String t.toList := by
  rw [notAfter_eq s t _ 0 (Nat.le_refl _), List.drop_zero, List.drop_zero, ← utf8String_toList, ← utf8String_toList, bytesLe_eq,
    decide_eq_true_eq]

end Internal
end JsonLib
