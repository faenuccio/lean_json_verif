/-
# What a packed entry gives

The accessors of `JsonLib.Internal.Packed` give the numbers that stand in the index of the machine (`startAt_eq`, `kindAt_eq`,
`endAt_eq`, `stringAt_eq`, `stopAt_eq`), and the entries that the fast indexer makes are those that the machine writes
(`unpack_scalarEntry`, `unpack_stringEntry`, `unpack_openEntry`, `unpack_setRest`). All of this holds for both forms of an entry.
-/
module

public import JsonLib.Doc

public section

namespace JsonLib.Internal

/-- The number at `p` in the index, 0 after the end. -/
@[expose] def numAt (t : Array Nat) (p : Nat) : Nat := if h : p < t.size then t[p] else 0

/-! ## One entry -/

theorem small_pack {f r : Nat} (hf : f < 2 ^ 41) (hr : r < 2 ^ 22) :
    f + (r <<< 41) ≤ 0x7FFFFFFFFFFFFFFF ∧ (f + (r <<< 41)) &&& 0x1FFFFFFFFFF = f ∧ (f + (r <<< 41)) >>> 41 = r := by
  rw [show (0x1FFFFFFFFFF : Nat) = 2 ^ 41 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem firstOf_small {f r : Nat} (hf : f < 2 ^ 41) (hr : r < 2 ^ 22) : firstOf (f + (r <<< 41)) = f := by
  obtain ⟨h1, h2, _⟩ := small_pack hf hr
  rw [firstOf, ite_eq_left h1, h2]

theorem restOf_small {f r : Nat} (hf : f < 2 ^ 41) (hr : r < 2 ^ 22) : restOf (f + (r <<< 41)) = r := by
  obtain ⟨h1, _, h3⟩ := small_pack hf hr
  rw [restOf, ite_eq_left h1, h3]

theorem firstOf_large {f : Nat} (hf : f < 2 ^ 128) (r : Nat) : firstOf (packLarge f r) = f := by
  rw [firstOf, packLarge, ite_eq_right (by omega), firstLarge]; omega

theorem restOf_large {f : Nat} (hf : f < 2 ^ 128) (r : Nat) : restOf (packLarge f r) = r := by
  rw [restOf, packLarge, ite_eq_right (by omega), restLarge]; omega

theorem firstOf_pack {f : Nat} (hf : f < 2 ^ 128) (r : Nat) : firstOf (pack f r) = f := by
  unfold pack
  split
  · next h => exact firstOf_small h.1 h.2
  · exact firstOf_large hf r

theorem restOf_pack {f : Nat} (hf : f < 2 ^ 128) (r : Nat) : restOf (pack f r) = r := by
  unfold pack
  split
  · next h => exact restOf_small h.1 h.2
  · exact restOf_large hf r

theorem firstOf_lt (x : Nat) : firstOf x < 2 ^ 128 := by
  unfold firstOf
  split
  · exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  · exact Nat.mod_lt _ (by decide)

/-- The kind can be read in both forms without knowing which it is. -/
theorem kind_eq (x : Nat) : x &&& 7 = firstOf x % 8 := by
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold firstOf
  split
  · rw [show (0x1FFFFFFFFFF : Nat) = 2 ^ 41 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · unfold firstLarge; omega

theorem firstOf_zero : firstOf 0 = 0 := by simp [firstOf]
theorem restOf_zero : restOf 0 = 0 := by simp [restOf]

/-! ## The accessors -/

theorem entryAt_lt {t : Array Nat} {p : Nat} (h : p < t.size) : entryAt t p = t[p] := dite_eq_left h
theorem entryAt_ge {t : Array Nat} {p : Nat} (h : ¬ p < t.size) : entryAt t p = 0 := dite_eq_right h

@[simp] theorem size_unpack (t : Array Nat) : (unpack t).size = 2 * t.size := by simp [unpack]

theorem first_eq (t : Array Nat) (p : Nat) : firstOf (entryAt t p) = numAt (unpack t) (2 * p) := by
  unfold numAt
  split
  · simp [unpack]
  · next h => rw [entryAt_ge (by simp at h; omega), firstOf_zero]

theorem secondAt_ge {t : Array Nat} {p : Nat} (h : ¬ p < t.size) : secondAt t p = 0 := by
  simp [secondAt, kindAt, endAt, entryAt_ge h, firstOf_zero, restOf_zero]

theorem second_eq (t : Array Nat) (p : Nat) : secondAt t p = numAt (unpack t) (2 * p + 1) := by
  unfold numAt
  split
  · have h1 : (2 * p + 1) % 2 = 1 := by omega
    have h2 : (2 * p + 1) / 2 = p := by omega
    simp [unpack, h1, h2]
  · next h => exact secondAt_ge (by simp at h; omega)

theorem kindAt_eq (t : Array Nat) (p : Nat) : kindAt t p = numAt (unpack t) (2 * p) % 8 := by
  rw [← first_eq, kindAt, kind_eq]

theorem startAt_eq (t : Array Nat) (p : Nat) : startAt t p = numAt (unpack t) (2 * p) / 8 := by
  rw [← first_eq, startAt, Nat.shiftRight_eq_div_pow]

theorem stringAt_eq {t : Array Nat} {p : Nat} (h : numAt (unpack t) (2 * p) % 8 = kString) :
    stringAt t p = numAt (unpack t) (2 * p + 1) := by
  rw [← kindAt_eq] at h
  rw [← second_eq, secondAt]; simp [h, kString, kArray, kObject]

theorem endAt_eq {t : Array Nat} {p : Nat} (h : numAt (unpack t) (2 * p) % 8 ≠ kString)
    (ha : numAt (unpack t) (2 * p) % 8 ≠ kArray) (ho : numAt (unpack t) (2 * p) % 8 ≠ kObject) :
    endAt t p = numAt (unpack t) (2 * p + 1) := by
  rw [← kindAt_eq] at h ha ho
  rw [← second_eq, secondAt]; simp only [h, ha, ho, or_self, ite_false]

/-- For an array or object that is no longer open. -/
theorem stopAt_eq {t : Array Nat} {p : Nat}
    (h : numAt (unpack t) (2 * p) % 8 = kArray ∨ numAt (unpack t) (2 * p) % 8 = kObject)
    (h0 : numAt (unpack t) (2 * p + 1) ≠ 0) : 2 * stopAt t p = numAt (unpack t) (2 * p + 1) := by
  rw [← kindAt_eq] at h
  rw [← second_eq, secondAt] at h0 ⊢
  simp only [h, ite_true] at h0 ⊢
  split
  · next e => exact absurd (ite_eq_left e) h0
  · rfl

/-! ## Entries that are made -/

theorem ext_numAt {s t : Array Nat} (h : s.size = t.size) (h' : ∀ p, numAt s p = numAt t p) : s = t := by
  refine Array.ext h fun i hi hi' => ?_
  have := h' i
  rwa [numAt, numAt, dite_eq_left hi, dite_eq_left hi'] at this

theorem numAt_push (t : Array Nat) (x p : Nat) : numAt (t.push x) p = if p = t.size then x else numAt t p := by
  unfold numAt
  by_cases h : p = t.size
  · subst h; simp
  · by_cases h' : p < t.size
    · rw [dite_eq_left (by simp; omega), dite_eq_left h', ite_eq_right h, Array.getElem_push_lt]
    · rw [dite_eq_right (by simp; omega), dite_eq_right h', ite_eq_right h]

theorem entryAt_push (t : Array Nat) (x p : Nat) : entryAt (t.push x) p = if p = t.size then x else entryAt t p :=
  numAt_push t x p

theorem secondAt_congr {s t : Array Nat} {p : Nat} (h : entryAt s p = entryAt t p) : secondAt s p = secondAt t p := by
  unfold secondAt kindAt stopAt stringAt endAt; rw [h]

/-- Two indices are equal if their entries are. -/
theorem unpack_ext {t : Array Nat} {s : Array Nat} (h : s.size = 2 * t.size)
    (h' : ∀ p, firstOf (entryAt t p) = numAt s (2 * p) ∧ secondAt t p = numAt s (2 * p + 1)) : unpack t = s := by
  refine ext_numAt (by simp [h]) fun p => ?_
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [show p = 2 * (p / 2) by omega, ← first_eq]; exact (h' _).1
  · rw [show p = 2 * (p / 2) + 1 by omega, ← second_eq]; exact (h' _).2

/-- A new entry. -/
theorem unpack_push (t : Array Nat) (x : Nat) :
    unpack (t.push x) = ((unpack t).push (firstOf x)).push (secondAt (t.push x) t.size) := by
  refine unpack_ext (by simp; omega) fun p => ?_
  simp only [numAt_push, Array.size_push, size_unpack]
  by_cases h : p = t.size
  · subst h
    refine ⟨?_, by simp⟩
    rw [entryAt_push, ite_eq_left rfl]; simp
  · have e : entryAt (t.push x) p = entryAt t p := by rw [entryAt_push, ite_eq_right h]
    rw [secondAt_congr e, e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨first_eq .., second_eq ..⟩

/-- The decoded parts of a new entry. -/
theorem secondAt_push {t : Array Nat} {x f r : Nat} (hf : firstOf x = f) (hr : restOf x = r) :
    secondAt (t.push x) t.size =
      if f % 8 = kArray ∨ f % 8 = kObject then if r = 0 then 0 else 2 * (t.size + r)
      else if f % 8 = kString then 2 * (f / 8) + r else f / 8 + r := by
  simp only [secondAt, kindAt, stopAt, stringAt, endAt, entryAt_push, ite_true, kind_eq, hf, hr, Nat.shiftRight_eq_div_pow]

/-! ## Entries that the indexer makes in words

On a machine with 32 bits the bound `0x4000000000` for `i` is 0, so that all entries have the large form. -/

theorem lt_bound {i : USize} (h : i < 0x4000000000) : USize.size = 2 ^ 64 ∧ i.toNat < 2 ^ 38 := by
  have h := USize.lt_iff_toNat_lt.1 h
  rcases USize.size_eq with e | e
  · have : (0x4000000000 : USize).toNat = 0x4000000000 % USize.size := USize.toNat_ofNat'
    rw [e] at this; omega
  · have : (0x4000000000 : USize).toNat = 0x4000000000 % USize.size := USize.toNat_ofNat'
    rw [e] at this; exact ⟨e, by omega⟩

theorem toNat_lit (hs : USize.size = 2 ^ 64) {n : Nat} (hn : n < 2 ^ 64) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', ← USize.size, hs]; exact Nat.mod_eq_of_lt hn

/-- The small form, computed in words. -/
theorem word_eq {f r : USize} (hs : USize.size = 2 ^ 64) (hf : f.toNat < 2 ^ 41) (hr : r.toNat < 2 ^ 22) :
    (f + r <<< 41).toNat = f.toNat + (r.toNat <<< 41) := by
  have hb : System.Platform.numBits = 64 := by
    rcases System.Platform.numBits_eq with e | e
    · rw [USize.size, e] at hs; omega
    · exact e
  have h41 : (41 : USize).toNat = 41 := by
    exact toNat_lit hs (n := 41) (by omega)
  have e : (r <<< 41).toNat = r.toNat <<< 41 := by
    rw [USize.toNat_shiftLeft, h41, hb, Nat.shiftLeft_eq, show 41 % 64 = 41 from rfl]; omega
  rw [USize.toNat_add, e, hb, Nat.shiftLeft_eq]; omega

theorem toNat_first {i k : USize} (hs : USize.size = 2 ^ 64) (hi : i.toNat < 2 ^ 38) (hk : k.toNat < 8) :
    (8 * i + k).toNat = 8 * i.toNat + k.toNat := by
  have h8 : (8 : USize).toNat = 8 := by
    exact toNat_lit hs (n := 8) (by omega)
  rw [USize.toNat_add, USize.toNat_mul, h8, ← USize.size, hs]; omega

theorem first_lt (i : USize) {k : Nat} (hk : k < 8) : 8 * i.toNat + k < 2 ^ 128 := by
  have := i.toNat_lt_size
  rcases USize.size_eq with e | e <;> omega

/-- The two parts of the entry of a number or literal. -/
theorem scalarEntry_parts {i e k : USize} (hk : k.toNat < 8) (h : i.toNat ≤ e.toNat) :
    firstOf (scalarEntry i e k) = 8 * i.toNat + k.toNat ∧ restOf (scalarEntry i e k) = e.toNat - i.toNat := by
  unfold scalarEntry
  split
  · next c =>
    obtain ⟨hs, hi⟩ := lt_bound c.1
    have hr := USize.lt_iff_toNat_lt.1 c.2
    have e1 := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 h)
    have e2 := toNat_first hs hi hk
    have h22 : (0x400000 : USize).toNat = 2 ^ 22 := by
      exact toNat_lit hs (n := 0x400000) (by omega)
    simp only
    rw [word_eq hs (by omega) (by omega), e1, e2]
    exact ⟨firstOf_small (by omega) (by omega), restOf_small (by omega) (by omega)⟩
  · exact ⟨firstOf_large (first_lt i hk) _, restOf_large (first_lt i hk) _⟩

/-- The two parts of the entry of a string or name. -/
theorem stringEntry_parts {i e : USize} {v : Nat} (hv : e.toNat = v / 2) (h : i.toNat ≤ e.toNat) :
    firstOf (stringEntry i e v) = 8 * i.toNat + kString ∧ restOf (stringEntry i e v) = v - 2 * i.toNat := by
  unfold stringEntry
  split
  · next c =>
    obtain ⟨hs, hi⟩ := lt_bound c.1
    have hr := USize.lt_iff_toNat_lt.1 c.2
    have e1 := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 h)
    have l1 : (1 : USize).toNat = 1 := toNat_lit hs (n := 1) (by omega)
    have l2 : (2 : USize).toNat = 2 := toNat_lit hs (n := 2) (by omega)
    have l21 : (0x200000 : USize).toNat = 0x200000 := toNat_lit hs (n := 0x200000) (by omega)
    have lv : (v % 2).toUSize.toNat = v % 2 := toNat_lit hs (n := v % 2) (by omega)
    have e2 := toNat_first (k := 1) hs hi (by omega)
    have e3 : (2 * (e - i) + (v % 2).toUSize).toNat = v - 2 * i.toNat := by
      rw [USize.toNat_add, USize.toNat_mul, l2, lv, ← USize.size, hs, e1]; omega
    simp only
    rw [word_eq hs (by omega) (by omega), e2, e3, l1]
    exact ⟨firstOf_small (by omega) (by omega), restOf_small (by omega) (by omega)⟩
  · exact ⟨firstOf_large (first_lt i (by decide)) _, restOf_large (first_lt i (by decide)) _⟩

/-- The two parts of the entry of an array or object that is still open. -/
theorem openEntry_parts {i k : USize} (hk : k.toNat < 8) :
    firstOf (openEntry i k) = 8 * i.toNat + k.toNat ∧ restOf (openEntry i k) = 0 := by
  unfold openEntry
  split
  · next c =>
    obtain ⟨hs, hi⟩ := lt_bound c
    rw [toNat_first hs hi hk]
    have h1 := firstOf_small (f := 8 * i.toNat + k.toNat) (r := 0) (by omega) (by omega)
    have h2 := restOf_small (f := 8 * i.toNat + k.toNat) (r := 0) (by omega) (by omega)
    simp only [Nat.zero_shiftLeft, Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  · exact ⟨firstOf_large (first_lt i hk) _, restOf_large (first_lt i hk) _⟩

theorem unpack_scalarEntry (t : Array Nat) {i e k : USize} (hk : k.toNat < 8) (h1 : k.toNat ≠ kString) (h2 : k.toNat ≠ kArray)
    (h3 : k.toNat ≠ kObject) (h : i.toNat ≤ e.toNat) :
    unpack (t.push (scalarEntry i e k)) = ((unpack t).push (8 * i.toNat + k.toNat)).push e.toNat := by
  obtain ⟨hf, hr⟩ := scalarEntry_parts hk h
  have hm : (8 * i.toNat + k.toNat) % 8 = k.toNat := by omega
  rw [unpack_push, secondAt_push hf hr, hf, hm, ite_eq_right (not_or.2 ⟨h2, h3⟩), ite_eq_right h1]
  congr 1; omega

theorem unpack_stringEntry (t : Array Nat) {i e : USize} {v : Nat} (hv : e.toNat = v / 2) (h : i.toNat ≤ e.toNat) :
    unpack (t.push (stringEntry i e v)) = ((unpack t).push (8 * i.toNat + kString)).push v := by
  obtain ⟨hf, hr⟩ := stringEntry_parts hv h
  have hm : (8 * i.toNat + kString) % 8 = kString := by simp only [kString]; omega
  rw [unpack_push, secondAt_push hf hr, hf, hm, ite_eq_right (by decide), ite_eq_left rfl]
  congr 1; simp only [kString]; omega

theorem unpack_openEntry (t : Array Nat) {i k : USize} (hk : k.toNat = kArray ∨ k.toNat = kObject) :
    unpack (t.push (openEntry i k)) = ((unpack t).push (8 * i.toNat + k.toNat)).push 0 := by
  have hk' : k.toNat < 8 := by rcases hk with e | e <;> rw [e] <;> decide
  obtain ⟨hf, hr⟩ := openEntry_parts (i := i) hk'
  have hm : (8 * i.toNat + k.toNat) % 8 = k.toNat := by omega
  rw [unpack_push, secondAt_push hf hr, hf, hm, ite_eq_left hk, ite_eq_left rfl]

/-! ## The end of an array or object -/

@[simp] theorem size_setRest (t : Array Nat) (p r : Nat) : (setRest t p r).size = t.size := by
  unfold setRest; split <;> simp

theorem entryAt_setRest {t : Array Nat} {p r : Nat} (h : p < t.size) (q : Nat) :
    entryAt (setRest t p r) q = if q = p then pack (firstOf (entryAt t p)) r else entryAt t q := by
  rw [setRest, dite_eq_left h, entryAt_lt h]
  by_cases hq : q < t.size
  · rw [entryAt_lt (by simpa using hq), Array.getElem_set, entryAt_lt hq]
    by_cases e : p = q
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  · rw [entryAt_ge (by simpa using hq), entryAt_ge hq, ite_eq_right (by omega)]

/-- The kinds stay. -/
theorem kindAt_setRest (t : Array Nat) (p r q : Nat) : kindAt (setRest t p r) q = kindAt t q := by
  by_cases h : p < t.size
  · rw [kindAt, kindAt, entryAt_setRest h]
    split
    · next e => rw [kind_eq, kind_eq, firstOf_pack (firstOf_lt _), e]
    · rfl
  · rw [setRest, dite_eq_right h]

theorem unpack_setRest {t : Array Nat} {o n : Nat} (h : o < t.size) (hk : kindAt t o = kArray ∨ kindAt t o = kObject)
    (hn : 0 < n) : unpack (setRest t o n) = (unpack t).set! (2 * o + 1) (2 * (o + n)) := by
  have num : ∀ p, numAt ((unpack t).set! (2 * o + 1) (2 * (o + n))) p =
      if p = 2 * o + 1 then 2 * (o + n) else numAt (unpack t) p := by
    intro p
    unfold numAt
    by_cases hp : p < (unpack t).size
    · rw [dite_eq_left (by simpa using hp), dite_eq_left hp]
      simp only [Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds (by simpa using hp)]
      simp only [eq_comm]
    · rw [dite_eq_right (by simpa using hp), dite_eq_right hp, ite_eq_right (by simp at hp; omega)]
  refine unpack_ext (by simp) fun p => ?_
  rw [num, num, ite_eq_right (by omega), entryAt_setRest h]
  by_cases e : p = o
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl, firstOf_pack (firstOf_lt _), first_eq]
    refine ⟨rfl, ?_⟩
    rw [secondAt, kindAt_setRest, stopAt, entryAt_setRest h, ite_eq_left rfl, restOf_pack (firstOf_lt _)]
    simp only [hk, ite_true]; exact ite_eq_right (by omega)
  · rw [ite_eq_right e, ite_eq_right (by omega), ← first_eq, ← second_eq]
    exact ⟨rfl, secondAt_congr (by rw [entryAt_setRest h, ite_eq_right e])⟩

/-- The kind of an array or object that has just begun. -/
theorem kindAt_openEntry (t : Array Nat) {i k : USize} (hk : k.toNat < 8) : kindAt (t.push (openEntry i k)) t.size = k.toNat := by
  rw [kindAt, entryAt_push, ite_eq_left rfl, kind_eq, (openEntry_parts hk).1]; omega

/-- The machine ends an array or object in the same way. -/
theorem close_setRest {t : Array Nat} {o : Nat} (h : o < t.size) (hk : kindAt t o = kArray ∨ kindAt t o = kObject) (st : Stack) :
    close (2 * o) (unpack t) st = ⟨.after, unpack (setRest t o (t.size - o)), st⟩ := by
  rw [close, unpack_setRest h hk (by omega), size_unpack, show o + (t.size - o) = t.size by omega]

/-- The numbers of the kinds, in words. -/
theorem toNat_kind {n : Nat} (h : n < 8) : (USize.ofNat n).toNat = n := by
  rw [USize.toNat_ofNat', ← USize.size]
  rcases USize.size_eq with e | e <;> rw [e] <;> omega

end JsonLib.Internal
