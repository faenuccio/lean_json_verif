/-
# Numbers from the text

`number_eq`: the function `number` of `JsonLib.Internal.Digits`, applied to a number of the text, gives the
decimal that the specification assigns to it. Before that `digits_eq`: the digits are read as `digitsVal` reads them, however many they are.
-/
module

public import JsonLibVerif.Text
public import JsonLibVerif.Number
public import JsonLib.Internal.Digits
public import JsonSpec.Proofs.Number
public import JsonSpec.Proofs.Numerals

public section

namespace JsonLib

open JsonSpec

namespace Internal

/-! ## Pieces of the text -/

/-- The byte of an ASCII character (American Standard Code for Information Interchange). -/
@[expose] def code (c : Char) : UInt8 := UInt8.ofNat c.toNat

theorem code_toNat {c : Char} (h : c.toNat < 128) : (code c).toNat = c.toNat :=
  UInt8.toNat_ofNat_of_lt' (Nat.lt_trans h (by decide))

theorem code_inj {c c' : Char} (h : c.toNat < 128) (h' : c'.toNat < 128) (e : code c = code c') : c = c' := by
  rw [← Char.toNat_inj, ← code_toNat h, ← code_toNat h', e]

theorem utf8String_ascii {cs : List Char} (h : ∀ c ∈ cs, c.toNat < 128) : utf8String cs = cs.map code := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have e : utf8 c = [code c] := by
      have := h c List.mem_cons_self
      unfold utf8 code
      simp only
      rw [ite_eq_left (by omega)]
    rw [List.map_cons, ← ih fun c hc => h c (List.mem_cons_of_mem _ hc), ← List.singleton_append (l := cs),
      JsonSpec.utf8String_append, utf8String_singleton, e]
    rfl

/-- From `i` to `j` the text is `cs`. -/
structure Piece (a : ByteArray) (i j : USize) (cs : List Char) : Prop where
  rest : ∃ bs, Rest a i (cs.map code ++ bs)
  stop : j.toNat = i.toNat + cs.length

variable {a : ByteArray} {i j m : USize} {c : Char} {cs cs' ds : List Char}

theorem Piece.split (h : Piece a i j (cs ++ cs')) (hm : m.toNat = i.toNat + cs.length) :
    Piece a i m cs ∧ Piece a m j cs' := by
  obtain ⟨⟨bs, h1⟩, h2⟩ := h
  rw [List.map_append, List.append_assoc] at h1
  rw [List.length_append] at h2
  have hr := h1.size
  have hs := h1.small
  simp only [List.length_append, List.length_map] at hr
  have hle : i ≤ m := USize.le_iff_toNat_le.2 (by omega)
  have hd : (m - i).toNat = cs.length := by rw [USize.toNat_sub_of_le _ _ hle]; omega
  have e : i + (m - i) = m := by
    rw [← USize.toNat_inj, h1.toNat_add (by simp [hd]), hd, hm]
  have := h1.add (k := m - i) (by rw [hd, List.length_map])
  rw [e] at this
  exact ⟨⟨⟨_, h1⟩, hm⟩, ⟨⟨_, this⟩, by omega⟩⟩

theorem Piece.byteAt (h : Piece a i j (c :: cs)) : byteAt a i = code c :=
  let ⟨⟨_, h⟩, _⟩ := h; h.byteAt_zero

theorem Piece.succ (h : Piece a i j (c :: cs)) : (i + 1).toNat = i.toNat + 1 := by
  obtain ⟨⟨_, h⟩, _⟩ := h
  rw [h.toNat_add (by rw [toNat_one]; simp), toNat_one]

theorem Piece.tail (h : Piece a i j (c :: cs)) : Piece a (i + 1) j cs :=
  (Piece.split (cs := [c]) h h.succ).2

theorem Piece.lt (h : Piece a i j (c :: cs)) : i < j := by
  rw [USize.lt_iff_toNat_lt, h.stop, List.length_cons]; omega

theorem Piece.not_lt (h : Piece a i j []) : ¬ i < j := by
  rw [USize.lt_iff_toNat_lt, h.stop, List.length_nil]; omega

theorem Piece.lt_size (h : Piece a i j (c :: cs)) : i < a.usize :=
  let ⟨⟨_, h⟩, _⟩ := h; h.lt (by simp)

theorem Piece.uget (h : Piece a i j (c :: cs)) (h' : i.toNat < a.size) : a.uget i h' = code c := by
  rw [← h.byteAt, Internal.byteAt, dite_eq_left h.lt_size]

theorem Piece.le (h : Piece a i j cs) : i.toNat ≤ j.toNat ∧ j.toNat ≤ a.size := by
  obtain ⟨⟨_, h⟩, e⟩ := h
  have := h.size
  simp only [List.length_append, List.length_map] at this
  omega

theorem Piece.small (h : Piece a i j cs) : a.size < USize.size := let ⟨⟨_, h⟩, _⟩ := h; h.small

/-! ## Digits -/

theorem digit_toNat (h : IsDigit c) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := h

theorem digit_ascii (h : IsDigit c) : c.toNat < 128 := by have := digit_toNat h; omega

theorem digit_val (c : Char) : digitVal c = c.toNat - 48 := rfl

theorem digit_ne (h : IsDigit c) {c' : Char} (h' : c'.toNat < 48 ∨ 57 < c'.toNat ∧ c'.toNat < 128) :
    code c ≠ code c' := by
  have := digit_toNat h
  intro e
  cases code_inj (by omega) (by omega) e
  omega

theorem digit_sub (h : IsDigit c) : (code c - 0x30).toUInt64.toNat = digitVal c := by
  have := digit_toNat h
  have e := code_toNat (digit_ascii h)
  rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by rw [e]; exact this.1)), e]
  rfl

theorem digitsVal_lt (h : ∀ c ∈ ds, IsDigit c) : digitsVal ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons c ds ih =>
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have h9 : digitVal c ≤ 9 := by
      have := digit_toNat (h c List.mem_cons_self); rw [digit_val c]; omega
    rw [digitsVal_cons, List.length_cons, Nat.pow_succ]
    have := Nat.mul_le_mul_right (10 ^ ds.length) h9
    omega

theorem digitsVal_zeros (h : ∀ c ∈ ds, c = '0') : digitsVal ds = 0 := by
  induction ds with
  | nil => rfl
  | cons c ds ih =>
    rw [digitsVal_cons, h c List.mem_cons_self, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [digitVal]

/-- The digits of a text with a decimal point. -/
@[expose] def noPoint (cs : List Char) : List Char := cs.filter (· ≠ '.')

theorem noPoint_digits (h : ∀ c ∈ ds, IsDigit c) : noPoint ds = ds := by
  refine List.filter_eq_self.2 fun c hc => ?_
  have := digit_toNat (h c hc)
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  rintro rfl
  revert this; decide

theorem digits64_eq : ∀ (cs : List Char) {i : USize} {acc : UInt64}, Piece a i j cs →
    (∀ c ∈ cs, IsDigit c ∨ c = '.') →
    acc.toNat * 10 ^ (noPoint cs).length + digitsVal (noPoint cs) < 2 ^ 64 →
    (digits64 a i j acc).toNat = acc.toNat * 10 ^ (noPoint cs).length + digitsVal (noPoint cs) := by
  intro cs
  induction cs with
  | nil =>
    intro i acc h _ _
    rw [digits64]
    simp only [h.not_lt, ite_false, dite_eq_ite, ite_self]
    simp [noPoint]
  | cons c cs ih =>
    intro i acc h hc hb
    have hc' : ∀ c ∈ cs, IsDigit c ∨ c = '.' := fun c h => hc c (List.mem_cons_of_mem _ h)
    rw [digits64, dite_eq_left h.lt_size, ite_eq_left h.lt]
    simp only [h.uget]
    rcases hc c List.mem_cons_self with hd | rfl
    · have e : noPoint (c :: cs) = c :: noPoint cs := by
        have := noPoint_digits (ds := [c]) (by simpa using hd)
        rw [← List.singleton_append (l := cs), noPoint, List.filter_append]
        exact congrArg (· ++ noPoint cs) this
      rw [e, digitsVal_cons, List.length_cons, Nat.pow_succ] at hb ⊢
      have hp : 0 < 10 ^ (noPoint cs).length := Nat.pow_pos (by decide)
      have e2 : acc.toNat * (10 ^ (noPoint cs).length * 10) + (digitVal c * 10 ^ (noPoint cs).length + digitsVal (noPoint cs))
          = (acc.toNat * 10 + digitVal c) * 10 ^ (noPoint cs).length + digitsVal (noPoint cs) := by grind
      rw [e2] at hb ⊢
      have hlt : acc.toNat * 10 + digitVal c < 2 ^ 64 := by
        have := Nat.le_mul_of_pos_right (acc.toNat * 10 + digitVal c) hp
        omega
      have e1 : (acc * 10 + (code c - 0x30).toUInt64).toNat = acc.toNat * 10 + digitVal c := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, digit_sub hd]
        show (acc.toNat * 10 % 2 ^ 64 + digitVal c) % 2 ^ 64 = _
        omega
      rw [ite_eq_right (show ¬ code c = 0x2E from digit_ne hd (c' := '.') (by decide)), ih h.tail hc' (by rw [e1]; exact hb), e1]
    · rw [ite_eq_left (show code '.' = 0x2E by decide)]
      have e : noPoint ('.' :: cs) = noPoint cs := by simp [noPoint]
      rw [e] at hb ⊢
      exact ih h.tail hc' hb

theorem digits64_short (h : Piece a i j cs) (hc : ∀ c ∈ cs, IsDigit c ∨ c = '.') (hl : (noPoint cs).length ≤ 19) :
    (digits64 a i j 0).toNat = digitsVal (noPoint cs) := by
  have hd : ∀ c ∈ noPoint cs, IsDigit c := by
    intro c h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact (hc c h1).resolve_right (by simpa using h2)
  have := digitsVal_lt hd
  have := Nat.pow_le_pow_right (n := 10) (by decide) hl
  have e := digits64_eq cs (acc := 0) h hc (by simp only [UInt64.toNat_zero]; omega)
  simpa using e

/-- The powers that `halves` uses: the first is `10^w`, the last `10^18`. -/
inductive Powers : List Nat → Nat → Prop
  | one : Powers [10 ^ 18] 18
  | double {ps w} : Powers ps w → Powers (10 ^ (2 * w) :: ps) (2 * w)

theorem powers_spec {n : Nat} : ∀ (fuel : Nat) {w p : Nat} {ps : List Nat}, Powers (p :: ps) w → p = 10 ^ w →
    n ≤ 2 * w * 2 ^ fuel → ∀ {r : List Nat × Nat}, powers n w p ps fuel = r → Powers r.1 r.2 ∧ n ≤ 2 * r.2 := by
  intro fuel
  induction fuel with
  | zero => intro w p ps h _ hn r hr; subst hr; exact ⟨h, by simpa [powers] using hn⟩
  | succ fuel ih =>
    intro w p ps h hp hn r hr
    rw [powers] at hr
    split at hr
    · next h' => subst hr; exact ⟨h, h'⟩
    · have e : p * p = 10 ^ (2 * w) := by rw [hp, ← Nat.pow_add]; congr 1; omega
      rw [e] at hr
      exact ih h.double rfl (by rw [Nat.pow_succ] at hn; grind) hr

theorem halves_eq {ps : List Nat} {w : Nat} (hp : Powers ps w) : ∀ {i j : Nat} {ds : List Char},
    Piece a i.toUSize j.toUSize ds → i.toUSize.toNat = i → j.toUSize.toNat = j → (∀ c ∈ ds, IsDigit c) →
    ds.length ≤ 2 * w → halves a i j w ps = digitsVal ds := by
  have base : ∀ {i j w : Nat} {ds : List Char}, Piece a i.toUSize j.toUSize ds → (∀ c ∈ ds, IsDigit c) →
      ds.length ≤ 18 → halves a i j w [] = digitsVal ds := by
    intro i j w ds h hd hl
    rw [halves, digits64_short h (fun c h => .inl (hd c h)) (by rw [noPoint_digits hd]; omega), noPoint_digits hd]
  have step : ∀ {w : Nat} {ps : List Nat} {i j : Nat} {ds : List Char},
      (∀ {i j : Nat} {ds : List Char}, Piece a i.toUSize j.toUSize ds → i.toUSize.toNat = i → j.toUSize.toNat = j →
        (∀ c ∈ ds, IsDigit c) → ds.length ≤ w → halves a i j (w / 2) ps = digitsVal ds) →
      Piece a i.toUSize j.toUSize ds → i.toUSize.toNat = i → j.toUSize.toNat = j → (∀ c ∈ ds, IsDigit c) →
      ds.length ≤ 2 * w → halves a i j w (10 ^ w :: ps) = digitsVal ds := by
    intro w ps i j ds ih h hi hj hd hl
    have hs := h.stop
    rw [hi, hj] at hs
    rw [halves]
    split
    · exact ih h hi hj hd (by omega)
    · have hm : (j - w).toUSize.toNat = j - w :=
        USize.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le j w) (by have := h.le; have := h.small; omega))
      have hk : (ds.take (ds.length - w)).length = ds.length - w := by rw [List.length_take]; omega
      rw [← List.take_append_drop (ds.length - w) ds] at h
      obtain ⟨h1, h2⟩ := h.split (m := (j - w).toUSize) (by rw [hm, hi, hk]; omega)
      have hk' : (ds.drop (ds.length - w)).length = w := by rw [List.length_drop]; omega
      rw [ih h1 hi hm (fun c h => hd c (List.mem_of_mem_take h)) (by omega),
        ih h2 hm hj (fun c h => hd c (List.mem_of_mem_drop h)) (by omega)]
      conv => rhs; rw [← List.take_append_drop (ds.length - w) ds, digitsVal_append, hk']
  induction hp with
  | one => exact fun h hi hj hd hl => step (fun h _ _ hd hl => base h hd hl) h hi hj hd hl
  | @double ps w _ ih =>
    intro i j ds h hi hj hd hl
    refine step (fun h hi hj hd hl => ?_) h hi hj hd hl
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ih h hi hj hd hl

theorem longDigits_eq (h : Piece a i j ds) (hd : ∀ c ∈ ds, IsDigit c) :
    longDigits a i.toNat j.toNat = digitsVal ds := by
  have hs := h.stop
  have hlen : j.toNat - i.toNat = ds.length := by omega
  have hb : ds.length ≤ 2 * 18 * 2 ^ ds.length.log2 := by
    have := Nat.lt_log2_self (n := ds.length)
    rw [Nat.pow_succ] at this
    omega
  rw [longDigits, hlen, log2_eq]
  obtain ⟨h1, h2⟩ := powers_spec _ .one rfl hb rfl
  have e : ∀ k : USize, k.toNat.toUSize = k := fun k => USize.ofNat_toNat
  exact halves_eq h1 (by rw [e, e]; exact h) (by rw [e]) (by rw [e]) hd h2

theorem toNat_small {k : Nat} (h : k < 2 ^ 32) : (USize.ofNat k).toNat = k :=
  USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)

theorem Piece.length_le (h : Piece a i j cs) {k : Nat} (hk : k < 2 ^ 32) :
    j - i ≤ USize.ofNat k ↔ cs.length ≤ k := by
  have := h.le
  rw [USize.le_iff_toNat_le, toNat_small hk, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 this.1), h.stop]
  omega

/-- **The digits of a piece of text**, any number of them. -/
theorem digits_eq (h : Piece a i j ds) (hd : ∀ c ∈ ds, IsDigit c) : digits a i j = digitsVal ds := by
  rw [digits]
  split
  · next hl =>
    have hl := (h.length_le (k := 18) (by decide)).1 hl
    rw [digits64_short h (fun c h => .inl (hd c h)) (by rw [noPoint_digits hd]; omega), noPoint_digits hd]
  · exact longDigits_eq h hd

/-! ## The parts of a number -/

/-- A text without digits at its beginning: it is empty or begins with a point, `e` or `E`. -/
@[expose] def AfterDigits (cs : List Char) : Prop := ∀ c r, cs = c :: r → c = '.' ∨ c = 'e' ∨ c = 'E'

theorem pointEnd_eq : ∀ (ds : List Char) {i : USize}, Piece a i j (ds ++ cs) → (∀ c ∈ ds, IsDigit c) → AfterDigits cs →
    (pointEnd a i j).toNat = i.toNat + ds.length := by
  intro ds
  induction ds with
  | nil =>
    intro i h _ hc
    cases cs with
    | nil =>
      rw [pointEnd]
      simp only [(show Piece a i j [] from h).not_lt, ite_false, dite_eq_ite, ite_self]
      exact h.stop
    | cons c cs =>
      have h : Piece a i j (c :: cs) := h
      rw [pointEnd, dite_eq_left h.lt_size, ite_eq_left h.lt]
      simp only [h.uget]
      rw [ite_eq_left]; · rfl
      rcases hc c cs rfl with rfl | rfl | rfl <;> decide
  | cons c ds ih =>
    intro i h hd hc
    have h : Piece a i j (c :: (ds ++ cs)) := h
    have hcd := hd c List.mem_cons_self
    rw [pointEnd, dite_eq_left h.lt_size, ite_eq_left h.lt]
    simp only [h.uget]
    rw [ite_eq_right, ih h.tail (fun c hc => hd c (List.mem_cons_of_mem _ hc)) hc, h.succ, List.length_cons]
    · omega
    · rintro (e | e | e)
      · exact digit_ne hcd (c' := '.') (by decide) e
      · exact digit_ne hcd (c' := 'e') (by decide) e
      · exact digit_ne hcd (c' := 'E') (by decide) e

theorem zerosStart_eq : ∀ (n : Nat) {cs : List Char} {j : USize}, cs.length = n → Piece a i j cs →
    (∀ c ∈ cs, c.toNat < 128) →
    ∃ x y, cs = x ++ y ∧ (∀ c ∈ y, c = '0' ∨ c = '.') ∧ (zerosStart a i j).toNat = i.toNat + x.length := by
  intro n
  induction n with
  | zero =>
    intro cs j hn h _
    cases List.eq_nil_of_length_eq_zero hn
    exact ⟨[], [], rfl, by simp, by rw [zerosStart, dite_eq_right h.not_lt]; rfl⟩
  | succ n ih =>
    intro cs j hn h ha
    have hne : cs ≠ [] := by rintro rfl; cases hn
    obtain ⟨cs, c, rfl⟩ : ∃ l c, cs = l ++ [c] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
    have hs := h.stop
    simp only [List.length_append, List.length_singleton] at hn hs
    have h1 : (1 : USize) ≤ j := USize.le_iff_toNat_le.2 (by rw [toNat_one]; omega)
    obtain ⟨h2, h3⟩ := h.split (m := j - 1) (by rw [USize.toNat_sub_of_le _ _ h1, toNat_one]; omega)
    have hc := ha c (by simp)
    rw [zerosStart, dite_eq_left (USize.lt_iff_toNat_lt.2 (by omega))]
    simp only [h3.byteAt]
    split
    · next h0 =>
      obtain ⟨x, y, rfl, hy, e⟩ := ih (by omega) h2 fun c hc => ha c (by simp [hc])
      refine ⟨x, y ++ [c], by simp, ?_, e⟩
      intro c' hc'
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact hy c' hc'
      · cases List.mem_singleton.1 hc'
        exact h0.imp (code_inj (c' := '0') hc (by decide)) (code_inj (c' := '.') hc (by decide))
    · exact ⟨cs ++ [c], [], by simp, by simp, by simpa using hs⟩

theorem exponent_eq {x : Int} (h : Piece a i j cs) (hx : (cs = [] ∧ x = 0) ∨ ExpText cs x) :
    (if i < j then exponent a (i + 1) j else 0) = x := by
  rcases hx with ⟨rfl, rfl⟩ | hx
  · rw [ite_eq_right h.not_lt]
  · cases hx with
    | @plain e ds he hne hd =>
      rw [ite_eq_left h.lt, exponent]
      have h1 := h.tail
      cases ds with
      | nil => exact absurd rfl hne
      | cons c ds =>
        have hc := hd c List.mem_cons_self
        simp only [h1.byteAt]
        rw [ite_eq_right (show ¬ code c = 0x2D from digit_ne hc (c' := '-') (by decide)),
          ite_eq_right (show ¬ code c = 0x2B from digit_ne hc (c' := '+') (by decide)), digits_eq h1 hd]
    | @plus e ds he hne hd =>
      rw [ite_eq_left h.lt, exponent]
      have h1 := h.tail
      simp only [h1.byteAt]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), digits_eq h1.tail hd]
    | @minus e ds he hne hd =>
      rw [ite_eq_left h.lt, exponent]
      have h1 := h.tail
      simp only [h1.byteAt]
      rw [ite_eq_left (by decide), digits_eq h1.tail hd]

theorem ExpText_after {x : Int} (h : (cs = [] ∧ x = 0) ∨ ExpText cs x) : AfterDigits cs := by
  rintro c r rfl
  rcases h with ⟨h, _⟩ | h
  · cases h
  · cases h <;> exact .inr ‹_›

/-! ## The number -/

theorem AfterDigits.point {r : List Char} : AfterDigits ('.' :: r) := by
  rintro c r' e; cases e; exact .inl rfl

/-- What `number` computes once the exponent `x` is read: `D` are the digits from `i` to `m`, with the point. -/
theorem number_core {neg : Bool} {int fracPart frac : List Char} {x : Int} {p : USize}
    (h : Piece a i m (int ++ fracPart)) (hp : p.toNat = i.toNat + int.length) (hi : ∀ c ∈ int, IsDigit c)
    (hf : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac) :
    (let q := zerosStart a i m
      if q = i then JsonNumber.zero
      else if q ≤ p then JsonNumber.make neg (digits a i q) (x + (p - q).toNat)
      else
        let f := q - p - 1
        let c := if q - i ≤ 19 then (digits64 a i q 0).toNat
          else digits a i p * 10 ^ f.toNat + digits a (p + 1) q
        JsonNumber.make neg c (x - f.toNat)).decimal.toRat = numeralValue neg int frac x := by
  have hfd : ∀ c ∈ frac, IsDigit c := by
    rcases hf with ⟨_, rfl⟩ | hf
    · simp
    · exact hf.2.2
  have hD : ∀ c ∈ int ++ fracPart, IsDigit c ∨ c = '.' := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact .inl (hi c hc)
    · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _, hf⟩
      · cases hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr rfl
        · exact .inl (hf c hc)
  obtain ⟨y, z, e, hz, hq⟩ := zerosStart_eq _ rfl h fun c hc =>
    (hD c hc).elim digit_ascii fun h => by rw [h]; decide
  have hz0 : ∀ c ∈ z, IsDigit c → c = '0' := fun c hc hd => (hz c hc).resolve_right fun e => by
    subst e; revert hd; unfold IsDigit; decide
  rw [e] at h
  obtain ⟨h1, h2⟩ := h.split hq
  generalize zerosStart a i m = q at hq h1 h2 ⊢
  have hrest : (∃ w, y = int ++ '.' :: w ∧ fracPart = '.' :: frac ∧ frac = w ++ z) ∨
      ∃ w, int = y ++ w ∧ z = w ++ fracPart := by
    rcases List.append_eq_append_iff.1 e with ⟨w, e1, e2⟩ | ⟨w, e1, e2⟩
    · cases w with
      | nil => exact .inr ⟨[], by simpa using e1.symm, by simpa using e2.symm⟩
      | cons c w =>
        rcases hf with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at e2; cases e2
        · rw [h, List.cons_append, List.cons.injEq] at e2
          obtain ⟨rfl, e2⟩ := e2
          exact .inl ⟨w, e1, h, e2⟩
    · exact .inr ⟨w, e1, e2⟩
  dsimp only
  rcases hrest with ⟨w, rfl, _, rfl⟩ | ⟨w, rfl, rfl⟩
  · -- there are digits after the point, `w`, followed by the zeros `z`
    rw [List.length_append, List.length_cons] at hq
    have hw : ∀ c ∈ w, IsDigit c := fun c h => hfd c (by simp [h])
    have hiw : ∀ c ∈ int ++ w, IsDigit c := fun c h => (List.mem_append.1 h).elim (hi c) (hw c)
    obtain ⟨h3, h4⟩ := h1.split hp
    have hle : p ≤ q := USize.le_iff_toNat_le.2 (by omega)
    have h1p : (1 : USize) ≤ q - p := USize.le_iff_toNat_le.2 (by
      rw [toNat_one, USize.toNat_sub_of_le _ _ hle]; omega)
    have hk : (q - p - 1).toNat = w.length := by
      rw [USize.toNat_sub_of_le _ _ h1p, USize.toNat_sub_of_le _ _ hle, toNat_one]; omega
    have hn : noPoint (int ++ '.' :: w) = int ++ w := by
      have e1 := noPoint_digits hi
      have e2 := noPoint_digits hw
      unfold noPoint at *
      rw [List.filter_append, e1, List.filter_cons_of_neg (by simp), e2]
    have hc : (if q - i ≤ 19 then (digits64 a i q 0).toNat
        else digits a i p * 10 ^ w.length + digits a (p + 1) q) = digitsVal (int ++ w) := by
      split
      · next hl =>
        have hl := (h1.length_le (k := 19) (by decide)).1 hl
        rw [List.length_append, List.length_cons] at hl
        rw [digits64_short h1 (fun c h => ?_) (by rw [hn, List.length_append]; omega), hn]
        rcases List.mem_append.1 h with h | h
        · exact .inl (hi c h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr rfl
          · exact .inl (hw c h)
      · rw [digits_eq h3 hi, digits_eq h4.tail hw, digitsVal_append]
    rw [ite_eq_right (by rw [← USize.toNat_inj]; omega), ite_eq_right (by rw [USize.le_iff_toNat_le]; omega), hk, hc,
      JsonNumber.make_toRat, numeralValue, digitsVal_append, digitsVal_append,
      digitsVal_zeros fun c h => hz0 c h (hfd c (by simp [h])), Nat.add_zero, List.length_append, Rat.mul_assoc]
    congr 1
    rw [Int.sub_eq_add_neg, Decimal.ten_zpow_add, Rat.zpow_neg, Rat.zpow_natCast, Rat.div_def]
    have e1 : (10 : Rat) ^ w.length ≠ 0 := by rw [← Rat.zpow_natCast]; exact Decimal.ten_zpow_ne_zero _
    have e2 : (10 : Rat) ^ z.length ≠ 0 := by rw [← Rat.zpow_natCast]; exact Decimal.ten_zpow_ne_zero _
    push_cast
    have e3 : (10 : Rat) ^ (w.length + z.length) = (10 : Rat) ^ w.length * (10 : Rat) ^ z.length := by
      rw [← Rat.zpow_natCast, Int.natCast_add, Decimal.ten_zpow_add, Rat.zpow_natCast, Rat.zpow_natCast]
    rw [e3]
    grind
  · -- the digits after `y`, `w` and those after the point, are zeros
    have hy : ∀ c ∈ y, IsDigit c := fun c h => hi c (by simp [h])
    have e1 : digitsVal w = 0 := digitsVal_zeros fun c h => hz0 c (by simp [h]) (hi c (by simp [h]))
    have e2 : digitsVal frac = 0 := digitsVal_zeros fun c hc => by
      refine hz0 c ?_ (hfd c hc)
      rcases hf with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · cases hc
      · simp [hc]
    rw [List.length_append] at hp
    have e3 : numeralValue neg (y ++ w) frac x = (if neg then -1 else 1) * ((digitsVal y : Nat) * (10 : Rat) ^ (x + (w.length : Nat))) := by
      rw [numeralValue, digitsVal_append, e1, e2, Decimal.ten_zpow_add, Rat.zpow_natCast]
      push_cast
      grind
    rw [e3]
    split
    · next h0 =>
      subst h0
      cases List.eq_nil_of_length_eq_zero (l := y) (by omega)
      rw [JsonNumber.zero_toRat]; simp
    · rw [ite_eq_left (USize.le_iff_toNat_le.2 (by omega)), digits_eq h1 hy, JsonNumber.make_toRat,
        USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by omega)), hp, hq]
      congr 4
      omega

/-- **The number of a piece of text.** -/
theorem number_toRat {x : List Char} {d : Decimal} (h : Piece a i j x) (hx : NumberText .none x d) :
    (number a i j).decimal.toRat = d.toRat := by
  obtain ⟨neg, int, fracPart, frac, expPart, exp, _, hint, hfrac, hexp, _, _, hv⟩ := hx
  have hi : ∀ c ∈ int, IsDigit c := by
    cases hint with
    | zero => simp; unfold IsDigit; decide
    | nonzero h1 h2 =>
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨Char.le_trans (by decide) h1.1, h1.2⟩
      · exact h2 c hc
  have hne : int ≠ [] := by cases hint <;> simp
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
  rw [hv, number]
  simp only [hs.1]
  replace h := hs.2
  generalize (if neg then i + 1 else i) = i at h ⊢
  have haf := ExpText_after hexp
  have hp := pointEnd_eq int h hi (by
    rcases hfrac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact haf
    · exact .point)
  generalize pointEnd a i j = p at hp ⊢
  obtain ⟨_, h2⟩ := h.split hp
  have hm : (if byteAt a p = 0x2E ∧ p < j then pointEnd a (p + 1) j else p).toNat =
      i.toNat + (int ++ fracPart).length := by
    rcases hfrac with ⟨rfl, _⟩ | ⟨rfl, _, hf⟩
    · rw [ite_eq_right, hp, List.append_nil]
      rintro ⟨h3, h4⟩
      cases expPart with
      | nil => exact absurd h4 (show Piece a p j [] from h2).not_lt
      | cons c r =>
        have h2 : Piece a p j (c :: r) := h2
        rw [h2.byteAt] at h3
        rcases hexp with ⟨h, _⟩ | h
        · cases h
        · have he : c = 'e' ∨ c = 'E' := by cases h <;> assumption
          rcases he with rfl | rfl <;> exact absurd h3 (by decide)
    · have h2 : Piece a p j ('.' :: (frac ++ expPart)) := h2
      rw [ite_eq_left ⟨by rw [h2.byteAt]; decide, h2.lt⟩, pointEnd_eq frac h2.tail hf haf, h2.succ, hp,
        List.length_append, List.length_cons]
      omega
  generalize (if byteAt a p = 0x2E ∧ p < j then pointEnd a (p + 1) j else p) = m at hm ⊢
  rw [← List.append_assoc] at h
  obtain ⟨h3, h4⟩ := h.split hm
  rw [exponent_eq h4 hexp]
  simp only [pow10_eq]
  exact number_core h3 hp hi hfrac

/-- **The number of an entry** is the one that the specification gives to its text. -/
theorem number_eq {A x B : List Char} {d : Decimal} (hs : a.size < USize.size)
    (hT : utf8String (A ++ x ++ B) = a.data.toList) (hx : NumberText .none x d) :
    (number a (pos A).toUSize (pos (A ++ x)).toUSize).decimal = d := by
  have hl : pos (A ++ x) + (utf8String B).length = a.size := by
    rw [show a.size = a.data.toList.length from Array.length_toList.symm, ← hT, JsonSpec.utf8String_append,
      List.length_append, pos]
  have hx' : utf8String x = x.map code := utf8String_ascii fun c hc => by
    rcases hx.numberChars.1 c hc with h | h | h | h | h | h
    · exact digit_ascii h
    all_goals subst h; decide
  have hp : pos (A ++ x) = pos A + x.length := by rw [pos_append, pos, pos, hx', List.length_map]
  have e1 : (pos A).toUSize.toNat = pos A := USize.toNat_ofNat_of_lt' (by omega)
  have e2 : (pos (A ++ x)).toUSize.toNat = pos (A ++ x) := USize.toNat_ofNat_of_lt' (by omega)
  refine Decimal.toRat_inj.1 (number_toRat ⟨⟨utf8String B, hs, ?_, by omega⟩, by omega⟩ hx)
  rw [e1, ← hT, List.append_assoc, JsonSpec.utf8String_append, JsonSpec.utf8String_append, hx', pos, List.drop_left]

end Internal

end JsonLib
