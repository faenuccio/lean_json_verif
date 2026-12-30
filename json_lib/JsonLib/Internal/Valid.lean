/-
# Strings that need no second check

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

`stringEnd` looks at every byte of a string. Where it finds no escape, the bytes are valid UTF-8 (`stringEnd_valid`), so a string
read from them needs no check of its own (`scanned?`).
-/
module

public import JsonLib.Internal.Index
public import JsonLib.Internal.Text

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal

/-- A number masked to its low `k` bits, or a number whose low `k` bits are clear: a sum. -/
private theorem mask_or {x m b k : Nat} (hm : m + 1 = 2 ^ k) (hb : b % 2 ^ k = 0) : x &&& m ||| b = x % (m + 1) + b := by
  rw [hm, ← Nat.and_two_pow_sub_one_eq_mod, ← hm, Nat.add_sub_cancel, Nat.or_comm, ← Nat.div_add_mod b (2 ^ k), hb,
    Nat.add_zero, ← Nat.two_pow_add_eq_or_of_lt (hm ▸ Nat.lt_succ_of_le Nat.and_le_right), Nat.add_comm]

/-- The encoding of a character, by its number: from core's lemmas for each length of encoding, not from the definition. -/
private theorem encode_of_val {c : Char} {n : Nat} (h : c.val.toNat = n) : String.utf8EncodeChar c =
    if n ≤ 0x7f then [UInt8.ofNat n] else if n ≤ 0x7ff then [UInt8.ofNat (n / 64 % 0x20 + 0xc0), UInt8.ofNat (n % 0x40 + 0x80)]
    else if n ≤ 0xffff then [UInt8.ofNat (n / 4096 % 0x10 + 0xe0), UInt8.ofNat (n / 64 % 0x40 + 0x80), UInt8.ofNat (n % 0x40 + 0x80)]
    else [UInt8.ofNat (n / 262144 % 8 + 0xf0), UInt8.ofNat (n / 4096 % 0x40 + 0x80), UInt8.ofNat (n / 64 % 0x40 + 0x80),
      UInt8.ofNat (n % 0x40 + 0x80)] := by
  rcases Char.utf8Size_eq c with hs | hs | hs | hs
  · have hv := Char.utf8Size_eq_one_iff.1 hs
    simp only [UInt32.le_iff_toNat_le, UInt32.reduceToNat, h] at hv
    rw [String.utf8EncodeChar_eq_singleton hs, ite_eq_left hv, List.cons.injEq, ← UInt8.toNat_inj]
    simp only [UInt32.toNat_toUInt8, UInt8.toNat_ofNat', h, and_true]
  · have hv := Char.utf8Size_eq_two_iff.1 hs
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat, h] at hv
    rw [String.utf8EncodeChar_eq_cons_cons hs, ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt8.toNat_ofNat', UInt8.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, h, and_true]
    rw [mask_or (k := 5) (by decide) (by decide), mask_or (k := 6) (by decide) (by decide), Nat.shiftRight_eq_div_pow]
    omega
  · have hv := Char.utf8Size_eq_three_iff.1 hs
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.reduceToNat, h] at hv
    rw [String.utf8EncodeChar_eq_cons_cons_cons hs, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt8.toNat_ofNat', UInt8.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, h, and_true]
    rw [mask_or (k := 4) (by decide) (by decide), mask_or (k := 6) (by decide) (by decide),
      mask_or (k := 6) (by decide) (by decide), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  · have hv := Char.utf8Size_eq_four_iff.1 hs
    simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat, h] at hv
    rw [String.utf8EncodeChar_eq_cons_cons_cons_cons hs, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    simp only [List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_or, UInt8.toNat_and, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, UInt8.toNat_ofNat', UInt8.reduceToNat, UInt32.reduceToNat, Nat.reduceMod, h, and_true]
    rw [mask_or (k := 3) (by decide) (by decide), mask_or (k := 6) (by decide) (by decide),
      mask_or (k := 6) (by decide) (by decide), mask_or (k := 6) (by decide) (by decide), Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega

private theorem byte_ofNat_eq {x : UInt8} {n : Nat} (h : n = x.toNat) : UInt8.ofNat n = x := by
  subst h; exact UInt8.ofNat_toNat

/-- Every number of a character is that of one. -/
private theorem char_of_nat {n : Nat} (h : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) : ∃ c : Char, c.val.toNat = n :=
  ⟨Char.ofNat n, by
    rw [Char.ofNat, dite_eq_left (by simp only [Nat.isValidChar]; omega)]
    simp only [Char.ofNatAux, UInt32.ofBitVec_ofNatLT, UInt32.toNat_ofNatLT]⟩

/-- Two bytes in the ranges of RFC 3629 are a character. -/
private theorem two_bytes {w x : UInt8} (hw : 0xC2 ≤ w.toNat ∧ w.toNat ≤ 0xDF) (hx : 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF) :
    ∃ c : Char, String.utf8EncodeChar c = [w, x] := by
  obtain ⟨c, hc⟩ := char_of_nat (n := w.toNat % 32 * 64 + x.toNat % 64) (by omega)
  refine ⟨c, ?_⟩
  rw [encode_of_val hc, ite_eq_right (by omega), ite_eq_left (by omega), byte_ofNat_eq (x := w) (by omega), byte_ofNat_eq (x := x) (by omega)]

/-- Three bytes in the ranges of RFC 3629 are a character. -/
private theorem three_bytes {w x y : UInt8} (hw : 0xE0 ≤ w.toNat ∧ w.toNat ≤ 0xEF)
    (hx : (if w.toNat = 0xE0 then 0xA0 else 0x80) ≤ x.toNat ∧ x.toNat ≤ (if w.toNat = 0xED then 0x9F else 0xBF))
    (hy : 0x80 ≤ y.toNat ∧ y.toNat ≤ 0xBF) : ∃ c : Char, String.utf8EncodeChar c = [w, x, y] := by
  have h1 : (w.toNat = 0xE0 → 0xA0 ≤ x.toNat) ∧ 0x80 ≤ x.toNat := by split at hx <;> omega
  have h2 : (w.toNat = 0xED → x.toNat ≤ 0x9F) ∧ x.toNat ≤ 0xBF := by split at hx <;> split at hx <;> omega
  obtain ⟨c, hc⟩ := char_of_nat (n := w.toNat % 16 * 4096 + x.toNat % 64 * 64 + y.toNat % 64) (by omega)
  refine ⟨c, ?_⟩
  rw [encode_of_val hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    byte_ofNat_eq (x := w) (by omega), byte_ofNat_eq (x := x) (by omega), byte_ofNat_eq (x := y) (by omega)]

/-- Four bytes in the ranges of RFC 3629 are a character. -/
private theorem four_bytes {w x y z : UInt8} (hw : 0xF0 ≤ w.toNat ∧ w.toNat ≤ 0xF4)
    (hx : (if w.toNat = 0xF0 then 0x90 else 0x80) ≤ x.toNat ∧ x.toNat ≤ (if w.toNat = 0xF4 then 0x8F else 0xBF))
    (hy : 0x80 ≤ y.toNat ∧ y.toNat ≤ 0xBF) (hz : 0x80 ≤ z.toNat ∧ z.toNat ≤ 0xBF) :
    ∃ c : Char, String.utf8EncodeChar c = [w, x, y, z] := by
  have h1 : (w.toNat = 0xF0 → 0x90 ≤ x.toNat) ∧ 0x80 ≤ x.toNat := by split at hx <;> omega
  have h2 : (w.toNat = 0xF4 → x.toNat ≤ 0x8F) ∧ x.toNat ≤ 0xBF := by split at hx <;> split at hx <;> omega
  obtain ⟨c, hc⟩ := char_of_nat (n := w.toNat % 8 * 262144 + x.toNat % 64 * 4096 + y.toNat % 64 * 64 + z.toNat % 64)
    (by omega)
  refine ⟨c, ?_⟩
  rw [encode_of_val hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    byte_ofNat_eq (x := w) (by omega), byte_ofNat_eq (x := x) (by omega), byte_ofNat_eq (x := y) (by omega), byte_ofNat_eq (x := z) (by omega)]

/-- The bytes from `i` to `e` are valid UTF-8. -/
def ValidAt (a : ByteArray) (i e : Nat) : Prop := (a.extract i e).IsValidUTF8

theorem validAt_self (a : ByteArray) (i : Nat) : ValidAt a i i := by
  rw [ValidAt, ByteArray.extract_same]; exact ByteArray.isValidUTF8_empty

theorem validAt_trans {a : ByteArray} {i k e : Nat} (h1 : i ≤ k) (h2 : k ≤ e) (h : ValidAt a i k) (h' : ValidAt a k e) :
    ValidAt a i e := by
  rw [ValidAt, ByteArray.extract_eq_extract_append_extract k h1 h2]; exact h.append h'

theorem validAt_of_char {a : ByteArray} {i : Nat} {l : List UInt8} (h : a.extract i (i + l.length) = l.toByteArray)
    (c : Char) (hc : String.utf8EncodeChar c = l) : ValidAt a i (i + l.length) :=
  ⟨[c], by rw [h, List.utf8Encode_singleton, hc]⟩

theorem validAt_ascii {a : ByteArray} {i : Nat} (hi : i < a.size) (hb : a[i].toNat < 0x80) : ValidAt a i (i + 1) := by
  obtain ⟨c, hc⟩ := char_of_nat (n := a[i].toNat) (by omega)
  exact validAt_of_char (l := [a[i]]) (ByteArray.extract_add_one hi) c (by
    rw [encode_of_val hc, ite_eq_left (by omega), byte_ofNat_eq (x := a[i]) rfl])

private theorem uget_eq {a : ByteArray} {i : USize} (h : i.toNat < a.size) : a.uget i h = a[i.toNat] := rfl

/-- What `utf8Rest` accepts: `n + 1` bytes, the first from `lo` to `hi`, the others from 0x80 to 0xBF. -/
theorem utf8Rest_spec {a : ByteArray} : ∀ (n : Nat) {i : USize} {lo hi : UInt8}, utf8Rest a i lo hi n ≠ 0 →
    ∃ h : i.toNat + n + 1 ≤ a.size, (utf8Rest a i lo hi n).toNat = i.toNat + n + 1 ∧ lo ≤ a[i.toNat] ∧ a[i.toNat] ≤ hi ∧
      ∀ m (hm : 1 ≤ m ∧ m ≤ n), 0x80 ≤ a[i.toNat + m] ∧ a[i.toNat + m] ≤ 0xBF
  | 0, i, lo, hi, h => by
    unfold utf8Rest at h ⊢
    dsimp only at h ⊢
    by_cases hi' : i < a.usize
    · have := lt_size hi'
      have s := toNat_succ hi'
      rw [dite_eq_left hi'] at h ⊢
      by_cases hb : lo ≤ a.uget i (lt_size hi') ∧ a.uget i (lt_size hi') ≤ hi
      · rw [ite_eq_left hb, ite_eq_left rfl, s]
        exact ⟨by omega, rfl, hb.1, hb.2, fun m hm => by omega⟩
      · rw [ite_eq_right hb] at h; exact absurd rfl h
    · rw [dite_eq_right hi'] at h; exact absurd rfl h
  | n + 1, i, lo, hi, h => by
    rw [utf8Rest_succ] at h ⊢
    by_cases hi' : i < a.usize
    · have := lt_size hi'
      have s := toNat_succ hi'
      rw [dite_eq_left hi'] at h ⊢
      by_cases hb : lo ≤ a.uget i (lt_size hi') ∧ a.uget i (lt_size hi') ≤ hi
      · rw [ite_eq_left hb] at h ⊢
        obtain ⟨hs, he, h1, h2, h3⟩ := utf8Rest_spec n h
        simp only [s] at hs he h1 h2 h3
        refine ⟨by omega, by rw [he]; omega, hb.1, hb.2, fun m hm => ?_⟩
        by_cases m1 : m = 1
        · subst m1; exact ⟨h1, h2⟩
        · have := h3 (m - 1) (by omega)
          simp only [show i.toNat + 1 + (m - 1) = i.toNat + m by omega] at this
          exact this
      · rw [ite_eq_right hb] at h; exact absurd rfl h
    · rw [dite_eq_right hi'] at h; exact absurd rfl h

theorem validAt_two {a : ByteArray} {j : Nat} (hs : j + 2 ≤ a.size) (hw : 0xC2 ≤ a[j].toNat ∧ a[j].toNat ≤ 0xDF)
    (hx : 0x80 ≤ a[j + 1].toNat ∧ a[j + 1].toNat ≤ 0xBF) : ValidAt a j (j + 2) :=
  let ⟨c, hc⟩ := two_bytes hw hx
  validAt_of_char (l := [a[j], a[j + 1]]) (ByteArray.extract_add_two hs) c hc

theorem validAt_three {a : ByteArray} {j : Nat} (hs : j + 3 ≤ a.size) (hw : 0xE0 ≤ a[j].toNat ∧ a[j].toNat ≤ 0xEF)
    (hx : (if a[j].toNat = 0xE0 then 0xA0 else 0x80) ≤ a[j + 1].toNat ∧ a[j + 1].toNat ≤ (if a[j].toNat = 0xED then 0x9F else 0xBF))
    (hy : 0x80 ≤ a[j + 2].toNat ∧ a[j + 2].toNat ≤ 0xBF) : ValidAt a j (j + 3) :=
  let ⟨c, hc⟩ := three_bytes hw hx hy
  validAt_of_char (l := [a[j], a[j + 1], a[j + 2]]) (ByteArray.extract_add_three hs) c hc

theorem validAt_four {a : ByteArray} {j : Nat} (hs : j + 4 ≤ a.size) (hw : 0xF0 ≤ a[j].toNat ∧ a[j].toNat ≤ 0xF4)
    (hx : (if a[j].toNat = 0xF0 then 0x90 else 0x80) ≤ a[j + 1].toNat ∧ a[j + 1].toNat ≤ (if a[j].toNat = 0xF4 then 0x8F else 0xBF))
    (hy : 0x80 ≤ a[j + 2].toNat ∧ a[j + 2].toNat ≤ 0xBF) (hz : 0x80 ≤ a[j + 3].toNat ∧ a[j + 3].toNat ≤ 0xBF) :
    ValidAt a j (j + 4) :=
  let ⟨c, hc⟩ := four_bytes hw hx hy hz
  validAt_of_char (l := [a[j], a[j + 1], a[j + 2], a[j + 3]]) (ByteArray.extract_add_four hs) c hc

/-- What a lead byte says about the bytes after it. -/
def LeadSays (b : UInt8) (n : Nat) (lo hi : UInt8) : Prop :=
  (n = 0 ∧ lo.toNat = 0x80 ∧ hi.toNat = 0xBF ∧ 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF) ∨
  (n = 1 ∧ lo.toNat = (if b.toNat = 0xE0 then 0xA0 else 0x80) ∧ hi.toNat = (if b.toNat = 0xED then 0x9F else 0xBF) ∧
    0xE0 ≤ b.toNat ∧ b.toNat ≤ 0xEF) ∨
  (n = 2 ∧ lo.toNat = (if b.toNat = 0xF0 then 0x90 else 0x80) ∧ hi.toNat = (if b.toNat = 0xF4 then 0x8F else 0xBF) ∧
    0xF0 ≤ b.toNat ∧ b.toNat ≤ 0xF4)

instance (b : UInt8) (n : Nat) (lo hi : UInt8) : Decidable (LeadSays b n lo hi) := by unfold LeadSays; infer_instance

/-- `LeadSays` holds for the result of `utf8Lead`. -/
def leadOk (b : UInt8) : Bool :=
  match utf8Lead b with
  | some (.utf8 n lo hi) => decide (LeadSays b n lo hi)
  | _ => true

theorem leadOk_all : ∀ b, leadOk b = true := forall_byte (by decide +kernel)

theorem leadSays {b : UInt8} {n : Nat} {lo hi : UInt8} (h : utf8Lead b = some (.utf8 n lo hi)) : LeadSays b n lo hi := by
  have := leadOk_all b; rw [leadOk, h] at this; exact of_decide_eq_true this

/-- The sequence that `utf8End` accepts after the byte at `j` is a character. -/
theorem utf8End_valid {a : ByteArray} {j : USize} (hj : j < a.usize) (h : utf8End a (j + 1) (a.uget j (lt_size hj)) ≠ 0) :
    j.toNat < (utf8End a (j + 1) (a.uget j (lt_size hj))).toNat ∧
      ValidAt a j.toNat (utf8End a (j + 1) (a.uget j (lt_size hj))).toNat := by
  have hl := lt_size hj
  have s := toNat_succ hj
  rw [uget_eq hl] at h ⊢
  unfold utf8End at h ⊢
  split at h
  · next n lo hi hb =>
    obtain ⟨hs, he, h1, h2, h3⟩ := utf8Rest_spec n h
    simp only [s, UInt8.le_iff_toNat_le] at hs he h1 h2 h3
    rw [he]
    refine ⟨by omega, ?_⟩
    have b3 := fun m hm => h3 m hm
    rcases leadSays hb with ⟨rfl, hlo, hhi, hw⟩ | ⟨rfl, hlo, hhi, hw⟩ | ⟨rfl, hlo, hhi, hw⟩
    · exact validAt_two (by omega) hw ⟨by omega, by omega⟩
    · have := b3 1 (by omega)
      simp only [UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
      exact validAt_three (by omega) hw ⟨by omega, by omega⟩ this
    · have x1 := b3 1 (by omega)
      have x2 := b3 2 (by omega)
      simp only [UInt8.reduceToNat, Nat.add_assoc, Nat.reduceAdd] at x1 x2
      exact validAt_four (by omega) hw ⟨by omega, by omega⟩ x1 x2
  · exact absurd rfl h

/-- The bytes that `plainEnd` passes are ASCII. -/
theorem plainEnd_valid (a : ByteArray) (i : USize) : ValidAt a i.toNat (plainEnd a i).toNat := by
  fun_induction plainEnd a i with
  | case1 i h hp ih =>
    have := lt_size h
    have s := toNat_succ h
    have hb : (a.uget i (lt_size h)).toNat < 0x80 := by
      simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
      exact UInt8.lt_iff_toNat_lt.1 hp.1.1.2
    have := le_plainEnd a (i + 1)
    rw [s] at ih this
    exact validAt_trans (Nat.le_succ _) this (validAt_ascii (by omega) hb) ih
  | _ => exact validAt_self _ _

/-- After an escape the result is odd, or 0. -/
theorem stringEnd_odd (a : ByteArray) (i : USize) (esc : Bool) : esc = true → stringEnd a i esc ≠ 0 →
    stringEnd a i esc % 2 = 1 := by
  fun_induction stringEnd a i esc with
  | case1 => intro he _; subst he; simp only [Bool.toNat_true]; omega
  | case2 _ _ _ _ _ _ _ _ _ ih => intro _ hn; exact ih rfl hn
  | case5 _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | _ => intro _ h; exact absurd rfl h

/-- A string without escapes that `stringEnd` accepts is valid UTF-8: the bytes from `i` to the closing quotation mark. -/
theorem stringEnd_valid (a : ByteArray) (i : USize) (esc : Bool) : stringEnd a i esc ≠ 0 → stringEnd a i esc % 2 = 0 →
    esc = false ∧ i.toNat < stringEnd a i esc / 2 ∧ stringEnd a i esc / 2 ≤ a.usize.toNat ∧
      ValidAt a i.toNat (stringEnd a i esc / 2 - 1) := by
  fun_induction stringEnd a i esc with
  | case1 i esc j h _ _ =>
    intro _ hp
    have s := toNat_succ h
    have hj : i.toNat ≤ j.toNat := le_plainEnd a i
    cases esc
    · have v : 2 * (j + 1).toNat + false.toNat = 2 * (j.toNat + 1) := by rw [s]; rfl
      rw [v, show 2 * (j.toNat + 1) / 2 - 1 = j.toNat by omega]
      have := USize.lt_iff_toNat_lt.1 h
      exact ⟨rfl, by omega, by omega, plainEnd_valid a i⟩
    · simp only [Bool.toNat_true] at hp; omega
  | case2 i esc j h _ _ _ k _ _ =>
    intro hn hp
    have := stringEnd_odd a k true rfl hn
    omega
  | case5 i esc j h _ _ _ _ k hk ih =>
    intro hn hp
    obtain ⟨he, h1, h3, h2⟩ := ih hn hp
    have hk0 : k ≠ 0 := fun e => by rw [e] at hk; exact USize.not_lt_zero hk
    obtain ⟨c1, c2⟩ := utf8End_valid h hk0
    change j.toNat < k.toNat at c1
    change ValidAt a j.toNat k.toNat at c2
    have hj : i.toNat ≤ j.toNat := le_plainEnd a i
    exact ⟨he, by omega, h3, validAt_trans hj (by omega) (plainEnd_valid a i) (validAt_trans (by omega) (by omega) c2 h2)⟩
  | _ => intro h; exact absurd rfl h

/-- `string? a replace i v`, where `v` is what `stringEnd` gave: a string without escapes is copied and not checked again. -/
@[inline] def scanned? (a : @& ByteArray) (replace : Bool) (i : USize) (v : Nat) (hv : stringEnd a i false = v) : Option String :=
  if h : v ≠ 0 ∧ v % 2 = 0 then
    some (extractString a i.toNat (v / 2 - 1) (by subst hv; exact (stringEnd_valid a i false h.1 h.2).2.2.2))
  else string? a replace i v

theorem scanned?_eq (a : ByteArray) (replace : Bool) (i : USize) (v : Nat) (hv : stringEnd a i false = v) :
    scanned? a replace i v hv = string? a replace i v := by
  unfold scanned?
  split
  · next h =>
    obtain ⟨-, -, hb, hval⟩ := stringEnd_valid a i false (hv ▸ h.1) (hv ▸ h.2)
    rw [hv] at hb hval
    have e : (v / 2 - 1).toUSize.toNat = v / 2 - 1 := by
      have := a.usize.toNat_lt_size
      have hs : USize.size = 2 ^ System.Platform.numBits := rfl
      simp only [Nat.toUSize]; exact Nat.mod_eq_of_lt (by omega)
    have hu : isUTF8 (a.extract i.toNat (v / 2 - 1)) = true := ByteArray.validateUTF8_eq_true_iff.2 hval
    unfold string?
    rw [ite_eq_left h.2, slice, ofBytes, e, dite_eq_left hu]; rfl
  · rfl

end JsonLib.Internal
