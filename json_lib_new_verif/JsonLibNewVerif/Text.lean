/-
# Strings from the text

The functions of `JsonLibNew.Internal.Text`, applied to a string of the text with the code units `us`:

* `string?_eq`: the string is that of the characters of `us`; a lone surrogate is replaced, or there is no
  string;
* `units_entry`: the code units are `us`, and `countUnits_entry`: they are counted correctly;
* `stringIs_iff`: comparing in place is the same as decoding and comparing.
-/
module

public import JsonLibNewVerif.Describes
public import JsonLibNewVerif.Sound
public import JsonLibNew.Internal.Text
public import JsonSpec.Proofs.Chars
public import JsonSpec.Proofs.Bytes

public section

namespace JsonLib.Internal

open JsonSpec (utf8String utf8 CharsText CharText StringText UEscape SimpleEscape IsHexDig IsUnescaped utf16
  utf16String characters IsHighSurrogate IsLowSurrogate IsSurrogate surrogateVal hexVal)

/-! ## The rest of a text -/

/-- From `i` the bytes of `a` are `bs`. -/
structure Rest (a : ByteArray) (i : USize) (bs : List UInt8) : Prop where
  small : a.size < USize.size
  drop : a.data.toList.drop i.toNat = bs
  le : i.toNat ≤ a.size

variable {a : ByteArray} {i : USize} {b : UInt8} {bs bs' : List UInt8}

theorem Rest.size (h : Rest a i bs) : i.toNat + bs.length = a.size := by
  have := h.le
  rw [← h.drop, List.length_drop, Array.length_toList]
  exact Nat.add_sub_of_le h.le

theorem Rest.toNat_add (h : Rest a i bs) {k : USize} (hk : k.toNat ≤ bs.length) :
    (i + k).toNat = i.toNat + k.toNat := by
  have := h.size; have := h.small
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)

theorem Rest.lt (h : Rest a i bs) (hb : 0 < bs.length) : i < a.usize := by
  rw [USize.lt_iff_toNat_lt, usize_toNat h.small]
  have := h.size; omega

theorem Rest.byteAt (h : Rest a i bs) {k : USize} (hk : k.toNat < bs.length) :
    Internal.byteAt a (i + k) = bs[k.toNat] := by
  have e := h.toNat_add (Nat.le_of_lt hk)
  have hs := h.size
  have hl : i + k < a.usize := by rw [USize.lt_iff_toNat_lt, usize_toNat h.small, e]; omega
  rw [Internal.byteAt, dite_eq_left hl]
  have : a.uget (i + k) (lt_size hl) = a.data.toList[(i + k).toNat]'(by rw [Array.length_toList]; exact lt_size hl) :=
    (Array.getElem_toList _).symm
  rw [this]
  simp only [← h.drop, List.getElem_drop, e]

theorem Rest.byteAt_zero (h : Rest a i (b :: bs)) : Internal.byteAt a i = b := by
  have := h.byteAt (k := 0) (by simp)
  simpa using this

theorem Rest.add (h : Rest a i (bs ++ bs')) {k : USize} (hk : k.toNat = bs.length) : Rest a (i + k) bs' := by
  have e := h.toNat_add (k := k) (by simp [hk])
  refine ⟨h.small, ?_, ?_⟩
  · rw [e, ← List.drop_drop, h.drop, hk, List.drop_left]
  · have := h.size; rw [List.length_append] at this; omega

theorem toNat_one : (1 : USize).toNat = 1 := USize.toNat_one

theorem Rest.succ (h : Rest a i (b :: bs)) : Rest a (i + 1) bs :=
  h.add (bs := [b]) (k := 1) toNat_one

/-! ## Bytes as a string -/

theorem ofBytes_eq {b : ByteArray} {S : List Char} (h : b.data.toList = utf8String S) :
    ofBytes b = String.ofList S := by
  have hv : b.IsValidUTF8 := JsonSpec.isValidUTF8_iff.2 ⟨S, h.symm⟩
  have hv' : b.validateUTF8 = true := by simpa using hv
  rw [ofBytes, dite_eq_left hv', ← String.toByteArray_inj]
  refine ByteArray.ext (Array.toList_inj.1 ?_)
  rw [← JsonSpec.utf8String_toList (String.ofList S), String.toList_ofList, ← h]
  rfl

theorem no_reverse_solidus {x : List UInt8} {c : Char} (h : x = utf8 c) (hc : c ≠ '\\') : ∀ b ∈ x, b ≠ 0x5C := by
  subst h
  intro b hb e
  subst e
  have hr := JsonSpec.toNat_range c
  unfold utf8 at hb
  have key : ∀ n : Nat, n < 256 → (0x5C : UInt8) = UInt8.ofNat n → n = 0x5C := by
    intro n hn e
    have := congrArg UInt8.toNat e
    rw [UInt8.toNat_ofNat_of_lt' hn] at this
    exact this.symm
  simp only at hb
  split at hb
  · rw [List.mem_singleton] at hb
    have := key _ (by omega) hb
    exact hc (Char.toNat_inj.1 this)
  · repeat' split at hb
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      first
        | (rcases hb with hb | hb <;> (have := key _ (by omega) hb; omega))
        | (rcases hb with hb | hb | hb <;> (have := key _ (by omega) hb; omega))
        | (rcases hb with hb | hb | hb | hb <;> (have := key _ (by omega) hb; omega))

/-! ## Escapes -/

/-- A small distance. (`simp` does not look into it.) -/
def off (k : Nat) : USize := USize.ofNat k

theorem toNat_off {k : Nat} (h : k < 100) : (off k).toNat = k := USize.toNat_ofNat_of_lt_32 (Nat.lt_trans h (by decide))

theorem add_off {i : USize} (m n k : Nat) (h : m + n = k := by rfl) : i + off m + off n = i + off k := by
  subst h
  rw [USize.add_assoc, off, off, off, USize.ofNat_add]

theorem Rest.byte (h : Rest a i bs) (k : Nat) (hl : k < bs.length) (hk : k < 100 := by decide) :
    Internal.byteAt a (i + off k) = bs[k] := by
  have := h.byteAt (k := off k) (by rwa [toNat_off hk])
  simpa only [toNat_off hk] using this

theorem Rest.skip (h : Rest a i (bs ++ bs')) (k : Nat) (hl : bs.length = k) (hk : k < 100 := by decide) :
    Rest a (i + off k) bs' := h.add (by rw [toNat_off hk, hl])

theorem Rest.lt_of_length {j : USize} (h : Rest a i bs) (h' : Rest a j bs') (hl : bs'.length < bs.length) : i < j := by
  have := h.size; have := h'.size
  rw [USize.lt_iff_toNat_lt]; omega

theorem utf8_ne_nil (c : Char) : utf8 c ≠ [] := by
  unfold utf8; simp only; repeat' split
  all_goals exact fun h => nomatch h

theorem hexValue_eq {c : Char} (h : IsHexDig c) : (hexValue (UInt8.ofNat c.toNat)).toNat = hexVal c := by
  have key : ∀ n : Fin 128, IsHexDig (Char.ofNat n) → (hexValue (UInt8.ofNat n)).toNat = hexVal (Char.ofNat n) := by
    decide
  have hc : c.toNat < 128 := by have := isHexDig_iff.1 h; omega
  have := key ⟨c.toNat, hc⟩ (by simpa using h)
  simpa using this

theorem utf8_hex {c : Char} (h : IsHexDig c) : utf8 c = [UInt8.ofNat c.toNat] :=
  utf8_of_lt (by have := isHexDig_iff.1 h; omega)

theorem hex4_eq {i : USize} {p q r s : Char} (hp : IsHexDig p) (hq : IsHexDig q) (hr : IsHexDig r)
    (hs : IsHexDig s) {R : List UInt8} (h : Rest a i (utf8String [p, q, r, s] ++ R)) :
    (hex4 a i).toNat = JsonSpec.hex4 p q r s := by
  simp only [utf8String, List.flatMap_cons, List.flatMap_nil, utf8_hex hp, utf8_hex hq, utf8_hex hr, utf8_hex hs,
    List.append_nil, List.cons_append, List.nil_append] at h
  have h0 := h.byteAt_zero
  have h1 := h.byte 1 (by simp)
  have h2 := h.byte 2 (by simp)
  have h3 := h.byte 3 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2 h3
  have e : hex4 a i = ((hexValue (byteAt a i) * 16 + hexValue (byteAt a (i + off 1))) * 16 +
    hexValue (byteAt a (i + off 2))) * 16 + hexValue (byteAt a (i + off 3)) := rfl
  rw [e, h0, h1, h2, h3]
  have := hexValue_eq hp; have := hexValue_eq hq; have := hexValue_eq hr; have := hexValue_eq hs
  have := JsonSpec.hexVal_lt hp; have := JsonSpec.hexVal_lt hq
  have := JsonSpec.hexVal_lt hr; have := JsonSpec.hexVal_lt hs
  simp only [UInt16.toNat_add, UInt16.toNat_mul, UInt16.reduceToNat, JsonSpec.hex4] at *
  omega

theorem isHigh_iff {u : UInt16} : isHigh u = true ↔ IsHighSurrogate u.toNat := by
  simp [isHigh, IsHighSurrogate, UInt16.le_iff_toNat_le]
theorem isLow_iff {u : UInt16} : isLow u = true ↔ IsLowSurrogate u.toNat := by
  simp [isLow, IsLowSurrogate, UInt16.le_iff_toNat_le]

theorem simpleEscape_eq {e c : Char} (h : SimpleEscape e c) : utf8 e = [UInt8.ofNat e.toNat] ∧
    UInt8.ofNat e.toNat ≠ 0x75 ∧ simpleEscape (UInt8.ofNat e.toNat) = c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

theorem utf8String_unicode {p q r s : Char} : utf8String ['\\', 'u', p, q, r, s] =
    0x5C :: 0x75 :: utf8String [p, q, r, s] := rfl

theorem utf16_head_not_low {c : Char} {us : List UInt16} {v : UInt16} (h : (utf16 c ++ us).head? = some v) :
    ¬ IsLowSurrogate v.toNat := by
  rcases JsonSpec.utf16_cases c with ⟨u, hu, _, e⟩ | ⟨u, w, hu, _, _, e⟩ <;> rw [e] at h <;> cases h
  · exact (JsonSpec.not_high_of_not_isSurrogate hu).2
  · exact hu.not_low

theorem length_unicode {p q r s : Char} (hp : IsHexDig p) (hq : IsHexDig q) (hr : IsHexDig r)
    (hs : IsHexDig s) : (utf8String [p, q, r, s]).length = 4 := by
  simp [utf8String, utf8_hex hp, utf8_hex hq, utf8_hex hr, utf8_hex hs]

/-- Whether a low surrogate follows, as an escape. -/
theorem low_follows {i : USize} {B : List Char} {us : List UInt16} (hB : CharsText B us) {R : List UInt8}
    (h : Rest a i (utf8String B ++ 0x22 :: R)) :
    (byteAt a i = 0x5C ∧ byteAt a (i + off 1) = 0x75 ∧ isLow (hex4 a (i + off 2)) = true ∧
      ∃ B' us', us = hex4 a (i + off 2) :: us' ∧ CharsText B' us' ∧ (utf8String B').length < (utf8String B).length ∧
        Rest a (i + off 6) (utf8String B' ++ 0x22 :: R) ∧ ∃ X, B = X ++ B' ∧ CharsText X [hex4 a (i + off 2)]) ∨
    (¬ (byteAt a i = 0x5C ∧ byteAt a (i + off 1) = 0x75 ∧ isLow (hex4 a (i + off 2)) = true) ∧
      ∀ v, us.head? = some v → ¬ IsLowSurrogate v.toNat) := by
  cases hB with
  | nil =>
    refine .inr ⟨fun ⟨h', _⟩ => ?_, fun v h => by cases h⟩
    rw [h.byteAt_zero] at h'; exact absurd h' (by decide)
  | @cons x B' ux us' hx hB' =>
    cases hx with
    | @unescaped c hc =>
      refine .inr ⟨fun ⟨h', _⟩ => ?_, fun v h => utf16_head_not_low h⟩
      rw [JsonSpec.utf8String_append, utf8String_singleton] at h
      cases e : utf8 c with
      | nil => exact absurd e (utf8_ne_nil c)
      | cons b r =>
        rw [e] at h
        rw [h.byteAt_zero] at h'
        exact no_reverse_solidus e.symm hc.2.2 b (by simp) h'
    | @escape e c he =>
      refine .inr ⟨fun ⟨_, h', _⟩ => ?_, fun v h => utf16_head_not_low h⟩
      obtain ⟨h1, h2, _⟩ := simpleEscape_eq he
      have e' : utf8String ['\\', e] = [0x5C, UInt8.ofNat e.toNat] := by
        simp only [utf8String, List.flatMap_cons, h1]; rfl
      rw [JsonSpec.utf8String_append, e'] at h
      rw [h.byte 1 (by simp)] at h'
      exact h2 h'
    | @unicode _ n hn =>
      have hl := hn.toNat_ofNat
      have hX := CharsText.cons (.unicode hn) .nil
      obtain ⟨p, q, r, s, rfl, hp, hq, hr, hs, e⟩ := hn
      rw [JsonSpec.utf8String_append, utf8String_unicode] at h
      have h1 := h.byteAt_zero
      have h2 := h.byte 1 (by simp)
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h2
      have h3 : Rest a (i + off 2) (utf8String [p, q, r, s] ++ (utf8String B' ++ 0x22 :: R)) :=
        Rest.skip (bs := [0x5C, 0x75]) (by simpa using h) 2 rfl
      have h4 := hex4_eq hp hq hr hs h3
      have e4 : UInt16.ofNat n = hex4 a (i + off 2) := UInt16.toNat_inj.1 (by rw [hl, h4, e])
      by_cases hv : isLow (hex4 a (i + off 2)) = true
      · refine .inl ⟨h1, h2, hv, B', us', by rw [e4]; rfl, hB', by rw [JsonSpec.utf8String_append, utf8String_unicode]; simp; omega, ?_,
          ['\\', 'u', p, q, r, s], rfl, by simpa [e4] using hX⟩
        have := h3.skip 4 (length_unicode hp hq hr hs)
        rwa [add_off 2 4 6] at this
      · refine .inr ⟨fun h => hv h.2.2, fun v h => ?_⟩
        cases h
        rw [e4, ← isLow_iff]; exact hv

/-- **An escape of the text**, read at its `\`: the function finds its end and what it stands for. -/
theorem escapeAt_eq {i : USize} {B : List Char} {us : List UInt16} (hB : CharsText ('\\' :: B) us) {R : List UInt8}
    (h : Rest a i (utf8String ('\\' :: B) ++ 0x22 :: R)) :
    ∃ B' us', CharsText B' us' ∧ (utf8String B').length < (utf8String ('\\' :: B)).length ∧
      Rest a (escapeAt a i).2 (utf8String B' ++ 0x22 :: R) ∧
      i < (escapeAt a i).2 ∧ (match (escapeAt a i).1 with
        | .char c => us = utf16 c ++ us'
        | .lone u => us = u :: us' ∧ characters us = none :: characters us') ∧
      ∀ c, (escapeAt a i).1 = .char c → ∃ X, '\\' :: B = X ++ B' ∧ CharsText X (utf16 c) := by
  suffices h : ∃ B' us', CharsText B' us' ∧ (utf8String B').length < (utf8String ('\\' :: B)).length ∧
      Rest a (escapeAt a i).2 (utf8String B' ++ 0x22 :: R) ∧ (match (escapeAt a i).1 with
        | .char c => us = utf16 c ++ us'
        | .lone u => us = u :: us' ∧ characters us = none :: characters us') ∧
      ∀ c, (escapeAt a i).1 = .char c → ∃ X, '\\' :: B = X ++ B' ∧ CharsText X (utf16 c) by
    obtain ⟨B', us', h1, h2, h3, h4⟩ := h
    exact ⟨B', us', h1, h2, h3, Rest.lt_of_length ‹_› h3 (by simpa using h2), h4⟩
  generalize hb : '\\' :: B = body at hB h ⊢
  cases hB with
  | nil => cases hb
  | @cons x B' ux us' hx hB' =>
    cases hx with
    | unescaped hc => exact absurd (List.cons.inj hb).1.symm hc.2.2
    | @escape e c he =>
      have hX := CharsText.cons (.escape he) .nil
      obtain ⟨h1, h2, h3⟩ := simpleEscape_eq he
      have e' : utf8String (['\\', e] ++ B') = 0x5C :: UInt8.ofNat e.toNat :: utf8String B' := by
        simp only [utf8String, List.cons_append, List.nil_append, List.flatMap_cons, h1]; rfl
      rw [e'] at h ⊢
      have h4 := h.byte 1 (by simp)
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h4
      have h5 : Rest a (i + off 2) (utf8String B' ++ 0x22 :: R) :=
        Rest.skip (bs := [0x5C, UInt8.ofNat e.toNat]) (by simpa using h) 2 rfl
      have e5 : escapeAt a i = (.char c, i + off 2) := by
        unfold escapeAt
        have h4' : byteAt a (i + 1) = UInt8.ofNat e.toNat := h4
        simp only [h4', h2, ite_false, h3]; rfl
      rw [e5]
      exact ⟨B', us', hB', by simp; omega, h5, rfl, fun c' h => by cases h; exact ⟨['\\', e], rfl, by simpa using hX⟩⟩
    | @unicode _ n hn =>
      have hl := hn.toNat_ofNat
      have hX := CharsText.cons (.unicode hn) .nil
      obtain ⟨p, q, r, s, rfl, hp, hq, hr, hs, e⟩ := hn
      have hlen : (utf8String B').length < (utf8String (['\\', 'u', p, q, r, s] ++ B')).length := by
        rw [JsonSpec.utf8String_append, utf8String_unicode]; simp; omega
      rw [JsonSpec.utf8String_append, utf8String_unicode] at h
      have h2 := h.byte 1 (by simp)
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at h2
      have h2 : byteAt a (i + 1) = 0x75 := h2
      have h3 : Rest a (i + off 2) (utf8String [p, q, r, s] ++ (utf8String B' ++ 0x22 :: R)) :=
        Rest.skip (bs := [0x5C, 0x75]) (by simpa using h) 2 rfl
      have h4 := hex4_eq hp hq hr hs h3
      have e4 : UInt16.ofNat n = hex4 a (i + 2) := UInt16.toNat_inj.1 (by rw [hl, e]; exact h4.symm)
      have h6 : Rest a (i + off 6) (utf8String B' ++ 0x22 :: R) := by
        have := h3.skip 4 (length_unicode hp hq hr hs)
        rwa [add_off 2 4 6] at this
      rw [e4] at hX ⊢
      unfold escapeAt
      simp only [h2, ite_true]
      generalize hex4 a (i + 2) = u at hX e4 ⊢
      by_cases hh : isHigh u = true
      · rw [ite_eq_left hh]
        have hh' := isHigh_iff.1 hh
        rcases low_follows hB' h6 with ⟨q1, q2, q3, B'', us'', rfl, hB'', hl'', h'', X, rfl, hX'⟩ | ⟨q, hv⟩
        · rw [add_off 6 1 7] at q2
          rw [add_off 6 2 8] at q3 hX' ⊢
          rw [add_off 6 6 12] at h''
          rw [ite_eq_left ⟨q1, q2, q3⟩]
          have := JsonSpec.utf16_ofNat_surrogateVal hh' (isLow_iff.1 q3)
          simp only [UInt16.ofNat_toNat] at this
          refine ⟨B'', us'', hB'', by omega, h'', (congrArg (· ++ us'') this).symm, fun c' h => ?_⟩
          have this : utf16 c' = [u, hex4 a (i + off 8)] := by rw [← Escaped.char.inj h]; exact this
          refine ⟨['\\', 'u', p, q, r, s] ++ X, by simp, ?_⟩
          have hX := CharsText.cons (.unicode ⟨p, q, r, s, rfl, hp, hq, hr, hs, e⟩) hX'
          rw [e4] at hX
          rw [this]; exact hX
        · rw [add_off 6 1 7, add_off 6 2 8] at q
          have q : ¬ (byteAt a (i + 6) = 0x5C ∧ byteAt a (i + 7) = 0x75 ∧ isLow (hex4 a (i + 8)) = true) := q
          rw [ite_eq_right q]
          exact ⟨B', us', hB', hlen, h6, ⟨rfl, JsonSpec.characters_loneHigh hh' hv⟩, fun c' h => by cases h⟩
      · rw [ite_eq_right hh]
        by_cases hh2 : isLow u = true
        · rw [ite_eq_left hh2]
          exact ⟨B', us', hB', hlen, h6, ⟨rfl, JsonSpec.characters_loneLow (isLow_iff.1 hh2) _⟩, fun c' h => by cases h⟩
        · rw [ite_eq_right hh2]
          have := JsonSpec.utf16_ofNat (u := u) (JsonSpec.not_isSurrogate (fun h => hh (isHigh_iff.2 h)) (fun h => hh2 (isLow_iff.2 h)))
          refine ⟨B', us', hB', hlen, h6, (congrArg (· ++ us') this).symm, fun c' h => ?_⟩
          cases h
          exact ⟨['\\', 'u', p, q, r, s], rfl, by rw [this]; simpa using hX⟩

/-! ## Decoding -/

/-- The characters of `us`, each lone surrogate replaced by U+FFFD, or `none` if there is one. -/
@[expose] def charsOf (replace : Bool) (us : List UInt16) : Option (List Char) :=
  (if replace then JsonSpec.LoneSurrogates.replace else .reject).apply us

theorem charsOf_nil (r : Bool) : charsOf r [] = some [] := by cases r <;> rfl

theorem charsOf_false (us : List UInt16) : charsOf false us = (characters us).mapM id := rfl
theorem charsOf_true (us : List UInt16) : charsOf true us = some ((characters us).map (·.getD '\uFFFD')) := rfl

theorem charsOf_some {r : Bool} {us us' : List UInt16} {c : Char} (h : characters us = some c :: characters us') :
    charsOf r us = (charsOf r us').map (c :: ·) := by
  cases r
  · rw [charsOf_false, charsOf_false, h, List.mapM_cons]
    cases List.mapM id (characters us') <;> rfl
  · simp [charsOf_true, h]

theorem charsOf_none {r : Bool} {us us' : List UInt16} (h : characters us = none :: characters us') :
    charsOf r us = if r then (charsOf r us').map ('\uFFFD' :: ·) else none := by
  cases r
  · rw [charsOf_false, h, List.mapM_cons]; rfl
  · simp [charsOf_true, h]

theorem charsOf_utf16String (r : Bool) (S : List Char) : charsOf r (utf16String S) = some S := by
  induction S with
  | nil => exact charsOf_nil r
  | cons c S ih =>
    rw [utf16String, List.flatMap_cons, charsOf_some (JsonSpec.characters_utf16_append c _)]
    exact congrArg (Option.map _) ih

theorem pushChar_eq (acc : ByteArray) (c : Char) :
    (pushChar acc c).data.toList = acc.data.toList ++ utf8 c := by
  have hr := (JsonSpec.toNat_range c).2
  have hc : c.val.toNat = c.toNat := rfl
  have push : ∀ (b : ByteArray) (x : UInt8), (b.push x).data.toList = b.data.toList ++ [x] := fun b x => by
    simp [ByteArray.push]
  have eq : ∀ (x : UInt32) (m : Nat), x.toNat = m → x.toUInt8 = UInt8.ofNat m := fun x m h => by
    rw [← h]; apply UInt8.toNat_inj.1; simp
  have tail : ∀ (x : UInt32) (m : Nat), x.toNat = m → (0x80 + x % 64).toUInt8 = UInt8.ofNat (0b10000000 + m % 2 ^ 6) := by
    intro x m h
    refine eq _ _ ?_
    simp only [UInt32.toNat_add, UInt32.toNat_mod, UInt32.reduceToNat, h]; omega
  unfold pushChar utf8
  have l1 : c.toNat ≤ 0x7F ↔ c.toNat < 128 := by omega
  have l2 : c.toNat ≤ 0x7FF ↔ c.toNat < 2048 := by omega
  have l3 : c.toNat ≤ 0xFFFF ↔ c.toNat < 65536 := by omega
  simp only [UInt32.lt_iff_toNat_lt, hc, UInt32.reduceToNat, l1, l2, l3]
  by_cases h1 : c.toNat < 128
  · simp only [h1, ite_true]; rw [push, eq _ _ hc]
  by_cases h2 : c.toNat < 2048
  · simp only [h1, h2, ite_true, ite_false]; rw [push, push, tail _ _ hc, eq _ (0b11000000 + c.toNat / 2 ^ 6)]
    · simp
    · simp only [UInt32.toNat_add, UInt32.toNat_div, UInt32.reduceToNat, hc]; omega
  by_cases h3 : c.toNat < 65536
  · simp only [h1, h2, h3, ite_true, ite_false]; rw [push, push, push, tail _ _ hc, eq _ (0b11100000 + c.toNat / 2 ^ 12),
      tail _ (c.toNat / 2 ^ 6)]
    · simp
    · simp only [UInt32.toNat_div, UInt32.reduceToNat, hc]
    · simp only [UInt32.toNat_add, UInt32.toNat_div, UInt32.reduceToNat, hc]; omega
  · simp only [h1, h2, h3, ite_false]; rw [push, push, push, push, tail _ _ hc,
      eq _ (0b11110000 + c.toNat / 2 ^ 18), tail _ (c.toNat / 2 ^ 12), tail _ (c.toNat / 2 ^ 6)]
    · simp
    · simp only [UInt32.toNat_div, UInt32.reduceToNat, hc]
    · simp only [UInt32.toNat_div, UInt32.reduceToNat, hc]
    · simp only [UInt32.toNat_add, UInt32.toNat_div, UInt32.reduceToNat, hc]; omega

theorem byte_loop {r : Bool} {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) : ∀ {xs ys : List UInt8}
    {i : USize} {acc : ByteArray}, (∀ b ∈ xs, b ≠ 0x5C) → Rest a i (xs ++ ys) → 0x22 :: R <:+ ys →
    ∃ j acc', Rest a j ys ∧ acc'.data.toList = acc.data.toList ++ xs ∧
      decodeFrom a r i e acc = decodeFrom a r j e acc' := by
  intro xs
  induction xs with
  | nil => intro ys i acc _ h _; exact ⟨i, acc, h, by simp, rfl⟩
  | cons b xs ih =>
    intro ys i acc hb h hy
    obtain ⟨j, acc', h1, h2, h3⟩ := ih (i := i + 1) (acc := acc.push b) (fun b h => hb b (by simp [h])) h.succ hy
    refine ⟨j, acc', h1, by simp [h2], ?_⟩
    have hie : i < e := Rest.lt_of_length h he (by have := hy.length_le; simp at *; omega)
    rw [decodeFrom, dite_eq_left ⟨h.lt (by simp), hie⟩]
    simp only [h.byteAt_zero, ite_eq_right (hb b (by simp))]
    exact h3

theorem decodeFrom_eq {r : Bool} {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) : ∀ (n : Nat) {B : List Char}
    {us : List UInt16} {i : USize} {acc : ByteArray} {S : List Char}, (utf8String B).length ≤ n → CharsText B us →
    Rest a i (utf8String B ++ 0x22 :: R) → acc.data.toList = utf8String S →
    decodeFrom a r i e acc = (charsOf r us).map fun cs => String.ofList (S ++ cs) := by
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro B us i acc S hn hB h hS
    cases B with
    | nil =>
      have hi : ¬ i < e := by
        have := h.size; have := he.size
        rw [USize.lt_iff_toNat_lt]; simp at *; omega
      cases JsonSpec.charsText_nil_iff.1 hB
      rw [decodeFrom, dite_eq_right (fun h => hi h.2), ofBytes_eq hS, charsOf_nil]
      simp
    | cons c B =>
      have hpos : 0 < (utf8 c).length := List.length_pos_iff.2 (utf8_ne_nil c)
      have hlen : (utf8String (c :: B)).length = (utf8 c).length + (utf8String B).length := by
        simp [utf8String]
      first
      | omega
      | by_cases hc : c = '\\'
        · subst hc
          obtain ⟨B', us', h1, h2, h3, h4, h5, _⟩ := escapeAt_eq hB h
          have hie : i < e := Rest.lt_of_length h he (by simp at *; omega)
          have hb : byteAt a i = 0x5C := Rest.byteAt_zero (bs := utf8String B ++ 0x22 :: R) h
          rw [decodeFrom, dite_eq_left ⟨h.lt (by simp; omega), hie⟩]
          simp only [hb, ite_true, h4, dite_true]
          generalize escapeAt a i = x at *
          obtain ⟨x, k⟩ := x
          cases x with
          | char c =>
            simp only at h5 ⊢
            rw [ih (S := S ++ [c]) (by omega) h1 h3 (by rw [pushChar_eq, hS, JsonSpec.utf8String_append, utf8String_singleton]),
              h5, charsOf_some (JsonSpec.characters_utf16_append c us')]
            cases charsOf r us' <;> simp
          | lone u =>
            simp only at h5 ⊢
            rw [charsOf_none h5.2]
            cases r with
            | false => rfl
            | true =>
              simp only [ite_true]
              rw [ih (S := S ++ ['\uFFFD']) (by omega) h1 h3 (by rw [pushChar_eq, hS, JsonSpec.utf8String_append, utf8String_singleton])]
              cases charsOf true us' <;> simp
        · obtain ⟨_, us', rfl, hB'⟩ := (JsonSpec.charsText_cons_iff_isUnescaped hc).1 hB
          have e1 : utf8String (c :: B) = utf8 c ++ utf8String B := by simp [utf8String]
          rw [e1, List.append_assoc] at h
          obtain ⟨j, acc', h1, h2, h3⟩ := byte_loop (r := r) (acc := acc) he (no_reverse_solidus rfl hc) h (List.suffix_append ..)
          rw [h3, ih (S := S ++ [c]) (by omega) hB' h1 (by rw [h2, hS, JsonSpec.utf8String_append, utf8String_singleton]),
            charsOf_some (JsonSpec.characters_utf16_append c us')]
          cases charsOf r us' <;> simp

/-! ## Code units -/

/-- The inside of a string up to its first escape. -/
theorem split_escape {B : List Char} {us : List UInt16} (h : CharsText B us) :
    ∃ P B' us', B = P ++ B' ∧ us = utf16String P ++ us' ∧ CharsText B' us' ∧ '\\' ∉ P ∧
      (B' = [] ∨ ∃ B'', B' = '\\' :: B'') := by
  induction B generalizing us with
  | nil => exact ⟨[], [], us, rfl, rfl, h, by simp, .inl rfl⟩
  | cons c B ih =>
    by_cases hc : c = '\\'
    · exact ⟨[], c :: B, us, rfl, rfl, h, by simp, .inr ⟨B, by rw [hc]⟩⟩
    · obtain ⟨_, us', rfl, h'⟩ := (JsonSpec.charsText_cons_iff_isUnescaped hc).1 h
      obtain ⟨P, B', us'', rfl, rfl, h1, h2, h3⟩ := ih h'
      exact ⟨c :: P, B', us'', rfl, by simp [utf16String], h1, by simp [h2, Ne.symm hc], h3⟩

/-- Text without `\` stands for itself. -/
theorem charsText_plain {P B : List Char} {us : List UInt16} (h : CharsText (P ++ B) us) (hP : '\\' ∉ P) :
    CharsText P (utf16String P) := by
  induction P generalizing us with
  | nil => exact .nil
  | cons c P ih =>
    rw [List.mem_cons, not_or] at hP
    obtain ⟨hc, _, _, h⟩ := (JsonSpec.charsText_cons_iff_isUnescaped (Ne.symm hP.1)).1 h
    exact .unescaped hc (ih h hP.2)

theorem no_reverse_solidus_string {P : List Char} (h : '\\' ∉ P) : ∀ b ∈ utf8String P, b ≠ 0x5C := by
  intro b hb
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hb
  exact no_reverse_solidus rfl (fun e => h (e ▸ hc)) b hb

/-- The first escape is found, or the end. -/
theorem escapeStart_eq {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) : ∀ {xs ys : List UInt8} {i : USize},
    (∀ b ∈ xs, b ≠ 0x5C) → Rest a i (xs ++ ys) → (ys = 0x22 :: R ∨ ∃ zs, ys = 0x5C :: zs ∧ (0x22 :: R).length < ys.length) →
    Rest a (escapeStart a i e) ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys i _ h hy
    rcases hy with rfl | ⟨zs, rfl, hl⟩
    · have hi : ¬ i < e := by
        have := h.size; have := he.size
        rw [USize.lt_iff_toNat_lt]; simp at *; omega
      rw [escapeStart]; simp only [hi, ite_false]; split <;> exact he
    · have hie : i < e := Rest.lt_of_length h he hl
      have hb := h.byteAt_zero
      rw [Internal.byteAt, dite_eq_left (h.lt (by simp))] at hb
      rw [escapeStart, dite_eq_left (h.lt (by simp)), ite_eq_left hie, ite_eq_left hb]; exact h
  | cons b xs ih =>
    intro ys i hb h hy
    have hl : (0x22 :: R).length ≤ ys.length := by
      rcases hy with rfl | ⟨_, _, h⟩ <;> omega
    have hie : i < e := Rest.lt_of_length h he (by simp at *; omega)
    have hb' := h.byteAt_zero
    rw [Internal.byteAt, dite_eq_left (h.lt (by simp))] at hb'
    rw [escapeStart, dite_eq_left (h.lt (by simp)), ite_eq_left hie, hb', ite_eq_right (hb b (by simp))]
    exact ih (fun b h => hb b (by simp [h])) h.succ hy

theorem slice_eq {j : USize} {P : List Char} {ys : List UInt8} (h : Rest a i (utf8String P ++ ys)) (h' : Rest a j ys) :
    slice a i j = String.ofList P := by
  refine ofBytes_eq ?_
  have := h.size; have := h'.size
  have e : (a.extract i.toNat j.toNat).data.toList = (a.data.toList.drop i.toNat).take (j.toNat - i.toNat) := by
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [e, h.drop, show j.toNat - i.toNat = (utf8String P).length by simp at *; omega, List.take_left]

theorem pushUnits_eq (acc : Array UInt16) (c : Char) : pushUnits acc c = acc ++ (utf16 c).toArray := by
  unfold pushUnits utf16
  simp only
  apply Array.toList_inj.1
  split <;> simp

theorem foldl_pushUnits (P : List Char) : ∀ acc : Array UInt16,
    P.foldl pushUnits acc = acc ++ (utf16String P).toArray := by
  induction P with
  | nil => intro acc; simp [utf16String]
  | cons c P ih => intro acc; rw [List.foldl_cons, ih, pushUnits_eq]; simp [utf16String]

theorem unitsFrom_eq {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) : ∀ (n : Nat) {B : List Char}
    {us : List UInt16} {i : USize} {acc : Array UInt16}, (utf8String B).length ≤ n → CharsText B us →
    Rest a i (utf8String B ++ 0x22 :: R) → unitsFrom a i e acc = acc ++ us.toArray := by
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro B us i acc hn hB h
    obtain ⟨P, B', us', rfl, rfl, hB', hP, hB2⟩ := split_escape hB
    rw [JsonSpec.utf8String_append, List.append_assoc] at h
    rw [JsonSpec.utf8String_append, List.length_append] at hn
    have hj := escapeStart_eq he (no_reverse_solidus_string hP) h (by
      rcases hB2 with rfl | ⟨B'', rfl⟩
      · exact .inl rfl
      · refine .inr ⟨utf8String B'' ++ 0x22 :: R, rfl, ?_⟩
        have : (utf8String ('\\' :: B'')).length = 1 + (utf8String B'').length := by
          simp [utf8String]; rfl
        simp; omega)
    rw [unitsFrom]
    generalize escapeStart a i e = j at *
    simp only [slice_eq h hj, String.foldl_eq_foldl_toList, String.toList_ofList, foldl_pushUnits]
    rcases hB2 with rfl | ⟨B'', rfl⟩
    · cases JsonSpec.charsText_nil_iff.1 hB'
      have hi : ¬ j < e := by
        have := hj.size; have := he.size
        rw [USize.lt_iff_toNat_lt]; simp at *; omega
      rw [ite_eq_right hi]; simp
    · have hpos : (utf8String ('\\' :: B'')).length = 1 + (utf8String B'').length := by
        simp [utf8String]; rfl
      first
      | omega
      | obtain ⟨B3, us3, h1, h2, h3, h4, h5, _⟩ := escapeAt_eq hB' hj
        have hje : j < e := Rest.lt_of_length hj he (by simp; omega)
        rw [ite_eq_left hje]
        have hij : i.toNat ≤ j.toNat := by have := h.size; have := hj.size; simp at *; omega
        have hik : i < (escapeAt a j).2 := by rw [USize.lt_iff_toNat_lt] at h4 ⊢; omega
        have hia : i < a.usize := h.lt (by simp; omega)
        simp only [hik, hia, and_self, dite_true]
        generalize escapeAt a j = x at *
        obtain ⟨x, k⟩ := x
        cases x with
        | char c =>
          simp only at h5 ⊢
          rw [ih (by omega) h1 h3, h5, pushUnits_eq]; simp
        | lone u =>
          simp only at h5 ⊢
          rw [ih (by omega) h1 h3, h5.1]; simp

/-! ## How many code units -/

/-- What `countUnits` adds for a byte. -/
@[expose] def unitsAt (b : UInt8) : Nat := if b &&& 0xC0 = 0x80 then 0 else if b < 0xF0 then 1 else 2

/-- A byte that does not begin an escape. -/
theorem countUnits_byte {e : USize} {R ys : List UInt8} (he : Rest a e (0x22 :: R)) {i : USize} {b : UInt8}
    (hb : b ≠ 0x5C) (h : Rest a i (b :: ys)) (hy : (0x22 :: R).length ≤ ys.length) {stop count : Nat} :
    countUnits a i e stop count =
      if stop < count then count else countUnits a (i + 1) e stop (count + unitsAt b) := by
  have hie : i < e := Rest.lt_of_length h he (by simp at *; omega)
  have hi : i < i + 1 := by
    have := h.size; have := h.succ.size
    rw [USize.lt_iff_toNat_lt]; simp at *; omega
  rw [countUnits, dite_eq_left ⟨h.lt (by simp), hie⟩]
  simp only [h.byteAt_zero, ite_eq_right hb, hi, dite_true, unitsAt]
  repeat' split
  all_goals rfl

theorem unitsAt_table : (∀ m < 256, unitsAt (.ofNat m) = if 0x80 ≤ m ∧ m < 0xC0 then 0 else if m < 0xF0 then 1 else 2) := by
  decide +kernel

theorem lead_one {n : Nat} (h : n < 0xF0) (h' : n < 0x80 ∨ 0xC0 ≤ n) : unitsAt (.ofNat n) = 1 := by
  rw [unitsAt_table n (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem lead_two {n : Nat} (h : 0xF0 ≤ n) (h' : n < 0x100) : unitsAt (.ofNat n) = 2 := by
  rw [unitsAt_table n h', ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lead_none {n : Nat} (h : n < 2 ^ 6) : unitsAt (.ofNat (0b10000000 + n)) = 0 := by
  rw [unitsAt_table _ (by omega), ite_eq_left (by omega)]

/-- An escape is one code unit, up to the byte after it. -/
theorem countUnits_escape {e : USize} {R ys : List UInt8} (he : Rest a e (0x22 :: R)) {i : USize} {b : UInt8}
    (h : Rest a i (0x5C :: b :: ys)) (hy : (0x22 :: R).length ≤ ys.length) {k : Nat} (hk : k < 100)
    (hl : k ≤ (0x5C :: b :: ys).length) (hk' : k = if b = 0x75 then 6 else 2) {stop count : Nat} :
    countUnits a i e stop count =
      if stop < count then count else countUnits a (i + off k) e stop (count + 1) := by
  have hie : i < e := Rest.lt_of_length h he (by simp at *; omega)
  have hb : byteAt a (i + 1) = b := h.byte 1 (by simp)
  have hi : i < i + off k := by
    have hk0 : 0 < k := by rw [hk']; split <;> omega
    rw [USize.lt_iff_toNat_lt, h.toNat_add (by rw [toNat_off hk]; exact hl), toNat_off hk]; omega
  have ek : (if byteAt a (i + 1) = 0x75 then i + 6 else i + 2) = i + off k := by
    rw [hb, hk']; split <;> rfl
  rw [countUnits, dite_eq_left ⟨h.lt (by simp), hie⟩]
  simp only [h.byteAt_zero, ite_true, ek, hi, dite_true]
  split <;> rfl

/-- A character that does not begin an escape. Counted exactly, up to `stop`. -/
theorem countUnits_char {e : USize} {R ys : List UInt8} (he : Rest a e (0x22 :: R)) {i : USize} {c : Char}
    (hc : c ≠ '\\') (h : Rest a i (utf8 c ++ ys)) (hy : (0x22 :: R).length ≤ ys.length) {stop count : Nat} :
    ∃ j, Rest a j ys ∧ ((stop < count + (utf16 c).length ∧ stop < countUnits a i e stop count) ∨
      countUnits a i e stop count = countUnits a j e stop (count + (utf16 c).length)) := by
  have hb := no_reverse_solidus (c := c) rfl hc
  have hr := JsonSpec.toNat_range c
  have len : (utf16 c).length = if c.toNat < 0x10000 then 1 else 2 := by unfold utf16; split <;> rfl
  rw [len]
  unfold utf8 at h hb
  simp only at h hb
  generalize c.toNat = n at *
  split at h
  · next h1 =>
    simp only [ite_eq_left h1, List.mem_singleton, forall_eq] at hb
    refine ⟨i + 1, h.succ, ?_⟩
    rw [countUnits_byte he hb h hy, lead_one (by omega) (by omega), ite_eq_left (show n < 0x10000 by omega)]
    split <;> simp_all; omega
  · next h1 =>
    simp only [ite_eq_right h1] at hb
    split at h
    · next h2 =>
      simp only [ite_eq_left h2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
      refine ⟨i + 1 + 1, h.succ.succ, ?_⟩
      rw [countUnits_byte he hb.1 h (by simp at *; omega), countUnits_byte he hb.2 h.succ hy,
        lead_one (by omega) (by omega), lead_none (by omega), ite_eq_left (show n < 0x10000 by omega)]
      split
      · left; omega
      · split
        · left; omega
        · right; rfl
    · next h2 =>
      simp only [ite_eq_right h2] at hb
      split at h
      · next h3 =>
        simp only [ite_eq_left h3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
        refine ⟨i + 1 + 1 + 1, h.succ.succ.succ, ?_⟩
        rw [countUnits_byte he hb.1 h (by simp at *; omega), countUnits_byte he hb.2.1 h.succ (by simp at *; omega),
          countUnits_byte he hb.2.2 h.succ.succ hy,
          lead_one (by omega) (by omega), lead_none (by omega), lead_none (by omega), ite_eq_left (show n < 0x10000 by omega)]
        split
        · left; omega
        · split
          · left; omega
          · right; rfl
      · next h3 =>
        simp only [ite_eq_right h3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
        refine ⟨i + 1 + 1 + 1 + 1, h.succ.succ.succ.succ, ?_⟩
        rw [countUnits_byte he hb.1 h (by simp at *; omega), countUnits_byte he hb.2.1 h.succ (by simp at *; omega),
          countUnits_byte he hb.2.2.1 h.succ.succ (by simp at *; omega), countUnits_byte he hb.2.2.2 h.succ.succ.succ hy,
          lead_two (by omega) (by omega), lead_none (by omega), lead_none (by omega), lead_none (by omega),
          ite_eq_right (show ¬ n < 0x10000 by omega)]
        split
        · left; omega
        · split
          · left; omega
          · right; rfl

/-- `countUnits` counts exactly, up to `stop`. -/
theorem countUnits_eq {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) {stop : Nat} {B : List Char}
    {us : List UInt16} (hB : CharsText B us) : ∀ {i : USize} {count : Nat}, Rest a i (utf8String B ++ 0x22 :: R) →
    min (stop + 1) (countUnits a i e stop count) = min (stop + 1) (count + us.length) := by
  induction hB with
  | nil =>
    intro i count h
    have hi : ¬ i < e := by
      have := h.size; have := he.size
      rw [USize.lt_iff_toNat_lt]; simp at *; omega
    rw [countUnits, dite_eq_right (fun h => hi h.2)]; rfl
  | @cons x B' ux us' hx hB' ih =>
    intro i count h
    cases hx with
    | @unescaped c hc =>
      rw [JsonSpec.utf8String_append, utf8String_singleton, List.append_assoc] at h
      obtain ⟨j, h1, ⟨h2, h3⟩ | h2⟩ := countUnits_char (stop := stop) (count := count) he hc.2.2 h (by simp)
      · rw [List.length_append]; omega
      · rw [h2, ih h1, List.length_append]; congr 1; omega
    | @escape e' c hc =>
      obtain ⟨h1, h2, _⟩ := simpleEscape_eq hc
      have e1 : utf8String ['\\', e'] = [0x5C, UInt8.ofNat e'.toNat] := by
        simp only [utf8String, List.flatMap_cons, h1]; rfl
      rw [JsonSpec.utf8String_append, e1, List.append_assoc] at h
      have h3 := h.skip 2 rfl
      have h := countUnits_escape (stop := stop) (count := count) he h (by simp) (k := 2) (by decide) (by simp) (by rw [ite_eq_right h2])
      have hl : (utf16 c).length = 1 := by
        rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      rw [h, List.length_append, hl]
      split
      · omega
      · rw [ih h3]; congr 1; omega
    | @unicode _ n hn =>
      obtain ⟨p, q, r, s, rfl, hp, hq, hr, hs, _⟩ := hn
      have hl := length_unicode hp hq hr hs
      rw [JsonSpec.utf8String_append, utf8String_unicode, List.append_assoc] at h
      have h3 : Rest a (i + off 6) (utf8String B' ++ 0x22 :: R) :=
        h.skip 6 (by simp [hl])
      have h := countUnits_escape (stop := stop) (count := count) he h (by simp; omega) (k := 6) (by decide) (by simp; omega) rfl
      rw [h, List.length_append]
      split
      · omega
      · rw [ih h3]; congr 1; simp; omega

/-! ## Strings by their entries -/

/-- The place of a string of the text, from the two numbers of its entry. -/
theorem StringEntry.place {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) :
    ∃ B R, CharsText B us ∧ Rest a (k₁ / 8 + 1).toUSize (utf8String B ++ 0x22 :: R) ∧
      Rest a (k₂ / 2 - 1).toUSize (0x22 :: R) ∧ k₂ % 2 = (decide ('\\' ∈ B)).toNat ∧
      k₂ / 2 - 1 - (k₁ / 8 + 1).toUSize.toNat = (utf8String B).length := by
  obtain ⟨A, x, C, rfl, hx, rfl, rfl⟩ := h
  obtain ⟨B, rfl, hB⟩ := JsonSpec.Rfc8259.matches_string_iff.1 hx
  have e1 : utf8String ('"' :: B ++ ['"']) = 0x22 :: (utf8String B ++ [0x22]) := by
    simp [utf8String]; rfl
  have hl : a.size = (utf8String A).length + (2 + (utf8String B).length + (utf8String C).length) := by
    have e : a.size = a.data.toList.length := Array.length_toList.symm
    rw [e, ← hT]
    simp only [JsonSpec.utf8String_append, List.length_append, e1]
    simp; omega
  have e2 : a.data.toList = utf8String A ++ 0x22 :: (utf8String B ++ 0x22 :: utf8String C) := by
    rw [← hT, JsonSpec.utf8String_append, JsonSpec.utf8String_append, e1]; simp
  have hd : decide ('\\' ∈ '"' :: B ++ ['"']) = decide ('\\' ∈ B) := by simp
  have hb : (decide ('\\' ∈ B)).toNat < 2 := by
    generalize decide ('\\' ∈ B) = b; cases b <;> decide
  have e3 : pos (A ++ ('"' :: B ++ ['"'])) = (utf8String A).length + (utf8String B).length + 2 := by
    rw [pos_append, pos, pos, e1]; simp; omega
  have q1 : (8 * pos A + kString) / 8 + 1 = (utf8String A).length + 1 := by
    simp only [pos, kString]; omega
  rw [hd, e3]
  have q2 : (2 * ((utf8String A).length + (utf8String B).length + 2) + (decide ('\\' ∈ B)).toNat) / 2 - 1 =
      (utf8String A).length + 1 + (utf8String B).length := by omega
  have u1 : ((utf8String A).length + 1).toUSize.toNat = (utf8String A).length + 1 :=
    USize.toNat_ofNat_of_lt' (by omega)
  have u2 : ((utf8String A).length + 1 + (utf8String B).length).toUSize.toNat =
      (utf8String A).length + 1 + (utf8String B).length := USize.toNat_ofNat_of_lt' (by omega)
  rw [q1, q2]
  have d1 : a.data.toList.drop ((utf8String A).length + 1) = utf8String B ++ 0x22 :: utf8String C := by
    rw [e2, ← List.drop_drop, List.drop_left]; rfl
  refine ⟨B, utf8String C, hB, ⟨hs, ?_, ?_⟩, ⟨hs, ?_, ?_⟩, by omega, by rw [u1]; omega⟩
  · rw [u1, d1]
  · rw [u1]; omega
  · rw [u2, ← List.drop_drop, d1, List.drop_left]
  · rw [u2]; omega

/-- Without an escape a string consists of characters. -/
theorem units_of_no_escape {B : List Char} {us : List UInt16} (h : CharsText B us) (hB : '\\' ∉ B) :
    us = utf16String B := by
  obtain ⟨P, B', us', rfl, rfl, h1, _, rfl | ⟨_, rfl⟩⟩ := split_escape h
  · rw [JsonSpec.charsText_nil_iff.1 h1]; simp
  · simp at hB

/-- **The string of an entry.** -/
theorem string?_eq {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) (r : Bool) :
    string? a r (k₁ / 8 + 1).toUSize k₂ = (charsOf r us).map String.ofList := by
  obtain ⟨B, R, hB, h1, h2, h3, _⟩ := h.place hs hT
  unfold string?
  by_cases hm : '\\' ∈ B
  · simp only [h3, hm, decide_true, Bool.toNat_true, show ¬ (1 = 0) by decide, ite_false]
    rw [decode, decodeFrom_eq h2 _ (S := []) (Nat.le_refl _) hB h1 (by simp [ByteArray.emptyWithCapacity]; rfl)]
    rfl
  · simp only [h3, hm, decide_false, Bool.toNat_false, ite_true, slice_eq h1 h2]
    rw [units_of_no_escape hB hm, charsOf_utf16String]; rfl

/-- **The number of code units of an entry.** -/
theorem countUnits_entry {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {stop : Nat} :
    stop < countUnits a (k₁ / 8 + 1).toUSize (k₂ / 2 - 1).toUSize stop 0 ↔ stop < us.length := by
  obtain ⟨B, R, hB, h1, h2, _, _⟩ := h.place hs hT
  have := countUnits_eq h2 (stop := stop) (count := 0) hB h1
  omega

theorem units_eq (i e : USize) : units a i e = unitsFrom a i e #[] := rfl

/-- **The code units of an entry.** -/
theorem units_entry {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) :
    units a (k₁ / 8 + 1).toUSize (k₂ / 2 - 1).toUSize = us.toArray := by
  obtain ⟨B, R, hB, h1, h2, _, _⟩ := h.place hs hT
  rw [units_eq, unitsFrom_eq h2 _ (Nat.le_refl _) hB h1]; simp

theorem equalFrom_iff {s : String} : ∀ (n : Nat) {i : USize} {j : Nat} {xs ys : List UInt8},
    s.utf8ByteSize - j = n → xs.length = n → Rest a i (xs ++ ys) →
    (equalFrom a i s j = true ↔ xs = s.toByteArray.data.toList.drop j) := by
  have hl : s.toByteArray.data.toList.length = s.utf8ByteSize := Array.length_toList
  intro n
  induction n with
  | zero =>
    intro i j xs ys hj hx _
    cases List.eq_nil_of_length_eq_zero hx
    rw [equalFrom, dite_eq_right (by omega), List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i j xs ys hj hx h
    cases xs with
    | nil => cases hx
    | cons b xs =>
      have hj' : j < s.utf8ByteSize := by omega
      have hj2 : j < s.toByteArray.data.toList.length := by rw [hl]; exact hj'
      rw [equalFrom, dite_eq_left hj', Bool.and_eq_true, ih (by omega) (by simpa using hx) h.succ, h.byteAt_zero,
        List.drop_eq_getElem_cons hj2, List.cons.injEq, beq_iff_eq]
      have : s.getUTF8Byte ⟨j⟩ hj' = s.toByteArray.data.toList[j] := (Array.getElem_toList _).symm
      rw [this]

/-- **The comparison with an entry** is that of the decoded string. -/
theorem stringIs_iff {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {r : Bool} {s : String} :
    stringIs a r (k₁ / 8 + 1).toUSize k₂ s = true ↔ charsOf r us = some s.toList := by
  have hd := string?_eq h hs hT r
  have key : ((charsOf r us).map String.ofList = some s) ↔ charsOf r us = some s.toList := by
    cases charsOf r us with
    | none => simp
    | some cs =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => by rw [← h, String.toList_ofList], fun h => by rw [h, String.ofList_toList]⟩
  rw [← key, ← hd]
  obtain ⟨B, R, hB, h1, h2, h3, h4⟩ := h.place hs hT
  unfold stringIs string?
  split
  · rw [Bool.and_eq_true, beq_iff_eq, h4, Option.some.injEq, slice_eq h1 h2]
    have e : (utf8String B = s.toByteArray.data.toList) ↔ String.ofList B = s := by
      rw [← JsonSpec.utf8String_toList, JsonSpec.utf8String_inj]
      exact ⟨fun h => by rw [h, String.ofList_toList], fun h => by rw [← h, String.toList_ofList]⟩
    rw [← e]
    constructor
    · rintro ⟨h5, h6⟩
      exact (equalFrom_iff _ (by omega) h5 h1).1 h6
    · intro h5
      have h6 : (utf8String B).length = s.utf8ByteSize := by rw [h5]; exact Array.length_toList
      exact ⟨h6, (equalFrom_iff _ (by omega) h6 h1).2 h5⟩
  · exact beq_iff_eq

end JsonLib.Internal
