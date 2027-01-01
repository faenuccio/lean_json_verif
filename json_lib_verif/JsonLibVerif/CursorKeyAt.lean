/-
# The name of the next member, for the caller to compare

`Cursor.keyAt` gives the name of the next member, without escapes, and `Name.is` compares it with a string. This module
proves that
the two answer as `nameAt` does: where `keyAt` gives a name that `Name.is` finds equal to `str`, the next member has the
name `str`
and its value is where `keyAt` says (`keyAt_nameAt`, `keyAt_key`); and where the next member has the name `str`, `keyAt`
gives it
(`nameAt_keyAt`). So a caller that chooses a field with `keyAt` and `Name.is` reads what `field` would read, and the laws of
`field_law` apply.
-/
module

public import JsonLibVerif.CursorWin

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a : ByteArray}

/-- White space skipped twice is skipped once. -/
theorem skipWs_idem_ka (a : ByteArray) (i : USize) : skipWs a (skipWs a i) = skipWs a i := by
  fun_induction skipWs a i with
  | case1 i h hw ih => exact ih
  | case2 i h hw => rw [skipWs, dite_eq_left h, ite_eq_right hw]
  | case3 i h => rw [skipWs, dite_eq_right h]

/-- The length of the name that `keyAt` gives, computed in `USize`, is its length in `Nat`. -/
theorem name_length_ka (hs : a.size < USize.size) {q : USize} (hq : q < a.usize) (hne : stringEnd a (q + 1) false ≠ 0) :
    ((stringEnd a (q + 1) false / 2).toUSize - 1 - (q + 1)).toNat = stringEnd a (q + 1) false / 2 - 1 - (q + 1).toNat := by
  have b := stringEnd_bound a (q + 1) false hne
  have h1 := toNat_succ hq
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  have e : (stringEnd a (q + 1) false / 2).toUSize.toNat = stringEnd a (q + 1) false / 2 :=
    USize.toNat_ofNat_of_lt' (by omega)
  have e1 : ((stringEnd a (q + 1) false / 2).toUSize - 1).toNat = stringEnd a (q + 1) false / 2 - 1 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [e, USize.toNat_one]; omega)), e, USize.toNat_one]
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [e1]; omega)), e1]

/-- The test of `keyAt` with the string of `memberFrom`: after `i`, the name of `keyAt` is `str` exactly where `nameIs` says
so. -/
theorem nameIs_iff_ka (hs : a.size < USize.size) {i q c : USize} {str : String} (hq : q < a.usize)
    (hie : i < (stringEnd a (q + 1) false / 2).toUSize) (hev : stringEnd a (q + 1) false % 2 = 0) :
    nameIs a q (stringEnd a (q + 1) false) str =
      Name.is a ⟨q + 1, (stringEnd a (q + 1) false / 2).toUSize - 1, c⟩ str := by
  have hne : stringEnd a (q + 1) false ≠ 0 := by
    intro h0; rw [h0] at hie; simp [USize.lt_iff_toNat_lt] at hie
  simp only [nameIs, Name.is, name_length_ka hs hq hne, hev, beq_self_eq_true, Bool.true_and]

end

/-- The part of `keyAt` after the `{` or the `,`: the name from `i` on, and the position of its value. -/
def nameRest_ka (a : ByteArray) (i : USize) : Name :=
  let q := skipWs a i
  if hq : q < a.usize then
    if a.uget q (lt_size hq) = 0x22 then
      let v := stringEnd a (q + 1) false
      let e := (v / 2).toUSize
      if i < e ∧ v % 2 = 0 then
        let c := skipWs a e
        if hc : c < a.usize then
          if a.uget c (lt_size hc) = 0x3A then ⟨q + 1, e - 1, c + 1⟩ else .none
        else .none
      else .none
    else .none
  else .none

section
variable {a : ByteArray}

/-- `keyAt`, unfolded: white space, a comma or the start, then the name. -/
theorem keyAt_eq_ka (cur : USize) (first : Bool) :
    keyAt a cur first =
      if h : skipWs a cur < a.usize then
        if (first || a.uget (skipWs a cur) (lt_size h) == 0x2C) = true then
          nameRest_ka a (if first then skipWs a cur else skipWs a cur + 1)
        else .none
      else .none := by
  unfold keyAt nameRest_ka; rfl

/-- Where the rest of a name is read, a quotation mark stands after the white space. -/
theorem nameRest_quote_ka {i : USize} (h0 : (nameRest_ka a i).value ≠ 0) :
    ∃ hq : skipWs a i < a.usize, a.uget (skipWs a i) (lt_size hq) = 0x22 := by
  unfold nameRest_ka at h0
  dsimp only at h0
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0
  by_cases hb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  exact ⟨hq, hb⟩

/-- Where the name from `i` is `str`, `memberFrom` with the test of `nameFrom` gives the position of its value. -/
theorem memberFrom_of_rest_ka (hs : a.size < USize.size) {i : USize} {str : String} (h0 : (nameRest_ka a i).value ≠ 0)
    (hn : Name.is a (nameRest_ka a i) str = true) :
    memberFrom a i (fun j v => nameIs a j v str) = (nameRest_ka a i).value := by
  unfold nameRest_ka at h0 hn ⊢
  unfold memberFrom
  dsimp only at h0 hn ⊢
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 hn ⊢
  rw [dite_eq_left hq]
  by_cases hb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  rw [ite_eq_left hb] at h0 hn ⊢
  rw [ite_eq_left hb]
  by_cases hc : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧ stringEnd a (skipWs a i + 1) false % 2 = 0
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 hn ⊢
  by_cases hk : skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 hn ⊢
  by_cases hd : a.uget (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize) (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd] at hn ⊢
  have e := nameIs_iff_ka (str := str)
    (c := skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize + 1) hs hq hc.1 hc.2
  rw [ite_eq_left ⟨hc.1, by rw [e]; exact hn⟩, dite_eq_left hk, ite_eq_left hd]

/-- Where `memberFrom` with the test of `nameFrom` answers, the name from `i` is `str`, and its value is there. -/
theorem rest_of_memberFrom_ka (hs : a.size < USize.size) {i : USize} {str : String}
    (h0 : memberFrom a i (fun j v => nameIs a j v str) ≠ 0) :
    (nameRest_ka a i).value = memberFrom a i (fun j v => nameIs a j v str) ∧ Name.is a (nameRest_ka a i) str = true := by
  unfold nameRest_ka
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 ⊢
  rw [dite_eq_left hq]
  by_cases hb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  rw [ite_eq_left hb] at h0 ⊢
  rw [ite_eq_left hb]
  by_cases hc : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧
    nameIs a (skipWs a i) (stringEnd a (skipWs a i + 1) false) str = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 ⊢
  have hev : stringEnd a (skipWs a i + 1) false % 2 = 0 := by
    have := hc.2; simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1
  rw [ite_eq_left ⟨hc.1, hev⟩]
  by_cases hk : skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 ⊢
  rw [dite_eq_left hk]
  by_cases hd : a.uget (skipWs a (stringEnd a (skipWs a i + 1) false / 2).toUSize) (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd, ite_eq_left hd]
  refine ⟨rfl, ?_⟩
  rw [← nameIs_iff_ka hs hq hc.1 hev]; exact hc.2

/-- Where the rest of a name is read after white space, a quotation mark stands there. -/
theorem quote_at_ka {cur : USize} (hj : skipWs a cur < a.usize) (h0 : (nameRest_ka a (skipWs a cur)).value ≠ 0) :
    a.uget (skipWs a cur) (lt_size hj) = 0x22 := by
  obtain ⟨hq, hb⟩ := nameRest_quote_ka h0
  have e := skipWs_idem_ka a cur
  simp only [e] at hb
  exact hb

/-- Where `keyAt` gives a name that `Name.is` finds equal to `str`, the next member has the name `str`, and its value is where
`keyAt` says: `nameAt` gives the same position. -/
theorem keyAt_nameAt {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size)
    (h0 : (keyAt a cur first).value ≠ 0) (hn : Name.is a (keyAt a cur first) str = true) :
    nameAt a cur first str = (keyAt a cur first).value := by
  rw [keyAt_eq_ka] at h0 hn ⊢
  unfold nameAt memberAt nameFrom
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hn ⊢
  rw [dite_eq_left hj]
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 hn ⊢
  cases first
  · simp only [Bool.false_eq_true, ite_false, Bool.false_or, beq_iff_eq] at h0 hn hf ⊢
    rw [ite_eq_left hf]
    exact memberFrom_of_rest_ka hs h0 hn
  · simp only [ite_true] at h0 hn ⊢
    have hb := quote_at_ka hj h0
    rw [ite_eq_right (by rw [hb]; decide)]
    exact memberFrom_of_rest_ka hs h0 hn

/-- Where the next member has the name `str`, `keyAt` gives its name, which `Name.is` finds equal to `str`, and the position of
its value. -/
theorem nameAt_keyAt {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size)
    (h0 : nameAt a cur first str ≠ 0) :
    (keyAt a cur first).value = nameAt a cur first str ∧ Name.is a (keyAt a cur first) str = true := by
  rw [keyAt_eq_ka]
  unfold nameAt memberAt nameFrom at h0 ⊢
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left hj]
  cases first
  · simp only [Bool.false_eq_true, ite_false, Bool.false_or, beq_iff_eq] at h0 ⊢
    by_cases hf : a.uget (skipWs a cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
    rw [ite_eq_left hf] at h0 ⊢
    rw [ite_eq_left hf]
    exact rest_of_memberFrom_ka hs h0
  · simp only [ite_true, Bool.true_or] at h0 ⊢
    by_cases hf : a.uget (skipWs a cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hf] at h0; exact absurd rfl h0
    rw [ite_eq_right hf] at h0 ⊢
    exact rest_of_memberFrom_ka hs h0

/-- A string without escapes ends with a quote, at the position before the end that `stringEnd` gives. -/
theorem stringEnd_quote_ka (i : USize) (esc : Bool) (h0 : stringEnd a i esc ≠ 0) (hev : stringEnd a i esc % 2 = 0) :
    ∃ h : stringEnd a i esc / 2 - 1 < a.size, a[stringEnd a i esc / 2 - 1] = 0x22 := by
  fun_induction stringEnd a i esc with
  | case1 i esc j hj _ hb =>
    have s := toNat_succ hj
    have e : (2 * (j + 1).toNat + esc.toNat) / 2 - 1 = j.toNat := by
      cases esc <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    simp only [e]
    exact ⟨lt_size hj, hb⟩
  | case2 _ _ _ _ _ _ _ _ _ ih => exact ih h0 hev
  | case5 _ _ _ _ _ _ _ _ _ _ ih => exact ih h0 hev
  | _ => exact absurd rfl h0

/-- Where `nameFrom` answers, the name compared byte for byte answers the same. -/
theorem rawNameFrom_of_memberFrom_ka (hs : a.size < USize.size) {i : USize} {str : String}
    (h0 : memberFrom a i (fun j v => nameIs a j v str) ≠ 0) :
    rawNameFrom a (skipWs a i) str = memberFrom a i (fun j v => nameIs a j v str) := by
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hq : skipWs a i < a.usize
  case neg => rw [dite_eq_right hq] at h0; exact absurd rfl h0
  rw [dite_eq_left hq] at h0 ⊢
  by_cases hb : a.uget (skipWs a i) (lt_size hq) = 0x22
  case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
  rw [ite_eq_left hb] at h0 ⊢
  by_cases hc : i < (stringEnd a (skipWs a i + 1) false / 2).toUSize ∧
    nameIs a (skipWs a i) (stringEnd a (skipWs a i + 1) false) str = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 ⊢
  have hne : stringEnd a (skipWs a i + 1) false ≠ 0 := by
    intro e; have := hc.1; rw [e] at this; simp [USize.lt_iff_toNat_lt] at this
  have hn := hc.2
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨⟨hev, hlen⟩, heq⟩ := hn
  obtain ⟨hlt, hquote⟩ := stringEnd_quote_ka (skipWs a i + 1) false hne hev
  have bd := stringEnd_bound a (skipWs a i + 1) false hne
  have s1 := toNat_succ hq
  have hn : (skipWs a i).toNat + 1 + str.utf8ByteSize = stringEnd a (skipWs a i + 1) false / 2 - 1 := by omega
  rw [rawNameFrom_eq hs]
  have hlt' : (skipWs a i).toNat + 1 + str.utf8ByteSize < a.size := by omega
  rw [dite_eq_left hlt']
  have hq' : a[(skipWs a i).toNat + 1 + str.utf8ByteSize] = 0x22 := by simp only [hn]; exact hquote
  rw [ite_eq_left ⟨hq', heq⟩]
  have eu : ((skipWs a i).toNat + 1 + str.utf8ByteSize).toUSize + 1 = (stringEnd a (skipWs a i + 1) false / 2).toUSize := by
    apply USize.toNat_inj.1
    rw [USize.toNat_add, USize.toNat_one, toUSize_toNat_ws (by omega), toUSize_toNat_ws (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [eu]

/-- Where the next member has the name `str`, `key` answers as `nameAt` does: the converse of `key_eq`. -/
theorem key_of_nameAt {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size)
    (h0 : nameAt a cur first str ≠ 0) : key a cur first str = nameAt a cur first str := by
  by_cases hp : plainName str = true
  case neg => simp only [key, plainNameAt, hp, Bool.false_eq_true, ite_false]
  simp only [key, plainNameAt, hp, ite_true]
  unfold nameAt memberAt nameFrom at h0 ⊢
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left hj]
  cases first
  · simp only [Bool.false_eq_true, ite_false, Bool.false_or, beq_iff_eq] at h0 ⊢
    by_cases hf : a.uget (skipWs a cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
    rw [ite_eq_left hf] at h0 ⊢
    rw [ite_eq_left hf]
    obtain ⟨hq, hb⟩ := nameRest_quote_ka (by rw [(rest_of_memberFrom_ka hs h0).1]; exact h0)
    rw [dite_eq_left hq, ite_eq_left hb]
    exact rawNameFrom_of_memberFrom_ka hs h0
  · simp only [ite_true, Bool.true_or] at h0 ⊢
    by_cases hf : a.uget (skipWs a cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hf] at h0; exact absurd rfl h0
    rw [ite_eq_right hf] at h0 ⊢
    have hr := rest_of_memberFrom_ka hs h0
    have hb := quote_at_ka hj (by rw [hr.1]; exact h0)
    rw [dite_eq_left hj, ite_eq_left hb]
    have e := rawNameFrom_of_memberFrom_ka hs h0
    rw [skipWs_idem_ka] at e
    exact e

/-- Where `keyAt` gives a name that `Name.is` finds equal to `str`, `key` gives the position of its value: a caller that chooses
a field with `keyAt` and `Name.is` reads what `field` reads. -/
theorem keyAt_key {cur : USize} {first : Bool} {str : String} (hs : a.size < USize.size)
    (h0 : (keyAt a cur first).value ≠ 0) (hn : Name.is a (keyAt a cur first) str = true) :
    key a cur first str = (keyAt a cur first).value := by
  have e := keyAt_nameAt hs h0 hn
  rw [key_of_nameAt hs (by rw [e]; exact h0), e]

end

/-- The value of the name from `i` is where `memberFrom` finds it, with a test that asks only for a string without escapes. -/
theorem rest_value_ka (a : ByteArray) (i : USize) :
    (nameRest_ka a i).value = memberFrom a i (fun _ v => v % 2 == 0) := by
  unfold nameRest_ka memberFrom
  simp only [beq_iff_eq]
  repeat' split <;> try rfl

/-! ## In a window -/

/-- A name with its positions shifted back by `s`. -/
def Name.shift (n : Name) (s : USize) : Name := ⟨n.start - s, n.stop - s, n.value - s⟩

/-- The name from `i` in the window: the name in the text, shifted by `s`, where its value begins inside the window. -/
theorem nameRest_win_ka {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} (h1 : s.toNat ≤ i.toNat)
    (h0 : (nameRest_ka a i).value ≠ 0) (hE : (nameRest_ka a i).value.toNat ≤ s.toNat + b.size) :
    nameRest_ka b (i - s) = (nameRest_ka a i).shift s := by
  have hsm := w.small
  have hle := w.le
  unfold nameRest_ka at h0 hE ⊢
  dsimp only at h0 hE ⊢
  have hJi := le_skipWs a i
  generalize hJ : skipWs a i = J at h0 hE hJi ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hq : a.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 hE ⊢
  generalize hV : stringEnd a (J + 1) false = V at h0 hE ⊢
  generalize he : (V / 2).toUSize = e at h0 hE ⊢
  by_cases hc : i < e ∧ V % 2 = 0
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 hE ⊢
  have hCe := le_skipWs a e
  generalize hC : skipWs a e = C at h0 hE hCe ⊢
  by_cases hk : C < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 hE ⊢
  by_cases hd : a.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd] at hE ⊢
  simp only at hE
  have hsC := toNat_succ hk
  have hsJ := toNat_succ hj
  rw [hsC] at hE
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : V ≠ 0 := by
    intro h; rw [h] at he; rw [← he] at hie; simp at hie
  have bd := stringEnd_bound a (J + 1) false (by rw [hV]; exact hV0)
  rw [hV] at bd
  have heN : e.toNat = V / 2 := by rw [← he]; exact toUSize_toNat_ws (by omega)
  have hJ' : skipWs a i = J := hJ
  rw [skipWs_eq_ws w h1 (by rw [hJ']; omega), hJ']
  have hb := (w.lt_iff (show s.toNat ≤ J.toNat by omega)).2 (show J.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb, w.uget (by omega) hb hj, ite_eq_left hq, ← Win.succ_sub,
    stringEnd_win w (by omega) (by rw [hV]; exact hV0) (by rw [hV]; omega), hV]
  have heB : ((V - 2 * s.toNat) / 2).toUSize = e - s :=
    usub_eq_ws (by omega) (by rw [toUSize_toNat_ws (by omega)]; omega)
  have hev : (V - 2 * s.toNat) % 2 = 0 := by omega
  rw [heB, ite_eq_left ⟨usub_lt_ws h1 (by omega) hc.1, hev⟩]
  rw [← hC, skipWs_eq_ws w (by omega) (by rw [hC]; omega), hC]
  have hb2 := (w.lt_iff (show s.toNat ≤ C.toNat by omega)).2 (show C.toNat < s.toNat + b.size by omega)
  rw [dite_eq_left hb2, w.uget (by omega) hb2 hk, ite_eq_left hd, Win.succ_sub]
  simp only [Name.shift, Name.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `keyAt` in the window: where it gives a name in the text whose value begins inside the window, it gives the same name in the
window, with its positions shifted by `s`. -/
theorem keyAt_win {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} (h1 : s.toNat ≤ cur.toNat)
    (h0 : (keyAt a cur first).value ≠ 0) (hE : (keyAt a cur first).value.toNat ≤ s.toNat + b.size) :
    keyAt b (cur - s) first = (keyAt a cur first).shift s := by
  rw [keyAt_eq_ka] at h0 hE ⊢
  rw [keyAt_eq_ka]
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 hE ⊢
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 hE ⊢
  have hJ := le_skipWs a cur
  have hI : (skipWs a cur).toNat ≤ (if first then skipWs a cur else skipWs a cur + 1).toNat := by
    cases first
    · simp only [Bool.false_eq_true, ite_false]; have := toNat_succ hj; omega
    · simp only [ite_true]; exact Nat.le_refl _
  have bd := (memberFrom_bound a _ _ (by rw [← rest_value_ka]; exact h0)).1
  rw [← rest_value_ka] at bd
  obtain ⟨hjb, ej, hu⟩ : ∃ hb : skipWs b (cur - s) < b.usize, skipWs b (cur - s) = skipWs a cur - s ∧
      b.uget (skipWs b (cur - s)) (lt_size hb) = a.uget (skipWs a cur) (lt_size hj) := by
    have e := skipWs_eq_ws w h1 (by omega)
    have h1' : s.toNat ≤ (skipWs a cur).toNat := by omega
    have hb : skipWs a cur - s < b.usize := (w.lt_iff h1').2 (by omega)
    have hb' : skipWs b (cur - s) < b.usize := by rw [e]; exact hb
    refine ⟨hb', e, ?_⟩
    have := w.uget h1' hb hj
    simp only [e]; exact this
  rw [dite_eq_left hjb, hu, ite_eq_left hf]
  have eI : (if first = true then skipWs b (cur - s) else skipWs b (cur - s) + 1) =
      (if first = true then skipWs a cur else skipWs a cur + 1) - s := by
    cases first
    · simp only [Bool.false_eq_true, ite_false]; rw [ej, Win.succ_sub]
    · simp only [ite_true]; exact ej
  rw [eI]
  exact nameRest_win_ka w (by omega) h0 hE

/-- The positions of the name from `i`: after `i`, in order, and the value after the name. -/
theorem nameRest_bound_ka {a : ByteArray} (hs : a.size < USize.size) {i : USize} (h0 : (nameRest_ka a i).value ≠ 0) :
    i.toNat < (nameRest_ka a i).start.toNat ∧ (nameRest_ka a i).start.toNat ≤ (nameRest_ka a i).stop.toNat ∧
      (nameRest_ka a i).stop.toNat < (nameRest_ka a i).value.toNat ∧ (nameRest_ka a i).value.toNat ≤ a.size := by
  unfold nameRest_ka at h0 ⊢
  dsimp only at h0 ⊢
  have hJi := le_skipWs a i
  generalize hJ : skipWs a i = J at h0 hJi ⊢
  by_cases hj : J < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  by_cases hq : a.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 ⊢
  generalize hV : stringEnd a (J + 1) false = V at h0 ⊢
  generalize he : (V / 2).toUSize = e at h0 ⊢
  by_cases hc : i < e ∧ V % 2 = 0
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 ⊢
  have hCe := le_skipWs a e
  generalize hC : skipWs a e = C at h0 hCe ⊢
  by_cases hk : C < a.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [dite_eq_left hk] at h0 ⊢
  by_cases hd : a.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd]
  simp only
  have hsC := toNat_succ hk
  have hsJ := toNat_succ hj
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : V ≠ 0 := by
    intro h; rw [h] at he; rw [← he] at hie; simp at hie
  have bd := stringEnd_bound a (J + 1) false (by rw [hV]; exact hV0)
  rw [hV] at bd
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  have heN : e.toNat = V / 2 := by rw [← he]; exact toUSize_toNat_ws (by omega)
  have he1 : (e - 1).toNat = e.toNat - 1 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 (by rw [USize.toNat_one]; omega)), USize.toNat_one]
  have := lt_size hk
  rw [he1, hsC, hsJ]
  omega

/-- The positions of the name that `keyAt` gives: after `cur`, in order, and the value after the name. -/
theorem keyAt_bound {a : ByteArray} (hs : a.size < USize.size) {cur : USize} {first : Bool}
    (h0 : (keyAt a cur first).value ≠ 0) :
    cur.toNat < (keyAt a cur first).start.toNat ∧ (keyAt a cur first).start.toNat ≤ (keyAt a cur first).stop.toNat ∧
      (keyAt a cur first).stop.toNat < (keyAt a cur first).value.toNat ∧ (keyAt a cur first).value.toNat ≤ a.size := by
  rw [keyAt_eq_ka] at h0 ⊢
  by_cases hj : skipWs a cur < a.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [dite_eq_left hj] at h0 ⊢
  by_cases hf : (first || a.uget (skipWs a cur) (lt_size hj) == 0x2C) = true
  case neg => rw [ite_eq_right hf] at h0; exact absurd rfl h0
  rw [ite_eq_left hf] at h0 ⊢
  have hI : cur.toNat ≤ (if first then skipWs a cur else skipWs a cur + 1).toNat := by
    have := le_skipWs a cur
    cases first
    · simp only [Bool.false_eq_true, ite_false]; have := toNat_succ hj; omega
    · simp only [ite_true]; exact this
  have := nameRest_bound_ka hs h0
  omega

/-- `Name.is` in the window, for the name that `keyAt` gives shifted by `s`, answers as in the text, where the value of the name
begins inside the window. -/
theorem Name.is_win {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} (str : String)
    (h1 : s.toNat ≤ cur.toNat) (h0 : (keyAt a cur first).value ≠ 0)
    (hE : (keyAt a cur first).value.toNat ≤ s.toNat + b.size) :
    Name.is b ((keyAt a cur first).shift s) str = Name.is a (keyAt a cur first) str := by
  have bd := keyAt_bound w.small h0
  generalize keyAt a cur first = n at bd h0 hE
  obtain ⟨st, sp, v⟩ := n
  simp only at bd hE
  simp only [Name.is, Name.shift]
  have el : sp - s - (st - s) = sp - st := by grind
  rw [el]
  by_cases hl : (sp - st).toNat = str.utf8ByteSize
  · have hl' := hl
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 bd.2.1)] at hl'
    rw [equalFrom_win w st 0 (by omega) (by omega)]
  · have : ((sp - st).toNat == str.utf8ByteSize) = false := by simpa using hl
    rw [this, Bool.false_and, Bool.false_and]

end JsonLib.Internal.Cursor
