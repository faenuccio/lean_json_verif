/-
# From the window back to the text

The converse of `JsonLibVerif.CursorWinString`: a step of the cursor that succeeds in a window `b` of a text `a` (`Win a b s`)
succeeds in the same way in `a`, with its positions shifted by `s`. The end of a string (`stringEnd_unwin`), the name of a member
(`nameAt_unwin`), a given string or name compared byte for byte (`rawStringFrom_unwin`, `rawNameFrom_unwin`), and `key`
(`key_unwin`). So where `key` fails in the text it fails in the window too, which `optField` needs.
-/
module

public import JsonLibVerif.CursorWinString

public section

namespace JsonLib.Internal.Cursor

open JsonLib.Internal JsonLib.Internal.RawName

section
variable {a b : ByteArray} {s : USize}

/-! ## Positions -/

theorem addNat_uw (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) : (j + s).toNat = j.toNat + s.toNat := by
  have := w.le; have := w.small
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)

theorem lt_uw (w : Win a b s) {j : USize} (hj : j < b.usize) : j + s < a.usize := by
  have := lt_size hj
  rw [USize.lt_iff_toNat_lt, w.ausize_toNat, addNat_uw w (by omega)]; have := w.le; omega

theorem uget_uw (w : Win a b s) {j : USize} (hj : j < b.usize) :
    a.uget (j + s) (lt_size (lt_uw w hj)) = b.uget j (lt_size hj) := by
  have := lt_size hj
  have h1 : s.toNat ≤ (j + s).toNat := by rw [addNat_uw w (by omega)]; omega
  have hb : j + s - s < b.usize := by rw [USize.add_sub_cancel]; exact hj
  have e := w.uget h1 hb (lt_uw w hj)
  rw [← e]
  simp only [USize.add_sub_cancel]

theorem succ_add_uw (j s : USize) : j + 1 + s = j + s + 1 := by
  rw [USize.add_assoc, USize.add_comm 1, ← USize.add_assoc]

theorem not_lt_uw (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : ¬ j < b.usize) : j.toNat = b.size := by
  rw [USize.lt_iff_toNat_lt, w.usize_toNat] at h; omega

theorem usize_eq_uw {x y : USize} (h : x.toNat = y.toNat) : x = y := USize.toNat_inj.1 h

/-- `skipWs` back in the text, where it stops inside the window. -/
theorem skipWs_unwin (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : skipWs b j < b.usize) :
    skipWs a (j + s) = skipWs b j + s := by
  have e := skipWs_win w (j + s) (by rw [addNat_uw w hj]; omega) (by rw [addNat_uw w hj]; omega)
  rw [USize.add_sub_cancel] at e
  have hl := lt_size h
  have := le_skipWs a (j + s)
  have := addNat_uw w hj
  apply usize_eq_uw
  rw [addNat_uw w (by omega)]
  omega

/-- `plainEnd` back in the text, where it stops inside the window. -/
theorem plainEnd_unwin (w : Win a b s) {j : USize} (hj : j.toNat ≤ b.size) (h : plainEnd b j < b.usize) :
    plainEnd a (j + s) = plainEnd b j + s := by
  have e := plainEnd_win w (j + s) (by rw [addNat_uw w hj]; omega) (by rw [addNat_uw w hj]; omega)
  rw [USize.add_sub_cancel] at e
  have hl := lt_size h
  have := le_plainEnd a (j + s)
  have := addNat_uw w hj
  apply usize_eq_uw
  rw [addNat_uw w (by omega)]
  omega

/-! ## Escapes and UTF-8 sequences -/

theorem hexEnd_unwin (w : Win a b s) : ∀ (n : Nat) (j : USize), j.toNat ≤ b.size → hexEnd b j n ≠ 0 →
    hexEnd a (j + s) n = hexEnd b j n + s
  | 0, j, _, _ => by simp [hexEnd]
  | n + 1, j, _, h0 => by
    simp only [hexEnd] at h0 ⊢
    by_cases hb : j < b.usize
    · rw [dite_eq_left hb] at h0 ⊢
      rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
      by_cases hx : isHex (b.uget j (lt_size hb)) = true
      · rw [ite_eq_left hx] at h0 ⊢
        rw [ite_eq_left hx, ← succ_add_uw]
        have := lt_size hb; have := toNat_succ hb
        exact hexEnd_unwin w n (j + 1) (by omega) h0
      · rw [ite_eq_right hx] at h0; exact absurd rfl h0
    · rw [dite_eq_right hb] at h0; exact absurd rfl h0

theorem escapeEnd_unwin (w : Win a b s) {j : USize} (_hj : j.toNat ≤ b.size) (h0 : escapeEnd b j ≠ 0) :
    escapeEnd a (j + s) = escapeEnd b j + s := by
  unfold escapeEnd at h0 ⊢
  by_cases hb : j < b.usize
  case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
  rw [dite_eq_left hb] at h0 ⊢
  rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
  dsimp only at h0 ⊢
  have := lt_size hb; have := toNat_succ hb
  by_cases c1 : isSimpleEscape (b.uget j (lt_size hb)) = true
  · rw [ite_eq_left c1, ite_eq_left c1, succ_add_uw]
  · rw [ite_eq_right c1] at h0; rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : b.uget j (lt_size hb) = 0x75
    · rw [ite_eq_left c2] at h0; rw [ite_eq_left c2, ite_eq_left c2, ← succ_add_uw]
      exact hexEnd_unwin w 4 (j + 1) (by omega) h0
    · rw [ite_eq_right c2] at h0; exact absurd rfl h0

theorem utf8Rest_unwin (w : Win a b s) : ∀ (n : Nat) (j : USize) (lo hi : UInt8), j.toNat ≤ b.size →
    utf8Rest b j lo hi n ≠ 0 → utf8Rest a (j + s) lo hi n = utf8Rest b j lo hi n + s := by
  intro n
  induction n with
  | zero =>
    intro j lo hi hj h0
    simp only [utf8Rest_zero_ws] at h0 ⊢
    by_cases hb : j < b.usize
    case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
    rw [dite_eq_left hb] at h0 ⊢
    rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
    split
    · rw [succ_add_uw]
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  | succ n ih =>
    intro j lo hi hj h0
    simp only [utf8Rest_succ] at h0 ⊢
    by_cases hb : j < b.usize
    case neg => rw [dite_eq_right hb] at h0; exact absurd rfl h0
    rw [dite_eq_left hb] at h0 ⊢
    rw [dite_eq_left (lt_uw w hb), uget_uw w hb]
    have := lt_size hb; have := toNat_succ hb
    split
    · next hc =>
      rw [ite_eq_left hc] at h0
      rw [← succ_add_uw]; exact ih (j + 1) _ _ (by omega) h0
    · next hc => rw [ite_eq_right hc] at h0; exact absurd rfl h0

theorem utf8End_unwin (w : Win a b s) {j : USize} (c : UInt8) (hj : j.toNat ≤ b.size) (h0 : utf8End b j c ≠ 0) :
    utf8End a (j + s) c = utf8End b j c + s := by
  unfold utf8End at h0 ⊢
  split
  · next n lo hi _ =>
    simp only [*] at h0
    exact utf8Rest_unwin w n j lo hi hj h0
  · next hn =>
    split at h0
    · next n lo hi e => exact absurd e (hn n lo hi)
    · exact absurd rfl h0

theorem later_pos_uw {x y : USize} (h : Later b x y) (h0 : y ≠ 0) : x.toNat < y.toNat ∧ y.toNat ≤ b.size := by
  rcases h with h | h
  · exact absurd h h0
  · exact h

end

/-! ## The end of a string -/

theorem stringEnd_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) (j : USize) (esc : Bool)
    (hj : j.toNat ≤ b.size) (h0 : stringEnd b j esc ≠ 0) : stringEnd a (j + s) esc = stringEnd b j esc + 2 * s.toNat := by
  fun_induction stringEnd b j esc with
  | case1 i esc q hq c hc =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hl := lt_size hq'
    have hs := toNat_succ hq'
    have hs' : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := hs
    have hp := plainEnd_unwin w hj hq'
    rw [stringEnd, hp]
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_left hc', ← succ_add_uw, addNat_uw w (by omega), hs']
    omega
  | case2 i esc q hq c hc hbs k hk ih =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hbs' : b.uget (plainEnd b i) (lt_size hq') = 0x5C := hbs
    have hk' : i < escapeEnd b (plainEnd b i + 1) := hk
    have hl := lt_size hq'
    have hs : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := toNat_succ hq'
    have hle := le_plainEnd b i
    have lat := later_pos_uw (later_escapeEnd (a := b) (plainEnd b i + 1)) (ne_zero_ws hk')
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have he := escapeEnd_unwin w (j := plainEnd b i + 1) (by omega) (ne_zero_ws hk')
    rw [stringEnd, plainEnd_unwin w hj hq']
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_right hc', ite_eq_left hbs', ← succ_add_uw, he]
    have hlt : i + s < escapeEnd b (plainEnd b i + 1) + s := by
      rw [USize.lt_iff_toNat_lt, addNat_uw w hj, addNat_uw w lat.2]; omega
    rw [ite_eq_left hlt]
    exact ih lat.2 h0
  | case5 i esc q hq c hc hbs hlt k hk ih =>
    have hq' : plainEnd b i < b.usize := hq
    have hc' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x22 := hc
    have hbs' : ¬ b.uget (plainEnd b i) (lt_size hq') = 0x5C := hbs
    have hlt' : ¬ b.uget (plainEnd b i) (lt_size hq') < 0x20 := hlt
    have hk' : i < utf8End b (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) := hk
    have hl := lt_size hq'
    have hs : (plainEnd b i + 1).toNat = (plainEnd b i).toNat + 1 := toNat_succ hq'
    have hle := le_plainEnd b i
    have lat := later_pos_uw (later_utf8End (a := b) (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')))
      (ne_zero_ws hk')
    have hki := USize.lt_iff_toNat_lt.1 hk'
    have he := utf8End_unwin w (j := plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) (by omega) (ne_zero_ws hk')
    rw [stringEnd, plainEnd_unwin w hj hq']
    dsimp only
    rw [dite_eq_left (lt_uw w hq'), uget_uw w hq', ite_eq_right hc', ite_eq_right hbs', ite_eq_right hlt',
      ← succ_add_uw, he]
    have hlt2 : i + s < utf8End b (plainEnd b i + 1) (b.uget (plainEnd b i) (lt_size hq')) + s := by
      rw [USize.lt_iff_toNat_lt, addNat_uw w hj, addNat_uw w lat.2]; omega
    rw [ite_eq_left hlt2]
    exact ih lat.2 h0
  | _ => exact absurd rfl h0

/-- `stringEnd` back in the text: where it accepts a string in the window, it accepts it in the text, with its end shifted by
`s`. -/
theorem stringEnd_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {i : USize} {esc : Bool} (h1 : s.toNat ≤ i.toNat)
    (h2 : i.toNat ≤ s.toNat + b.size) (h0 : stringEnd b (i - s) esc ≠ 0) :
    stringEnd a i esc = stringEnd b (i - s) esc + 2 * s.toNat := by
  have := stringEnd_unwin_core w (i - s) esc (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

/-! ## Names -/

/-- `nameIs` back in the text. -/
theorem nameIs_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {str : String} (j : USize) (v : Nat)
    (h2 : j.toNat + 2 ≤ v / 2) (h3 : v / 2 ≤ b.size) (h : nameIs b j v str = true) :
    nameIs a (j + s) (v + 2 * s.toNat) str = true := by
  have hle := w.le
  have hj : j < b.usize := by rw [USize.lt_iff_toNat_lt, w.usize_toNat]; omega
  have hs := toNat_succ hj
  have ha := lt_uw w hj
  have hs2 := toNat_succ ha
  have hjs := addNat_uw w (j := j) (by omega)
  simp only [nameIs, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨hm, hn⟩, he⟩ := h
  refine ⟨⟨by omega, by rw [hs2]; omega⟩, ?_⟩
  have e := equalFrom_win w (str := str) (j + 1 + s) 0 (by rw [addNat_uw w (by omega)]; omega)
    (by rw [addNat_uw w (by omega)]; omega)
  rw [USize.add_sub_cancel] at e
  rw [← succ_add_uw, ← e, he]

/-- `memberFrom` back in the text. -/
theorem memberFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {okA okB : USize → Nat → Bool}
    (hok : ∀ j v, j.toNat + 2 ≤ v / 2 → v / 2 ≤ b.size → okB j v = true → okA (j + s) (v + 2 * s.toNat) = true)
    {i : USize} (hi : i.toNat ≤ b.size) (h0 : memberFrom b i okB ≠ 0) :
    memberFrom a (i + s) okA = memberFrom b i okB + s := by
  have hsm := w.small; have hle := w.le
  unfold memberFrom at h0 ⊢
  dsimp only at h0 ⊢
  have hJi := le_skipWs b i
  by_cases hj : skipWs b i < b.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hi hj]
  generalize hJ : skipWs b i = J at h0 hJi hj ⊢
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left (lt_uw w hj), uget_uw w hj]
  by_cases hq : b.uget J (lt_size hj) = 0x22
  case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
  rw [ite_eq_left hq] at h0 ⊢
  rw [ite_eq_left hq]
  have hJs := toNat_succ hj
  have hJl := lt_size hj
  by_cases hc : i < (stringEnd b (J + 1) false / 2).toUSize ∧ okB J (stringEnd b (J + 1) false) = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc] at h0 ⊢
  have hie := USize.lt_iff_toNat_lt.1 hc.1
  have hV0 : stringEnd b (J + 1) false ≠ 0 := by intro h; rw [h] at hie; simp at hie
  have bd := stringEnd_bound b _ false hV0
  have hst := stringEnd_unwin_core w (J + 1) false (by omega) hV0
  rw [← succ_add_uw, hst]
  generalize hV : stringEnd b (J + 1) false = V at h0 hc hie hV0 bd hst ⊢
  have heN : (V / 2).toUSize.toNat = V / 2 := toUSize_toNat_ws (by omega)
  have heA : ((V + 2 * s.toNat) / 2).toUSize = (V / 2).toUSize + s :=
    usize_eq_uw (by rw [addNat_uw w (by omega), toUSize_toNat_ws (by omega), heN]; omega)
  have his := addNat_uw w hi
  rw [heA, ite_eq_left ⟨by rw [USize.lt_iff_toNat_lt, his, addNat_uw w (by omega)]; omega,
    hok J V (by omega) (by omega) hc.2⟩]
  have hCe := le_skipWs b (V / 2).toUSize
  by_cases hk : skipWs b (V / 2).toUSize < b.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [skipWs_unwin w (by omega) hk]
  generalize hC : skipWs b (V / 2).toUSize = C at h0 hk hCe ⊢
  rw [dite_eq_left hk] at h0 ⊢
  rw [dite_eq_left (lt_uw w hk), uget_uw w hk]
  by_cases hd : b.uget C (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd, ite_eq_left hd, succ_add_uw]

/-- `memberAt` back in the text. -/
theorem memberAt_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {fA fB : USize → USize}
    (hf : ∀ i, i.toNat ≤ b.size → fB i ≠ 0 → fA (i + s) = fB i + s)
    {cur : USize} {first : Bool} (hc : cur.toNat ≤ b.size) (h0 : memberAt b cur first fB ≠ 0) :
    memberAt a (cur + s) first fA = memberAt b cur first fB + s := by
  unfold memberAt at h0 ⊢
  dsimp only at h0 ⊢
  by_cases hj : skipWs b cur < b.usize
  case neg => rw [dite_eq_right hj] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hc hj]
  rw [dite_eq_left hj] at h0 ⊢
  rw [dite_eq_left (lt_uw w hj), uget_uw w hj]
  have hJs := toNat_succ hj
  have hJl := lt_size hj
  cases first with
  | true =>
    simp only [ite_true] at h0 ⊢
    by_cases hb : b.uget (skipWs b cur) (lt_size hj) = 0x7D
    case pos => rw [ite_eq_left hb] at h0; exact absurd rfl h0
    rw [ite_eq_right hb] at h0 ⊢
    rw [ite_eq_right hb]
    exact hf _ (by omega) h0
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h0 ⊢
    by_cases hb : b.uget (skipWs b cur) (lt_size hj) = 0x2C
    case neg => rw [ite_eq_right hb] at h0; exact absurd rfl h0
    rw [ite_eq_left hb] at h0 ⊢
    rw [ite_eq_left hb, ← succ_add_uw]
    exact hf _ (by omega) h0

/-- `nameAt` back in the text: where the next member has the name `str` in the window, it has it in the text, with the position
of its value shifted by `s`. -/
theorem nameAt_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : nameAt b (cur - s) first str ≠ 0) :
    nameAt a cur first str = nameAt b (cur - s) first str + s := by
  have e := memberAt_unwin w (fA := fun i => nameFrom a i str) (fB := fun i => nameFrom b i str) (first := first)
    (fun i hi h0 => memberFrom_unwin w (fun j v h2 h3 h => nameIs_unwin w j v h2 h3 h) hi h0)
    (cur := cur - s) (by rw [Win.sub_toNat h1]; omega) h0
  rw [USize.sub_add_cancel] at e
  exact e

/-! ## Strings and names compared byte for byte -/

/-- `rawStringFrom` back in the text, with the bound of its end. -/
theorem rawStringFrom_unwin_le {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (hq : q.toNat ≤ b.size) (h0 : rawStringFrom b q str ≠ 0) :
    rawStringFrom a (q + s) str = rawStringFrom b q str + s ∧ (rawStringFrom b q str).toNat ≤ b.size := by
  have hsm := w.small
  have hle := w.le
  have hbs : b.size < USize.size := by omega
  have hpow : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [rawStringFrom_eq hbs] at h0 ⊢
  rw [rawStringFrom_eq hsm]
  by_cases hn : q.toNat + 1 + str.utf8ByteSize < b.size
  case neg => rw [dite_eq_right hn] at h0; exact absurd rfl h0
  rw [dite_eq_left hn] at h0 ⊢
  by_cases hc : b[q.toNat + 1 + str.utf8ByteSize] = 0x22 ∧ equalFrom b (q + 1) str 0 = true
  case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
  rw [ite_eq_left hc]
  have hqs := addNat_uw w hq
  have hn' : (q + s).toNat + 1 + str.utf8ByteSize < a.size := by omega
  rw [dite_eq_left hn']
  have hg := w.get _ hn
  have e1 : s.toNat + (q.toNat + 1 + str.utf8ByteSize) = (q + s).toNat + 1 + str.utf8ByteSize := by omega
  simp only [e1] at hg
  have hql : q < b.usize := by rw [USize.lt_iff_toNat_lt, w.usize_toNat]; omega
  have hq1 := toNat_succ hql
  have e := equalFrom_win w (str := str) (q + 1 + s) 0 (by rw [addNat_uw w (by omega)]; omega)
    (by rw [addNat_uw w (by omega)]; omega)
  rw [USize.add_sub_cancel] at e
  rw [← hg, ← succ_add_uw, ← e, ite_eq_left hc]
  have hu : (q.toNat + 1 + str.utf8ByteSize).toUSize.toNat = q.toNat + 1 + str.utf8ByteSize := toUSize_toNat_ws (by omega)
  have hus : ((q.toNat + 1 + str.utf8ByteSize).toUSize + 1).toNat = q.toNat + 1 + str.utf8ByteSize + 1 := by
    rw [USize.toNat_add, hu, USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨usize_eq_uw ?_, by rw [hus]; omega⟩
  rw [addNat_uw w (j := (q.toNat + 1 + str.utf8ByteSize).toUSize + 1) (by rw [hus]; omega), hus, USize.toNat_add,
    toUSize_toNat_ws (by omega), USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `rawStringFrom` back in the text. -/
theorem rawStringFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (h1 : s.toNat ≤ q.toNat) (h2 : q.toNat ≤ s.toNat + b.size) (h0 : rawStringFrom b (q - s) str ≠ 0) :
    rawStringFrom a q str = rawStringFrom b (q - s) str + s := by
  have := (rawStringFrom_unwin_le w (q := q - s) (by rw [Win.sub_toNat h1]; omega) h0).1
  rwa [USize.sub_add_cancel] at this

/-- `rawNameFrom` is `rawStringFrom` followed by white space and a colon. -/
theorem rawNameFrom_split_uw (x : ByteArray) (q : USize) (str : String) :
    rawNameFrom x q str = if rawStringFrom x q str = 0 then 0 else
      (if hc : skipWs x (rawStringFrom x q str) < x.usize then
        (if x.uget (skipWs x (rawStringFrom x q str)) (lt_size hc) = 0x3A then skipWs x (rawStringFrom x q str) + 1 else 0)
      else 0) := by
  unfold rawNameFrom rawStringFrom
  dsimp only
  by_cases h : str.utf8ByteSize < x.size ∧ q < q + 1 + str.utf8ByteSize.toUSize ∧ q + 1 + str.utf8ByteSize.toUSize < x.usize
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases hc : x.uget (q + 1 + str.utf8ByteSize.toUSize) (lt_size h.2.2) = 0x22 ∧
      equalFrom x (q + 1) str 0 = true
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (ne_zero_ws (i := q + 1 + str.utf8ByteSize.toUSize)
        (USize.lt_iff_toNat_lt.2 (by rw [toNat_succ h.2.2]; omega)))]
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_left rfl]

/-- `rawNameFrom` back in the text. -/
theorem rawNameFrom_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (hq : q.toNat ≤ b.size) (h0 : rawNameFrom b q str ≠ 0) : rawNameFrom a (q + s) str = rawNameFrom b q str + s := by
  rw [rawNameFrom_split_uw] at h0 ⊢
  rw [rawNameFrom_split_uw]
  by_cases hr : rawStringFrom b q str = 0
  case pos => rw [ite_eq_left hr] at h0; exact absurd rfl h0
  rw [ite_eq_right hr] at h0 ⊢
  obtain ⟨hra, hrl⟩ := rawStringFrom_unwin_le w hq hr
  have hrs := addNat_uw w hrl
  have hra0 : rawStringFrom a (q + s) str ≠ 0 := by
    rw [hra]; intro h; have h' := congrArg USize.toNat h; rw [hrs, USize.toNat_zero] at h'
    have := rawStringFrom_bound_ws (by have := w.le; have := w.small; omega) hr; omega
  rw [ite_eq_right hra0, hra]
  by_cases hk : skipWs b (rawStringFrom b q str) < b.usize
  case neg => rw [dite_eq_right hk] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hrl hk]
  rw [dite_eq_left hk] at h0 ⊢
  rw [dite_eq_left (lt_uw w hk), uget_uw w hk]
  by_cases hd : b.uget (skipWs b (rawStringFrom b q str)) (lt_size hk) = 0x3A
  case neg => rw [ite_eq_right hd] at h0; exact absurd rfl h0
  rw [ite_eq_left hd, ite_eq_left hd, succ_add_uw]

/-- `rawNameFrom` back in the text. -/
theorem rawNameFrom_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {q : USize} {str : String}
    (h1 : s.toNat ≤ q.toNat) (h2 : q.toNat ≤ s.toNat + b.size) (h0 : rawNameFrom b (q - s) str ≠ 0) :
    rawNameFrom a q str = rawNameFrom b (q - s) str + s := by
  have := rawNameFrom_unwin_core w (q := q - s) (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

/-! ## `key` -/

theorem key_unwin_core {a b : ByteArray} {s : USize} (w : Win a b s) {j : USize} {first : Bool} {str : String}
    (hj : j.toNat ≤ b.size) (h0 : key b j first str ≠ 0) : key a (j + s) first str = key b j first str + s := by
  by_cases hp : plainName str = true
  case neg =>
    simp only [key, plainNameAt, hp, Bool.false_eq_true, ite_false] at h0 ⊢
    have := nameAt_unwin w (cur := j + s) (first := first) (str := str) (by rw [addNat_uw w hj]; omega)
      (by rw [addNat_uw w hj]; omega) (by rw [USize.add_sub_cancel]; exact h0)
    rwa [USize.add_sub_cancel] at this
  simp only [key, plainNameAt, hp, ite_true] at h0 ⊢
  by_cases hJ : skipWs b j < b.usize
  case neg => rw [dite_eq_right hJ] at h0; exact absurd rfl h0
  rw [skipWs_unwin w hj hJ]
  rw [dite_eq_left hJ] at h0 ⊢
  rw [dite_eq_left (lt_uw w hJ), uget_uw w hJ]
  have hJs := toNat_succ hJ
  have hJl := lt_size hJ
  cases first with
  | true =>
    simp only [Bool.true_or, ite_true] at h0 ⊢
    rw [dite_eq_left hJ] at h0 ⊢
    rw [dite_eq_left (lt_uw w hJ), uget_uw w hJ]
    by_cases hq : b.uget (skipWs b j) (lt_size hJ) = 0x22
    case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
    rw [ite_eq_left hq] at h0 ⊢
    rw [ite_eq_left hq]
    exact rawNameFrom_unwin_core w (by omega) h0
  | false =>
    simp only [Bool.false_or, Bool.false_eq_true, ite_false] at h0 ⊢
    by_cases hc : (b.uget (skipWs b j) (lt_size hJ) == 0x2C) = true
    case neg => rw [ite_eq_right hc] at h0; exact absurd rfl h0
    rw [ite_eq_left hc] at h0 ⊢
    rw [ite_eq_left hc]
    have hQi := le_skipWs b (skipWs b j + 1)
    by_cases hQ : skipWs b (skipWs b j + 1) < b.usize
    case neg => rw [dite_eq_right hQ] at h0; exact absurd rfl h0
    rw [← succ_add_uw, skipWs_unwin w (by omega) hQ]
    rw [dite_eq_left hQ] at h0 ⊢
    rw [dite_eq_left (lt_uw w hQ), uget_uw w hQ]
    have hQl := lt_size hQ
    by_cases hq : b.uget (skipWs b (skipWs b j + 1)) (lt_size hQ) = 0x22
    case neg => rw [ite_eq_right hq] at h0; exact absurd rfl h0
    rw [ite_eq_left hq] at h0 ⊢
    rw [ite_eq_left hq]
    exact rawNameFrom_unwin_core w (by omega) h0

/-- `key` back in the text: where the next member has the name `str` in the window, it has it in the text, with the position
of its value shifted by `s`. So where `key` fails in the text, it fails in the window. -/
theorem key_unwin {a b : ByteArray} {s : USize} (w : Win a b s) {cur : USize} {first : Bool} {str : String}
    (h1 : s.toNat ≤ cur.toNat) (h2 : cur.toNat ≤ s.toNat + b.size) (h0 : key b (cur - s) first str ≠ 0) :
    key a cur first str = key b (cur - s) first str + s := by
  have := key_unwin_core w (j := cur - s) (by rw [Win.sub_toNat h1]; omega) h0
  rwa [USize.sub_add_cancel] at this

end JsonLib.Internal.Cursor
