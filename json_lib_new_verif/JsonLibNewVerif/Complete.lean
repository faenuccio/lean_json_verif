/-
# Every JSON text is accepted

`Ok c st bs`: in the control state `c` with the open arrays and objects `st`, the machine reads `bs` to its
end and accepts, wherever it stands and whatever the index holds. Every production of the grammar leads from
the state in which it begins to the state in which it ends; the lemmas say so backwards, for an
arbitrary rest of the text. `run_complete` is the result: the machine accepts every JSON text.
-/
module

public import JsonLibNewVerif.Sound

public section

namespace JsonLib.Internal

open JsonSpec

/-- The machine accepts when it reads `bs` from the state `s` at position `i`. -/
@[expose] def Acc (i : Nat) (s : State) : List UInt8 → Prop
  | [] => ∃ t, finish i s = .ok t
  | b :: bs => ∃ s', step i b s = .ok s' ∧ Acc (i + 1) s' bs

@[expose] def Ok (c : Control) (st : Stack) (bs : List UInt8) : Prop := ∀ i t, Acc i ⟨c, t, st⟩ bs

theorem Acc.result {a : ByteArray} {i : Nat} {s : State} {bs : List UInt8} (h : Acc i s bs) :
    i + bs.length = a.size → ∃ t, (feed i s bs).bind (fun s' => (finish a.size s').toOption) = some t := by
  induction bs generalizing i s with
  | nil => rintro e; obtain ⟨t, h⟩ := h; exact ⟨t, by simp [feed, ← e, h, Except.toOption]⟩
  | cons b bs ih =>
    intro e; obtain ⟨s', hs, h⟩ := h
    simp only [feed, hs]; exact ih h (by simp at e; omega)

/-- One byte that leads to `c'`, with `st'`. -/
theorem Ok.byte {c c' : Control} {st st' : Stack} {b : UInt8} {bs : List UInt8} (h : Ok c' st' bs)
    (hs : ∀ i t, ∃ t', step i b ⟨c, t, st⟩ = .ok ⟨c', t', st'⟩) : Ok c st (b :: bs) := fun i t =>
  let ⟨_, e⟩ := hs i t
  ⟨_, e, h _ _⟩

/-! ## Whitespace -/

theorem ws_char {c : Char} (h : IsWs c) : ∃ b, utf8 c = [b] ∧ isWs b = true := by
  have h := isWs_iff.1 h
  exact ⟨_, utf8_of_lt (by omega), isWs_toNat.2 (by rw [toNat_ofNat_char (by omega)]; omega)⟩

/-- A control state that whitespace does not change. -/
@[expose] def SkipsWs (c : Control) : Prop :=
  ∀ st i t b, isWs b = true → step i b ⟨c, t, st⟩ = .ok ⟨c, t, st⟩

theorem skips_value : SkipsWs .value := fun _ _ _ _ h => by simp [step, h]
theorem skips_name : SkipsWs .name := fun _ _ _ _ h => by simp [step, h]
theorem skips_colon : SkipsWs .colon := fun _ _ _ _ h => by simp [step, h]
theorem skips_valueOrClose : SkipsWs .valueOrClose := fun _ _ _ _ h => by simp [step, h]
theorem skips_nameOrClose : SkipsWs .nameOrClose := fun _ _ _ _ h => by simp [step, h]
theorem skips_after : SkipsWs .after := fun _ _ _ _ h => by simp [step, stepAfter, h]

theorem Ok.ws {c : Control} {st : Stack} {R : List UInt8} (hc : SkipsWs c) (h : Ok c st R) {w : List Char}
    (hw : Ws w) : Ok c st (utf8String w ++ R) := by
  induction w with
  | nil => exact h
  | cons d w ih =>
    obtain ⟨b, e, hb⟩ := ws_char (hw d (by simp))
    simp only [utf8String, List.flatMap_cons, e, List.cons_append, List.nil_append]
    exact (ih fun c hc => hw c (by simp [hc])).byte fun i t => ⟨t, hc st i t b hb⟩

theorem stepValue_ok {i : Nat} {b : UInt8} {x y : Expected} {t : Array Nat} {st : Stack} {s : State}
    (h : stepValue i b x t st = .ok s) : stepValue i b y t st = .ok s := by
  grind [stepValue]

/-- What is accepted where a value is expected is accepted after `[`. -/
theorem valueOrClose_of {st : Stack} {R : List UInt8} : ∀ {i : Nat} {t : Array Nat}, Acc i ⟨.value, t, st⟩ R →
    Acc i ⟨.valueOrClose, t, st⟩ R := by
  induction R with
  | nil => intro i t ⟨_, h⟩; cases h
  | cons b R ih =>
    intro i t ⟨s', hs, h⟩
    by_cases hb : isWs b = true
    · simp only [step, hb, ite_true] at hs; cases hs
      exact ⟨_, skips_valueOrClose _ _ _ _ hb, ih h⟩
    · simp only [step, hb] at hs
      refine ⟨s', ?_, h⟩
      have hb' : b ≠ 0x5D := by rintro rfl; simp [stepValue, isDigit] at hs
      simp only [step, hb, hb', ite_false]
      exact stepValue_ok (by simpa using hs)

theorem nameOrClose_of {st : Stack} {R : List UInt8} : ∀ {i : Nat} {t : Array Nat}, Acc i ⟨.name, t, st⟩ R →
    Acc i ⟨.nameOrClose, t, st⟩ R := by
  induction R with
  | nil => intro i t ⟨_, h⟩; cases h
  | cons b R ih =>
    intro i t ⟨s', hs, h⟩
    by_cases hb : isWs b = true
    · simp only [step, hb, ite_true] at hs; cases hs
      exact ⟨_, skips_nameOrClose _ _ _ _ hb, ih h⟩
    · simp only [step, hb] at hs
      refine ⟨s', ?_, h⟩
      have hb' : b = 0x22 := by apply Classical.byContradiction; intro hn; rw [ite_eq_right hn] at hs; cases hs
      subst hb'
      exact hs

/-- A structural character between two control states that skip whitespace. -/
theorem Ok.structural {c c' : Control} {st st' : Stack} {R : List UInt8} {d : Char} {b : UInt8} {S : List Char}
    (hS : Structural d S) (hd : utf8 d = [b]) (hc : SkipsWs c) (hc' : SkipsWs c') (h : Ok c' st' R)
    (hs : ∀ i t, ∃ t', step i b ⟨c, t, st⟩ = .ok ⟨c', t', st'⟩) : Ok c st (utf8String S ++ R) := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := hS
  have := ((h.ws hc' hw').byte hs).ws hc hw
  simpa [utf8String, hd] using this

/-! ## Strings -/

/-- Inside a string, whether or not an escape has been read. -/
@[expose] def InString (nm : Bool) (s : StringState) (st : Stack) (R : List UInt8) : Prop :=
  ∀ e, Ok (.string nm e s) st R

theorem InString.byte {nm : Bool} {s s' : StringState} {st : Stack} {b : UInt8} {R : List UInt8}
    (h : InString nm s' st R) (hs : ∀ i t e, ∃ e', stepString i b nm e s t st = .ok ⟨.string nm e' s', t, st⟩) :
    InString nm s st (b :: R) := fun e i t =>
  let ⟨e', he⟩ := hs i t e
  ⟨_, he, h e' _ _⟩

theorem inString_completes {nm : Bool} {st : Stack} {R : List UInt8} (h : InString nm .plain st R) :
    ∀ {n : Nat} {lo hi : UInt8} {q : List UInt8}, Completes n lo hi q → InString nm (.utf8 n lo hi) st (q ++ R)
  | 0, _, _, _, ⟨_, rfl, h1, h2⟩ => h.byte fun _ _ e => ⟨e, by simp [stepString, h1, h2]⟩
  | _ + 1, _, _, _, ⟨_, _, rfl, h1, h2, hq⟩ =>
    (inString_completes h hq).byte fun _ _ e => ⟨e, by simp [stepString, h1, h2]⟩

/-- `utf8Lead` at a byte whose range is known. -/
macro "lead" : tactic => `(tactic| (
  unfold utf8Lead
  simp only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.reduceToNat]
  repeat' split
  all_goals first | rfl | (exfalso; omega)))

theorem completes_utf8Lead {bs : List UInt8} (h : Rfc3629.Utf8Char bs) :
    (∃ b, bs = [b] ∧ b.toNat < 128) ∨
    ∃ b q n lo hi, bs = b :: q ∧ 128 ≤ b.toNat ∧ utf8Lead b = some (.utf8 n lo hi) ∧ Completes n lo hi q := by
  have c0 : ∀ {b lo hi : UInt8}, Rfc3629.InRange lo.toNat hi.toNat b → Completes 0 lo hi [b] := fun h =>
    ⟨_, rfl, UInt8.le_iff_toNat_le.2 h.1, UInt8.le_iff_toNat_le.2 h.2⟩
  have c1 : ∀ {n} {b lo hi : UInt8} {q}, Rfc3629.InRange lo.toNat hi.toNat b → Completes n 0x80 0xBF q →
      Completes (n + 1) lo hi (b :: q) := fun h hq =>
    ⟨_, _, rfl, UInt8.le_iff_toNat_le.2 h.1, UInt8.le_iff_toNat_le.2 h.2, hq⟩
  cases h with
  | one h => exact .inl ⟨_, rfl, by have := h.2; omega⟩
  | @two a _ h hb =>
    exact .inr ⟨_, _, 0, 0x80, 0xBF, rfl, by have := h.1; omega, by have := h.1; have := h.2; lead, c0 hb⟩
  | threeE0 hb hc => exact .inr ⟨_, _, _, _, _, rfl, by decide, rfl, c1 hb (c0 hc)⟩
  | @threeE1 a _ _ h hb hc =>
    exact .inr ⟨_, _, 1, 0x80, 0xBF, rfl, by have := h.1; omega, by have := h.1; have := h.2; lead, c1 hb (c0 hc)⟩
  | threeED hb hc => exact .inr ⟨_, _, _, _, _, rfl, by decide, rfl, c1 hb (c0 hc)⟩
  | @threeEE a _ _ h hb hc =>
    exact .inr ⟨_, _, 1, 0x80, 0xBF, rfl, by have := h.1; omega, by have := h.1; have := h.2; lead, c1 hb (c0 hc)⟩
  | fourF0 hb hc hd => exact .inr ⟨_, _, _, _, _, rfl, by decide, rfl, c1 hb (c1 hc (c0 hd))⟩
  | @fourF1 a _ _ _ h hb hc hd =>
    exact .inr ⟨_, _, 2, 0x80, 0xBF, rfl, by have := h.1; omega, by have := h.1; have := h.2; lead,
      c1 hb (c1 hc (c0 hd))⟩
  | fourF4 hb hc hd => exact .inr ⟨_, _, _, _, _, rfl, by decide, rfl, c1 hb (c1 hc (c0 hd))⟩

theorem inString_chars {nm : Bool} {st : Stack} {B : List Char} {us : List UInt16} (hB : CharsText B us)
    {R : List UInt8} (h : InString nm .plain st R) : InString nm .plain st (utf8String B ++ R) := by
  induction hB with
  | nil => exact h
  | @cons cs cs' _ _ hc _ ih =>
    rw [utf8String_append, List.append_assoc]
    generalize utf8String cs' ++ R = R' at ih
    cases hc with
    | @unescaped c hu =>
      rw [utf8String_singleton]
      obtain ⟨h1, h2, h3⟩ := hu
      have h2 : c.toNat ≠ 34 := fun h => h2 (Char.toNat_inj.1 h)
      have h3 : c.toNat ≠ 92 := fun h => h3 (Char.toNat_inj.1 h)
      rcases completes_utf8Lead (Rfc3629.utf8Char_utf8 c) with ⟨b, hb, hlt⟩ | ⟨b, q, n, lo, hi, e, hb, hl, hq⟩
      · have hc : c.toNat < 128 := by
          obtain ⟨c', hc, e⟩ := ascii b hlt
          have : c = c' := by simpa using utf8String_inj.1 (by simp [utf8String, hb, hc] : utf8String [c] = utf8String [c'])
          rw [this]; omega
        rw [utf8_of_lt hc]
        refine ih.byte fun i t e => ⟨e, ?_⟩
        have hp : isPlain (UInt8.ofNat c.toNat) = true := by
          simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ← UInt8.toNat_inj,
            UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, toNat_ofNat_char hc]
          exact ⟨⟨⟨h1, hc⟩, h2⟩, h3⟩
        have n1 : UInt8.ofNat c.toNat ≠ 0x22 := by
          rw [ne_eq, ← UInt8.toNat_inj, toNat_ofNat_char hc]; exact h2
        have n2 : UInt8.ofNat c.toNat ≠ 0x5C := by
          rw [ne_eq, ← UInt8.toNat_inj, toNat_ofNat_char hc]; exact h3
        simp only [stepString, n1, n2, hp, ite_true, ite_false]
      · rw [e]
        refine (inString_completes ih hq).byte fun i t e => ⟨e, ?_⟩
        have hp : isPlain b = false := by
          have : ¬ b < 0x80 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 hb
          simp [isPlain, this]
        have n1 : b ≠ 0x22 := by rintro rfl; simp at hb
        have n2 : b ≠ 0x5C := by rintro rfl; simp at hb
        have n3 : ¬ b < 0x20 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 (Nat.le_trans (by decide) hb)
        simp [stepString, n1, n2, n3, hp, hl]
    | @escape e c hs =>
      have key : ∃ b, utf8 e = [b] ∧ isSimpleEscape b = true := by
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact ⟨_, byte _, rfl⟩
      obtain ⟨b, hb, hs⟩ := key
      have e1 : utf8 '\\' = [0x5C] := byte '\\'
      simp only [utf8String, List.flatMap_cons, List.flatMap_nil, hb, e1, List.cons_append, List.nil_append]
      refine InString.byte (s' := .escape) ?_ fun _ _ _ => ⟨true, by simp [stepString]⟩
      exact ih.byte fun _ _ e => ⟨e, by simp [stepString, hs]⟩
    | @unicode cs n hu =>
      obtain ⟨x, y, z, w, rfl, hx, hy, hz, hw, _⟩ := hu
      have key : ∀ {c}, IsHexDig c → ∃ b, utf8 c = [b] ∧ isHex b = true := by
        intro c h
        have h := isHexDig_iff.1 h
        exact ⟨_, utf8_of_lt (by omega), isHex_toNat.2 (by rw [toNat_ofNat_char (by omega)]; exact h)⟩
      obtain ⟨x', ex, hx⟩ := key hx
      obtain ⟨y', ey, hy⟩ := key hy
      obtain ⟨z', ez, hz⟩ := key hz
      obtain ⟨w', ew, hw⟩ := key hw
      have e1 : utf8 '\\' = [0x5C] := byte '\\'
      have e2 : utf8 'u' = [0x75] := byte 'u'
      simp only [utf8String, List.flatMap_cons, List.flatMap_nil, ex, ey, ez, ew, e1, e2, List.cons_append,
        List.nil_append]
      refine InString.byte (s' := .escape) ?_ fun _ _ _ => ⟨true, by simp [stepString]⟩
      refine InString.byte (s' := .hex 3) ?_ fun _ _ e => ⟨e, by simp [stepString, isSimpleEscape]⟩
      refine InString.byte (s' := .hex 2) ?_ fun _ _ e => ⟨e, by simp [stepString, hx]⟩
      refine InString.byte (s' := .hex 1) ?_ fun _ _ e => ⟨e, by simp [stepString, hy]⟩
      refine InString.byte (s' := .hex 0) ?_ fun _ _ e => ⟨e, by simp [stepString, hz]⟩
      exact ih.byte fun _ _ e => ⟨e, by simp [stepString, hw]⟩

/-- A string, from the byte after the quotation mark that opens it. -/
theorem ok_string {c : Control} (nm : Bool) {st : Stack} {K : List Char} {us : List UInt16} (hK : StringText K us)
    {R : List UInt8} (h : Ok (if nm then .colon else .after) st R)
    (hs : ∀ i t, ∃ t', step i 0x22 ⟨c, t, st⟩ = .ok ⟨.string nm false .plain, t', st⟩) :
    Ok c st (utf8String K ++ R) := by
  obtain ⟨B, rfl, hB⟩ := hK
  have e : utf8 '"' = [0x22] := byte '"'
  have : InString nm .plain st (0x22 :: R) := fun e => h.byte fun i t => ⟨_, by simp only [step, stepString, ite_true]; rfl⟩
  have := (inString_chars hB this false).byte hs
  simpa [utf8String, e] using this

/-! ## Numbers -/

/-- What may follow a value does not continue a number. -/
theorem number_end {s : NumberState} (hs : s.complete = true) {st : Stack} {R : List UInt8} (h : Ok .after st R) :
    Ok (.number s) st R := by
  intro i t
  cases R with
  | nil =>
    obtain ⟨_, h⟩ := h i t
    cases st with
    | nil => exact ⟨_, by simp only [finish, hs, ite_true]; rfl⟩
    | _ => cases h
  | cons b R =>
    obtain ⟨s', e, h⟩ := h i (t.push i)
    refine ⟨s', ?_, h⟩
    have hb : s.step b = none := by
      simp only [step, stepAfter] at e
      have key : isWs b = true ∨ b = 0x2C ∨ b = 0x5D ∨ b = 0x7D := by
        by_cases h1 : isWs b = true
        · exact .inl h1
        by_cases h2 : b = 0x2C
        · exact .inr (.inl h2)
        by_cases h3 : b = 0x5D
        · exact .inr (.inr (.inl h3))
        by_cases h4 : b = 0x7D
        · exact .inr (.inr (.inr h4))
        simp only [h1, h2, h3, h4, ite_false] at e
        cases st <;> cases e
      have key : b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D ∨ b = 0x2C ∨ b = 0x5D ∨ b = 0x7D := by
        rcases key with h | h | h | h
        · rcases isWs_toNat.1 h with h | h | h | h
          · exact .inl (UInt8.toNat_inj.1 h)
          · exact .inr (.inl (UInt8.toNat_inj.1 h))
          · exact .inr (.inr (.inl (UInt8.toNat_inj.1 h)))
          · exact .inr (.inr (.inr (.inl (UInt8.toNat_inj.1 h))))
        all_goals simp [h]
      rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;> first | rfl | cases hs
    simp only [step, hb, hs, ite_true]
    exact e

theorem digit_char {c : Char} (h : IsDigit c) : ∃ b, utf8 c = [b] ∧ isDigit b = true ∧ b.toNat = c.toNat := by
  have h := isDigit_iff.1 h
  exact ⟨_, utf8_of_lt (by omega), isDigit_toNat.2 (by rw [toNat_ofNat_char (by omega)]; exact h),
    toNat_ofNat_char (by omega)⟩

theorem Ok.numberByte {s s' : NumberState} {st : Stack} {b : UInt8} {R : List UInt8} (h : Ok (.number s') st R)
    (hs : s.step b = some s') : Ok (.number s) st (b :: R) := h.byte fun _ t => ⟨t, by simp only [step, hs]⟩

theorem ok_digits {s : NumberState} (hs : ∀ b, isDigit b = true → s.step b = some s) {st : Stack} {R : List UInt8}
    (h : Ok (.number s) st R) {ds : List Char} (hd : ∀ c ∈ ds, IsDigit c) :
    Ok (.number s) st (utf8String ds ++ R) := by
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    obtain ⟨b, e, hb, _⟩ := digit_char (hd d (by simp))
    simp only [utf8String, List.flatMap_cons, e, List.cons_append, List.nil_append]
    exact (ih fun c hc => hd c (by simp [hc])).numberByte (hs b hb)

/-- One digit or more. -/
theorem ok_digits1 {s s' : NumberState} (hs : ∀ b, isDigit b = true → s.step b = some s')
    (hs' : ∀ b, isDigit b = true → s'.step b = some s') {st : Stack} {R : List UInt8}
    (h : Ok (.number s') st R) {ds : List Char} (hne : ds ≠ []) (hd : ∀ c ∈ ds, IsDigit c) :
    Ok (.number s) st (utf8String ds ++ R) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
    obtain ⟨b, e, hb, _⟩ := digit_char (hd d (by simp))
    simp only [utf8String, List.flatMap_cons, e, List.cons_append, List.nil_append]
    exact (ok_digits hs' h fun c hc => hd c (by simp [hc])).numberByte (hs b hb)

theorem ok_exponent {s : NumberState} (hs : s = .zero ∨ s = .int ∨ s = .frac) {st : Stack} {R : List UInt8}
    (h : Ok .after st R) {x : List Char} {n : Int} (hx : (x = [] ∧ n = 0) ∨ ExpText x n) :
    Ok (.number s) st (utf8String x ++ R) := by
  rcases hx with ⟨rfl, _⟩ | hx
  · exact number_end (by rcases hs with rfl | rfl | rfl <;> rfl) h
  have he : ∀ {e : Char} {R}, (e = 'e' ∨ e = 'E') → Ok (.number .e) st R → Ok (.number s) st (utf8 e ++ R) := by
    intro e R he h
    rcases he with rfl | rfl
    · exact h.numberByte (b := 0x65) (by rcases hs with rfl | rfl | rfl <;> rfl)
    · exact h.numberByte (b := 0x45) (by rcases hs with rfl | rfl | rfl <;> rfl)
  have hexp := number_end (s := .exp) rfl h
  have d1 : ∀ b, isDigit b = true → NumberState.step .exp b = some .exp := fun b h => by simp [NumberState.step, h]
  have d2 : ∀ b, isDigit b = true → NumberState.step .e b = some .exp := fun b h => by simp [NumberState.step, h]
  have d3 : ∀ b, isDigit b = true → NumberState.step .sign b = some .exp := fun b h => by simp [NumberState.step, h]
  cases hx with
  | plain h' hne hds =>
    have := he h' (ok_digits1 d2 d1 hexp hne hds)
    simpa [utf8String] using this
  | plus h' hne hds =>
    have := he h' ((ok_digits1 d3 d1 hexp hne hds).numberByte (s := .e) (b := 0x2B) rfl)
    simpa [utf8String, show utf8 '+' = [0x2B] from byte '+'] using this
  | minus h' hne hds =>
    have := he h' ((ok_digits1 d3 d1 hexp hne hds).numberByte (s := .e) (b := 0x2D) rfl)
    simpa [utf8String, show utf8 '-' = [0x2D] from byte '-'] using this

theorem ok_fraction {s : NumberState} (hs : s = .zero ∨ s = .int) {st : Stack} {R : List UInt8}
    (h : Ok .after st R) {x : List Char} {n : Int} (hx : (x = [] ∧ n = 0) ∨ ExpText x n) {f ds : List Char}
    (hf : (f = [] ∧ ds = []) ∨ FracText f ds) : Ok (.number s) st (utf8String f ++ (utf8String x ++ R)) := by
  rcases hf with ⟨rfl, _⟩ | ⟨rfl, hne, hds⟩
  · exact ok_exponent (by rcases hs with rfl | rfl <;> simp) h hx
  have := (ok_digits1 (s := .point) (s' := .frac) (fun b h => by simp [NumberState.step, h])
    (fun b h => by simp [NumberState.step, h]) (ok_exponent (.inr (.inr rfl)) h hx) hne hds).numberByte
    (s := s) (b := 0x2E) (by rcases hs with rfl | rfl <;> rfl)
  simpa [utf8String, show utf8 '.' = [0x2E] from byte '.'] using this

theorem ok_number {L : NumberLimits} {V : List Char} {d : Decimal} (hV : NumberText L V d) {st : Stack} {R : List UInt8}
    (h : Ok .after st R) : Ok .value st (utf8String V ++ R) := by
  cases hV with
  | mk neg int f ds x n _ hint hf hx =>
    simp only [utf8String_append, List.append_assoc]
    have hz := ok_fraction (.inl rfl) h hx hf
    have hi := ok_fraction (.inr rfl) h hx hf
    generalize utf8String f ++ (utf8String x ++ R) = R' at hz hi
    cases hint with
    | zero =>
      rw [utf8String_singleton, show utf8 '0' = [0x30] from byte '0']
      cases neg with
      | false => exact hz.byte fun _ _ => ⟨_, rfl⟩
      | true =>
        have := (hz.numberByte (s := .minus) (b := 0x30) rfl).byte (c := .value) (b := 0x2D) fun _ _ => ⟨_, rfl⟩
        simpa [utf8String, show utf8 '-' = [0x2D] from byte '-'] using this
    | @nonzero d ds hd hds =>
      have hd := isDigit19_iff.1 hd
      obtain ⟨b, e, hb, hn⟩ := digit_char (isDigit_iff.2 ⟨by omega, hd.2⟩)
      have hi := ok_digits (fun b h => by simp [NumberState.step, h]) hi hds
      have h0 : ∀ u : UInt8, u.toNat < 49 ∨ 57 < u.toNat → b ≠ u := by rintro u h rfl; omega
      have hw : isWs b = false := by
        rw [← Bool.not_eq_true, isWs_toNat]; omega
      cases neg with
      | false =>
        have := hi.byte (c := .value) (b := b) fun _ _ => ⟨_, by
          simp only [step, hw, stepValue, h0 0x22 (by decide), h0 0x5B (by decide), h0 0x7B (by decide),
            h0 0x2D (by decide), h0 0x30 (by decide), hb, ite_true, ite_false, Bool.false_eq_true]
          rfl⟩
        simpa [utf8String, e] using this
      | true =>
        have := (hi.numberByte (s := .minus) (b := b) (by
          simp only [NumberState.step, h0 0x30 (by decide), hb, ite_true, ite_false])).byte
          (c := .value) (b := 0x2D) fun _ _ => ⟨_, rfl⟩
        simpa [utf8String, e, show utf8 '-' = [0x2D] from byte '-'] using this

/-! ## Values -/

theorem ok_literal {st : Stack} {R : List UInt8} (h : Ok .after st R) : ∀ {r : List UInt8}, r ≠ [] →
    Ok (.literal r) st (r ++ R)
  | [_], _ => h.byte fun _ _ => ⟨_, by simp only [step, ite_true]; rfl⟩
  | _ :: y :: r, _ => (ok_literal h (r := y :: r) (by simp)).byte fun _ t => ⟨t, by simp [step]⟩

/-- An array or an object begins. -/
theorem ok_open {open_ : Nat → Stack → Stack} {c' : Control} {st : Stack} {R : List UInt8} {d : Char} {b : UInt8}
    {S : List Char} (hS : Structural d S) (hd : utf8 d = [b]) (hc' : SkipsWs c')
    (h : ∀ o, Ok c' (open_ o st) R)
    (hs : ∀ i t, ∃ t' o, step i b ⟨.value, t, st⟩ = .ok ⟨c', t', open_ o st⟩) :
    Ok .value st (utf8String S ++ R) := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := hS
  have : Ok .value st (b :: (utf8String w' ++ R)) := fun i t =>
    let ⟨_, o, e⟩ := hs i t
    ⟨_, e, (h o).ws hc' hw' _ _⟩
  simpa [utf8String, hd] using this.ws skips_value hw

mutual

theorem ok_value {L : NumberLimits} {V : List Char} {c : Content} {st : Stack} {R : List UInt8} (h : Ok .after st R) :
    ValueText L V c → Ok .value st (utf8String V ++ R)
  | .false_ => (ok_literal h (r := [0x61, 0x6C, 0x73, 0x65]) (by simp)).byte (b := 0x66) fun _ _ => ⟨_, rfl⟩
  | .null_ => (ok_literal h (r := [0x75, 0x6C, 0x6C]) (by simp)).byte (b := 0x6E) fun _ _ => ⟨_, rfl⟩
  | .true_ => (ok_literal h (r := [0x72, 0x75, 0x65]) (by simp)).byte (b := 0x74) fun _ _ => ⟨_, rfl⟩
  | .number hV => ok_number hV h
  | .string hV => ok_string false hV h fun _ _ => ⟨_, rfl⟩
  | .array hV => ok_array h hV
  | .object hV => ok_object h hV

theorem ok_array {L : NumberLimits} {V : List Char} {cs : List Content} {st : Stack} {R : List UInt8}
    (h : Ok .after st R) : ArrayText L V cs → Ok .value st (utf8String V ++ R)
  | .empty hb he => by
    have := ok_open hb (byte '[') skips_valueOrClose (R := _ ++ R) (fun o => Ok.structural (b := 0x5D) he (byte ']')
      (st := .array o st) skips_valueOrClose skips_after h fun _ _ => ⟨_, rfl⟩) fun _ _ => ⟨_, _, rfl⟩
    simpa [utf8String_append] using this
  | .elements hb hV he => by
    have := ok_open hb (byte '[') skips_valueOrClose (R := _ ++ (_ ++ R)) (fun o i t => valueOrClose_of
      (ok_elements (o := o) (Ok.structural (b := 0x5D) he (byte ']') skips_after skips_after h
        fun _ _ => ⟨_, rfl⟩) hV i t)) fun _ _ => ⟨_, _, rfl⟩
    simpa [utf8String_append] using this

theorem ok_object {L : NumberLimits} {V : List Char} {ms : List (List UInt16 × Content)} {st : Stack} {R : List UInt8}
    (h : Ok .after st R) : ObjectText L V ms → Ok .value st (utf8String V ++ R)
  | .empty hb he => by
    have := ok_open hb (byte '{') skips_nameOrClose (R := _ ++ R) (fun o => Ok.structural (b := 0x7D) he (byte '}')
      (st := .object o st) skips_nameOrClose skips_after h fun _ _ => ⟨_, rfl⟩) fun _ _ => ⟨_, _, rfl⟩
    simpa [utf8String_append] using this
  | .members hb hV he => by
    have := ok_open hb (byte '{') skips_nameOrClose (R := _ ++ (_ ++ R)) (fun o i t => nameOrClose_of
      (ok_members (o := o) (Ok.structural (b := 0x7D) he (byte '}') skips_after skips_after h
        fun _ _ => ⟨_, rfl⟩) hV i t)) fun _ _ => ⟨_, _, rfl⟩
    simpa [utf8String_append] using this

theorem ok_elements {L : NumberLimits} {V : List Char} {cs : List Content} {o : Nat} {st : Stack} {R : List UInt8}
    (h : Ok .after (.array o st) R) : ElementsText L V cs → Ok .value (.array o st) (utf8String V ++ R)
  | .single hV => ok_value h hV
  | .cons hV hs hVs => by
    have := ok_value (Ok.structural (b := 0x2C) hs (byte ',') skips_after skips_value (st := .array o st) (ok_elements h hVs)
      fun _ t => ⟨t, rfl⟩) hV
    simpa [utf8String_append] using this

theorem ok_members {L : NumberLimits} {V : List Char} {ms : List (List UInt16 × Content)} {o : Nat} {st : Stack}
    {R : List UInt8} (h : Ok .after (.object o st) R) :
    MembersText L V ms → Ok .name (.object o st) (utf8String V ++ R)
  | .single hV => ok_member h hV
  | .cons hV hs hVs => by
    have := ok_member (Ok.structural (b := 0x2C) hs (byte ',') skips_after skips_name (st := .object o st) (ok_members h hVs)
      fun _ t => ⟨t, rfl⟩) hV
    simpa [utf8String_append] using this

theorem ok_member {L : NumberLimits} {V : List Char} {m : List UInt16 × Content} {st : Stack} {R : List UInt8}
    (h : Ok .after st R) : MemberText L V m → Ok .name st (utf8String V ++ R)
  | .mk hk hs hV => by
    have := ok_string (c := .name) true hk (Ok.structural (b := 0x3A) hs (byte ':') skips_colon skips_value
      (ok_value h hV) fun _ t => ⟨t, rfl⟩) fun _ _ => ⟨_, rfl⟩
    simpa [utf8String_append] using this

end

theorem acc_text {T : List Char} {c : Content} (h : JsonText T c) :
    Acc 0 .init (utf8String T) := by
  obtain ⟨w, V, w', hw, hw', rfl, hV⟩ := jsonText_iff.1 h
  have h0 : Ok .after .nil [] := fun _ t => ⟨t, rfl⟩
  have := (ok_value (h0.ws skips_after hw') hV).ws skips_value hw
  simpa [utf8String_append, State.init] using this 0 #[]

/-- **The machine accepts every JSON text.** -/
theorem run_complete {a : ByteArray} {T : List Char} {c : Content} (hT : utf8String T = a.data.toList)
    (h : JsonText T c) : ∃ t, run a 0 .init = .ok t := by
  have := acc_text h
  rw [hT] at this
  obtain ⟨t, ht⟩ := this.result (a := a) (by rw [Array.length_toList]; exact Nat.zero_add _)
  have e := result_eq_feed a 0 .init (Nat.zero_le _)
  rw [List.drop_zero, ht, result] at e
  revert e
  cases run a 0 .init with
  | ok t' => exact fun _ => ⟨t', rfl⟩
  | error => exact fun e => nomatch e

end JsonLib.Internal
