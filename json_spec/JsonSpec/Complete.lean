/-
# Completeness of the decision procedure, decidability, and uniqueness of strict values

Every JSON text according to the grammar of RFC 8259 (Request for Comments 8259, whose grammar
is written in Augmented Backus–Naur Form, ABNF) as formalised in `JsonSpec.Grammar` is accepted
by the checker of `JsonSpec.Decide`: `JsonText m L cs v → ∃ v', check m L cs = some v'`
(`check_complete`); in `strict` mode the checker returns exactly the denoted value, `v' = v`.
Together with the soundness theorems of `JsonSpec.Sound` this makes `check` a decision
procedure for `IsJsonText` and for `∃ v, JsonText m L cs v`, whence the `Decidable` instances at
the end of the file, and it proves that a text denotes at most one value in strict mode
(`JsonText.strict_unique_eq`).

The proofs are by induction on the derivation. The checker reads literals and digit runs
greedily, so each completeness lemma assumes that the text after the production is `Delimited`
(empty, or beginning with whitespace, `,`, `]` or `}`); for the elements of an array and the
members of an object the text after them begins, after whitespace, with the closing bracket. The
fuel of `checkValue` and of the loops `checkElements` and `checkMembers` must exceed the length of
the text, which `check` guarantees by using `cs.length + 1`.
-/
module

public import JsonSpec.Sound

@[expose] public section

namespace JsonSpec

/-! ## Whitespace -/

theorem skipWs_skipWs (cs : List Char) : skipWs (skipWs cs) = skipWs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : IsWs c
    · rw [skipWs_cons_of_ws hc, ih]
    · rw [skipWs_cons_of_not_ws hc, skipWs_cons_of_not_ws hc]

theorem skipWs_append_cons_of_not_ws {w : List Char} (hw : Ws w) {c : Char} (hc : ¬ IsWs c)
    (cs : List Char) : skipWs (w ++ c :: cs) = c :: cs := by
  rw [skipWs_append_of_ws hw, skipWs_cons_of_not_ws hc]

theorem Delimited.ws_append {w : List Char} (hw : Ws w) {rest : List Char} (h : Delimited rest) :
    Delimited (w ++ rest) := by
  cases w with
  | nil => exact h
  | cons c w => intro c' hc'; cases hc'; exact Or.inl hw.head

theorem Delimited.of_ws {w : List Char} (hw : Ws w) : Delimited w := by
  cases w with
  | nil => intro c h; cases h
  | cons c w => intro c' hc'; cases hc'; exact Or.inl hw.head

theorem Delimited.comma (rest : List Char) : Delimited (',' :: rest) := by
  intro c h; cases h; exact Or.inr (Or.inl rfl)

theorem Delimited.closeArray (rest : List Char) : Delimited (']' :: rest) := by
  intro c h; cases h; exact Or.inr (Or.inr (Or.inl rfl))

theorem Delimited.closeObject (rest : List Char) : Delimited ('}' :: rest) := by
  intro c h; cases h; exact Or.inr (Or.inr (Or.inr rfl))

/-- What may follow a value is neither a digit nor a character that could continue a number. -/
theorem Delimited.head_not_number {rest : List Char} (h : Delimited rest) {c : Char}
    (hc : rest.head? = some c) :
    ¬ IsDigit c ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' ∧ c ≠ '+' ∧ c ≠ '-' := by
  rcases h c hc with hws | rfl | rfl | rfl
  · rcases hws with rfl | rfl | rfl | rfl <;> decide
  all_goals decide

theorem not_isDigit_of_not_ws_delim {c : Char} (h : IsWs c ∨ c = ',' ∨ c = ']' ∨ c = '}') :
    ¬ IsDigit c := by
  rcases h with hws | rfl | rfl | rfl
  · rcases hws with rfl | rfl | rfl | rfl <;> decide
  all_goals decide

/-! ## Strings -/

/-- The six characters at the head of `cs ++ '"' :: rest`, when they are a `\uXXXX` escape with
four hexadecimal digits, all belong to `cs` (the quotation mark is not a hexadecimal digit). -/
theorem take_six_of_hex {cs rest : List Char} {a b c d : Char} {rest' : List Char}
    (h : cs ++ '"' :: rest = '\\' :: 'u' :: a :: b :: c :: d :: rest')
    (hhex : IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d) :
    cs.take 6 = ['\\', 'u', a, b, c, d] := by
  have hq : ¬ IsHexDig '"' := by decide
  match cs with
  | [] => simp at h
  | [_] => simp at h
  | [_, _] => simp at h; obtain ⟨-, -, ha, -⟩ := h; subst ha; exact absurd hhex.1 hq
  | [_, _, _] => simp at h; obtain ⟨-, -, -, hb, -⟩ := h; subst hb; exact absurd hhex.2.1 hq
  | [_, _, _, _] =>
    simp at h; obtain ⟨-, -, -, -, hc, -⟩ := h; subst hc; exact absurd hhex.2.2.1 hq
  | [_, _, _, _, _] =>
    simp at h; obtain ⟨-, -, -, -, -, hd, -⟩ := h; subst hd; exact absurd hhex.2.2.2 hq
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h; rfl

theorem uEscape_elim {u : List Char} {n : Nat} (h : UEscape u n) :
    ∃ a b c d, u = ['\\', 'u', a, b, c, d] ∧ (IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d) ∧
      n = hex4 a b c d := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := h
  exact ⟨a, b, c, d, rfl, ⟨ha, hb, hc, hd⟩, rfl⟩

theorem simpleEscape?_complete {e c : Char} (h : SimpleEscape e c) : simpleEscape? e = some c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem SimpleEscape.ne_u {e c : Char} (h : SimpleEscape e c) : e ≠ 'u' := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨rfl, -⟩ <;> decide

/-- `checkStringFuel` on a two-character escape `\e` with `e ≠ 'u'`. -/
theorem checkStringFuel_succ_escape (m : Mode) (n : Nat) {e : Char} (he : e ≠ 'u')
    (rest : List Char) :
    checkStringFuel m (n + 1) ('\\' :: e :: rest) =
      match simpleEscape? e with
      | some c => consChar c (checkStringFuel m n rest)
      | none => none := by
  rw [checkStringFuel.eq_def]
  simp only []
  split
  · rename_i h; simp at h
  · rename_i h; simp at h
  · rename_i h; simp at h; exact absurd h.1 he
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rfl
  · rename_i hne h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl (hne e rest rfl)

/-- `checkStringFuel` on an `unescaped` character. -/
theorem checkStringFuel_succ_unescaped (m : Mode) (n : Nat) {c : Char} (hc : IsUnescaped c)
    (rest : List Char) :
    checkStringFuel m (n + 1) (c :: rest) = consChar c (checkStringFuel m n rest) := by
  rw [checkStringFuel.eq_def]
  simp only []
  split
  · rename_i h; simp at h
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.1
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.2
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.2
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left hc]

/-- **Completeness of `checkStringFuel`**, by induction on the derivation: with fuel exceeding
the length of the body, the checker accepts `body ++ '"' :: rest` and returns `rest`; in `strict`
mode it returns exactly the denoted scalar values. -/
theorem checkStringFuel_complete {m : Mode} {body t : List Char} (h : CharsText m body t) :
    ∀ (n : Nat) (rest : List Char), body.length < n →
    ∃ t', checkStringFuel m n (body ++ '"' :: rest) = some (t', rest) ∧ (m = .strict → t' = t) := by
  induction h with
  | nil =>
    intro n rest hn
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n => exact ⟨[], rfl, fun _ => rfl⟩
  | unescaped hc _ ih =>
    intro n rest hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨t', ht', hs⟩ := ih n rest (Nat.lt_of_succ_lt_succ hn)
      refine ⟨_ :: t', ?_, fun hm => by rw [hs hm]⟩
      rw [List.cons_append, checkStringFuel_succ_unescaped m n hc, ht']
      rfl
  | escape he _ ih =>
    intro n rest hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨t', ht', hs⟩ := ih n rest (by simp at hn; omega)
      refine ⟨_ :: t', ?_, fun hm => by rw [hs hm]⟩
      rw [List.cons_append, List.cons_append, checkStringFuel_succ_escape m n he.ne_u,
        simpleEscape?_complete he, ht']
      rfl
  | unicode hu hn' _ ih =>
    intro n rest hn
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨t', ht', hs⟩ := ih n rest (by simp at hn; omega)
      refine ⟨_ :: t', ?_, fun hm => by rw [hs hm]⟩
      have hhi : ¬ IsHighSurrogate (hex4 a b c d) := fun h => hn' ⟨h.1, by unfold IsHighSurrogate at h; omega⟩
      have hlo : ¬ IsLowSurrogate (hex4 a b c d) := fun h => hn' ⟨by unfold IsLowSurrogate at h; omega, h.2⟩
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex, ite_eq_right hhi,
        ite_eq_right hlo, ht']
      rfl
  | pair hu₁ hu₂ hhi hlo _ ih =>
    intro n rest hn
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu₁
    obtain ⟨a', b', c', d', rfl, hhex', rfl⟩ := uEscape_elim hu₂
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨t', ht', hs⟩ := ih n rest (by simp at hn; omega)
      refine ⟨_ :: t', ?_, fun hm => by rw [hs hm]⟩
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex, ite_eq_left hhi,
        ite_eq_left (And.intro hhex'.1 (And.intro hhex'.2.1 (And.intro hhex'.2.2.1
          (And.intro hhex'.2.2.2 hlo)))), ht']
      rfl
  | loneHigh hm hu hhi hnot _ ih =>
    intro n rest hn
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      rename_i cs t' hcs
      obtain ⟨t'', ht'', -⟩ := ih n rest (by simp at hn; omega)
      subst hm
      refine ⟨'�' :: t'', ?_, fun hm => nomatch hm⟩
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex, ite_eq_left hhi]
      split
      · rename_i a' b' c' d' rest' heq
        rw [ite_eq_right]
        · simp only [loneSurrogate, ht'']; rfl
        · intro hcond
          apply hnot
          refine ⟨hex4 a' b' c' d', hcond.2.2.2.2, a', b', c', d', ?_, hcond.1, hcond.2.1,
            hcond.2.2.1, hcond.2.2.2.1, rfl⟩
          exact take_six_of_hex heq ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1⟩
      · simp only [loneSurrogate, ht'']; rfl
  | loneLow hm hu hlo _ ih =>
    intro n rest hn
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨t'', ht'', -⟩ := ih n rest (by simp at hn; omega)
      subst hm
      refine ⟨'�' :: t'', ?_, fun hm => nomatch hm⟩
      have hhi : ¬ IsHighSurrogate (hex4 a b c d) := by
        unfold IsHighSurrogate IsLowSurrogate at *; omega
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex, ite_eq_right hhi,
        ite_eq_left hlo, loneSurrogate, ht'']
      rfl

/-- **Completeness of `checkString`.** -/
theorem checkString_complete {m : Mode} {body t : List Char} (h : CharsText m body t)
    (rest : List Char) :
    ∃ t', checkString m (body ++ '"' :: rest) = some (t', rest) ∧ (m = .strict → t' = t) :=
  checkStringFuel_complete h _ rest (by simp)

/-! ## Numbers -/

/-- The text `x` does not begin with a digit. -/
def NoDigitHead (x : List Char) : Prop := ∀ c, x.head? = some c → ¬ IsDigit c

theorem NoDigitHead.nil : NoDigitHead [] := fun _ h => nomatch h

theorem NoDigitHead.cons {c : Char} (hc : ¬ IsDigit c) (x : List Char) : NoDigitHead (c :: x) := by
  intro c' h; cases h; exact hc

theorem Delimited.noDigitHead {rest : List Char} (h : Delimited rest) : NoDigitHead rest :=
  fun _ hc => (h.head_not_number hc).1

theorem digitRun_append {ds : List Char} (hds : ∀ c ∈ ds, IsDigit c) {x : List Char}
    (hx : NoDigitHead x) : digitRun (ds ++ x) = (ds, x) := by
  have hds' : ∀ c ∈ ds, decide (IsDigit c) = true := fun c hc => decide_eq_true (hds c hc)
  have hx' : x.takeWhile (fun c => decide (IsDigit c)) = [] ∧
      x.dropWhile (fun c => decide (IsDigit c)) = x := by
    cases x with
    | nil => exact ⟨rfl, rfl⟩
    | cons c x =>
      have hc : ¬ IsDigit c := hx c rfl
      simp [hc]
  unfold digitRun
  rw [List.takeWhile_append_of_pos hds', List.dropWhile_append_of_pos hds', hx'.1, hx'.2,
    List.append_nil]

theorem digits1_complete {ds : List Char} (hne : ds ≠ []) (hds : ∀ c ∈ ds, IsDigit c)
    {x : List Char} (hx : NoDigitHead x) : digits1 (ds ++ x) = some (ds, x) := by
  unfold digits1
  rw [digitRun_append hds hx]
  exact ite_eq_right hne

theorem checkMinus_of_ne {c : Char} (hc : c ≠ '-') (cs : List Char) :
    checkMinus (c :: cs) = (false, c :: cs) := by
  rw [checkMinus.eq_def]
  split
  · rename_i h; simp at h; exact absurd h.1 hc
  · rfl

theorem IntText.head {int : List Char} (h : IntText int) :
    ∃ c cs, int = c :: cs ∧ IsDigit c := by
  cases h with
  | zero => exact ⟨'0', [], rfl, by decide⟩
  | nonzero hd _ => exact ⟨_, _, rfl, ⟨Nat.le_trans (by decide) hd.1, hd.2⟩⟩

theorem checkInt_complete {int : List Char} (h : IntText int) {x : List Char}
    (hx : NoDigitHead x) : checkInt (int ++ x) = some (int, x) := by
  cases h with
  | zero => rfl
  | nonzero hd hds =>
    rename_i d ds
    have hd0 : d ≠ '0' := fun h => by subst h; exact absurd hd.1 (by decide)
    rw [List.cons_append, checkInt.eq_def]
    split
    · rename_i h; simp at h; exact absurd h.1 hd0
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left hd, digitRun_append hds hx]
    · rename_i h; simp at h

theorem checkFrac_complete_none {x : List Char} (hx : ∀ c, x.head? = some c → c ≠ '.') :
    checkFrac x = some ([], x) := by
  cases x with
  | nil => rfl
  | cons c x =>
    have hc := hx c rfl
    rw [checkFrac.eq_def]
    split
    · rename_i h; simp at h; exact absurd h.1 hc
    · rfl

theorem checkFrac_complete {fracPart frac : List Char} (h : FracText fracPart frac) {x : List Char}
    (hx : NoDigitHead x) : checkFrac (fracPart ++ x) = some (frac, x) := by
  obtain ⟨rfl, hne, hds⟩ := h
  rw [List.cons_append, checkFrac.eq_def]
  simp only []
  exact digits1_complete hne hds hx

theorem checkExp_complete_none {x : List Char} (hx : ∀ c, x.head? = some c → c ≠ 'e' ∧ c ≠ 'E') :
    checkExp x = some (0, x) := by
  cases x with
  | nil => rfl
  | cons c x =>
    have hc := hx c rfl
    rw [checkExp.eq_def]
    simp only []
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hc.1 rfl
    · exact hc.2 rfl

theorem checkExp_complete {expPart : List Char} {exp : Int} (h : ExpText expPart exp)
    {x : List Char} (hx : NoDigitHead x) : checkExp (expPart ++ x) = some (exp, x) := by
  cases h with
  | plain he hne hds =>
    rename_i e ds
    obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds' => exact ⟨d, ds', rfl⟩
    have hd : IsDigit d := hds d (List.mem_cons_self ..)
    have hplus : d ≠ '+' := fun h => by subst h; exact absurd hd (by decide)
    have hminus : d ≠ '-' := fun h => by subst h; exact absurd hd (by decide)
    rw [List.cons_append, checkExp.eq_def]
    simp only []
    rw [ite_eq_left he]
    split
    · rename_i h; simp at h; exact absurd h.1 hplus
    · rename_i h; simp at h; exact absurd h.1 hminus
    · rw [digits1_complete hne hds hx]
  | plus he hne hds =>
    rw [List.cons_append, List.cons_append, checkExp.eq_def]
    simp only []
    rw [ite_eq_left he, digits1_complete hne hds hx]
  | minus he hne hds =>
    rw [List.cons_append, List.cons_append, checkExp.eq_def]
    simp only []
    rw [ite_eq_left he, digits1_complete hne hds hx]

/-- **Completeness of `checkNumber`.** A `number` production followed by a delimited text is
read exactly, and denotes exactly the decimal of the grammar. -/
theorem checkNumber_complete {L : Limits} {ns : List Char} {d : Decimal} (h : NumberText L ns d)
    {rest : List Char} (hrest : Delimited rest) : checkNumber L (ns ++ rest) = some (d, rest) := by
  cases h with
  | mk neg int fracPart frac expPart exp d hint hfrac hexp hfracLimit hexpLimit hvalue =>
    -- The text after the exponent part.
    have hrest' := hrest.noDigitHead
    have hrestE : ∀ c, rest.head? = some c → c ≠ 'e' ∧ c ≠ 'E' := fun c hc =>
      ⟨(hrest.head_not_number hc).2.2.1, (hrest.head_not_number hc).2.2.2.1⟩
    -- The exponent part with what follows it.
    have hexpEq : checkExp (expPart ++ rest) = some (exp, rest) := by
      rcases hexp with ⟨rfl, rfl⟩ | hexp
      · exact checkExp_complete_none hrestE
      · exact checkExp_complete hexp hrest'
    have hexpHead : NoDigitHead (expPart ++ rest) ∧
        ∀ c, (expPart ++ rest).head? = some c → c ≠ '.' := by
      rcases hexp with ⟨rfl, -⟩ | hexp
      · exact ⟨hrest', fun c hc => (hrest.head_not_number hc).2.1⟩
      · cases hexp with
        | plain he _ _ | plus he _ _ | minus he _ _ =>
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;> cases hc <;>
            rcases he with rfl | rfl <;> decide
    -- The fraction part with what follows it.
    have hfracEq : checkFrac (fracPart ++ expPart ++ rest) = some (frac, expPart ++ rest) := by
      rcases hfrac with ⟨rfl, rfl⟩ | hfrac
      · exact checkFrac_complete_none hexpHead.2
      · rw [List.append_assoc]; exact checkFrac_complete hfrac hexpHead.1
    have hfracHead : NoDigitHead (fracPart ++ expPart ++ rest) := by
      rcases hfrac with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
      · exact hexpHead.1
      · exact NoDigitHead.cons (by decide) _
    -- The integer part.
    have hintEq : checkInt (int ++ fracPart ++ expPart ++ rest) = some (int, fracPart ++ expPart ++ rest) := by
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc fracPart]
      exact checkInt_complete hint hfracHead
    -- The sign.
    have hminusEq : checkMinus ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart ++ rest) =
        (neg, int ++ fracPart ++ expPart ++ rest) := by
      cases neg with
      | true => rfl
      | false =>
        obtain ⟨c, cs, rfl, hc⟩ := hint.head
        have hc' : c ≠ '-' := fun h => by subst h; exact absurd hc (by decide)
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
        exact checkMinus_of_ne hc' _
    simp only [checkNumber, List.append_assoc] at hminusEq hintEq hfracEq hexpEq ⊢
    rw [hminusEq]
    simp only [hintEq, hfracEq, hexpEq]
    rw [ite_eq_left ⟨hfracLimit, hexpLimit⟩, Decimal.eq_ofParts_iff.mpr hvalue]

/-! ## Values: whitespace invariance of the checkers -/

theorem checkValue_skipWs (m : Mode) (L : Limits) (fuel : Nat) (cs : List Char) :
    checkValue m L fuel (skipWs cs) = checkValue m L fuel cs := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [checkValue, skipWs_skipWs]

theorem checkValue_ws_append (m : Mode) (L : Limits) (fuel : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) : checkValue m L fuel (w ++ cs) = checkValue m L fuel cs := by
  rw [← checkValue_skipWs, skipWs_append_of_ws hw, checkValue_skipWs]

theorem checkElements_ws_append (m : Mode) (L : Limits) (fuel n : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) :
    checkElements (checkValue m L fuel) n (w ++ cs) = checkElements (checkValue m L fuel) n cs := by
  cases n with
  | zero => rfl
  | succ n => simp only [checkElements, checkValue_ws_append m L fuel hw]

theorem checkMembers_ws_append (m : Mode) (L : Limits) (fuel n : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) :
    checkMembers m (checkValue m L fuel) n (w ++ cs) =
      checkMembers m (checkValue m L fuel) n cs := by
  cases n with
  | zero => rfl
  | succ n => simp only [checkMembers, skipWs_append_of_ws hw]


theorem checkElements_skipWs (m : Mode) (L : Limits) (fuel n : Nat) (cs : List Char) :
    checkElements (checkValue m L fuel) n (skipWs cs) = checkElements (checkValue m L fuel) n cs := by
  have h := checkElements_ws_append m L fuel n (ws_takeWs cs) (skipWs cs)
  rw [takeWs_append_skipWs] at h; exact h.symm

theorem checkMembers_skipWs (m : Mode) (L : Limits) (fuel n : Nat) (cs : List Char) :
    checkMembers m (checkValue m L fuel) n (skipWs cs) =
      checkMembers m (checkValue m L fuel) n cs := by
  have h := checkMembers_ws_append m L fuel n (ws_takeWs cs) (skipWs cs)
  rw [takeWs_append_skipWs] at h; exact h.symm

/-! ## Values: the first character of a production -/

theorem IsDigit.not_ws {c : Char} (h : IsDigit c) : ¬ IsWs c := by
  rintro (rfl | rfl | rfl | rfl) <;> exact absurd h (by decide)

theorem NumberText.head {L : Limits} {ns : List Char} {d : Decimal} (h : NumberText L ns d) :
    ∃ c cs, ns = c :: cs ∧ (c = '-' ∨ IsDigit c) := by
  cases h with
  | mk neg int fracPart frac expPart exp _ hint _ _ _ _ _ =>
    cases neg with
    | true => exact ⟨'-', _, rfl, Or.inl rfl⟩
    | false =>
      obtain ⟨c, cs, rfl, hc⟩ := hint.head
      exact ⟨c, _, rfl, Or.inr hc⟩

/-- A `value` production is whitespace followed by a character that is not whitespace and not a
closing bracket. -/
theorem ValueText.head {m : Mode} {L : Limits} {body : List Char} {v : Value}
    (h : ValueText m L body v) :
    ∃ w c body', Ws w ∧ body = w ++ c :: body' ∧ ¬ IsWs c ∧ c ≠ ']' ∧ c ≠ '}' := by
  cases h with
  | false_ => exact ⟨[], 'f', _, Ws.nil, rfl, by decide, by decide, by decide⟩
  | null_ => exact ⟨[], 'n', _, Ws.nil, rfl, by decide, by decide, by decide⟩
  | true_ => exact ⟨[], 't', _, Ws.nil, rfl, by decide, by decide, by decide⟩
  | number hn =>
    obtain ⟨c, cs, rfl, hc⟩ := hn.head
    refine ⟨[], c, cs, Ws.nil, rfl, ?_, ?_, ?_⟩
    · rcases hc with rfl | hc
      · decide
      · exact hc.not_ws
    · rcases hc with rfl | hc
      · decide
      · rintro rfl; exact absurd hc (by decide)
    · rcases hc with rfl | hc
      · decide
      · rintro rfl; exact absurd hc (by decide)
  | string hs =>
    obtain ⟨body, rfl, -⟩ := hs
    exact ⟨[], '"', _, Ws.nil, rfl, by decide, by decide, by decide⟩
  | @arrayEmpty w₁ w₂ w₃ w₄ h₁ _ _ _ =>
    exact ⟨w₁, '[', w₂ ++ (w₃ ++ ']' :: w₄), h₁, by simp only [List.append_assoc, List.cons_append],
      by decide, by decide, by decide⟩
  | @array w₁ w₂ inner w₃ w₄ _ h₁ _ _ _ _ =>
    exact ⟨w₁, '[', w₂ ++ (inner ++ (w₃ ++ ']' :: w₄)), h₁,
      by simp only [List.append_assoc, List.cons_append], by decide, by decide, by decide⟩
  | @objectEmpty w₁ w₂ w₃ w₄ h₁ _ _ _ =>
    exact ⟨w₁, '{', w₂ ++ (w₃ ++ '}' :: w₄), h₁, by simp only [List.append_assoc, List.cons_append],
      by decide, by decide, by decide⟩
  | @object w₁ w₂ inner w₃ w₄ _ _ h₁ _ _ _ _ _ =>
    exact ⟨w₁, '{', w₂ ++ (inner ++ (w₃ ++ '}' :: w₄)), h₁,
      by simp only [List.append_assoc, List.cons_append], by decide, by decide, by decide⟩

/-- The text of the elements of an array, followed by anything, does not begin (after
whitespace) with `]`. -/
theorem ElementsText.skipWs_ne_close {m : Mode} {L : Limits} {inner : List Char} {vs : List Value}
    (h : ElementsText m L inner vs) (X rest' : List Char) : skipWs (inner ++ X) ≠ ']' :: rest' := by
  have key : ∀ {body : List Char} {v : Value}, ValueText m L body v → ∀ Y,
      skipWs (body ++ Y) ≠ ']' :: rest' := by
    intro body v hv Y
    obtain ⟨w, c, body', hw, rfl, hcws, hc, -⟩ := hv.head
    rw [List.append_assoc, List.cons_append, skipWs_append_cons_of_not_ws hw hcws]
    intro heq
    simp at heq
    exact hc heq.1
  cases h with
  | single hv => exact key hv X
  | cons hv _ _ _ =>
    simp only [List.append_assoc, List.cons_append]
    exact key hv _

/-- The text of the members of an object, followed by anything, begins with a quotation mark. -/
theorem MembersText.skipWs_append {m : Mode} {L : Limits} {inner : List Char}
    {ms : List (List Char × Value)} (h : MembersText m L inner ms) (X : List Char) :
    skipWs (inner ++ X) = inner ++ X ∧ ∃ inner', inner ++ X = '"' :: inner' := by
  have hq : ¬ IsWs '"' := by decide
  cases h with
  | single hk _ _ _ =>
    obtain ⟨kb, rfl, -⟩ := hk
    simp only [List.append_assoc, List.cons_append]
    exact ⟨skipWs_cons_of_not_ws hq _, _, rfl⟩
  | cons hk _ _ _ _ _ _ =>
    obtain ⟨kb, rfl, -⟩ := hk
    simp only [List.append_assoc, List.cons_append]
    exact ⟨skipWs_cons_of_not_ws hq _, _, rfl⟩

/-! ## Values: the dispatch of `checkValue` on the first character -/

theorem checkValue_succ_string (m : Mode) (L : Limits) (n : Nat) (rest : List Char) :
    checkValue m L (n + 1) ('"' :: rest) =
      match checkString m rest with
      | some (t, rest') => some (.string t, skipWs rest')
      | none => none := rfl

theorem checkValue_succ_array (m : Mode) (L : Limits) (n : Nat) (rest : List Char) :
    checkValue m L (n + 1) ('[' :: rest) =
      match skipWs rest with
      | ']' :: rest' => some (.array [], skipWs rest')
      | cs' =>
        match checkElements (checkValue m L n) n cs' with
        | some (vs, ']' :: rest') => some (.array vs, skipWs rest')
        | _ => none := rfl

theorem checkValue_succ_object (m : Mode) (L : Limits) (n : Nat) (rest : List Char) :
    checkValue m L (n + 1) ('{' :: rest) =
      match skipWs rest with
      | '}' :: rest' => some (.object [], skipWs rest')
      | cs' =>
        match checkMembers m (checkValue m L n) n cs' with
        | some (ms, '}' :: rest') =>
          match selectMembers m ms with
          | some ms' => some (.object ms', skipWs rest')
          | none => none
        | _ => none := rfl

/-- A text beginning with `-` or a digit is read as a number. -/
theorem checkValue_succ_number (m : Mode) (L : Limits) (n : Nat) {c : Char} (cs : List Char)
    (hc : c = '-' ∨ IsDigit c) :
    checkValue m L (n + 1) (c :: cs) =
      match checkNumber L (c :: cs) with
      | some (d, rest) => some (.number d, skipWs rest)
      | none => none := by
  have hws : ¬ IsWs c := by
    rcases hc with rfl | hc
    · decide
    · exact hc.not_ws
  rw [checkValue.eq_2, skipWs_cons_of_not_ws hws]
  split
  iterate 6
    rename_i h
    simp at h
    obtain ⟨h1, -⟩ := h
    rcases hc with rfl | hc
    · exact absurd h1 (by decide)
    · subst h1; exact absurd hc (by decide)
  rfl

/-! ## Values: completeness -/

mutual

/-- **Completeness of `checkValue`**, by induction on the derivation. A `value` production
followed by a delimited text is accepted, with fuel exceeding the length of the text, and the
remainder returned is the delimited text without its leading whitespace; in `strict` mode the
value returned is exactly the denoted value. -/
theorem ValueText.complete {m : Mode} {L : Limits} : ∀ {body : List Char} {v : Value},
    ValueText m L body v → ∀ (rest : List Char) (fuel : Nat), Delimited rest →
    (body ++ rest).length < fuel →
    ∃ v', checkValue m L fuel (body ++ rest) = some (v', skipWs rest) ∧ (m = .strict → v' = v)
  | _, _, .false_ => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n => exact ⟨_, rfl, fun _ => rfl⟩
  | _, _, .null_ => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n => exact ⟨_, rfl, fun _ => rfl⟩
  | _, _, .true_ => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n => exact ⟨_, rfl, fun _ => rfl⟩
  | _, _, .number hn => fun rest fuel hd hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨c, cs, rfl, hc⟩ := hn.head
      rw [List.cons_append, checkValue_succ_number m L n _ hc, ← List.cons_append,
        checkNumber_complete hn hd]
      exact ⟨_, rfl, fun _ => rfl⟩
  | _, _, .string hs => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨body, rfl, hb⟩ := hs
      obtain ⟨t', ht', hst⟩ := checkString_complete hb rest
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [checkValue_succ_string, ht']
      exact ⟨_, rfl, fun hm => by rw [hst hm]⟩
  | _, _, @ValueText.arrayEmpty _ _ w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      simp only [List.append_assoc, List.cons_append]
      rw [checkValue_ws_append m L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂,
        skipWs_append_cons_of_not_ws h₃ (by decide)]
      refine ⟨.array [], ?_, fun _ => rfl⟩
      show some (Value.array [], skipWs (w₄ ++ rest)) = _
      rw [skipWs_append_of_ws h₄]
  | _, _, @ValueText.array _ _ w₁ w₂ inner w₃ w₄ vs h₁ h₂ h₃ h₄ h => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at hf ⊢
      have hf' : (inner ++ (w₃ ++ ']' :: (w₄ ++ rest))).length < n := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      obtain ⟨vs', hvs, hs⟩ := ElementsText.complete h w₃ (w₄ ++ rest) n n h₃ hf' hf'
      rw [checkValue_ws_append m L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂]
      split
      · rename_i rest' heq
        exact absurd heq (h.skipWs_ne_close _ _)
      · rw [checkElements_skipWs, hvs]
        refine ⟨.array vs', ?_, fun hm => by rw [hs hm]⟩
        show some (Value.array vs', skipWs (w₄ ++ rest)) = _
        rw [skipWs_append_of_ws h₄]
  | _, _, @ValueText.objectEmpty _ _ w₁ w₂ w₃ w₄ h₁ h₂ h₃ h₄ => fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      simp only [List.append_assoc, List.cons_append]
      rw [checkValue_ws_append m L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂,
        skipWs_append_cons_of_not_ws h₃ (by decide)]
      refine ⟨.object [], ?_, fun _ => rfl⟩
      show some (Value.object [], skipWs (w₄ ++ rest)) = _
      rw [skipWs_append_of_ws h₄]
  | _, _, @ValueText.object _ _ w₁ w₂ inner w₃ w₄ ms ms'' h₁ h₂ h₃ h₄ h hsel =>
    fun rest fuel _ hf => by
    cases fuel with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at hf ⊢
      have hf' : (inner ++ (w₃ ++ '}' :: (w₄ ++ rest))).length < n := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      obtain ⟨ms', hms, hs⟩ := MembersText.complete h w₃ (w₄ ++ rest) n n h₃ hf' hf'
      obtain ⟨hskip, inner', hinner⟩ := h.skipWs_append (w₃ ++ '}' :: (w₄ ++ rest))
      rw [checkValue_ws_append m L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂]
      split
      · rename_i rest' heq
        rw [hskip, hinner] at heq
        simp at heq
      rw [checkMembers_skipWs, hms]
      cases m with
      | strict =>
        obtain ⟨heq, hnd⟩ := hsel
        rw [hs rfl]
        refine ⟨Value.object ms, ?_, fun _ => by rw [heq]⟩
        show (match selectMembers .strict ms with
          | some ms' => some (Value.object ms', skipWs (w₄ ++ rest))
          | none => none) = _
        rw [show selectMembers .strict ms = some ms by simp only [selectMembers, ite_eq_left hnd]]
        show some (Value.object ms, skipWs (w₄ ++ rest)) = _
        rw [skipWs_append_of_ws h₄]
      | liberal =>
        refine ⟨Value.object (selectLast ms'), ?_, fun hm => nomatch hm⟩
        show some (Value.object (selectLast ms'), skipWs (w₄ ++ rest)) = _
        rw [skipWs_append_of_ws h₄]

/-- Completeness of the loop over the elements of an array: the elements followed by whitespace
and `]` are accepted, with fuel exceeding the length of the text, and the remainder returned
begins with the `]`. -/
theorem ElementsText.complete {m : Mode} {L : Limits} : ∀ {inner : List Char} {vs : List Value},
    ElementsText m L inner vs → ∀ (w rest : List Char) (fuel n : Nat), Ws w →
    (inner ++ (w ++ ']' :: rest)).length < fuel → (inner ++ (w ++ ']' :: rest)).length < n →
    ∃ vs', checkElements (checkValue m L fuel) n (inner ++ (w ++ ']' :: rest)) =
      some (vs', ']' :: rest) ∧ (m = .strict → vs' = vs)
  | _, _, .single hv => fun w rest fuel n hw hf hn => by
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨v', hv', hs⟩ := ValueText.complete hv _ fuel ((Delimited.closeArray rest).ws_append hw) hf
      rw [checkElements.eq_2, hv', skipWs_append_cons_of_not_ws hw (by decide)]
      exact ⟨[v'], rfl, fun hm => by rw [hs hm]⟩
  | _, _, @ElementsText.cons _ _ cs w₁ w₂ rest₀ v vs hv h₁ h₂ h => fun w rest fuel n hw hf hn => by
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at hf hn ⊢
      have hd : Delimited (w₁ ++ ',' :: (w₂ ++ (rest₀ ++ (w ++ ']' :: rest)))) :=
        (Delimited.comma _).ws_append h₁
      obtain ⟨v', hv', hs⟩ := ValueText.complete hv _ fuel hd hf
      have hf' : (rest₀ ++ (w ++ ']' :: rest)).length < fuel := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      have hn' : (rest₀ ++ (w ++ ']' :: rest)).length < n := by
        simp only [List.length_append, List.length_cons] at hn ⊢; omega
      obtain ⟨vs', hvs, hs'⟩ := ElementsText.complete h w rest fuel n hw hf' hn'
      rw [checkElements.eq_2, hv', skipWs_append_cons_of_not_ws h₁ (by decide)]
      simp only []
      rw [checkElements_ws_append m L fuel n h₂, hvs]
      exact ⟨v' :: vs', rfl, fun hm => by rw [hs hm, hs' hm]⟩

/-- Completeness of the loop over the members of an object: the members followed by whitespace
and `}` are accepted, with fuel exceeding the length of the text, and the remainder returned
begins with the `}`; in `strict` mode the members returned are exactly those of the text. -/
theorem MembersText.complete {m : Mode} {L : Limits} : ∀ {inner : List Char}
    {ms : List (List Char × Value)},
    MembersText m L inner ms → ∀ (w rest : List Char) (fuel n : Nat), Ws w →
    (inner ++ (w ++ '}' :: rest)).length < fuel → (inner ++ (w ++ '}' :: rest)).length < n →
    ∃ ms', checkMembers m (checkValue m L fuel) n (inner ++ (w ++ '}' :: rest)) =
      some (ms', '}' :: rest) ∧ (m = .strict → ms' = ms)
  | _, _, @MembersText.single _ _ ks k w₁ w₂ cs v hk h₁ h₂ hv => fun w rest fuel n hw hf hn => by
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨kb, rfl, hkb⟩ := hk
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hf hn ⊢
      obtain ⟨k', hk', hks⟩ := checkString_complete hkb (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest))))
      have hf' : (cs ++ (w ++ '}' :: rest)).length < fuel := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      obtain ⟨v', hv', hs⟩ :=
        ValueText.complete hv _ fuel ((Delimited.closeObject rest).ws_append hw) hf'
      rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)]
      simp only []
      rw [hk']
      simp only []
      rw [skipWs_append_cons_of_not_ws h₁ (by decide)]
      simp only []
      rw [checkValue_ws_append m L fuel h₂, hv', skipWs_append_cons_of_not_ws hw (by decide)]
      exact ⟨[(k', v')], rfl, fun hm => by rw [hks hm, hs hm]⟩
  | _, _, @MembersText.cons _ _ ks k w₁ w₂ cs w₃ w₄ rest₀ v ms hk h₁ h₂ hv h₃ h₄ h =>
    fun w rest fuel n hw hf hn => by
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ n =>
      obtain ⟨kb, rfl, hkb⟩ := hk
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hf hn ⊢
      obtain ⟨k', hk', hks⟩ := checkString_complete hkb
        (w₁ ++ ':' :: (w₂ ++ (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₀ ++ (w ++ '}' :: rest)))))))
      have hf' : (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₀ ++ (w ++ '}' :: rest))))).length < fuel := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      have hd : Delimited (w₃ ++ ',' :: (w₄ ++ (rest₀ ++ (w ++ '}' :: rest)))) :=
        (Delimited.comma _).ws_append h₃
      obtain ⟨v', hv', hs⟩ := ValueText.complete hv _ fuel hd hf'
      have hf'' : (rest₀ ++ (w ++ '}' :: rest)).length < fuel := by
        simp only [List.length_append, List.length_cons] at hf ⊢; omega
      have hn' : (rest₀ ++ (w ++ '}' :: rest)).length < n := by
        simp only [List.length_append, List.length_cons] at hn ⊢; omega
      obtain ⟨ms', hms, hs'⟩ := MembersText.complete h w rest fuel n hw hf'' hn'
      rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)]
      simp only []
      rw [hk']
      simp only []
      rw [skipWs_append_cons_of_not_ws h₁ (by decide)]
      simp only []
      rw [checkValue_ws_append m L fuel h₂, hv', skipWs_append_cons_of_not_ws h₃ (by decide)]
      simp only []
      rw [checkMembers_ws_append m L fuel n h₄, hms]
      exact ⟨(k', v') :: ms', rfl, fun hm => by rw [hks hm, hs hm, hs' hm]⟩

end


/-! ## The whole text -/

theorem skipWs_of_ws {w : List Char} (hw : Ws w) : skipWs w = [] := by
  have h := skipWs_append_of_ws hw []
  rwa [List.append_nil] at h

/-- **Completeness of `check`.** A JSON text is accepted by the checker; in `strict` mode the
value returned is exactly the denoted value. -/
theorem check_complete {m : Mode} {L : Limits} {cs : List Char} {v : Value}
    (h : JsonText m L cs v) : ∃ v', check m L cs = some v' ∧ (m = .strict → v' = v) := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, rfl, hb⟩ := h
  have hf : (body ++ w₂).length < (w₁ ++ body ++ w₂).length + 1 := by
    simp only [List.length_append]; omega
  obtain ⟨v', hv', hs⟩ := ValueText.complete hb w₂ _ (Delimited.of_ws hw₂) hf
  refine ⟨v', ?_, hs⟩
  unfold check
  rw [List.append_assoc] at hv' ⊢
  rw [checkValue_ws_append m L _ hw₁, hv', skipWs_of_ws hw₂]

/-- A JSON text in `strict` mode denotes the value computed by the checker. -/
theorem check_eq_of_strict {L : Limits} {cs : List Char} {v : Value}
    (h : JsonText .strict L cs v) : check .strict L cs = some v := by
  obtain ⟨v', hv', hs⟩ := check_complete h
  rw [hv', hs rfl]

/-- Decidability: `check` in `liberal` mode decides whether a text is a JSON text of
RFC 8259 within the limits `L`. -/
theorem isSome_check_iff {L : Limits} {cs : List Char} :
    (check .liberal L cs).isSome ↔ IsJsonText L cs := by
  constructor
  · exact isJsonText_of_check
  · rintro ⟨v, hv⟩
    obtain ⟨v', hv', -⟩ := check_complete hv
    rw [hv']; rfl

/-- Decidability: `check` in mode `m` decides whether a text is a JSON text in mode `m`
within the limits `L`. -/
theorem isSome_check_iff_exists {m : Mode} {L : Limits} {cs : List Char} :
    (check m L cs).isSome ↔ ∃ v, JsonText m L cs v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, check_sound hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨v', hv', -⟩ := check_complete hv
    rw [hv']; rfl

theorem isSome_check_strict_iff {L : Limits} {cs : List Char} :
    (check .strict L cs).isSome ↔ ∃ v, JsonText .strict L cs v :=
  isSome_check_iff_exists

instance decidableIsJsonText (L : Limits) (cs : List Char) : Decidable (IsJsonText L cs) :=
  decidable_of_iff _ isSome_check_iff

instance decidableExistsJsonText (m : Mode) (L : Limits) (cs : List Char) :
    Decidable (∃ v, JsonText m L cs v) :=
  decidable_of_iff _ isSome_check_iff_exists

/-! ## A text denotes at most one value in strict mode

This is uniqueness of the value and not of the derivation: the grammar of the RFC is ambiguous in
the usual sense, since the space of the text ` []` belongs either to the first `ws` of `JSON-text`
or to that of `begin-array`, and both derivations are strict. All derivations of a text give the
same value. -/

/-- A strict derivation determines the value: two strict derivations of the
same text denote the same value (both are the value computed by the checker). -/
theorem JsonText.strict_unique_eq {L : Limits} {cs : List Char} {v₁ v₂ : Value}
    (h₁ : JsonText .strict L cs v₁) (h₂ : JsonText .strict L cs v₂) : v₁ = v₂ := by
  have e₁ := check_eq_of_strict h₁
  have e₂ := check_eq_of_strict h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- The weaker form of `JsonText.strict_unique_eq` with `Value.Equiv` in place of equality. -/
theorem JsonText.strict_unique {L : Limits} {cs : List Char} {v₁ v₂ : Value}
    (h₁ : JsonText .strict L cs v₁) (h₂ : JsonText .strict L cs v₂) : Value.Equiv v₁ v₂ :=
  (JsonText.strict_unique_eq h₁ h₂) ▸ Value.Equiv.refl v₁

/-! ## Fuel monotonicity

Not needed for completeness (whose statements quantify over the fuel), but a natural property of
the checker: more fuel never changes an accepted result. -/

theorem checkElements_mono {val val' : List Char → Option (Value × List Char)}
    (hval : ∀ cs r, val cs = some r → val' cs = some r) :
    ∀ (n : Nat) (cs : List Char) (r : List Value × List Char),
    checkElements val n cs = some r → checkElements val' (n + 1) cs = some r := by
  intro n
  induction n with
  | zero => intro cs r h; simp [checkElements] at h
  | succ n ih =>
    intro cs r h
    rw [checkElements.eq_2] at h
    rw [checkElements.eq_2]
    split at h
    · rename_i v rest hv
      rw [hval _ _ hv]
      simp only []
      split at h
      · rename_i vs rest' hrec
        rw [ih _ _ hrec]
        exact h
      · simp at h
    · rename_i v rest hne hv
      rw [hval _ _ hv]
      split
      · rename_i heq
        simp at heq; obtain ⟨-, rfl⟩ := heq; exact (hne _ rfl).elim
      · rename_i heq
        simp at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact h
      · rename_i heq
        simp at heq
    · simp at h

theorem checkMembers_mono {m : Mode} {val val' : List Char → Option (Value × List Char)}
    (hval : ∀ cs r, val cs = some r → val' cs = some r) :
    ∀ (n : Nat) (cs : List Char) (r : List (List Char × Value) × List Char),
    checkMembers m val n cs = some r → checkMembers m val' (n + 1) cs = some r := by
  intro n
  induction n with
  | zero => intro cs r h; simp [checkMembers] at h
  | succ n ih =>
    intro cs r h
    rw [checkMembers.eq_2] at h
    rw [checkMembers.eq_2]
    split at h
    · split at h
      · split at h
        · split at h
          · rename_i v rest hv
            rw [hval _ _ hv]
            simp only []
            split at h
            · rename_i ms rest' hrec
              rw [ih _ _ hrec]
              exact h
            · simp at h
          · rename_i v rest hne hv
            rw [hval _ _ hv]
            split
            · rename_i heq'
              simp at heq'; obtain ⟨-, rfl⟩ := heq'; exact (hne _ rfl).elim
            · rename_i heq'
              simp at heq'
              obtain ⟨rfl, rfl⟩ := heq'
              exact h
            · rename_i heq'
              simp at heq'
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- **Fuel monotonicity of `checkValue`.** -/
theorem checkValue_mono (m : Mode) (L : Limits) :
    ∀ (n : Nat) (cs : List Char) (r : Value × List Char),
    checkValue m L n cs = some r → checkValue m L (n + 1) cs = some r := by
  intro n
  induction n with
  | zero => intro cs r h; simp [checkValue] at h
  | succ n ih =>
    intro cs r h
    rw [checkValue.eq_2] at h
    rw [checkValue.eq_2]
    split at h
    · exact h
    · exact h
    · exact h
    · exact h
    · -- array
      split at h
      · exact h
      · split at h
        · rename_i vs rest' helems
          rw [checkElements_mono ih _ _ _ helems]
          exact h
        · simp at h
    · -- object
      split at h
      · exact h
      · split at h
        · rename_i ms rest' hmems
          rw [checkMembers_mono ih _ _ _ hmems]
          exact h
        · simp at h
    · exact h

theorem checkValue_mono_le (m : Mode) (L : Limits) {n n' : Nat} (hn : n ≤ n') {cs : List Char}
    {r : Value × List Char} (h : checkValue m L n cs = some r) : checkValue m L n' cs = some r := by
  induction hn with
  | refl => exact h
  | step _ ih => exact checkValue_mono m L _ _ _ ih

/-! ## Tests

The decision procedure at work: texts certified or refuted by `decide`. -/

section Tests

example : IsJsonText Limits.none "[1, 2]".toList := by decide
example : IsJsonText Limits.none " {\"a\" : [true, null, -1.5e3], \"b\" : \"x\\ny\"} ".toList := by
  decide
example : ¬ IsJsonText Limits.none "[1,]".toList := by decide
example : ¬ IsJsonText Limits.none "".toList := by decide
example : ¬ IsJsonText Limits.none "truex".toList := by decide
example : ¬ IsJsonText Limits.none "01".toList := by decide
example : IsJsonText Limits.none "{\"a\":1,\"a\":2}".toList := by decide
example : ¬ ∃ v, JsonText .strict Limits.none "{\"a\":1,\"a\":2}".toList v := by decide
example : ∃ v, JsonText .strict Limits.none "{\"a\":1,\"b\":2}".toList v := by decide
example : IsJsonText Limits.none "\"\\uDEAD\"".toList := by decide
example : ¬ ∃ v, JsonText .strict Limits.none "\"\\uDEAD\"".toList v := by decide
example : ¬ IsJsonText ⟨some 2, some 1⟩ "1.55".toList := by decide
example : IsJsonText ⟨some 2, some 1⟩ "1.5".toList := by decide

end Tests

/-- A number text denotes exactly one decimal: the relation `NumberText L ns d` is the graph of a
partial function from texts to decimals (see the docstring of `NumberText`). The proof applies the
completeness of `checkNumber` with an empty remainder to both derivations. -/
theorem NumberText.unique {L : Limits} {ns : List Char} {d₁ d₂ : Decimal}
    (h₁ : NumberText L ns d₁) (h₂ : NumberText L ns d₂) : d₁ = d₂ := by
  have hdel : Delimited ([] : List Char) := fun _ h => nomatch h
  have h := (checkNumber_complete h₁ hdel).symm.trans (checkNumber_complete h₂ hdel)
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
  exact h

end JsonSpec
