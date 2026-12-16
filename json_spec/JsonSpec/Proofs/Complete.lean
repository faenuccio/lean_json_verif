/-
# Completeness of the checker, decidability, and the one meaning of a text

Every JSON text according to the grammar of RFC 8259 (Request for Comments 8259, whose grammar
is written in Augmented Backus–Naur Form, ABNF) as formalised in `JsonSpec.Spec.Grammar` is accepted
by the checker of `JsonSpec.Checker.Decide`, which returns what the text says: `JsonText L cs c → check L cs =
some c` (`check_complete`). Together with the soundness theorems of `JsonSpec.Proofs.Sound` this has two
consequences.

* **A text says one thing** (`JsonText.unique`): two derivations of a text have the same content, since
  both have that which the checker returns. Under each policy it has at most one value
  (`HasValue.unique`).
* `check` is a decision procedure for `IsJsonText`, and `evaluate` one for `∃ v, HasValue p L cs v`,
  whence the `Decidable` instances at the end of the file.

The proofs are by induction on the derivation. The checker reads literals and digit runs
greedily, so each completeness lemma assumes that the text after the production is `Delimited`
(empty, or beginning with whitespace, `,`, `]` or `}`); for the elements of an array and the
members of an object the text after them begins, after whitespace, with the closing bracket. The
fuel of `checkValue` and of the loops `checkElements` and `checkMembers` must exceed the length of
the text, which `check` guarantees by using `cs.length + 1`.
-/
module

public import JsonSpec.Proofs.Sound
public import JsonSpec.Proofs.Weakening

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

theorem simpleEscape?_complete {e c : Char} (h : SimpleEscape e c) : simpleEscape? e = some c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `checkString` on a two-character escape `\e` with `e ≠ 'u'`. -/
theorem checkString_escape {e : Char} (he : e ≠ 'u') (rest : List Char) :
    checkString ('\\' :: e :: rest) =
      match simpleEscape? e with
      | some c => consUnits (utf16 c) (checkString rest)
      | none => none := by
  rw [checkString.eq_def]
  split
  · rename_i h; simp at h
  · rename_i h; simp at h
  · rename_i h; simp at h; exact absurd h.1 he
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rfl
  · rename_i hne h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl (hne e rest rfl)

/-- `checkString` on an `unescaped` character. -/
theorem checkString_unescaped {c : Char} (hc : IsUnescaped c) (rest : List Char) :
    checkString (c :: rest) = consUnits (utf16 c) (checkString rest) := by
  rw [checkString.eq_def]
  split
  · rename_i h; simp at h
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.1
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.2
  · rename_i h; simp at h; obtain ⟨rfl, -⟩ := h; exact absurd rfl hc.2.2
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [ite_eq_left hc]

/-- **Completeness of `checkString`**, by induction on the derivation: the checker accepts
`body ++ '"' :: rest` and returns the code units of `body`, and `rest`. -/
theorem checkString_complete {body : List Char} {us : List UInt16} (h : CharsText body us)
    (rest : List Char) : checkString (body ++ '"' :: rest) = some (us, rest) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    cases h with
    | unescaped h =>
      rw [List.append_assoc, List.cons_append, List.nil_append, checkString_unescaped h, ih]
      rfl
    | escape h =>
      rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        checkString_escape h.ne_u, simpleEscape?_complete h, ih]
      rfl
    | unicode h =>
      obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩ := h
      simp only [List.cons_append, List.nil_append, checkString,
        ite_eq_left (And.intro ha (And.intro hb (And.intro hc hd))), ih]
      rfl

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

theorem checkValue_skipWs (L : Limits) (fuel : Nat) (cs : List Char) :
    checkValue L fuel (skipWs cs) = checkValue L fuel cs := by
  cases fuel with
  | zero => rfl
  | succ n => simp only [checkValue, skipWs_skipWs]

theorem checkValue_ws_append (L : Limits) (fuel : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) : checkValue L fuel (w ++ cs) = checkValue L fuel cs := by
  rw [← checkValue_skipWs, skipWs_append_of_ws hw, checkValue_skipWs]

theorem checkElements_ws_append (L : Limits) (fuel n : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) :
    checkElements (checkValue L fuel) n (w ++ cs) = checkElements (checkValue L fuel) n cs := by
  cases n with
  | zero => rfl
  | succ n => simp only [checkElements, checkValue_ws_append L fuel hw]

theorem checkMembers_ws_append (L : Limits) (fuel n : Nat) {w : List Char} (hw : Ws w)
    (cs : List Char) :
    checkMembers (checkValue L fuel) n (w ++ cs) =
      checkMembers (checkValue L fuel) n cs := by
  cases n with
  | zero => rfl
  | succ n => simp only [checkMembers, skipWs_append_of_ws hw]


theorem checkElements_skipWs (L : Limits) (fuel n : Nat) (cs : List Char) :
    checkElements (checkValue L fuel) n (skipWs cs) = checkElements (checkValue L fuel) n cs := by
  have h := checkElements_ws_append L fuel n (ws_takeWs cs) (skipWs cs)
  rw [takeWs_append_skipWs] at h; exact h.symm

theorem checkMembers_skipWs (L : Limits) (fuel n : Nat) (cs : List Char) :
    checkMembers (checkValue L fuel) n (skipWs cs) =
      checkMembers (checkValue L fuel) n cs := by
  have h := checkMembers_ws_append L fuel n (ws_takeWs cs) (skipWs cs)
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
theorem ValueText.head {L : Limits} {body : List Char} {c : Content} (h : ValueText L body c) :
    ∃ w d body', Ws w ∧ body = w ++ d :: body' ∧ ¬ IsWs d ∧ d ≠ ']' ∧ d ≠ '}' := by
  have bracket {o : Char} {b x : List Char} (hb : Structural o b) (ho : ¬ IsWs o ∧ o ≠ ']' ∧ o ≠ '}') :
      ∃ w d body', Ws w ∧ b ++ x = w ++ d :: body' ∧ ¬ IsWs d ∧ d ≠ ']' ∧ d ≠ '}' := by
    obtain ⟨w, w', rfl, hw, -⟩ := hb
    exact ⟨w, o, w' ++ x, hw, by simp only [List.append_assoc, List.cons_append], ho⟩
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
  | array h =>
    cases h with
    | empty hb _ => exact bracket hb (by decide)
    | elements hb _ _ => rw [List.append_assoc]; exact bracket hb (by decide)
  | object h =>
    cases h with
    | empty hb _ => exact bracket hb (by decide)
    | members hb _ _ => rw [List.append_assoc]; exact bracket hb (by decide)

/-- The text of the elements of an array, followed by anything, does not begin (after
whitespace) with `]`. -/
theorem ElementsText.skipWs_ne_close {L : Limits} {inner : List Char} {es : List Content}
    (h : ElementsText L inner es) (X rest' : List Char) : skipWs (inner ++ X) ≠ ']' :: rest' := by
  have key : ∀ {body : List Char} {c : Content}, ValueText L body c → ∀ Y,
      skipWs (body ++ Y) ≠ ']' :: rest' := by
    intro body c hv Y
    obtain ⟨w, c, body', hw, rfl, hcws, hc, -⟩ := hv.head
    rw [List.append_assoc, List.cons_append, skipWs_append_cons_of_not_ws hw hcws]
    intro heq
    simp at heq
    exact hc heq.1
  cases h with
  | single hv => exact key hv X
  | cons hv _ _ =>
    simp only [List.append_assoc]
    exact key hv _

/-- The text of the members of an object, followed by anything, begins with a quotation mark. -/
theorem MembersText.skipWs_append {L : Limits} {inner : List Char}
    {ms : List (List UInt16 × Content)} (h : MembersText L inner ms) (X : List Char) :
    skipWs (inner ++ X) = inner ++ X ∧ ∃ inner', inner ++ X = '"' :: inner' := by
  have key {cs : List Char} {m : List UInt16 × Content} (h : MemberText L cs m) (Y : List Char) :
      skipWs (cs ++ Y) = cs ++ Y ∧ ∃ inner', cs ++ Y = '"' :: inner' := by
    cases h with
    | mk hk _ _ =>
      obtain ⟨kb, rfl, -⟩ := hk
      simp only [List.append_assoc, List.cons_append]
      exact ⟨skipWs_cons_of_not_ws (by decide) _, _, rfl⟩
  cases h with
  | single h => exact key h X
  | cons h _ _ =>
    simp only [List.append_assoc]
    exact key h _

/-! ## Values: the dispatch of `checkValue` on the first character -/

theorem checkValue_succ_string (L : Limits) (n : Nat) (rest : List Char) :
    checkValue L (n + 1) ('"' :: rest) =
      match checkString rest with
      | some (t, rest') => some (.string t, skipWs rest')
      | none => none := rfl

theorem checkValue_succ_array (L : Limits) (n : Nat) (rest : List Char) :
    checkValue L (n + 1) ('[' :: rest) =
      match skipWs rest with
      | ']' :: rest' => some (.array [], skipWs rest')
      | cs' =>
        match checkElements (checkValue L n) n cs' with
        | some (vs, ']' :: rest') => some (.array vs, skipWs rest')
        | _ => none := rfl

theorem checkValue_succ_object (L : Limits) (n : Nat) (rest : List Char) :
    checkValue L (n + 1) ('{' :: rest) =
      match skipWs rest with
      | '}' :: rest' => some (.object [], skipWs rest')
      | cs' =>
        match checkMembers (checkValue L n) n cs' with
        | some (ms, '}' :: rest') => some (.object ms, skipWs rest')
        | _ => none := rfl

/-- A text beginning with `-` or a digit is read as a number. -/
theorem checkValue_succ_number (L : Limits) (n : Nat) {c : Char} (cs : List Char)
    (hc : c = '-' ∨ IsDigit c) :
    checkValue L (n + 1) (c :: cs) =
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
followed by a delimited text is accepted, with fuel exceeding the length of the text; what is returned
is what the production says, and the delimited text without its leading whitespace. -/
theorem ValueText.complete {L : Limits} : ∀ {body : List Char} {c : Content},
    ValueText L body c → ∀ (rest : List Char) (fuel : Nat), Delimited rest →
    (body ++ rest).length < fuel → checkValue L fuel (body ++ rest) = some (c, skipWs rest)
  | _, _, _, _, 0, _, hf => absurd hf (Nat.not_lt_zero _)
  | _, _, .false_, _, _ + 1, _, _ => rfl
  | _, _, .null_, _, _ + 1, _, _ => rfl
  | _, _, .true_, _, _ + 1, _, _ => rfl
  | _, _, .number hn, rest, n + 1, hd, _ => by
    obtain ⟨c, cs, rfl, hc⟩ := hn.head
    rw [List.cons_append, checkValue_succ_number L n _ hc, ← List.cons_append,
      checkNumber_complete hn hd]
  | _, _, .string hs, rest, n + 1, _, _ => by
    obtain ⟨body, rfl, hb⟩ := hs
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [checkValue_succ_string, checkString_complete hb rest]
  | _, _, .array (.empty ⟨w₁, w₂, rfl, h₁, h₂⟩ ⟨w₃, w₄, rfl, h₃, h₄⟩), rest, n + 1, _, _ => by
    simp only [List.append_assoc, List.cons_append]
    rw [checkValue_ws_append L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂,
      skipWs_append_cons_of_not_ws h₃ (by decide)]
    show some (Content.array [], skipWs (w₄ ++ rest)) = _
    rw [skipWs_append_of_ws h₄]
  | _, _, .array (@ArrayText.elements _ _ inner _ es ⟨w₁, w₂, rfl, h₁, h₂⟩ h ⟨w₃, w₄, rfl, h₃, h₄⟩),
      rest, n + 1, _, hf => by
    simp only [List.append_assoc, List.cons_append] at hf ⊢
    have hf' : (inner ++ (w₃ ++ ']' :: (w₄ ++ rest))).length < n := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    rw [checkValue_ws_append L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂]
    split
    · rename_i rest' heq
      exact absurd heq (h.skipWs_ne_close _ _)
    · rw [checkElements_skipWs, ElementsText.complete h w₃ (w₄ ++ rest) n n h₃ hf' hf']
      show some (Content.array es, skipWs (w₄ ++ rest)) = _
      rw [skipWs_append_of_ws h₄]
  | _, _, .object (.empty ⟨w₁, w₂, rfl, h₁, h₂⟩ ⟨w₃, w₄, rfl, h₃, h₄⟩), rest, n + 1, _, _ => by
    simp only [List.append_assoc, List.cons_append]
    rw [checkValue_ws_append L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂,
      skipWs_append_cons_of_not_ws h₃ (by decide)]
    show some (Content.object [], skipWs (w₄ ++ rest)) = _
    rw [skipWs_append_of_ws h₄]
  | _, _, .object (@ObjectText.members _ _ inner _ ms ⟨w₁, w₂, rfl, h₁, h₂⟩ h ⟨w₃, w₄, rfl, h₃, h₄⟩),
      rest, n + 1, _, hf => by
    simp only [List.append_assoc, List.cons_append] at hf ⊢
    have hf' : (inner ++ (w₃ ++ '}' :: (w₄ ++ rest))).length < n := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    obtain ⟨hskip, inner', hinner⟩ := h.skipWs_append (w₃ ++ '}' :: (w₄ ++ rest))
    rw [checkValue_ws_append L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂]
    split
    · rename_i rest' heq
      rw [hskip, hinner] at heq
      simp at heq
    · rw [checkMembers_skipWs, MembersText.complete h w₃ (w₄ ++ rest) n n h₃ hf' hf']
      show some (Content.object ms, skipWs (w₄ ++ rest)) = _
      rw [skipWs_append_of_ws h₄]

/-- Completeness of the loop over the elements of an array: the elements followed by whitespace
and `]` are accepted, with fuel exceeding the length of the text, and the remainder returned
begins with the `]`. -/
theorem ElementsText.complete {L : Limits} : ∀ {inner : List Char} {es : List Content},
    ElementsText L inner es → ∀ (w rest : List Char) (fuel n : Nat), Ws w →
    (inner ++ (w ++ ']' :: rest)).length < fuel → (inner ++ (w ++ ']' :: rest)).length < n →
    checkElements (checkValue L fuel) n (inner ++ (w ++ ']' :: rest)) = some (es, ']' :: rest)
  | _, _, _, _, _, _, 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .single hv, w, rest, fuel, n + 1, hw, hf, _ => by
    rw [checkElements.eq_2, ValueText.complete hv _ fuel ((Delimited.closeArray rest).ws_append hw) hf,
      skipWs_append_cons_of_not_ws hw (by decide)]
    rfl
  | _, _, @ElementsText.cons _ cs _ rest₀ _ _ hv ⟨w₁, w₂, rfl, h₁, h₂⟩ h, w, rest, fuel, n + 1, hw,
      hf, hn => by
    simp only [List.append_assoc, List.cons_append] at hf hn ⊢
    have hf' : (rest₀ ++ (w ++ ']' :: rest)).length < fuel := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    have hn' : (rest₀ ++ (w ++ ']' :: rest)).length < n := by
      simp only [List.length_append, List.length_cons] at hn ⊢; omega
    rw [checkElements.eq_2, ValueText.complete hv _ fuel ((Delimited.comma _).ws_append h₁) hf,
      skipWs_append_cons_of_not_ws h₁ (by decide)]
    simp only []
    rw [checkElements_ws_append L fuel n h₂, ElementsText.complete h w rest fuel n hw hf' hn']

/-- Completeness of the loop over the members of an object: the members followed by whitespace
and `}` are accepted, with fuel exceeding the length of the text, and the remainder returned
begins with the `}`. -/
theorem MembersText.complete {L : Limits} : ∀ {inner : List Char}
    {ms : List (List UInt16 × Content)},
    MembersText L inner ms → ∀ (w rest : List Char) (fuel n : Nat), Ws w →
    (inner ++ (w ++ '}' :: rest)).length < fuel → (inner ++ (w ++ '}' :: rest)).length < n →
    checkMembers (checkValue L fuel) n (inner ++ (w ++ '}' :: rest)) = some (ms, '}' :: rest)
  | _, _, _, _, _, _, 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | _, _, .single (@MemberText.mk _ _ _ cs _ _ ⟨kb, hks, hkb⟩ ⟨w₁, w₂, hs, h₁, h₂⟩ hv), w, rest,
      fuel, n + 1, hw, hf, _ => by
    subst hks hs
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hf ⊢
    have hf' : (cs ++ (w ++ '}' :: rest)).length < fuel := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)]
    simp only [checkString_complete hkb]
    rw [skipWs_append_cons_of_not_ws h₁ (by decide)]
    simp only []
    rw [checkValue_ws_append L fuel h₂,
      ValueText.complete hv _ fuel ((Delimited.closeObject rest).ws_append hw) hf',
      skipWs_append_cons_of_not_ws hw (by decide)]
    rfl
  | _, _, @MembersText.cons _ _ _ rest₀ _ _ (@MemberText.mk _ _ _ cs _ _ ⟨kb, hks, hkb⟩
      ⟨w₁, w₂, hs, h₁, h₂⟩ hv) ⟨w₃, w₄, hs', h₃, h₄⟩ h, w, rest, fuel, n + 1, hw, hf, hn => by
    subst hks hs hs'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hf hn ⊢
    have hf' : (cs ++ (w₃ ++ ',' :: (w₄ ++ (rest₀ ++ (w ++ '}' :: rest))))).length < fuel := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    have hf'' : (rest₀ ++ (w ++ '}' :: rest)).length < fuel := by
      simp only [List.length_append, List.length_cons] at hf ⊢; omega
    have hn' : (rest₀ ++ (w ++ '}' :: rest)).length < n := by
      simp only [List.length_append, List.length_cons] at hn ⊢; omega
    rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)]
    simp only [checkString_complete hkb]
    rw [skipWs_append_cons_of_not_ws h₁ (by decide)]
    simp only []
    rw [checkValue_ws_append L fuel h₂,
      ValueText.complete hv _ fuel ((Delimited.comma _).ws_append h₃) hf',
      skipWs_append_cons_of_not_ws h₃ (by decide)]
    simp only []
    rw [checkMembers_ws_append L fuel n h₄, MembersText.complete h w rest fuel n hw hf'' hn']

end

/-! ## The whole text -/

theorem skipWs_of_ws {w : List Char} (hw : Ws w) : skipWs w = [] := by
  have h := skipWs_append_of_ws hw []
  rwa [List.append_nil] at h

/-- **Completeness of `check`.** A JSON text is accepted by the checker, which returns what the text
says. -/
theorem check_complete {L : Limits} {cs : List Char} {c : Content} (h : JsonText L cs c) :
    check L cs = some c := by
  obtain ⟨w₁, body, w₂, hw₁, hw₂, rfl, hb⟩ := h
  have hf : (body ++ w₂).length < (w₁ ++ body ++ w₂).length + 1 := by
    simp only [List.length_append]; omega
  have hc := hb.complete w₂ _ (Delimited.of_ws hw₂) hf
  unfold check
  rw [List.append_assoc] at hc ⊢
  rw [checkValue_ws_append L _ hw₁, hc, skipWs_of_ws hw₂]

/-- The checker computes the relation `JsonText`. -/
theorem check_iff {L : Limits} {cs : List Char} {c : Content} :
    check L cs = some c ↔ JsonText L cs c :=
  ⟨check_sound, check_complete⟩

/-- The function `evaluate` computes the relation `HasValue`. -/
theorem evaluate_iff {p : Policy} {L : Limits} {cs : List Char} {v : Value} :
    evaluate p L cs = some v ↔ HasValue p L cs v :=
  ⟨evaluate_sound, fun ⟨_, hc, hv⟩ => Option.bind_eq_some_iff.mpr ⟨_, check_complete hc, hv⟩⟩

theorem isSome_check_iff {L : Limits} {cs : List Char} :
    (check L cs).isSome ↔ IsJsonText L cs := by
  simp only [Option.isSome_iff_exists, check_iff, IsJsonText]

theorem isSome_evaluate_iff {p : Policy} {L : Limits} {cs : List Char} :
    (evaluate p L cs).isSome ↔ ∃ v, HasValue p L cs v := by
  simp only [Option.isSome_iff_exists, evaluate_iff]

/-- `check` decides whether a text is a JSON text within the limits `L`. -/
instance decidableIsJsonText (L : Limits) (cs : List Char) : Decidable (IsJsonText L cs) :=
  decidable_of_iff _ isSome_check_iff

/-- `evaluate` decides whether a text has a value under the policy `p`. -/
instance decidableExistsHasValue (p : Policy) (L : Limits) (cs : List Char) :
    Decidable (∃ v, HasValue p L cs v) :=
  decidable_of_iff _ isSome_evaluate_iff

/-! ## A text says one thing

This is uniqueness of the content and not of the derivation: the grammar of the RFC is ambiguous in
the usual sense, since the space of the text ` []` belongs either to the first `ws` of `JSON-text`
or to that of `begin-array`. All derivations of a text have the same content. -/

/-- **A JSON text says one thing.** This holds of every JSON text whatever, and the limits of the two
derivations are unrelated. -/
theorem JsonText.unique {L L' : Limits} {cs : List Char} {c c' : Content} (h : JsonText L cs c)
    (h' : JsonText L' cs c') : c = c' :=
  Option.some.inj ((check_complete h.of_limits).symm.trans (check_complete h'.of_limits))

/-- **Under each policy a text has at most one value.** -/
theorem HasValue.unique {p : Policy} {L L' : Limits} {cs : List Char} {v v' : Value}
    (h : HasValue p L cs v) (h' : HasValue p L' cs v') : v = v' := by
  obtain ⟨c, hc, hv⟩ := h
  obtain ⟨c', hc', hv'⟩ := h'
  rw [hc.unique hc', hv'] at hv
  exact (Option.some.inj hv).symm

/-! ## Fuel monotonicity

Not needed for completeness (whose statements quantify over the fuel), but a natural property of
the checker: more fuel never changes an accepted result. -/

theorem checkElements_mono {val val' : List Char → Option (Content × List Char)}
    (hval : ∀ cs r, val cs = some r → val' cs = some r) :
    ∀ (n : Nat) (cs : List Char) (r : List Content × List Char),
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

theorem checkMembers_mono {val val' : List Char → Option (Content × List Char)}
    (hval : ∀ cs r, val cs = some r → val' cs = some r) :
    ∀ (n : Nat) (cs : List Char) (r : List (List UInt16 × Content) × List Char),
    checkMembers val n cs = some r → checkMembers val' (n + 1) cs = some r := by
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
theorem checkValue_mono (L : Limits) :
    ∀ (n : Nat) (cs : List Char) (r : Content × List Char),
    checkValue L n cs = some r → checkValue L (n + 1) cs = some r := by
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

theorem checkValue_mono_le (L : Limits) {n n' : Nat} (hn : n ≤ n') {cs : List Char}
    {r : Content × List Char} (h : checkValue L n cs = some r) : checkValue L n' cs = some r := by
  induction hn with
  | refl => exact h
  | step _ ih => exact checkValue_mono L _ _ _ ih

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
example : ¬ ∃ v, StrictText Limits.none "{\"a\":1,\"a\":2}".toList v := by decide
example : ∃ v, StrictText Limits.none "{\"a\":1,\"b\":2}".toList v := by decide
example : IsJsonText Limits.none "\"\\uDEAD\"".toList := by decide
example : ¬ ∃ v, StrictText Limits.none "\"\\uDEAD\"".toList v := by decide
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
