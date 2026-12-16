/-
# Soundness of the decision procedure

Every content returned by the checker of `JsonSpec.Checker.Decide` is what the text says according to the
grammar of RFC 8259 (Request for Comments 8259, whose grammar is written in Augmented
Backus–Naur Form, ABNF) as formalised in `JsonSpec.Relations.Grammar`: `check L cs = some c → JsonTextWithin L cs c`
(`check_sound`). Each checking function has a soundness lemma of the same shape,
stating that the text it consumed is a production of the grammar with the returned content and
that the remainder it returns is exactly what follows that production. The proofs are by
induction on the fuel (`checkElements`, `checkMembers`, `checkValue`), by induction along the
recursion of the function (`checkString`) or by case analysis on the text (the number checkers).

The file begins with the facts about whitespace splitting (`takeWs`, `skipWs`) that the
soundness proof needs and that the completeness proof (`JsonSpec.Proofs.Complete`) will reuse.
-/
module

public import JsonSpec.Checker.Decide
public import JsonSpec.Proofs.Chars
public import JsonSpec.Proofs.Number

@[expose] public section

namespace JsonSpec

/-! ## Whitespace -/

theorem Ws.nil : Ws [] := fun _ h => nomatch h

theorem takeWs_append_skipWs (cs : List Char) : takeWs cs ++ skipWs cs = cs :=
  List.takeWhile_append_dropWhile

theorem takeWs_nil : takeWs [] = [] := rfl

theorem skipWs_nil : skipWs [] = [] := rfl

theorem takeWs_cons_of_ws {c : Char} (h : IsWs c) (cs : List Char) :
    takeWs (c :: cs) = c :: takeWs cs := by
  simp [takeWs, h]

theorem takeWs_cons_of_not_ws {c : Char} (h : ¬ IsWs c) (cs : List Char) :
    takeWs (c :: cs) = [] := by
  simp [takeWs, h]

theorem skipWs_cons_of_ws {c : Char} (h : IsWs c) (cs : List Char) :
    skipWs (c :: cs) = skipWs cs := by
  simp [skipWs, h]

theorem skipWs_cons_of_not_ws {c : Char} (h : ¬ IsWs c) (cs : List Char) :
    skipWs (c :: cs) = c :: cs := by
  simp [skipWs, h]

theorem ws_takeWs (cs : List Char) : Ws (takeWs cs) := by
  induction cs with
  | nil => exact Ws.nil
  | cons c cs ih =>
    by_cases hc : IsWs c
    · rw [takeWs_cons_of_ws hc]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact ih x hx
    · rw [takeWs_cons_of_not_ws hc]
      exact Ws.nil

theorem ws_append {w₁ w₂ : List Char} (h₁ : Ws w₁) (h₂ : Ws w₂) : Ws (w₁ ++ w₂) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h₁ c h
  · exact h₂ c h

/-- A structural character needs no whitespace around it. -/
theorem Structural.of_char (c : Char) : Structural c [c] := ⟨[], [], rfl, Ws.nil, Ws.nil⟩

theorem Ws.tail {c : Char} {w : List Char} (h : Ws (c :: w)) : Ws w :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Ws.head {c : Char} {w : List Char} (h : Ws (c :: w)) : IsWs c :=
  h c (List.mem_cons_self ..)

theorem takeWs_append_of_ws {w : List Char} (h : Ws w) (cs : List Char) :
    takeWs (w ++ cs) = w ++ takeWs cs := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.cons_append, takeWs_cons_of_ws h.head, ih h.tail, List.cons_append]

theorem skipWs_append_of_ws {w : List Char} (h : Ws w) (cs : List Char) :
    skipWs (w ++ cs) = skipWs cs := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.cons_append, skipWs_cons_of_ws h.head, ih h.tail]

/-- Splitting a text into its whitespace prefix and the rest, in a form suited to `subst`. -/
theorem skipWs_split (cs : List Char) : ∃ w cs', Ws w ∧ cs = w ++ cs' ∧ skipWs cs = cs' :=
  ⟨takeWs cs, skipWs cs, ws_takeWs cs, (takeWs_append_skipWs cs).symm, rfl⟩

/-! ## Strings -/

theorem consUnits_eq_some {us : List UInt16} {r : Option (List UInt16 × List Char)}
    {us' : List UInt16} {rest : List Char} :
    consUnits us r = some (us', rest) ↔ ∃ us'', r = some (us'', rest) ∧ us' = us ++ us'' := by
  rcases r with _ | ⟨us'', rest'⟩
  · simp [consUnits]
  · simp only [consUnits, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨us'', ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

theorem simpleEscape?_sound {e c : Char} (h : simpleEscape? e = some c) : SimpleEscape e c := by
  unfold simpleEscape? at h
  split at h <;> cases h <;> simp [SimpleEscape]

theorem uEscape_of_hex {a b c d : Char}
    (h : IsHexDig a ∧ IsHexDig b ∧ IsHexDig c ∧ IsHexDig d) :
    UEscape ['\\', 'u', a, b, c, d] (hex4 a b c d) :=
  ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩

/-- **Soundness of `checkString`.** The text consumed is a `*char` body followed by the closing
quotation mark, and it stands for the returned code units. -/
theorem checkString_sound {cs : List Char} {us : List UInt16} {rest : List Char}
    (h : checkString cs = some (us, rest)) :
    ∃ body, cs = body ++ '"' :: rest ∧ CharsText body us := by
  fun_induction checkString cs generalizing us rest with
  | case1 => cases h
  | case2 => cases h; exact ⟨[], rfl, .nil⟩
  | case3 a b c d cs hhex ih =>
    obtain ⟨us', h', rfl⟩ := consUnits_eq_some.mp h
    obtain ⟨body, rfl, hb⟩ := ih h'
    exact ⟨_, rfl, .unicode (uEscape_of_hex hhex) hb⟩
  | case4 => cases h
  | case5 e cs _ c hc ih =>
    obtain ⟨us', h', rfl⟩ := consUnits_eq_some.mp h
    obtain ⟨body, rfl, hb⟩ := ih h'
    exact ⟨_, rfl, .escape (simpleEscape?_sound hc) hb⟩
  | case6 => cases h
  | case7 c cs _ _ _ hu ih =>
    obtain ⟨us', h', rfl⟩ := consUnits_eq_some.mp h
    obtain ⟨body, rfl, hb⟩ := ih h'
    exact ⟨_, rfl, .unescaped hu hb⟩
  | case8 => cases h

/-! ## Numbers -/

theorem checkMinus_sound {cs : List Char} {neg : Bool} {cs₁ : List Char}
    (h : checkMinus cs = (neg, cs₁)) : cs = (if neg then ['-'] else []) ++ cs₁ := by
  unfold checkMinus at h
  split at h <;> simp_all

theorem digitRun_sound (cs : List Char) :
    cs = (digitRun cs).1 ++ (digitRun cs).2 ∧ ∀ c ∈ (digitRun cs).1, IsDigit c := by
  refine ⟨List.takeWhile_append_dropWhile.symm, ?_⟩
  induction cs with
  | nil => intro c hc; simp [digitRun] at hc
  | cons d cs ih =>
    intro c hc
    simp only [digitRun, List.takeWhile_cons] at hc
    split at hc
    · rename_i hd
      rcases List.mem_cons.mp hc with rfl | hc
      · exact of_decide_eq_true hd
      · exact ih c hc
    · simp at hc

theorem digits1_sound {cs ds rest : List Char} (h : digits1 cs = some (ds, rest)) :
    cs = ds ++ rest ∧ ds ≠ [] ∧ ∀ c ∈ ds, IsDigit c := by
  unfold digits1 at h
  split at h
  · simp at h
  · rename_i hne
    simp only [Option.some.injEq] at h
    obtain ⟨h₁, h₂⟩ := digitRun_sound cs
    rw [h] at h₁ h₂ hne
    exact ⟨h₁, hne, h₂⟩

theorem checkInt_sound {cs int rest : List Char} (h : checkInt cs = some (int, rest)) :
    cs = int ++ rest ∧ IntText int := by
  unfold checkInt at h
  split at h
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .zero⟩
  · rename_i c rest₀ hne
    split at h
    · rename_i hd
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨heq, hds⟩ := digitRun_sound rest₀
      exact ⟨by rw [List.cons_append, ← heq], .nonzero hd hds⟩
    · simp at h
  · simp at h

theorem checkFrac_sound {cs frac rest : List Char} (h : checkFrac cs = some (frac, rest)) :
    ∃ fracPart, cs = fracPart ++ rest ∧ ((fracPart = [] ∧ frac = []) ∨ FracText fracPart frac) := by
  unfold checkFrac at h
  split at h
  · rename_i rest₀
    obtain ⟨heq, hne, hds⟩ := digits1_sound h
    exact ⟨'.' :: frac, by rw [heq]; rfl, .inr ⟨rfl, hne, hds⟩⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩

theorem checkExp_sound {cs : List Char} {exp : Int} {rest : List Char}
    (h : checkExp cs = some (exp, rest)) :
    ∃ expPart, cs = expPart ++ rest ∧ ((expPart = [] ∧ exp = 0) ∨ ExpText expPart exp) := by
  unfold checkExp at h
  split at h
  · rename_i e rest₀
    split at h
    · rename_i he
      split at h
      · -- `e+`
        rename_i rest'
        split at h
        · rename_i ds r heq
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hr, hne, hds⟩ := digits1_sound heq
          exact ⟨e :: '+' :: ds, by rw [hr]; rfl, .inr (.plus he hne hds)⟩
        · simp at h
      · -- `e-`
        rename_i rest'
        split at h
        · rename_i ds r heq
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hr, hne, hds⟩ := digits1_sound heq
          exact ⟨e :: '-' :: ds, by rw [hr]; rfl, .inr (.minus he hne hds)⟩
        · simp at h
      · -- `e` followed by a digit
        split at h
        · rename_i ds r heq
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hr, hne, hds⟩ := digits1_sound heq
          exact ⟨e :: ds, by rw [hr]; rfl, .inr (.plain he hne hds)⟩
        · simp at h
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩
  · simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .inl ⟨rfl, rfl⟩⟩

/-- **Soundness of `checkNumber`.** The text consumed is a `number` production within the limits
`L` denoting the returned decimal. -/
theorem checkNumber_sound {L : NumberLimits} {cs : List Char} {d : Decimal} {rest : List Char}
    (h : checkNumber L cs = some (d, rest)) : ∃ ns, cs = ns ++ rest ∧ NumberText L ns d := by
  unfold checkNumber at h
  split at h
  rename_i neg cs₁ hminus
  split at h
  · simp at h
  · rename_i int cs₂ hint
    split at h
    · simp at h
    · rename_i frac cs₃ hfrac
      split at h
      · simp at h
      · rename_i exp cs₄ hexp
        split at h
        · rename_i hlim
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          have h₁ := checkMinus_sound hminus
          obtain ⟨h₂, hintT⟩ := checkInt_sound hint
          obtain ⟨fracPart, h₃, hfracT⟩ := checkFrac_sound hfrac
          obtain ⟨expPart, h₄, hexpT⟩ := checkExp_sound hexp
          refine ⟨_, ?_, .ofParts neg int fracPart frac expPart exp hintT hfracT hexpT hlim.1 hlim.2⟩
          rw [h₁, h₂, h₃, h₄]
          simp only [List.append_assoc]
        · simp at h

/-! ## Values -/

/-- The shape of the soundness statement for a checker `val` of one value surrounded by
whitespace: the text consumed is whitespace, a `value` production which says the returned content,
and whitespace. -/
def ValueSound (L : NumberLimits) (val : List Char → Option (Content × List Char)) : Prop :=
  ∀ {cs : List Char} {v : Content} {rest : List Char}, val cs = some (v, rest) →
    ∃ w₁ body w₂, cs = w₁ ++ body ++ w₂ ++ rest ∧ Ws w₁ ∧ Ws w₂ ∧ ValueText L body v

/-- Soundness of the loop over the elements of an array, given a sound checker for the
elements. -/
theorem checkElements_sound {L : NumberLimits} {val : List Char → Option (Content × List Char)}
    (hval : ValueSound L val) : ∀ (n : Nat) {cs : List Char} {vs : List Content} {rest : List Char},
    checkElements val n cs = some (vs, rest) →
    ∃ w₁ inner w₂, cs = w₁ ++ inner ++ w₂ ++ rest ∧ Ws w₁ ∧ Ws w₂ ∧ ElementsText L inner vs := by
  intro n
  induction n with
  | zero => intro cs vs rest h; simp [checkElements] at h
  | succ n ih =>
    intro cs vs rest h
    unfold checkElements at h
    split at h
    · -- a value followed by `,`
      rename_i v rest₁ hv
      split at h
      · rename_i vs' rest' hrec
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w₁, body, w₂, rfl, hw₁, hw₂, hb⟩ := hval hv
        obtain ⟨w₁', inner', w₂', rfl, hw₁', hw₂', hin⟩ := ih hrec
        refine ⟨w₁, _, w₂', ?_, hw₁, hw₂', .cons hb ⟨_, _, rfl, hw₂, hw₁'⟩ hin⟩
        simp
      · simp at h
    · -- the last value
      rename_i v rest₁ hne hv
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨w₁, body, w₂, rfl, hw₁, hw₂, hb⟩ := hval hv
      exact ⟨w₁, body, w₂, rfl, hw₁, hw₂, .single hb⟩
    · simp at h

/-- Soundness of the loop over the members of an object, given a sound checker for the
values. -/
theorem checkMembers_sound {L : NumberLimits} {val : List Char → Option (Content × List Char)}
    (hval : ValueSound L val) :
    ∀ (n : Nat) {cs : List Char} {ms : List (List UInt16 × Content)} {rest : List Char},
    checkMembers val n cs = some (ms, rest) →
    ∃ w₁ inner w₂, cs = w₁ ++ inner ++ w₂ ++ rest ∧ Ws w₁ ∧ Ws w₂ ∧ MembersText L inner ms := by
  intro n
  induction n with
  | zero => intro cs ms rest h; simp [checkMembers] at h
  | succ n ih =>
    intro cs ms rest h
    obtain ⟨w₀, cs₀, hw₀, rfl, hskip⟩ := skipWs_split cs
    unfold checkMembers at h
    rw [hskip] at h
    split at h
    · -- `"`
      rename_i cs₁
      split at h
      · rename_i k cs₂ hk
        obtain ⟨kbody, rfl, hkb⟩ := checkString_sound hk
        obtain ⟨w₁, cs₂', hw₁, rfl, hskip₂⟩ := skipWs_split cs₂
        rw [hskip₂] at h
        split at h
        · -- `:`
          rename_i cs₃
          split at h
          · -- a value followed by `,`
            rename_i v rest₁ hv
            split at h
            · rename_i ms' rest' hrec
              simp at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨w₂, body, w₃, rfl, hw₂, hw₃, hb⟩ := hval hv
              obtain ⟨w₄, inner', w₅, rfl, hw₄, hw₅, hin⟩ := ih hrec
              refine ⟨w₀, _, w₅, ?_, hw₀, hw₅,
                .cons (.mk ⟨kbody, rfl, hkb⟩ ⟨_, _, rfl, hw₁, hw₂⟩ hb) ⟨_, _, rfl, hw₃, hw₄⟩ hin⟩
              simp
            · simp at h
          · -- the last member
            rename_i v rest₁ hne hv
            simp at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨w₂, body, w₃, rfl, hw₂, hw₃, hb⟩ := hval hv
            refine ⟨w₀, _, w₃, ?_, hw₀, hw₃,
              .single (.mk ⟨kbody, rfl, hkb⟩ ⟨_, _, rfl, hw₁, hw₂⟩ hb)⟩
            simp
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- **Soundness of `checkValue`.** The text consumed is whitespace, a `value` production which says
the returned content, and whitespace; the returned remainder is what follows. -/
theorem checkValue_sound (L : NumberLimits) :
    ∀ (fuel : Nat) {cs : List Char} {v : Content} {rest : List Char},
    checkValue L fuel cs = some (v, rest) →
    ∃ w₁ body w₂, cs = w₁ ++ body ++ w₂ ++ rest ∧ Ws w₁ ∧ Ws w₂ ∧ ValueText L body v := by
  intro fuel
  induction fuel with
  | zero => intro cs v rest h; simp [checkValue] at h
  | succ fuel ih =>
    intro cs v rest h
    have hval : ValueSound L (checkValue L fuel) := fun h => ih h
    obtain ⟨w₀, cs₀, hw₀, rfl, hskip⟩ := skipWs_split cs
    unfold checkValue at h
    rw [hskip] at h
    split at h
    · -- `false`
      rename_i rest₀
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨w₀, _, takeWs rest₀, ?_, hw₀, ws_takeWs _, .false_⟩
      simp [takeWs_append_skipWs]
    · -- `null`
      rename_i rest₀
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨w₀, _, takeWs rest₀, ?_, hw₀, ws_takeWs _, .null_⟩
      simp [takeWs_append_skipWs]
    · -- `true`
      rename_i rest₀
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨w₀, _, takeWs rest₀, ?_, hw₀, ws_takeWs _, .true_⟩
      simp [takeWs_append_skipWs]
    · -- `string`
      rename_i rest₀
      split at h
      · rename_i t rest₁ hs
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨body, rfl, hb⟩ := checkString_sound hs
        refine ⟨w₀, _, takeWs rest₁, ?_, hw₀, ws_takeWs _,
          .string (cs := '"' :: body ++ ['"']) ⟨body, rfl, hb⟩⟩
        simp [takeWs_append_skipWs]
      · simp at h
    · -- `array`
      rename_i rest₀
      obtain ⟨w₁, cs₁, hw₁, rfl, hskip₁⟩ := skipWs_split rest₀
      rw [hskip₁] at h
      split at h
      · -- `[ ]`
        rename_i rest₁
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨w₀, _, takeWs rest₁, ?_, hw₀, ws_takeWs _,
          .array (.empty ⟨[], _, rfl, Ws.nil, hw₁⟩ ⟨[], [], rfl, Ws.nil, Ws.nil⟩)⟩
        simp [takeWs_append_skipWs]
      · rename_i hne
        split at h
        · rename_i vs rest₁ helems
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w₂, inner, w₃, rfl, hw₂, hw₃, hin⟩ := checkElements_sound hval fuel helems
          refine ⟨w₀, _, takeWs rest₁, ?_, hw₀, ws_takeWs _,
            .array (.elements ⟨[], _, rfl, Ws.nil, ws_append hw₁ hw₂⟩ hin ⟨_, [], rfl, hw₃, Ws.nil⟩)⟩
          simp [takeWs_append_skipWs]
        · simp at h
    · -- `object`
      rename_i rest₀
      obtain ⟨w₁, cs₁, hw₁, rfl, hskip₁⟩ := skipWs_split rest₀
      rw [hskip₁] at h
      split at h
      · -- `{ }`
        rename_i rest₁
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨w₀, _, takeWs rest₁, ?_, hw₀, ws_takeWs _,
          .object (.empty ⟨[], _, rfl, Ws.nil, hw₁⟩ ⟨[], [], rfl, Ws.nil, Ws.nil⟩)⟩
        simp [takeWs_append_skipWs]
      · rename_i hne
        split at h
        · rename_i ms rest₁ hmems
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w₂, inner, w₃, rfl, hw₂, hw₃, hin⟩ := checkMembers_sound hval fuel hmems
          refine ⟨w₀, _, takeWs rest₁, ?_, hw₀, ws_takeWs _,
            .object (.members ⟨[], _, rfl, Ws.nil, ws_append hw₁ hw₂⟩ hin
              ⟨_, [], rfl, hw₃, Ws.nil⟩)⟩
          simp [takeWs_append_skipWs]
        · simp at h
    · -- `number`
      split at h
      · rename_i d rest₁ hn
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ns, rfl, hns⟩ := checkNumber_sound hn
        refine ⟨w₀, ns, takeWs rest₁, ?_, hw₀, ws_takeWs _, .number hns⟩
        simp [takeWs_append_skipWs]
      · simp at h

/-- **Soundness of `check`.** A text accepted by the checker is a JSON text and says the returned
content. -/
theorem check_sound {L : NumberLimits} {cs : List Char} {c : Content} (h : check L cs = some c) :
    JsonTextWithin L cs c := by
  unfold check at h
  split at h
  · rename_i c' hc
    simp at h
    subst h
    obtain ⟨w₁, body, w₂, hcs, hw₁, hw₂, hb⟩ := checkValue_sound L _ hc
    exact ⟨w₁, body, w₂, hw₁, hw₂, by simpa using hcs, hb⟩
  · simp at h

/-- **Soundness of `evaluate`.** The value returned is the one that the policy gives to the text. -/
theorem evaluate_sound {p : Policy} {L : NumberLimits} {cs : List Char} {v : Value}
    (h : evaluate p L cs = some v) : HasValueWithin p L cs v := by
  obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨c, check_sound hc, hv⟩

end JsonSpec
