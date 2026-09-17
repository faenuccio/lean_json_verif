/-
# The number parser
-/
import LeanJsonVerif.Parsec.Rest
import LeanJsonVerif.Json.Value

namespace LeanJsonVerif

open JsonSpec JsonImpl.Json.Parser Std.Do
open Std.Internal.Parsec Std.Internal.Parsec.String

/-! ### Digits -/

theorem digit_val_eq {c : Char} (h : IsDigit c) :
    (c.val - (48 : UInt32)).toNat = c.toNat - 48 := by
  have h48 : (48 : UInt32) ≤ c.val := h.1
  rw [UInt32.toNat_sub_of_le _ _ h48]
  rfl

@[simp]
theorem decide_isDigit (c : Char) : (decide ('0' ≤ c) && decide (c ≤ '9')) = decide (IsDigit c) :=
  (Bool.decide_and _ _).symm

/-- The existential shape produced by `Spec.peek!_rest`, as a statement about `head?`, which is
the form in which the side conditions on the text following a number are stated. -/
theorem exists_eq_cons_iff_head? {α : Type} (l : List α) (a : α) :
    (∃ t, l = a :: t) ↔ l.head? = some a := by
  cases l <;> simp [eq_comm]

/-! ### The greedy digit split -/

/-- The digit test as a `Bool`-valued predicate, for `List.takeWhile`/`List.dropWhile`. -/
abbrev isDigitB (c : Char) : Bool := decide (IsDigit c)

theorem all_isDigit_takeWhile (cs : List Char) : ∀ c ∈ cs.takeWhile isDigitB, IsDigit c := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.takeWhile_cons]
    by_cases h : isDigitB c
    · simp only [h, if_true]
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact of_decide_eq_true h
      · exact ih a ha
    · simp [h]

theorem head?_dropWhile_isDigit (cs : List Char) :
    ∀ c, (cs.dropWhile isDigitB).head? = some c → ¬ IsDigit c := by
  intro c hc
  have := List.head?_dropWhile_not isDigitB cs
  rw [hc] at this
  simpa using this

/-- On a text of the form `ds ++ rest₀` with `ds` digits and `rest₀` not beginning with one, the
greedy split is exactly `ds`, `rest₀`. -/
theorem digit_split_eq {ds rest₀ : List Char} (hds : ∀ c ∈ ds, IsDigit c)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    (ds ++ rest₀).takeWhile isDigitB = ds ∧ (ds ++ rest₀).dropWhile isDigitB = rest₀ := by
  induction ds with
  | nil =>
    cases rest₀ with
    | nil => simp
    | cons c cs =>
      have : isDigitB c = false := by simp [hrest₀ c rfl]
      simp [List.takeWhile_cons, List.dropWhile_cons, this]
  | cons d ds ih =>
    have hd : isDigitB d = true := by simp [hds d (by simp)]
    have ih' := ih (fun c hc => hds c (List.mem_cons_of_mem _ hc))
    simp [List.takeWhile_cons, List.dropWhile_cons, hd, ih'.1, ih'.2]

/-! ### The digit runs -/

theorem natCore_spec (ds rest₀ : List Char) (hds : ∀ c ∈ ds, IsDigit c)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) (acc : Nat) :
    ⦃fun it => ⌜rest it = ds ++ rest₀⌝⦄ natCore acc
      ⦃⇓ n it' => ⌜rest it' = rest₀ ∧ n = Nat.ofDigitChars 10 ds acc⌝⦄ := by
  induction ds generalizing acc with
  | nil =>
    rw [natCore.eq_1]
    mvcgen -trivial
    all_goals (mleave; simp_all [exists_eq_cons_iff_head?, Nat.ofDigitChars_cons, digit_val_eq])
  | cons d ds ih =>
    rw [natCore.eq_1]
    mvcgen -trivial [ih]
    all_goals (mleave; simp_all [exists_eq_cons_iff_head?, Nat.ofDigitChars_cons, digit_val_eq])

theorem natCoreNumDigits_spec (ds rest₀ : List Char) (hds : ∀ c ∈ ds, IsDigit c)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) (acc digits : Nat) :
    ⦃fun it => ⌜rest it = ds ++ rest₀⌝⦄ natCoreNumDigits acc digits
      ⦃⇓ p it' => ⌜rest it' = rest₀ ∧ p = (Nat.ofDigitChars 10 ds acc, digits + ds.length)⌝⦄ := by
  induction ds generalizing acc digits with
  | nil =>
    rw [natCoreNumDigits.eq_1]
    mvcgen -trivial
    all_goals (mleave; simp_all [exists_eq_cons_iff_head?, Nat.ofDigitChars_cons, digit_val_eq])
  | cons d ds ih =>
    rw [natCoreNumDigits.eq_1]
    mvcgen -trivial [ih]
    all_goals
      (mleave; simp_all [exists_eq_cons_iff_head?, Nat.ofDigitChars_cons, digit_val_eq]; try omega)

/-- `natCore` reads the longest prefix of digits. -/
@[spec]
theorem natCore_greedy (cs : List Char) (acc : Nat) :
    ⦃fun it => ⌜rest it = cs⌝⦄ natCore acc
      ⦃⇓ n it' => ⌜rest it' = cs.dropWhile isDigitB ∧
        n = Nat.ofDigitChars 10 (cs.takeWhile isDigitB) acc⌝⦄ := by
  have h := natCore_spec (cs.takeWhile isDigitB) (cs.dropWhile isDigitB)
    (all_isDigit_takeWhile cs) (head?_dropWhile_isDigit cs) acc
  rwa [List.takeWhile_append_dropWhile] at h

/-- `natCoreNumDigits` reads the longest prefix of digits, counting them. -/
@[spec]
theorem natCoreNumDigits_greedy (cs : List Char) (acc digits : Nat) :
    ⦃fun it => ⌜rest it = cs⌝⦄ natCoreNumDigits acc digits
      ⦃⇓ p it' => ⌜rest it' = cs.dropWhile isDigitB ∧
        p = (Nat.ofDigitChars 10 (cs.takeWhile isDigitB) acc,
          digits + (cs.takeWhile isDigitB).length)⌝⦄ := by
  have h := natCoreNumDigits_spec (cs.takeWhile isDigitB) (cs.dropWhile isDigitB)
    (all_isDigit_takeWhile cs) (head?_dropWhile_isDigit cs) acc digits
  rwa [List.takeWhile_append_dropWhile] at h

/-! ### The toolchain helpers `lookahead` and `numSign` -/

/-- `lookahead p desc` consumes nothing: it succeeds when the next character satisfies `p` and
fails otherwise (including at the end of the input). -/
@[spec]
theorem lookahead_greedy (p : Char → Prop) [DecidablePred p] (desc : String) (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ Lean.Json.Parser.lookahead p desc
      ⦃post⟨fun _ it' => ⌜rest it' = cs ∧ ∃ c, cs.head? = some c ∧ p c⌝,
        fun _ it' => ⌜rest it' = cs ∧ ¬ ∃ c, cs.head? = some c ∧ p c⌝⟩⦄ := by
  unfold Lean.Json.Parser.lookahead
  mvcgen -trivial
  all_goals (mleave; simp_all [exists_eq_cons_iff_head?])

/-- `numSign` reads an optional minus sign. -/
@[spec]
theorem numSign_greedy (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ Lean.Json.Parser.numSign
      ⦃post⟨fun s it' => ⌜(cs.head? = some '-' ∧ s = -1 ∧ rest it' = cs.tail) ∨
              (cs.head? ≠ some '-' ∧ s = 1 ∧ rest it' = cs)⌝,
        fun _ it' => ⌜cs = [] ∧ rest it' = cs⌝⟩⦄ := by
  unfold Lean.Json.Parser.numSign
  mvcgen -trivial
  all_goals (mleave; simp_all [exists_eq_cons_iff_head?])

/-! ### The integer part -/

theorem IsDigit19.isDigit {c : Char} (h : IsDigit19 c) : IsDigit c :=
  ⟨Char.le_trans (by decide) h.1, h.2⟩

theorem digitsVal_eq (ds : List Char) : digitsVal ds = Nat.ofDigitChars 10 ds 0 := rfl

@[simp] theorem digitsVal_zero : digitsVal ['0'] = 0 := rfl

theorem eq_cons_tail_of_head? {α : Type} {l : List α} {a : α} (h : l.head? = some a) :
    l = a :: l.tail := by
  cases l <;> simp_all

/-- The greedy digit run starting at a `digit1-9` is an `int` production. -/
theorem intText_takeWhile {cs : List Char} {c : Char} (hc : cs.head? = some c)
    (h19 : IsDigit19 c) : IntText (cs.takeWhile isDigitB) := by
  cases cs with
  | nil => simp at hc
  | cons a as =>
    obtain rfl : a = c := by simpa using hc
    have ha : isDigitB a = true := by simp [IsDigit19.isDigit h19]
    rw [List.takeWhile_cons, ite_eq_left ha]
    exact IntText.nonzero h19 (fun x hx => all_isDigit_takeWhile as x hx)

/-- Soundness of `nat`: what it consumes is an `int` production denoting its result. -/
theorem nat_sound (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ nat
      ⦃⇓? n it' => ⌜∃ int, cs = int ++ rest it' ∧ IntText int ∧ n = digitsVal int⌝⦄ := by
  unfold nat natNonZero
  mvcgen -trivial
  all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?])
  · have h : cs = '0' :: cs.tail := eq_cons_tail_of_head? (a := '0') (by simp_all)
    exact ⟨['0'], by simpa using h, IntText.zero, rfl⟩
  · exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
      intText_takeWhile (c := ‹Char›) (by simp_all) (by simp_all [IsDigit19]), rfl⟩

/-- Completeness of `nat`: on an `int` production followed by a text that does not begin with a
digit, `nat` succeeds, consumes exactly the production and returns its value. -/
theorem nat_complete {int rest₀ : List Char} (h : IntText int)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => ⌜rest it = int ++ rest₀⌝⦄ nat
      ⦃⇓ n it' => ⌜rest it' = rest₀ ∧ n = digitsVal int⌝⦄ := by
  unfold nat natNonZero
  cases h with
  | zero =>
    mvcgen -trivial
    all_goals
      (mleave; intros
       simp_all [exists_eq_cons_iff_head?]
       try (exfalso; rename_i h1 h2; exact absurd h2.2.symm h1))
  | @nonzero d ds hd hds =>
    have hall : ∀ c ∈ d :: ds, IsDigit c := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact IsDigit19.isDigit hd
      · exact hds c hc
    have hsplit := digit_split_eq hall hrest₀
    have hd0 : ¬ d = '0' := by
      intro hdz
      exact absurd (hdz ▸ hd.1) (by decide)
    mvcgen -trivial
    all_goals
      (mleave; intros
       simp_all [exists_eq_cons_iff_head?, digitsVal, IsDigit19, hsplit.1, hsplit.2])

end LeanJsonVerif
