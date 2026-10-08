/-
# The number parser reads exactly the `number` productions

The number parser of `JsonLib.Json.Parser` is verified against
the relation `JsonGrammar.NumberText` of RFC 8259 §6 (RFC: Request for Comments, the series of the
IETF, the Internet Engineering Task Force, in which the JSON standard is published; JSON:
JavaScript Object Notation). The main results are

* `num_sound`: whenever `num` succeeds, the text it consumed is a `number` production within the
  implementation limits `implLimits`, and the decimal it denotes is *exactly*
  `⟨mantissa, exponent⟩` of the returned `JsonLib.JsonNumber` (equality, not `Decimal.Equiv`);
* `num_complete`: on a `number` production within the limits, followed by a text that begins with
  a delimiter (`JsonGrammar.Delimited`: nothing, whitespace, `,`, `]` or `}`), `num` succeeds,
  consumes exactly the production and returns exactly the denoted decimal.

The parser is exact because `numWithDecimals` computes `±(digits of int ++ frac)` with scale
`|frac|`, that is `Decimal.ofParts neg int frac 0`, and `exponent` applies
`JsonLib.JsonNumber.shiftr` (for `e-X`) or `JsonLib.JsonNumber.shiftl` (for `e+X`/`eX`), which are
precisely the two arms of `Decimal.ofParts` (`ofParts_applyExp`, `applyExp_shiftr`,
`applyExp_shiftl`); the truncated subtractions of `shiftl` match the case split
`exp.toNat ≤ |frac|` of `ofParts`. The two limit checks of the code (`d > USize.size` in
`numWithDecimals`, `n > USize.size` in the non-negative branch of `exponent`) are exactly the
hypotheses `hfracLimit` and `hexpLimit` of `NumberText.mk`.

The side condition `Delimited` is needed because the parser is greedy: `1` followed by `e5`
parses as `1e5`, and `12` followed by `3` as `123`.

Structure of the proofs. The digit runs `natCore`/`natCoreNumDigits` (declared with
`partial_fixpoint`) are specified by structural induction on the list of digits read, unfolding
one step with the equation lemma and passing the induction hypothesis to `mvcgen`
(`natCore_spec`); the registered `@[spec]` forms `natCore_greedy`/`natCoreNumDigits_greedy` state
the result for an arbitrary input through the greedy split `takeWhile`/`dropWhile`. The parser
helpers `lookahead` and `numSign` get registered specs with exact failure conditions
(`lookahead_greedy`, `numSign_greedy`). Every other function (`nat`, `natNumDigits`,
`natMaybeZero`, `numWithDecimals`, `exponent`, `num`) has a soundness triple (`_sound`, failure
part trivial, `⇓?`) and a completeness triple (`_complete`, no failure, `⇓`); they are not
registered and are passed to `mvcgen` explicitly, since a registered strongest form would have to
be inverted in the completeness proofs.
-/
module

public import JsonVerif.Parsec.Rest
public import JsonVerif.Json.Value
-- for the `#guard` checks, which run code at elaboration time
meta import Batteries
meta import JsonGrammar
meta import JsonLib
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace JsonVerif

open JsonGrammar JsonLib.Json.Parser Std.Do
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
    · simp only [h, ite_true]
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

/-! ### The parser helpers `lookahead` and `numSign` -/

/-- `lookahead p desc` consumes nothing: it succeeds when the next character satisfies `p` and
fails otherwise (including at the end of the input). -/
@[spec]
theorem lookahead_greedy (p : Char → Prop) [DecidablePred p] (desc : String) (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ JsonLib.Json.Parser.lookahead p desc
      ⦃post⟨fun _ it' => ⌜rest it' = cs ∧ ∃ c, cs.head? = some c ∧ p c⌝,
        fun _ it' => ⌜rest it' = cs ∧ ¬ ∃ c, cs.head? = some c ∧ p c⌝⟩⦄ := by
  unfold JsonLib.Json.Parser.lookahead
  mvcgen -trivial
  all_goals (mleave; simp_all [exists_eq_cons_iff_head?])

/-- `numSign` reads an optional minus sign. -/
@[spec]
theorem numSign_greedy (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ JsonLib.Json.Parser.numSign
      ⦃post⟨fun s it' => ⌜(cs.head? = some '-' ∧ s = -1 ∧ rest it' = cs.tail) ∨
              (cs.head? ≠ some '-' ∧ s = 1 ∧ rest it' = cs)⌝,
        fun _ it' => ⌜cs = [] ∧ rest it' = cs⌝⟩⦄ := by
  unfold JsonLib.Json.Parser.numSign
  mvcgen -trivial
  all_goals (mleave; simp_all [exists_eq_cons_iff_head?])

/-! ### The integer part -/

theorem IsDigit19.isDigit {c : Char} (h : IsDigit19 c) : IsDigit c :=
  ⟨Char.le_trans (by decide) h.1, h.2⟩

theorem digitsVal_eq (ds : List Char) : digitsVal ds = Nat.ofDigitChars 10 ds 0 := rfl

@[simp] theorem digitsVal_zero : digitsVal ['0'] = 0 := by rw [digitsVal_eq]; rfl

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

/-! ### Digit runs with a leading digit: the fraction and the exponent digits -/

theorem takeWhile_isDigit_ne_nil {cs : List Char} {c : Char} (hc : cs.head? = some c)
    (h : IsDigit c) : cs.takeWhile isDigitB ≠ [] := by
  cases cs with
  | nil => simp at hc
  | cons a as =>
    obtain rfl : a = c := by simpa using hc
    have ha : isDigitB a = true := by simp [h]
    rw [List.takeWhile_cons, ite_eq_left ha]
    simp

theorem takeWhile_isDigit_ne_nil' {cs : List Char} (h : ∃ c, cs.head? = some c ∧ IsDigit c) :
    cs.takeWhile isDigitB ≠ [] := by
  obtain ⟨c, hc, hd⟩ := h
  exact takeWhile_isDigit_ne_nil hc hd

/-- Soundness of `natNumDigits`: it reads a nonempty run of digits, returning its value and its
length. -/
theorem natNumDigits_sound (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ natNumDigits
      ⦃⇓? p it' => ⌜∃ ds, cs = ds ++ rest it' ∧ ds ≠ [] ∧ (∀ c ∈ ds, IsDigit c) ∧
        p = (digitsVal ds, ds.length)⌝⦄ := by
  unfold natNumDigits
  mvcgen -trivial
  all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?])
  exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
    takeWhile_isDigit_ne_nil' (by simp_all), all_isDigit_takeWhile cs, by simp [digitsVal]⟩

/-- Completeness of `natNumDigits`. -/
theorem natNumDigits_complete {ds rest₀ : List Char} (hne : ds ≠ [])
    (hds : ∀ c ∈ ds, IsDigit c) (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => ⌜rest it = ds ++ rest₀⌝⦄ natNumDigits
      ⦃⇓ p it' => ⌜rest it' = rest₀ ∧ p = (digitsVal ds, ds.length)⌝⦄ := by
  unfold natNumDigits
  have hsplit := digit_split_eq hds hrest₀
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds' => exact ⟨d, ds', rfl⟩
  have hd : IsDigit d := hds d (by simp)
  mvcgen -trivial
  all_goals
    (mleave; intros
     simp_all [exists_eq_cons_iff_head?, digitsVal, IsDigit, hsplit.1, hsplit.2])

/-- Soundness of `natMaybeZero`: it reads a nonempty run of digits. -/
theorem natMaybeZero_sound (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ natMaybeZero
      ⦃⇓? n it' => ⌜∃ ds, cs = ds ++ rest it' ∧ ds ≠ [] ∧ (∀ c ∈ ds, IsDigit c) ∧
        n = digitsVal ds⌝⦄ := by
  unfold natMaybeZero
  mvcgen -trivial
  all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?])
  exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
    takeWhile_isDigit_ne_nil' (by simp_all), all_isDigit_takeWhile cs, by simp [digitsVal]⟩

/-- Completeness of `natMaybeZero`. -/
theorem natMaybeZero_complete {ds rest₀ : List Char} (hne : ds ≠ [])
    (hds : ∀ c ∈ ds, IsDigit c) (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => ⌜rest it = ds ++ rest₀⌝⦄ natMaybeZero
      ⦃⇓ n it' => ⌜rest it' = rest₀ ∧ n = digitsVal ds⌝⦄ := by
  unfold natMaybeZero
  have hsplit := digit_split_eq hds hrest₀
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds' => exact ⟨d, ds', rfl⟩
  have hd : IsDigit d := hds d (by simp)
  mvcgen -trivial
  all_goals
    (mleave; intros
     simp_all [exists_eq_cons_iff_head?, digitsVal, IsDigit, hsplit.1, hsplit.2])

/-! ### The decimal denoted by the parts -/

theorem ofParts_zero (neg : Bool) (int frac : List Char) :
    Decimal.ofParts neg int frac 0 =
      ⟨if neg then -(digitsVal (int ++ frac) : Int) else (digitsVal (int ++ frac) : Int),
        frac.length⟩ := by
  unfold Decimal.ofParts
  simp

theorem ofParts_neg (neg : Bool) (int frac : List Char) (k : Nat) :
    Decimal.ofParts neg int frac (-(k : Int)) =
      ⟨(Decimal.ofParts neg int frac 0).mantissa,
        (Decimal.ofParts neg int frac 0).scale + k⟩ := by
  unfold Decimal.ofParts
  simp

theorem ofParts_pos (neg : Bool) (int frac : List Char) (k : Nat) :
    Decimal.ofParts neg int frac (k : Int) =
      ⟨(Decimal.ofParts neg int frac 0).mantissa * ((10 ^ (k - frac.length) : Nat) : Int),
        frac.length - k⟩ := by
  unfold Decimal.ofParts
  by_cases h : (k : Int) ≤ 0
  · have hk : k = 0 := by omega
    subst hk
    simp
  · simp only [h, ite_false, Int.toNat_natCast]
    by_cases h' : k ≤ frac.length
    · simp [h', Nat.sub_eq_zero_of_le h']
    · simp [h', Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le h'))]

theorem digitsVal_append (a b : List Char) :
    digitsVal (a ++ b) = 10 ^ b.length * digitsVal a + digitsVal b := by
  unfold digitsVal
  rw [Nat.ofDigitChars_append, Nat.ofDigitChars_eq_ofDigitChars_zero]

/-! ### `[ minus ] int [ frac ]` -/

set_option maxHeartbeats 1000000 in
theorem numWithDecimals_sound (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ numWithDecimals
      ⦃⇓? r it' => ⌜∃ (neg : Bool) (int fracPart frac : List Char),
          cs = (if neg then ['-'] else []) ++ int ++ fracPart ++ rest it' ∧
          IntText int ∧ ((fracPart = [] ∧ frac = []) ∨ FracText fracPart frac) ∧
          frac.length ≤ USize.size ∧
          (⟨r.mantissa, r.exponent⟩ : Decimal) = Decimal.ofParts neg int frac 0⌝⦄ := by
  unfold numWithDecimals
  mvcgen -trivial [nat_sound, natNumDigits_sound]
  all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?])
  · rename_i hsign hint _ _
    obtain ⟨hIT, hv⟩ := hint
    rcases hsign with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · exact Or.inr ⟨_, [], by rw [hr]; simpa using eq_cons_tail_of_head? hm, hIT, [],
        Or.inl ⟨rfl, rfl⟩, by simp, by simp [ofParts_zero, JsonLib.JsonNumber.fromInt]⟩
    · exact Or.inl ⟨_, [], by simp [hr], hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [ofParts_zero, JsonLib.JsonNumber.fromInt]⟩
  · rename_i hsign hint _ _ _ hpeek _ hlim hds
    obtain ⟨int, hi, hIT, rfl⟩ := hint
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := hds
    have h4 := eq_cons_tail_of_head? hpeek.2
    rw [hd] at h4
    rw [h4] at hi
    have hlim' : ds.length ≤ USize.size := by simpa using hlim
    rcases hsign with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · refine Or.inr ⟨int, '.' :: ds, ?_, hIT, ds, Or.inr ⟨rfl, hne, hdig⟩, hlim', ?_⟩
      · have hc : cs = '-' :: cs.tail := eq_cons_tail_of_head? hm
        rw [← hr, hi] at hc
        simpa using hc
      · simp [ofParts_zero, digitsVal_append, Int.mul_comm]
    · refine Or.inl ⟨int, '.' :: ds, ?_, hIT, ds, Or.inr ⟨rfl, hne, hdig⟩, hlim', ?_⟩
      · rw [← hr, hi]
        simp
      · simp [ofParts_zero, digitsVal_append, Int.mul_comm]
  · rename_i hsign hint _ _ _ hpeek
    obtain ⟨int, hi, hIT, rfl⟩ := hint
    rcases hsign with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · refine Or.inr ⟨int, [], ?_, hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [ofParts_zero, JsonLib.JsonNumber.fromInt]⟩
      rw [List.nil_append, ← hi, hr]
      simpa using eq_cons_tail_of_head? hm
    · refine Or.inl ⟨int, [], ?_, hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [ofParts_zero, JsonLib.JsonNumber.fromInt]⟩
      rw [List.nil_append, ← hi, hr]

theorem IntText.head_isDigit {int : List Char} (h : IntText int) :
    ∃ c, int.head? = some c ∧ IsDigit c := by
  cases h with
  | zero => exact ⟨'0', rfl, by decide⟩
  | nonzero hd _ => exact ⟨_, rfl, IsDigit19.isDigit hd⟩

set_option maxHeartbeats 1000000 in
theorem numWithDecimals_complete {neg : Bool} {int fracPart frac after : List Char}
    (hint : IntText int)
    (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
    (hlim : frac.length ≤ USize.size)
    (hafter : ∀ c, after.head? = some c → ¬ IsDigit c)
    (hafter' : after.head? ≠ some '.') :
    ⦃fun it => ⌜rest it = (if neg then ['-'] else []) ++ int ++ fracPart ++ after⌝⦄
      numWithDecimals
      ⦃⇓ r it' => ⌜rest it' = after ∧
          (⟨r.mantissa, r.exponent⟩ : Decimal) = Decimal.ofParts neg int frac 0⌝⦄ := by
  obtain ⟨c0, hc0, hc0d⟩ := IntText.head_isDigit hint
  have hc0' : c0 ≠ '-' := by intro h; rw [h] at hc0d; exact absurd hc0d (by decide)
  have hintne : int ≠ [] := by intro h; rw [h] at hc0; simp at hc0
  unfold numWithDecimals
  rcases hfrac with ⟨rfl, rfl⟩ | ⟨rfl, hne, hdig⟩
  · have hn := nat_complete hint hafter
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil] <;>
      mvcgen -trivial [hn] <;>
      (all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?]))
    all_goals
      first
        | omega
        | (exfalso; rename_i h1 h2; exact absurd h2.2.symm h1)
        | simp [ofParts_zero, JsonLib.JsonNumber.fromInt, digitsVal_append, Int.mul_comm]
  · have hdotrest : ∀ c, ('.' :: (frac ++ after)).head? = some c → ¬ IsDigit c := by
      intro c hc
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      decide
    have hn := nat_complete hint hdotrest
    have hf := natNumDigits_complete hne hdig hafter
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil] <;>
      mvcgen -trivial [hn, hf] <;>
      (all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?]))
    all_goals
      first
        | omega
        | (exfalso; rename_i h1 h2; exact absurd h2.2.symm h1)
        | simp [ofParts_zero, JsonLib.JsonNumber.fromInt, digitsVal_append, Int.mul_comm]

/-! ### The exponent part -/

/-- The effect of an exponent part of value `exp` on the decimal read so far. This is exactly
what `JsonLib.JsonNumber.shiftr` (for `exp ≤ 0`) and `JsonLib.JsonNumber.shiftl` (for `exp > 0`) do. -/
def applyExp (d : Decimal) (exp : Int) : Decimal :=
  if exp ≤ 0 then ⟨d.mantissa, d.scale + (-exp).toNat⟩
  else ⟨d.mantissa * ((10 ^ (exp.toNat - d.scale) : Nat) : Int), d.scale - exp.toNat⟩

theorem ofParts_applyExp (neg : Bool) (int frac : List Char) (exp : Int) :
    Decimal.ofParts neg int frac exp = applyExp (Decimal.ofParts neg int frac 0) exp := by
  have hscale : (Decimal.ofParts neg int frac 0).scale = frac.length := by rw [ofParts_zero]
  unfold applyExp
  rcases (by omega : exp ≤ 0 ∨ 0 < exp) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, exp = -(k : Int) := ⟨(-exp).toNat, by omega⟩
    rw [ofParts_neg, hscale]
    have hc : -(k : Int) ≤ 0 := by omega
    simp [hc]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, exp = (k : Int) := ⟨exp.toNat, by omega⟩
    rw [ofParts_pos, hscale]
    have hc : ¬ ((k : Int) ≤ 0) := by omega
    have hk : k ≠ 0 := by omega
    simp [hc, hk]

theorem applyExp_shiftr (v : JsonLib.JsonNumber) (n : Nat) :
    (⟨(v.shiftr n).mantissa, (v.shiftr n).exponent⟩ : Decimal) =
      applyExp ⟨v.mantissa, v.exponent⟩ (-(n : Int)) := by
  obtain ⟨m, e⟩ := v
  unfold applyExp JsonLib.JsonNumber.shiftr
  have hc : -(n : Int) ≤ 0 := by omega
  simp [hc]

theorem applyExp_shiftl (v : JsonLib.JsonNumber) (n : Nat) :
    (⟨(v.shiftl n).mantissa, (v.shiftl n).exponent⟩ : Decimal) =
      applyExp ⟨v.mantissa, v.exponent⟩ (n : Int) := by
  obtain ⟨m, e⟩ := v
  unfold applyExp JsonLib.JsonNumber.shiftl
  by_cases h : n = 0
  · subst h; simp
  · have hc : ¬ ((n : Int) ≤ 0) := by omega
    simp [hc, h]

theorem applyExp_zero (d : Decimal) : applyExp d 0 = d := by
  unfold applyExp
  simp

theorem eq_cons_cons_of_head? {α : Type} {l : List α} {a b : α} (h1 : l.head? = some a)
    (h2 : l[1]? = some b) : l = a :: b :: l.tail.tail := by
  cases l with
  | nil => simp at h1
  | cons x xs =>
    cases xs with
    | nil => simp at h2
    | cons y ys => simp_all

theorem usize_size_nonneg : (0 : Int) ≤ (2 : Int) ^ System.Platform.numBits :=
  Int.le_of_lt (Int.pow_pos (by decide))

set_option maxHeartbeats 1000000 in
/-- Soundness of `exponent value`: what it consumes is an `exp` production (or nothing), within
the limit, and the result is `value` shifted by the exponent. -/
theorem exponent_sound (value : JsonLib.JsonNumber) (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ exponent value
      ⦃⇓? r it' => ⌜∃ (expPart : List Char) (exp : Int),
          cs = expPart ++ rest it' ∧
          ((expPart = [] ∧ exp = 0) ∨ ExpText expPart exp) ∧
          (0 ≤ exp → exp.toNat ≤ USize.size) ∧
          (⟨r.mantissa, r.exponent⟩ : Decimal) = applyExp ⟨value.mantissa, value.exponent⟩ exp⌝⦄ := by
  unfold exponent
  mvcgen -trivial [natMaybeZero_sound]
  all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?])
  · exact Or.inl ⟨usize_size_nonneg, (applyExp_zero _).symm⟩
  · rename_i _ _ he hhead _ _ h1 _ hds
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := hds
    have hcs := eq_cons_cons_of_head? hhead.2 h1.2
    rw [hd] at hcs
    exact ⟨_ :: '-' :: ds, by simpa using hcs, _, Or.inr (ExpText.minus he hne hdig),
      fun _ => Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) usize_size_nonneg,
      applyExp_shiftr value _⟩
  · rename_i _ _ he hhead _ _ h1 _ hlim hds
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := hds
    have hcs := eq_cons_cons_of_head? hhead.2 h1.2
    rw [hd] at hcs
    exact ⟨_ :: '+' :: ds, by simpa using hcs, _, Or.inr (ExpText.plus he hne hdig),
      fun _ => by exact_mod_cast hlim, applyExp_shiftl value _⟩
  · rename_i _ _ he hhead _ _ _ _ hlim hds
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := hds
    have hcs := eq_cons_tail_of_head? hhead.2
    rw [hd] at hcs
    exact ⟨_ :: ds, by simpa using hcs, _, Or.inr (ExpText.plain he hne hdig),
      fun _ => by exact_mod_cast hlim, applyExp_shiftl value _⟩
  · exact Or.inl ⟨usize_size_nonneg, (applyExp_zero _).symm⟩

theorem IsDigit.ne_minus {c : Char} (h : IsDigit c) : c ≠ '-' := by
  intro hc; rw [hc] at h; exact absurd h (by decide)

theorem IsDigit.ne_plus {c : Char} (h : IsDigit c) : c ≠ '+' := by
  intro hc; rw [hc] at h; exact absurd h (by decide)

set_option maxHeartbeats 1000000 in
/-- Completeness of `exponent value`: on an `exp` production (or nothing) within the limit,
followed by a text that begins neither with a digit nor with `e`/`E`, `exponent` succeeds,
consumes exactly the production and shifts `value` by its exponent. -/
theorem exponent_complete (value : JsonLib.JsonNumber) {expPart after : List Char} {exp : Int}
    (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
    (hlim : 0 ≤ exp → exp.toNat ≤ USize.size)
    (hafter : ∀ c, after.head? = some c → ¬ IsDigit c ∧ c ≠ 'e' ∧ c ≠ 'E') :
    ⦃fun it => ⌜rest it = expPart ++ after⌝⦄ exponent value
      ⦃⇓ r it' => ⌜rest it' = after ∧
          (⟨r.mantissa, r.exponent⟩ : Decimal) = applyExp ⟨value.mantissa, value.exponent⟩ exp⌝⦄ := by
  have hafter' : ∀ c, after.head? = some c → ¬ IsDigit c := fun c hc => (hafter c hc).1
  unfold exponent
  rcases hexp with ⟨rfl, rfl⟩ | hE
  · mvcgen -trivial
    all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?, applyExp_zero])
    all_goals first | omega | (exfalso; simp_all [eq_comm])
  · cases hE with
    | @plain e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
        cases ds with
        | nil => exact absurd rfl hne
        | cons d ds' => exact ⟨d, ds', rfl⟩
      have hd : IsDigit d := hds d (by simp)
      have hlim' : digitsVal (d :: ds') ≤ USize.size := by simpa using hlim (by omega)
      have hdm := IsDigit.ne_minus hd
      have hdp := IsDigit.ne_plus hd
      rcases he with rfl | rfl <;> mvcgen -trivial [hn] <;>
        (all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?, applyExp_shiftl]))
      all_goals first | omega | (exfalso; simp_all [eq_comm])
    | @plus e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      have hlim' : digitsVal ds ≤ USize.size := by simpa using hlim (by omega)
      rcases he with rfl | rfl <;> mvcgen -trivial [hn] <;>
        (all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?, applyExp_shiftl]))
      all_goals first | omega | (exfalso; simp_all [eq_comm])
    | @minus e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      rcases he with rfl | rfl <;> mvcgen -trivial [hn] <;>
        (all_goals (mleave; intros; simp_all [exists_eq_cons_iff_head?, applyExp_shiftr]))
      all_goals first | omega | (exfalso; simp_all [eq_comm])

/-! ### `number = [ minus ] int [ frac ] [ exp ]` -/

/-- Soundness of `num`: what it consumes is a `number` production within the implementation
limits, denoting exactly the decimal `⟨mantissa, exponent⟩` returned. -/
theorem num_sound (cs : List Char) :
    ⦃fun it => ⌜rest it = cs⌝⦄ num
      ⦃⇓? n it' => ⌜∃ ns, cs = ns ++ rest it' ∧
        NumberText JsonVerif.implLimits ns ⟨n.mantissa, n.exponent⟩⌝⦄ := by
  unfold num
  mvcgen -trivial [numWithDecimals_sound, exponent_sound]
  all_goals (mleave; intros)
  rename_i h0 _ _ hw _ _ he
  obtain ⟨neg, int, fracPart, frac, hcs, hint, hfrac, hlim, hval⟩ := hw
  obtain ⟨expPart, exp, hcs', hexp, hlimE, hval'⟩ := he
  refine ⟨(if neg then ['-'] else []) ++ int ++ fracPart ++ expPart, ?_, ?_⟩
  · rw [← h0, hcs, hcs']
    simp only [List.append_assoc]
  · have hnt := NumberText.mk (L := JsonVerif.implLimits) neg int fracPart frac expPart exp
      hint hfrac hexp (Limits.within_some.2 hlim) (fun h => Limits.within_some.2 (hlimE h))
    rwa [hval', hval, ← ofParts_applyExp]

/-- A delimiter (`JsonGrammar.Delimited`) is not a digit, `.`, `e` or `E`. -/
theorem Delimited.head_not {rest₀ : List Char} (hd : Delimited rest₀) {c : Char}
    (hc : rest₀.head? = some c) : ¬ IsDigit c ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  rcases hd c hc with hw | rfl | rfl | rfl
  · simp only [IsWs] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  all_goals exact ⟨by decide, by decide, by decide, by decide⟩

/-- The text after `[ minus ] int [ frac ]`, that is, the exponent part followed by a delimited
text, begins neither with a digit nor with `.`. -/
theorem expPart_append_head {expPart rest₀ : List Char} {exp : Int}
    (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp) (hd : Delimited rest₀) :
    ∀ c, (expPart ++ rest₀).head? = some c → ¬ IsDigit c ∧ c ≠ '.' := by
  intro c hc
  rcases hexp with ⟨rfl, -⟩ | hE
  · exact ⟨(Delimited.head_not hd hc).1, (Delimited.head_not hd hc).2.1⟩
  · cases hE with
    | plain he _ _ | plus he _ _ | minus he _ _ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hc
      subst hc
      rcases he with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- Completeness of `num`: on a `number` production within the implementation limits followed
by a delimited text, `num` succeeds, consumes exactly the production and returns exactly the
denoted decimal. -/
theorem num_complete {ns rest₀ : List Char} {d : Decimal}
    (h : NumberText JsonVerif.implLimits ns d) (hd : Delimited rest₀) :
    ⦃fun it => ⌜rest it = ns ++ rest₀⌝⦄ num
      ⦃⇓ n it' => ⌜rest it' = rest₀ ∧ n.mantissa = d.mantissa ∧ n.exponent = d.scale⌝⦄ := by
  cases h with
  | mk neg int fracPart frac expPart exp hint hfrac hexp hfracLimit hexpLimit =>
    have hafterN : ∀ c, (expPart ++ rest₀).head? = some c → ¬ IsDigit c :=
      fun c hc => (expPart_append_head hexp hd c hc).1
    have hafterN' : (expPart ++ rest₀).head? ≠ some '.' :=
      fun hc => (expPart_append_head hexp hd _ hc).2 rfl
    have hafterE : ∀ c, rest₀.head? = some c → ¬ IsDigit c ∧ c ≠ 'e' ∧ c ≠ 'E' :=
      fun c hc => ⟨(Delimited.head_not hd hc).1, (Delimited.head_not hd hc).2.2⟩
    have hw := numWithDecimals_complete (neg := neg) hint hfrac (Limits.within_some.1 hfracLimit)
      hafterN hafterN'
    have he := fun v => exponent_complete v hexp (fun h => Limits.within_some.1 (hexpLimit h))
      hafterE
    unfold num
    mvcgen -trivial [hw, he]
    all_goals (mleave; intros)
    · rename_i h
      simpa only [List.append_assoc] using h
    · rename_i h
      exact h.1
    · rename_i h1 _ _ h2 h3
      refine ⟨h2, ?_⟩
      rw [h1.2, ← ofParts_applyExp] at h3
      exact ⟨congrArg Decimal.mantissa h3, congrArg Decimal.scale h3⟩

/-! ### Sanity checks

The parser and `Decimal.ofParts` agree on the samples, by evaluation. -/

/-- The mantissa and exponent computed by `num` on a string, if it succeeds. -/
private def evalNum (s : String) : Option (Int × Nat) :=
  match num.run s with
  | .ok n => some (n.mantissa, n.exponent)
  | .error _ => none

private def ofDecimal (d : Decimal) : Option (Int × Nat) := some (d.mantissa, d.scale)

#guard evalNum "-0" == some (0, 0)
#guard evalNum "-0" == ofDecimal (Decimal.ofParts true ['0'] [] 0)
#guard evalNum "1.500" == some (1500, 3)
#guard evalNum "1.500" == ofDecimal (Decimal.ofParts false ['1'] ['5', '0', '0'] 0)
#guard evalNum "1.5e1" == some (15, 0)
#guard evalNum "1.5e1" == ofDecimal (Decimal.ofParts false ['1'] ['5'] 1)
#guard evalNum "1.5e-1" == some (15, 2)
#guard evalNum "1.5e-1" == ofDecimal (Decimal.ofParts false ['1'] ['5'] (-1))
#guard evalNum "0.00123" == some (123, 5)
#guard evalNum "0.00123" == ofDecimal (Decimal.ofParts false ['0'] ['0', '0', '1', '2', '3'] 0)
#guard evalNum "1e+00003" == some (1000, 0)
#guard evalNum "1e+00003" == ofDecimal (Decimal.ofParts false ['1'] [] 3)
#guard evalNum "1.25e5" == some (125000, 0)
#guard evalNum "1.25e5" == ofDecimal (Decimal.ofParts false ['1'] ['2', '5'] 5)
#guard evalNum "01" == some (0, 0)
#guard evalNum "-" == none
#guard evalNum "1." == none
#guard evalNum "1e" == none

end JsonVerif
