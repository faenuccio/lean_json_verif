/-
# The number parser reads exactly the `number` productions

The number parser of `JsonLib.Json.Parser` is verified against
the relation `JsonSpec.NumberText` of RFC 8259 §6 (RFC: Request for Comments, the series of the
IETF, the Internet Engineering Task Force, in which the JSON standard is published; JSON:
JavaScript Object Notation). The main results are

* `num_exact`: whenever `num` succeeds, the text it consumed is a `number` production within the
  implementation limits `implNumberLimits`, and the `JsonLib.JsonNumber` returned is *exactly* the one that
  `numberOfParts` forms from the sign, the digits and the exponent of that text;
* `num_exact_complete`: on a `number` production within the limits, followed by a text that begins
  with a delimiter (`JsonSpec.Delimited`: nothing, whitespace, `,`, `]` or `}`), `num` succeeds,
  consumes exactly the production and returns exactly that number;
* `num_sound` and `num_complete`: the same in terms of `JsonSpec.NumberText`, that is, for the
  number denoted.

The first two say more than the last two. A `JsonLib.JsonNumber` is a pair of a mantissa and an
exponent, and several pairs denote one number: for `1.0` the parser returns `⟨10, 1⟩`, not `⟨1, 0⟩`.
The specification is not concerned with this difference, since `1.0` and `1` denote the same
`JsonSpec.Decimal`. `numberOfParts` records which pair is returned, and `toDecimal_numberOfParts`
proves that it denotes the number that the text denotes.

The parser returns this pair because `numWithDecimals` computes `±(digits of int ++ frac)` with
exponent `|frac|`, that is `numberOfParts neg int frac 0`, and `exponent` applies
`JsonLib.JsonNumber.shiftr` (for `e-X`) or `JsonLib.JsonNumber.shiftl` (for `e+X`/`eX`), which are
precisely the arms of `numberOfParts` (`numberOfParts_applyExp`, `applyExp_shiftr`,
`applyExp_shiftl`); the truncated subtractions of `shiftl` match the case split
`exp.toNat ≤ |frac|`. The two limit checks of the code (`d > USize.size` in
`numWithDecimals`, `n > maxExponent` in the non-negative branch of `exponent`) are exactly the
hypotheses `hfracLimit` and `hexpLimit` of `NumberPartsWithin.mk`.

The side condition `Delimited` is needed because the parser is greedy: `1` followed by `e5`
parses as `1e5`, and `12` followed by `3` as `123`.

Structure of the proofs. The digit runs `natCore`/`natCoreNumDigits` (declared with
`partial_fixpoint`) are specified by structural induction on the list of digits read, unfolding
one step with the equation lemma and passing the induction hypothesis to `vcgen`
(`natCore_spec`); the registered `@[spec]` forms `natCore_greedy`/`natCoreNumDigits_greedy` state
the result for an arbitrary input through the greedy split `takeWhile`/`dropWhile`. The parser
helpers `lookahead` and `numSign` get registered specs with exact failure conditions
(`lookahead_greedy`, `numSign_greedy`). Every other function (`nat`, `natNumDigits`,
`natMaybeZero`, `numWithDecimals`, `exponent`, `num`) has a soundness triple (`_sound`, failure
postcondition `fun _ _ => True`) and a completeness triple (`_complete`, failure postcondition
omitted, hence `⊥`: no failure); they are not registered and are passed to `vcgen` explicitly,
since a registered strongest form would have to be inverted in the completeness proofs. In a
branch that the hypotheses rule out, the call to such a function has no specification in scope;
`vcgen (errorOnMissingSpec := false)` leaves it in a verification condition, which the
contradictory hypotheses close.
-/
module

public import JsonLibVerif.Proofs.Parsec.Rest
public import JsonLibVerif.Proofs.Definitions
public import JsonLibVerif.Proofs.Limits
-- for the `#guard` checks, which run code at elaboration time
meta import JsonSpec.Checker.Decide
meta import JsonLib.Parser
meta import JsonLibVerif.Definitions
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib.Json.Parser Std.WP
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
      simp [this]
  | cons d ds ih =>
    have hd : isDigitB d = true := by simp [hds d (by simp)]
    have ih' := ih (fun c hc => hds c (List.mem_cons_of_mem _ hc))
    simp [hd, ih'.1, ih'.2]

/-! ### The digit runs -/

theorem natCore_spec (ds rest₀ : List Char) (hds : ∀ c ∈ ds, IsDigit c)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) (acc : Nat) :
    ⦃fun it => rest it = ds ++ rest₀⦄ natCore acc
      ⦃fun n it' => rest it' = rest₀ ∧ n = Nat.ofDigitChars 10 ds acc⦄ := by
  induction ds generalizing acc with
  | nil =>
    rw [natCore.eq_1]
    vcgen (errorOnMissingSpec := false)
    all_goals (simp_all)
  | cons d ds ih =>
    rw [natCore.eq_1]
    vcgen [ih]
    all_goals (simp_all (config := { zetaDelta := true }) [Nat.ofDigitChars_cons, digit_val_eq])

theorem natCoreNumDigits_spec (ds rest₀ : List Char) (hds : ∀ c ∈ ds, IsDigit c)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) (acc digits : Nat) :
    ⦃fun it => rest it = ds ++ rest₀⦄ natCoreNumDigits acc digits
      ⦃fun p it' => rest it' = rest₀ ∧ p = (Nat.ofDigitChars 10 ds acc, digits + ds.length)⦄ := by
  induction ds generalizing acc digits with
  | nil =>
    rw [natCoreNumDigits.eq_1]
    vcgen (errorOnMissingSpec := false)
    all_goals (simp_all)
  | cons d ds ih =>
    rw [natCoreNumDigits.eq_1]
    vcgen [ih]
    all_goals
      (simp_all (config := { zetaDelta := true }) [Nat.ofDigitChars_cons, digit_val_eq]; try omega)

/-- `natCore` reads the longest prefix of digits. -/
@[spec]
theorem natCore_greedy (cs : List Char) (acc : Nat) :
    ⦃fun it => rest it = cs⦄ natCore acc
      ⦃fun n it' => rest it' = cs.dropWhile isDigitB ∧
        n = Nat.ofDigitChars 10 (cs.takeWhile isDigitB) acc⦄ := by
  have h := natCore_spec (cs.takeWhile isDigitB) (cs.dropWhile isDigitB)
    (all_isDigit_takeWhile cs) (head?_dropWhile_isDigit cs) acc
  rwa [List.takeWhile_append_dropWhile] at h

/-- `natCoreNumDigits` reads the longest prefix of digits, counting them. -/
@[spec]
theorem natCoreNumDigits_greedy (cs : List Char) (acc digits : Nat) :
    ⦃fun it => rest it = cs⦄ natCoreNumDigits acc digits
      ⦃fun p it' => rest it' = cs.dropWhile isDigitB ∧
        p = (Nat.ofDigitChars 10 (cs.takeWhile isDigitB) acc,
          digits + (cs.takeWhile isDigitB).length)⦄ := by
  have h := natCoreNumDigits_spec (cs.takeWhile isDigitB) (cs.dropWhile isDigitB)
    (all_isDigit_takeWhile cs) (head?_dropWhile_isDigit cs) acc digits
  rwa [List.takeWhile_append_dropWhile] at h

/-! ### The parser helpers `lookahead` and `numSign` -/

/-- `lookahead p desc` consumes nothing: it succeeds when the next character satisfies `p` and
fails otherwise (including at the end of the input). -/
@[spec]
theorem lookahead_greedy (p : Char → Prop) [DecidablePred p] (desc : String) (cs : List Char) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.lookahead p desc
      ⦃fun _ it' => rest it' = cs ∧ ∃ c, cs.head? = some c ∧ p c;
        fun _ it' => rest it' = cs ∧ ¬ ∃ c, cs.head? = some c ∧ p c⦄ := by
  unfold JsonLib.Json.Parser.lookahead
  vcgen
  all_goals (simp_all)

/-- `numSign` reads an optional minus sign. -/
@[spec]
theorem numSign_greedy (cs : List Char) :
    ⦃fun it => rest it = cs⦄ JsonLib.Json.Parser.numSign
      ⦃fun s it' => (cs.head? = some '-' ∧ s = -1 ∧ rest it' = cs.tail) ∨
              (cs.head? ≠ some '-' ∧ s = 1 ∧ rest it' = cs);
                fun _ it' => cs = [] ∧ rest it' = cs⦄ := by
  unfold JsonLib.Json.Parser.numSign
  vcgen
  all_goals (simp_all)

/-! ### The integer part -/

theorem IsDigit19.isDigit {c : Char} (h : IsDigit19 c) : IsDigit c :=
  ⟨Char.le_trans (by decide) h.1, h.2⟩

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
    ⦃fun it => rest it = cs⦄ nat
      ⦃fun n it' => ∃ int, cs = int ++ rest it' ∧ IntText int ∧ n = digitsVal int;
        fun _ _ => True⦄ := by
  unfold nat natNonZero
  vcgen
  all_goals (intros; simp_all)
  · have h : cs = '0' :: cs.tail := eq_cons_tail_of_head? (a := '0') (by simp_all)
    exact ⟨['0'], by simpa using h, IntText.zero, rfl⟩
  · exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
      intText_takeWhile (c := ‹Char›) (by simp_all) (by simp_all [IsDigit19]),
      (digitsVal_eq_ofDigitChars _).symm⟩

/-- Completeness of `nat`: on an `int` production followed by a text that does not begin with a
digit, `nat` succeeds, consumes exactly the production and returns its value. -/
theorem nat_complete {int rest₀ : List Char} (h : IntText int)
    (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => rest it = int ++ rest₀⦄ nat
      ⦃fun n it' => rest it' = rest₀ ∧ n = digitsVal int⦄ := by
  unfold nat natNonZero
  cases h with
  | zero =>
    vcgen
    all_goals (intros; simp_all)
    -- `nat` reads `0`, so the test `c = '0'` succeeds: the other branch is impossible
    all_goals exact absurd ‹_ ∧ '0' = c›.2.symm ‹¬c = '0'›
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
    vcgen
    all_goals
      (intros
       try simp only [Bool.and_eq_true, decide_eq_true_eq, isDigit19_fold] at *
       simp_all [digitsVal_eq_ofDigitChars])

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
    ⦃fun it => rest it = cs⦄ natNumDigits
      ⦃fun p it' => ∃ ds, cs = ds ++ rest it' ∧ ds ≠ [] ∧ (∀ c ∈ ds, IsDigit c) ∧
        p = (digitsVal ds, ds.length); fun _ _ => True⦄ := by
  unfold natNumDigits
  vcgen
  all_goals (intros; simp_all)
  exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
    takeWhile_isDigit_ne_nil' (by simp_all), all_isDigit_takeWhile cs, by simp [digitsVal_eq_ofDigitChars]⟩

/-- Completeness of `natNumDigits`. -/
theorem natNumDigits_complete {ds rest₀ : List Char} (hne : ds ≠ [])
    (hds : ∀ c ∈ ds, IsDigit c) (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => rest it = ds ++ rest₀⦄ natNumDigits
      ⦃fun p it' => rest it' = rest₀ ∧ p = (digitsVal ds, ds.length)⦄ := by
  unfold natNumDigits
  have hsplit := digit_split_eq hds hrest₀
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds' => exact ⟨d, ds', rfl⟩
  have hd : IsDigit d := hds d (by simp)
  vcgen
  all_goals
    (intros
     simp_all [digitsVal_eq_ofDigitChars, IsDigit])

/-- Soundness of `natMaybeZero`: it reads a nonempty run of digits. -/
theorem natMaybeZero_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ natMaybeZero
      ⦃fun n it' => ∃ ds, cs = ds ++ rest it' ∧ ds ≠ [] ∧ (∀ c ∈ ds, IsDigit c) ∧
        n = digitsVal ds; fun _ _ => True⦄ := by
  unfold natMaybeZero
  vcgen
  all_goals (intros; simp_all)
  exact ⟨cs.takeWhile isDigitB, List.takeWhile_append_dropWhile.symm,
    takeWhile_isDigit_ne_nil' (by simp_all), all_isDigit_takeWhile cs, by simp [digitsVal_eq_ofDigitChars]⟩

/-- Completeness of `natMaybeZero`. -/
theorem natMaybeZero_complete {ds rest₀ : List Char} (hne : ds ≠ [])
    (hds : ∀ c ∈ ds, IsDigit c) (hrest₀ : ∀ c, rest₀.head? = some c → ¬ IsDigit c) :
    ⦃fun it => rest it = ds ++ rest₀⦄ natMaybeZero
      ⦃fun n it' => rest it' = rest₀ ∧ n = digitsVal ds⦄ := by
  unfold natMaybeZero
  have hsplit := digit_split_eq hds hrest₀
  obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d ds' => exact ⟨d, ds', rfl⟩
  have hd : IsDigit d := hds d (by simp)
  vcgen
  all_goals
    (intros
     simp_all [digitsVal_eq_ofDigitChars, IsDigit])

/-! ### The number returned, in terms of the parts of the text -/

/-- The text `ns` is a `number` production within the limits `L`, with the minus sign `neg`, the
integer digits `int`, the fraction digits `frac` (`[]` if there is no fraction) and the signed
exponent `exp` (`0` if there is none). It is the part of `JsonSpec.NumberText` that concerns the
text (`numberText_iff`), and the same as `JsonSpec.NumberParts` together with the limits
(`numberPartsWithin_iff`). -/
inductive NumberPartsWithin (L : NumberLimits) : List Char → Bool → List Char → List Char → Int → Prop
  | mk (neg : Bool) (int fracPart frac expPart : List Char) (exp : Int)
      (hint : IntText int)
      (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
      (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
      (hfracLimit : Limits.within L.maxFrac frac.length)
      (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat) :
      NumberPartsWithin L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart) neg int frac exp

theorem numberPartsWithin_iff {L : NumberLimits} {n : List Char} {neg : Bool} {int frac : List Char} {exp : Int} :
    NumberPartsWithin L n neg int frac exp ↔ NumberParts n neg int frac exp ∧
      Limits.within L.maxFrac frac.length ∧ (0 ≤ exp → Limits.within L.maxExp exp.toNat) := by
  simp only [NumberParts, Rfc8259.matches_int_iff, Rfc8259.matches_frac_iff, Rfc8259.matches_exp_iff]
  constructor
  · rintro ⟨_, _, fracPart, _, expPart, _, hint, hfrac, hexp, h₁, h₂⟩
    exact ⟨⟨fracPart, expPart, rfl, ⟨_, hint, rfl⟩, hfrac.imp id fun h => ⟨h.1, _, _, h, rfl⟩, hexp⟩, h₁, h₂⟩
  · rintro ⟨⟨fracPart, expPart, rfl, ⟨_, hint, _⟩, hfrac, hexp⟩, h₁, h₂⟩
    refine ⟨neg, int, fracPart, frac, expPart, exp, hint, hfrac.imp id fun ⟨e, _, ds, h, _⟩ => ?_, hexp, h₁, h₂⟩
    obtain rfl := (List.cons.inj (h.1.symm.trans e)).2
    exact h

theorem numberText_iff {L : NumberLimits} {ns : List Char} {d : Decimal} :
    NumberText L ns d ↔ ∃ neg int frac exp, NumberPartsWithin L ns neg int frac exp ∧
      d = Decimal.ofParts neg int frac exp := by
  constructor
  · rintro ⟨neg, int, fracPart, frac, expPart, exp, d, h₁, h₂, h₃, h₄, h₅, hvalue⟩
    exact ⟨neg, int, frac, exp, ⟨neg, int, fracPart, frac, expPart, exp, h₁, h₂, h₃, h₄, h₅⟩,
      Decimal.eq_ofParts_iff.mpr hvalue⟩
  · rintro ⟨_, _, _, _, ⟨neg, int, fracPart, frac, expPart, exp, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩
    exact .ofParts _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅

/-- The number that `numberOfParts` makes of the digits is `digitsVal`, by which the proofs speak of it. -/
theorem ofDigits_eq_digitsVal (ds : List Char) :
    Rfc8259.ofDigits 10 (ds.map fun c => c.toNat - 0x30) = digitsVal ds := Rfc8259.ofDigits_map ds

/-- The number returned denotes what the text denotes. -/
theorem toDecimal_numberOfParts (neg : Bool) (int frac : List Char) (exp : Int) :
    (numberOfParts neg int frac exp).toDecimal = Decimal.ofParts neg int frac exp := by
  unfold numberOfParts Decimal.ofParts JsonLib.JsonNumber.toDecimal
  simp only [ofDigits_eq_digitsVal]
  split
  · congr 1
    simp only
    omega
  · split
    · congr 1
      simp only
      omega
    · rw [Decimal.normalize_mul_ten_pow]
      congr 1
      simp only
      omega

theorem numberOfParts_zero (neg : Bool) (int frac : List Char) :
    numberOfParts neg int frac 0 =
      ⟨if neg then -(digitsVal (int ++ frac) : Int) else (digitsVal (int ++ frac) : Int),
        frac.length⟩ := by
  unfold numberOfParts
  rw [ofDigits_eq_digitsVal]
  simp

theorem numberOfParts_neg (neg : Bool) (int frac : List Char) (k : Nat) :
    numberOfParts neg int frac (-(k : Int)) =
      ⟨(numberOfParts neg int frac 0).mantissa,
        (numberOfParts neg int frac 0).exponent + k⟩ := by
  unfold numberOfParts
  simp

theorem numberOfParts_pos (neg : Bool) (int frac : List Char) (k : Nat) :
    numberOfParts neg int frac (k : Int) =
      ⟨(numberOfParts neg int frac 0).mantissa * ((10 ^ (k - frac.length) : Nat) : Int),
        frac.length - k⟩ := by
  unfold numberOfParts
  by_cases h : (k : Int) ≤ 0
  · have hk : k = 0 := by omega
    subst hk
    simp
  · simp only [h, ite_false, Int.toNat_natCast]
    by_cases h' : k ≤ frac.length
    · simp [h', Nat.sub_eq_zero_of_le h']
    · simp [h', Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_le h'))]

/-! ### `[ minus ] int [ frac ]` -/

theorem numWithDecimals_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ numWithDecimals
      ⦃fun r it' => ∃ (neg : Bool) (int fracPart frac : List Char),
          cs = (if neg then ['-'] else []) ++ int ++ fracPart ++ rest it' ∧
          IntText int ∧ ((fracPart = [] ∧ frac = []) ∨ FracText fracPart frac) ∧
          frac.length ≤ USize.size ∧
          r = numberOfParts neg int frac 0;
            fun _ _ => True⦄ := by
  unfold numWithDecimals
  vcgen [nat_sound, natNumDigits_sound]
  all_goals (intros; simp_all)
  · obtain ⟨hIT, -⟩ := ‹IntText _ ∧ _›
    rcases ‹(cs.head? = some '-' ∧ _) ∨ _› with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · exact Or.inr ⟨_, [], by rw [hr]; simpa using eq_cons_tail_of_head? hm, hIT, [],
        Or.inl ⟨rfl, rfl⟩, by simp, by simp [numberOfParts_zero, JsonLib.JsonNumber.fromInt]⟩
    · exact Or.inl ⟨_, [], by simp [hr], hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [numberOfParts_zero, JsonLib.JsonNumber.fromInt]⟩
  · obtain ⟨int, hi, hIT, rfl⟩ := ‹∃ int, _ = int ++ _ ∧ IntText int ∧ _›
    obtain ⟨ds, hd, hne, hdig, rfl, rfl⟩ := ‹∃ ds, _ = ds ++ _ ∧ ¬ds = [] ∧ _›
    have h4 := eq_cons_tail_of_head? ‹_ ∧ (_ : List Char).head? = some '.'›.2
    rw [hd] at h4
    rw [h4] at hi
    have hlim' : ds.length ≤ USize.size := by simpa using ‹_ ≤ 2 ^ System.Platform.numBits›
    rcases ‹(cs.head? = some '-' ∧ _) ∨ _› with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · refine Or.inr ⟨int, '.' :: ds, ?_, hIT, ds, Or.inr ⟨rfl, hne, hdig⟩, hlim', ?_⟩
      · have hc : cs = '-' :: cs.tail := eq_cons_tail_of_head? hm
        rw [← hr, hi] at hc
        simpa using hc
      · simp [mantissa', numberOfParts_zero, digitsVal_append]
    · refine Or.inl ⟨int, '.' :: ds, ?_, hIT, ds, Or.inr ⟨rfl, hne, hdig⟩, hlim', ?_⟩
      · rw [← hr, hi]
        simp
      · simp [mantissa', numberOfParts_zero, digitsVal_append]
  · obtain ⟨int, hi, hIT, rfl⟩ := ‹∃ int, _ = int ++ _ ∧ IntText int ∧ _›
    rcases ‹(cs.head? = some '-' ∧ _) ∨ _› with ⟨hm, rfl, hr⟩ | ⟨hm, rfl, hr⟩
    · refine Or.inr ⟨int, [], ?_, hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [numberOfParts_zero, JsonLib.JsonNumber.fromInt]⟩
      rw [List.nil_append, ← hi, hr]
      simpa using eq_cons_tail_of_head? hm
    · refine Or.inl ⟨int, [], ?_, hIT, [], Or.inl ⟨rfl, rfl⟩, by simp,
        by simp [numberOfParts_zero, JsonLib.JsonNumber.fromInt]⟩
      rw [List.nil_append, ← hi, hr]

theorem IntText.head_isDigit {int : List Char} (h : IntText int) :
    ∃ c, int.head? = some c ∧ IsDigit c := by
  cases h with
  | zero => exact ⟨'0', rfl, by decide⟩
  | nonzero hd _ => exact ⟨_, rfl, IsDigit19.isDigit hd⟩

theorem numWithDecimals_complete {neg : Bool} {int fracPart frac after : List Char}
    (hint : IntText int)
    (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
    (hlim : frac.length ≤ USize.size)
    (hafter : ∀ c, after.head? = some c → ¬ IsDigit c)
    (hafter' : after.head? ≠ some '.') :
    ⦃fun it => rest it = (if neg then ['-'] else []) ++ int ++ fracPart ++ after⦄
      numWithDecimals
      ⦃fun r it' => rest it' = after ∧
          r = numberOfParts neg int frac 0⦄ := by
  obtain ⟨c0, hc0, hc0d⟩ := IntText.head_isDigit hint
  have hc0' : c0 ≠ '-' := by intro h; rw [h] at hc0d; exact absurd hc0d (by decide)
  have hintne : int ≠ [] := by intro h; rw [h] at hc0; simp at hc0
  unfold numWithDecimals
  rcases hfrac with ⟨rfl, rfl⟩ | ⟨rfl, hne, hdig⟩
  · have hn := nat_complete hint hafter
    -- Here and below, `clear` removes what has been used: `simp_all` would try these hypotheses in every goal again.
    clear hafter
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil] <;>
      vcgen (errorOnMissingSpec := false) [hn] <;>
      (all_goals (intros; simp_all))
    all_goals simp [numberOfParts_zero, JsonLib.JsonNumber.fromInt]
  · have hdotrest : ∀ c, ('.' :: (frac ++ after)).head? = some c → ¬ IsDigit c := by
      intro c hc
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      decide
    have hn := nat_complete hint hdotrest
    have hf := natNumDigits_complete hne hdig hafter
    clear hafter hdotrest hdig
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] <;>
      vcgen [hn, hf] <;>
      (all_goals (intros; simp_all))
    all_goals
      first
        | omega
        -- the fraction begins with `.`, so the other branch of the test `c = '.'` is impossible
        | exact absurd ‹_ ∧ '.' = c›.2.symm ‹¬c = '.'›
        | simp [numberOfParts_zero, digitsVal_append]

/-! ### The exponent part -/

/-- The effect of an exponent part of value `exp` on the number read so far. This is exactly
what `JsonLib.JsonNumber.shiftr` (for `exp ≤ 0`) and `JsonLib.JsonNumber.shiftl` (for `exp > 0`) do. -/
def applyExp (d : JsonLib.JsonNumber) (exp : Int) : JsonLib.JsonNumber :=
  if exp ≤ 0 then ⟨d.mantissa, d.exponent + (-exp).toNat⟩
  else ⟨d.mantissa * ((10 ^ (exp.toNat - d.exponent) : Nat) : Int), d.exponent - exp.toNat⟩

theorem numberOfParts_applyExp (neg : Bool) (int frac : List Char) (exp : Int) :
    numberOfParts neg int frac exp = applyExp (numberOfParts neg int frac 0) exp := by
  have hexponent : (numberOfParts neg int frac 0).exponent = frac.length := by rw [numberOfParts_zero]
  unfold applyExp
  rcases (by omega : exp ≤ 0 ∨ 0 < exp) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, exp = -(k : Int) := ⟨(-exp).toNat, by omega⟩
    rw [numberOfParts_neg, hexponent]
    have hc : -(k : Int) ≤ 0 := by omega
    simp [hc]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, exp = (k : Int) := ⟨exp.toNat, by omega⟩
    rw [numberOfParts_pos, hexponent]
    have hc : ¬ ((k : Int) ≤ 0) := by omega
    have hk : k ≠ 0 := by omega
    simp [hk]

theorem applyExp_shiftr (v : JsonLib.JsonNumber) (n : Nat) :
    v.shiftr n =
      applyExp v (-(n : Int)) := by
  obtain ⟨m, e⟩ := v
  unfold applyExp JsonLib.JsonNumber.shiftr
  have hc : -(n : Int) ≤ 0 := by omega
  simp [hc]

theorem applyExp_shiftl (v : JsonLib.JsonNumber) (n : Nat) :
    v.shiftl n =
      applyExp v (n : Int) := by
  obtain ⟨m, e⟩ := v
  unfold applyExp JsonLib.JsonNumber.shiftl
  by_cases h : n = 0
  · subst h; simp
  · have hc : ¬ ((n : Int) ≤ 0) := by omega
    simp [h]

theorem applyExp_zero (d : JsonLib.JsonNumber) : applyExp d 0 = d := by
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

/-- Soundness of `exponent value`: what it consumes is an `exp` production (or nothing), within
the limit, and the result is `value` shifted by the exponent. -/
theorem exponent_sound (value : JsonLib.JsonNumber) (cs : List Char) :
    ⦃fun it => rest it = cs⦄ exponent value
      ⦃fun r it' => ∃ (expPart : List Char) (exp : Int),
          cs = expPart ++ rest it' ∧
          ((expPart = [] ∧ exp = 0) ∨ ExpText expPart exp) ∧
          (0 ≤ exp → exp.toNat ≤ JsonLib.JsonNumber.maxExponent) ∧
          r = applyExp value exp;
            fun _ _ => True⦄ := by
  unfold exponent
  vcgen [natMaybeZero_sound]
  all_goals (intros; simp_all)
  · exact Or.inl (applyExp_zero _).symm
  · have he := ‹_ = 'e' ∨ _ = 'E'›
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := ‹∃ ds, _ = ds ++ _ ∧ _›
    have hcs := eq_cons_cons_of_head? ‹_ ∧ cs.head? = some _›.2 ‹_ ∧ cs[1]? = some '-'›.2
    rw [hd] at hcs
    exact ⟨_ :: '-' :: ds, by simpa using hcs, _, Or.inr (ExpText.minus he hne hdig),
      fun _ => Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg _),
      applyExp_shiftr value _⟩
  · have he := ‹_ = 'e' ∨ _ = 'E'›
    have hlim := ‹_ ≤ JsonLib.JsonNumber.maxExponent›
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := ‹∃ ds, _ = ds ++ _ ∧ _›
    have hcs := eq_cons_cons_of_head? ‹_ ∧ cs.head? = some _›.2 ‹_ ∧ cs[1]? = some '+'›.2
    rw [hd] at hcs
    exact ⟨_ :: '+' :: ds, by simpa using hcs, _, Or.inr (ExpText.plus he hne hdig),
      fun _ => by exact_mod_cast hlim, applyExp_shiftl value _⟩
  · have he := ‹_ = 'e' ∨ _ = 'E'›
    have hlim := ‹_ ≤ JsonLib.JsonNumber.maxExponent›
    obtain ⟨ds, hd, hne, hdig, rfl⟩ := ‹∃ ds, _ = ds ++ _ ∧ _›
    have hcs := eq_cons_tail_of_head? ‹_ ∧ cs.head? = some _›.2
    rw [hd] at hcs
    exact ⟨_ :: ds, by simpa using hcs, _, Or.inr (ExpText.plain he hne hdig),
      fun _ => by exact_mod_cast hlim, applyExp_shiftl value _⟩
  · exact Or.inl (applyExp_zero _).symm

theorem IsDigit.ne_minus {c : Char} (h : IsDigit c) : c ≠ '-' := by
  intro hc; rw [hc] at h; exact absurd h (by decide)

theorem IsDigit.ne_plus {c : Char} (h : IsDigit c) : c ≠ '+' := by
  intro hc; rw [hc] at h; exact absurd h (by decide)

/-- Completeness of `exponent value`: on an `exp` production (or nothing) within the limit,
followed by a text that begins neither with a digit nor with `e`/`E`, `exponent` succeeds,
consumes exactly the production and shifts `value` by its exponent. -/
theorem exponent_complete (value : JsonLib.JsonNumber) {expPart after : List Char} {exp : Int}
    (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
    (hlim : 0 ≤ exp → exp.toNat ≤ JsonLib.JsonNumber.maxExponent)
    (hafter : ∀ c, after.head? = some c → ¬ IsDigit c ∧ c ≠ 'e' ∧ c ≠ 'E') :
    ⦃fun it => rest it = expPart ++ after⦄ exponent value
      ⦃fun r it' => rest it' = after ∧
          r =
            applyExp value exp⦄ := by
  have hafter' : ∀ c, after.head? = some c → ¬ IsDigit c := fun c hc => (hafter c hc).1
  unfold exponent
  rcases hexp with ⟨rfl, rfl⟩ | hE
  · vcgen (errorOnMissingSpec := false)
    all_goals (intros; simp_all [applyExp_zero])
  · cases hE with
    | @plain e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      obtain ⟨d, ds', rfl⟩ : ∃ d ds', ds = d :: ds' := by
        cases ds with
        | nil => exact absurd rfl hne
        | cons d ds' => exact ⟨d, ds', rfl⟩
      have hd : IsDigit d := hds d (by simp)
      have hlim' : digitsVal (d :: ds') ≤ JsonLib.JsonNumber.maxExponent := by simpa using hlim (by omega)
      have hdm := IsDigit.ne_minus hd
      have hdp := IsDigit.ne_plus hd
      clear hafter hafter' hlim hds
      vcgen [hn]
      all_goals (intros; simp_all [applyExp_shiftl])
      all_goals first | omega | (exfalso; simp_all [eq_comm])
    | @plus e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      have hlim' : digitsVal ds ≤ JsonLib.JsonNumber.maxExponent := by simpa using hlim (by omega)
      clear hafter hafter' hlim hds
      vcgen [hn]
      all_goals (intros; simp_all [applyExp_shiftl])
      all_goals first | omega | (exfalso; simp_all [eq_comm])
    | @minus e ds he hne hds =>
      have hn := natMaybeZero_complete hne hds hafter'
      clear hafter hafter' hlim hds
      vcgen [hn]
      all_goals (intros; simp_all [applyExp_shiftr])
      all_goals first | omega | (exfalso; simp_all [eq_comm])

/-! ### `number = [ minus ] int [ frac ] [ exp ]` -/

/-- **The number returned by the parser**, exactly: what `num` consumes is a `number` production
within the implementation limits, and the mantissa and exponent returned are those that
`numberOfParts` forms from its parts. -/
theorem num_exact (cs : List Char) :
    ⦃fun it => rest it = cs⦄ num
      ⦃fun n it' => ∃ (ns : List Char) (neg : Bool) (int frac : List Char) (exp : Int),
        cs = ns ++ rest it' ∧
        NumberPartsWithin Verif.implNumberLimits ns neg int frac exp ∧ n = numberOfParts neg int frac exp;
        fun _ _ => True⦄ := by
  unfold num
  vcgen [numWithDecimals_sound, exponent_sound]
  all_goals (intros)
  have h0 := ‹rest _ = cs›
  obtain ⟨neg, int, fracPart, frac, hcs, hint, hfrac, hlim, hval⟩ :=
    ‹∃ (neg : Bool) (int fracPart frac : List Char), _›
  obtain ⟨expPart, exp, hcs', hexp, hlimE, hval'⟩ := ‹∃ (expPart : List Char) (exp : Int), _›
  refine ⟨(if neg then ['-'] else []) ++ int ++ fracPart ++ expPart, neg, int, frac, exp, ?_,
    ⟨neg, int, fracPart, frac, expPart, exp, hint, hfrac, hexp, Limits.within_some.2 hlim,
      fun h => Limits.within_some.2 (hlimE h)⟩, ?_⟩
  · rw [← h0, hcs, hcs']
    simp only [List.append_assoc]
  · rw [hval', hval, ← numberOfParts_applyExp]

/-- Soundness of `num`: what it consumes is a `number` production within the implementation
limits, denoting the number returned. -/
theorem num_sound (cs : List Char) :
    ⦃fun it => rest it = cs⦄ num
      ⦃fun n it' => ∃ ns, cs = ns ++ rest it' ∧ NumberText Verif.implNumberLimits ns n.toDecimal;
        fun _ _ => True⦄ := by
  vcgen [num_exact]
  all_goals (intros)
  · obtain ⟨ns, neg, int, frac, exp, hcs, hparts, rfl⟩ :=
      ‹∃ (ns : List Char) (neg : Bool) (int frac : List Char) (exp : Int), _›
    rw [‹rest _ = cs›] at hcs
    exact ⟨ns, hcs, numberText_iff.mpr ⟨_, _, _, _, hparts, toDecimal_numberOfParts ..⟩⟩

/-- A delimiter (`JsonSpec.Delimited`) is not a digit, `.`, `e` or `E`. -/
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
by a delimited text, `num` succeeds, consumes exactly the production and returns exactly the number
that `numberOfParts` forms from its parts. -/
theorem num_exact_complete {ns rest₀ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (h : NumberPartsWithin Verif.implNumberLimits ns neg int frac exp) (hd : Delimited rest₀) :
    ⦃fun it => rest it = ns ++ rest₀⦄ num
      ⦃fun n it' => rest it' = rest₀ ∧ n = numberOfParts neg int frac exp⦄ := by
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
    vcgen [hw, he]
    all_goals (intros)
    · have h := ‹rest _ = _›
      simpa only [List.append_assoc] using h
    · exact (numberOfParts_applyExp ..).symm

/-- Completeness of `num` in terms of the number denoted. -/
theorem num_complete {ns rest₀ : List Char} {d : Decimal}
    (h : NumberText Verif.implNumberLimits ns d) (hd : Delimited rest₀) :
    ⦃fun it => rest it = ns ++ rest₀⦄ num
      ⦃fun n it' => rest it' = rest₀ ∧ n.toDecimal = d⦄ := by
  obtain ⟨neg, int, frac, exp, hparts, rfl⟩ := numberText_iff.mp h
  have hnum := num_exact_complete hparts hd
  vcgen [hnum]
  all_goals (intros; simp_all [toDecimal_numberOfParts])

/-! ### Sanity checks

The parser and `numberOfParts` agree on the samples, by evaluation. -/

/-- The mantissa and exponent computed by `num` on a string, if it succeeds. -/
private def evalNum (s : String) : Option (Int × Nat) :=
  match num.run s with
  | .ok n => some (n.mantissa, n.exponent)
  | .error _ => none

private def ofNumber (n : JsonLib.JsonNumber) : Option (Int × Nat) := some (n.mantissa, n.exponent)

#guard evalNum "-0" == some (0, 0)
#guard evalNum "-0" == ofNumber (numberOfParts true ['0'] [] 0)
#guard evalNum "1.500" == some (1500, 3)
#guard evalNum "1.500" == ofNumber (numberOfParts false ['1'] ['5', '0', '0'] 0)
#guard evalNum "1.5e1" == some (15, 0)
#guard evalNum "1.5e1" == ofNumber (numberOfParts false ['1'] ['5'] 1)
#guard evalNum "1.5e-1" == some (15, 2)
#guard evalNum "1.5e-1" == ofNumber (numberOfParts false ['1'] ['5'] (-1))
#guard evalNum "0.00123" == some (123, 5)
#guard evalNum "0.00123" == ofNumber (numberOfParts false ['0'] ['0', '0', '1', '2', '3'] 0)
#guard evalNum "1e+00003" == some (1000, 0)
#guard evalNum "1e+00003" == ofNumber (numberOfParts false ['1'] [] 3)
#guard evalNum "1.25e5" == some (125000, 0)
#guard evalNum "1.25e5" == ofNumber (numberOfParts false ['1'] ['2', '5'] 5)
#guard evalNum "01" == some (0, 0)
#guard evalNum "-" == none
#guard evalNum "1." == none
#guard evalNum "1e" == none

end Verif
