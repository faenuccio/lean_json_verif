/-
# Numbers (RFC 8259 §6)

```
number = [ minus ] int [ frac ] [ exp ]
decimal-point = %x2E       ; .
digit1-9 = %x31-39         ; 1-9
e = %x65 / %x45            ; e E
exp = e [ minus / plus ] 1*DIGIT
frac = decimal-point 1*DIGIT
int = zero / ( digit1-9 *DIGIT )
minus = %x2D               ; -
plus = %x2B                ; +
zero = %x30                ; 0
```

**The value.** "A number is represented in base 10 using decimal digits. It contains an integer
component that may be prefixed with an optional minus sign, which may be followed by a fraction part
and/or an exponent part." (§6) The text `[-] I [. F] [e X]`, with the digits `I` and `F` and the
signed exponent `X`, denotes the rational number

  ±(I + F / 10^|F|) · 10^X

where |F| is the number of digits of `F`, a missing fraction counts as 0 and a missing exponent as 0
(`numeralValue`). The minus sign of a zero has no effect: `-0` denotes the number 0, as `0` does
(`numberText_negZero`, in `JsonSpec.Proofs.Properties`). The RFC does not mention `-0` apart from admitting
it; software that keeps a negative zero distinguishes what is here one number.

"This specification allows implementations to set limits on the range and precision of numbers
accepted." (§6) The relation `NumberText L cs d` takes the limits `L` as a parameter (see
`JsonSpec.Spec.Limits`).

**What has to be read.** The definitions up to and including `NumberText`, with `Decimal` and
`Decimal.toRat` of `JsonSpec.Decimal`, `IsDigit`, `IsDigit19` and `digitVal` of `JsonSpec.Spec.Chars`,
and `Limits.within` of `JsonSpec.Spec.Limits`. The last section shows how the decimal is computed
(`Decimal.ofParts`) and proves that it is the one that `NumberText` describes.
-/
module

public import JsonSpec.Spec.Limits
public import JsonSpec.Spec.Decimal
public import JsonSpec.Spec.Chars

@[expose] public section

namespace JsonSpec

/-- The natural number written by a list of decimal digits, the most significant first: each digit
read multiplies what precedes it by ten and adds its own value. In positional terms, the first of
n + 1 digits counts 10^n times its value (`digitsVal_cons`). -/
def digitsVal (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + digitVal c) 0

/-- `int = zero / ( digit1-9 *DIGIT )`. -/
inductive IntText : List Char → Prop
  | zero : IntText ['0']
  | nonzero {d : Char} {ds : List Char} (hd : IsDigit19 d) (hds : ∀ c ∈ ds, IsDigit c) :
      IntText (d :: ds)

/-- `frac = decimal-point 1*DIGIT`; `FracText cs ds` states that `cs` is a `frac` production
whose digits are `ds`. -/
def FracText (cs ds : List Char) : Prop := cs = '.' :: ds ∧ ds ≠ [] ∧ ∀ c ∈ ds, IsDigit c

/-- `exp = e [ minus / plus ] 1*DIGIT`; `ExpText cs x` states that `cs` is an `exp` production
denoting the signed exponent `x`. -/
inductive ExpText : List Char → Int → Prop
  | plain {e : Char} {ds : List Char} (he : e = 'e' ∨ e = 'E') (hne : ds ≠ [])
      (hds : ∀ c ∈ ds, IsDigit c) : ExpText (e :: ds) (digitsVal ds)
  | plus {e : Char} {ds : List Char} (he : e = 'e' ∨ e = 'E') (hne : ds ≠ [])
      (hds : ∀ c ∈ ds, IsDigit c) : ExpText (e :: '+' :: ds) (digitsVal ds)
  | minus {e : Char} {ds : List Char} (he : e = 'e' ∨ e = 'E') (hne : ds ≠ [])
      (hds : ∀ c ∈ ds, IsDigit c) : ExpText (e :: '-' :: ds) (-(digitsVal ds : Int))

/-- The number that the text `[-] I [. F] [e X]` denotes (RFC 8259 §6): ±(I + F / 10^|F|) · 10^X.
Here `neg` says whether there is a minus sign, `int` and `frac` are the digits `I` and `F` (`[]` if
there is no fraction), and `exp` is the signed exponent `X` (0 if there is none). -/
def numeralValue (neg : Bool) (int frac : List Char) (exp : Int) : Rat :=
  (if neg then -1 else 1) *
    ((digitsVal int : Rat) + (digitsVal frac : Rat) / (10 : Rat) ^ frac.length) * (10 : Rat) ^ exp

/-- `number = [ minus ] int [ frac ] [ exp ]`, with the limits `L` (RFC 8259 §6).

**Meaning.** `NumberText L cs d` is a proposition, not a Boolean; it holds exactly when the text
`cs` is a `number` production of RFC 8259 whose fraction and exponent respect the limits `L`, and
the decimal `d` is the number that the text denotes, ±(I + F / 10^|F|) · 10^X (`numeralValue`). If
`cs` is not a well-formed number text, then `NumberText L cs d` is false for every `d`. If it is
well-formed and within the limits, then it holds for exactly one `d` (`NumberText.ofParts` below and
`NumberText.unique` in `JsonSpec.Proofs.Complete`), since a number has one representation as a `Decimal`:
`1.0`, `1` and `10e-1` denote the same decimal. The relation is therefore the graph of a partial
function from texts to decimals, and `checkNumber` of `JsonSpec.Checker.Decide` computes that function.

The relation is defined as an inductive predicate with a single introduction rule rather than as
an existential statement, so that `cases h` on a hypothesis `h : NumberText L cs d` yields the
parts of the text directly; the constructor arguments `int`, `fracPart`, `frac`, `expPart` and
`exp` are the integer digits, the fraction text `.F` with its digits `F`, and the exponent text
with its signed value, each of which may be absent.

**The hypotheses.** `hint` excludes a leading zero followed by further digits; `hfrac` and `hexp`
tie `fracPart` and `expPart`, which occur in the text, to `frac` and `exp`, which occur in the
value; `hfracLimit` and `hexpLimit` enforce the bounds `L.maxFrac` and `L.maxExp`; `hvalue` says
which number the text denotes. -/
inductive NumberText (L : Limits) : List Char → Decimal → Prop
  | mk (neg : Bool) (int fracPart frac expPart : List Char) (exp : Int) (d : Decimal)
      (hint : IntText int)
      (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
      (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
      (hfracLimit : Limits.within L.maxFrac frac.length)
      (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat)
      (hvalue : d.toRat = numeralValue neg int frac exp) :
      NumberText L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart) d

/-- A number text within the limits `L` is one, with the same value, within any weaker limits. -/
theorem NumberText.weaken {L L' : Limits} (hL : Limits.Weaker L L') {cs : List Char}
    {d : Decimal} (h : NumberText L cs d) : NumberText L' cs d := by
  cases h with
  | mk neg int fracPart frac expPart exp d hint hfrac hexp hfracLimit hexpLimit hvalue =>
    exact .mk neg int fracPart frac expPart exp d hint hfrac hexp (hL.2 _ hfracLimit)
      (fun hpos => hL.1 _ (hexpLimit hpos)) hvalue

/-! ## The value of a digit string -/

theorem foldl_digitVal (ds : List Char) (n : Nat) :
    ds.foldl (fun n c => 10 * n + digitVal c) n = n * 10 ^ ds.length + digitsVal ds := by
  unfold digitsVal
  induction ds generalizing n with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih, ih (10 * 0 + _)]
    grind

@[simp] theorem digitsVal_nil : digitsVal [] = 0 := rfl

/-- Positional notation: a digit counts 10^n times its value, where n is the number of digits that
follow it. -/
theorem digitsVal_cons (c : Char) (cs : List Char) :
    digitsVal (c :: cs) = digitVal c * 10 ^ cs.length + digitsVal cs := by
  rw [digitsVal, List.foldl_cons, foldl_digitVal, Nat.mul_zero, Nat.zero_add]

theorem digitsVal_append (a b : List Char) :
    digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b := by
  rw [digitsVal, List.foldl_append, foldl_digitVal]
  rfl

/-- `digitsVal` is the function by which Lean core reads a decimal numeral. -/
theorem digitsVal_eq_ofDigitChars (ds : List Char) : digitsVal ds = Nat.ofDigitChars 10 ds 0 := by
  rw [Nat.ofDigitChars_eq_foldl]
  rfl

/-- Reading the decimal digits of `n` gives `n`. -/
@[simp] theorem digitsVal_toDigits (n : Nat) : digitsVal (Nat.toDigits 10 n) = n := by
  rw [digitsVal_eq_ofDigitChars, Nat.ofDigitChars_ten_toDigits]

/-! ## Computing the decimal -/

/-- The decimal denoted by the parts of a number text: the digits of `I` followed by those of `F`,
with the sign, are the coefficient, and the exponent is X − |F|; final zeros are then moved from the
coefficient to the exponent. No power of ten is computed. -/
def Decimal.ofParts (neg : Bool) (int frac : List Char) (exp : Int) : Decimal :=
  Decimal.normalize (if neg then -(digitsVal (int ++ frac) : Int) else digitsVal (int ++ frac))
    (exp - frac.length)

/-- `Decimal.ofParts` computes the number that the text denotes. -/
theorem Decimal.toRat_ofParts (neg : Bool) (int frac : List Char) (exp : Int) :
    (Decimal.ofParts neg int frac exp).toRat = numeralValue neg int frac exp := by
  have hf : (10 : Rat) ^ frac.length ≠ 0 := by
    rw [← Rat.zpow_natCast]
    exact ten_zpow_ne_zero _
  have hsub : (10 : Rat) ^ (exp - frac.length) = (10 : Rat) ^ exp * ((10 : Rat) ^ frac.length)⁻¹ := by
    rw [Int.sub_eq_add_neg, ten_zpow_add, Rat.zpow_neg, Rat.zpow_natCast]
  rw [Decimal.ofParts, Decimal.toRat_normalize, numeralValue, hsub, Rat.div_def, digitsVal_append]
  cases neg <;> simp <;> push_cast <;> grind

/-- The decimal of a number text is the one that `Decimal.ofParts` computes. -/
theorem Decimal.eq_ofParts_iff {d : Decimal} {neg : Bool} {int frac : List Char} {exp : Int} :
    d = Decimal.ofParts neg int frac exp ↔ d.toRat = numeralValue neg int frac exp := by
  rw [← Decimal.toRat_inj, Decimal.toRat_ofParts]

/-- Every `number` production within the limits denotes the decimal that `Decimal.ofParts`
computes. -/
theorem NumberText.ofParts {L : Limits} (neg : Bool) (int fracPart frac expPart : List Char)
    (exp : Int) (hint : IntText int)
    (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
    (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
    (hfracLimit : Limits.within L.maxFrac frac.length)
    (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat) :
    NumberText L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart)
      (Decimal.ofParts neg int frac exp) :=
  .mk neg int fracPart frac expPart exp _ hint hfrac hexp hfracLimit hexpLimit
    (Decimal.toRat_ofParts ..)

/-! ## The minus sign -/

/-- A minus sign negates the number. -/
theorem numeralValue_neg (int frac : List Char) (exp : Int) :
    numeralValue true int frac exp = -numeralValue false int frac exp := by
  simp [numeralValue, Rat.neg_mul]

end JsonSpec
