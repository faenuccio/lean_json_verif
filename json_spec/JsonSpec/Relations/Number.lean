/-
# Numbers as relations (RFC 8259 §6)

A tool for proofs, not a part of the specification; see the head of `JsonSpec.Relations.Grammar`.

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
`JsonSpec.Relations.Limits`).

The decimal is described here by the number that it denotes. How it is computed is in
`JsonSpec.Checker.Decimal`, and that the two agree is proved in `JsonSpec.Proofs.Number`.
-/
module

public import JsonSpec.Relations.Limits
public import JsonSpec.Spec.Decimal
public import JsonSpec.Relations.Chars

@[expose] public section

namespace JsonSpec

/-- The natural number written by a list of decimal digits, the most significant first: each digit
read multiplies what precedes it by ten and adds its own value. In positional terms, the first of
n + 1 digits counts 10^n times its value (`digitsVal_cons`, in `JsonSpec.Proofs.Number`). -/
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
well-formed and within the limits, then it holds for exactly one `d` (`NumberText.ofParts` in
`JsonSpec.Proofs.Number` and `NumberText.unique` in `JsonSpec.Proofs.Complete`), since a number has one
representation as a `Decimal`: `1.0`, `1` and `10e-1` denote the same decimal. The relation is therefore the graph of a partial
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
inductive NumberText (L : NumberLimits) : List Char → Decimal → Prop
  | mk (neg : Bool) (int fracPart frac expPart : List Char) (exp : Int) (d : Decimal)
      (hint : IntText int)
      (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
      (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
      (hfracLimit : Limits.within L.maxFrac frac.length)
      (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat)
      (hvalue : d.toRat = numeralValue neg int frac exp) :
      NumberText L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart) d

end JsonSpec
