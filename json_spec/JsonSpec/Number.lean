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

"This specification allows implementations to set limits on the range and precision of numbers
accepted." (§6) The relation `NumberText L cs d` takes the limits `L` as a parameter (see
`JsonSpec.Basic`).

The decimal denoted by the text `[-] I [. F] [e ±X]` has mantissa `±(digits of I followed by
those of F)` and scale `|F|`, shifted by the exponent: `e−X` increases the scale by `X`; `e+X`
with `X ≤ |F|` decreases it by `X`; `e+X` with `X > |F|` multiplies the mantissa by
`10^(X − |F|)` and makes the scale `0`. Every other representative differs from this one by
`Decimal.Equiv` only. The minus sign of a zero has no effect: `-0` denotes the decimal `⟨0, 0⟩`, as
`0` does, since the mantissa is an integer and `-0 = 0`. (The RFC does not mention `-0` apart from
admitting it; software that keeps a negative zero distinguishes what is here one number.)
-/
module

public import JsonSpec.Value
public import JsonSpec.Chars

@[expose] public section

namespace JsonSpec

/-- The natural number written by a list of decimal digits (most significant first). -/
def digitsVal (ds : List Char) : Nat := Nat.ofDigitChars 10 ds 0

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

/-- The decimal denoted by the parts of a number text (see the file header). -/
def Decimal.ofParts (neg : Bool) (int frac : List Char) (exp : Int) : Decimal :=
  let n : Int := digitsVal (int ++ frac)
  let m : Int := if neg then -n else n
  let f := frac.length
  if exp ≤ 0 then ⟨m, f + (-exp).toNat⟩
  else if exp.toNat ≤ f then ⟨m, f - exp.toNat⟩
  else ⟨m * (10 : Int) ^ (exp.toNat - f), 0⟩

/-- `number = [ minus ] int [ frac ] [ exp ]`, with the limits `L` (RFC 8259 §6).

**Meaning.** `NumberText L cs d` is a proposition, not a Boolean; it holds exactly when both of
the following are true: the character list `cs` is a `number` production of RFC 8259 whose
fraction and exponent respect the limits `L`, and the decimal `d` is the value denoted by that
text, computed by `Decimal.ofParts` from its sign, integer digits, fraction digits and exponent
as described in the header of this file. If `cs` is not a well-formed number text, then
`NumberText L cs d` is false for every `d`. If it is well-formed and within the limits, then it
holds for exactly one `d`, the representative that `Decimal.ofParts` computes. The mantissa of that
decimal is the digit string of the text, with its sign, unless the exponent is positive and exceeds
the number of fraction digits; it then has the zeros that the exponent calls for as well (`1e3`
denotes `⟨1000, 0⟩`). The relation does not hold for the other decimals equivalent to this one
under `Decimal.Equiv`: without limits `1.0` denotes `⟨10, 1⟩` and not `⟨1, 0⟩`. (Under limits with
`maxFrac = some 0` the text `1.0` denotes nothing.) The relation is therefore the graph of a
partial function from texts to decimals; uniqueness of `d` is the theorem `NumberText.unique`
in `JsonSpec.Complete`, and the decision procedure `checkNumber` of `JsonSpec.Decide`
computes that function.

The relation is defined as an inductive predicate with a single introduction rule rather than as
an existential statement, so that `cases h` on a hypothesis `h : NumberText L cs d` yields the
parts of the text directly; the constructor arguments `int`, `fracPart`, `frac`, `expPart` and
`exp` are the integer digits, the fraction text `.F` with its digits `F`, and the exponent text
with its signed value, each of which may be absent.

**The hypotheses.** None of `hint`, `hfrac`, `hexp`, `hfracLimit` and `hexpLimit` occurs in the
conclusion above; each instead restricts which data may be so combined. `hint` excludes a
leading zero followed by further digits; `hfrac` and `hexp` tie `fracPart` and `expPart`, which
occur in the text, to `frac` and `exp`, which occur in the decimal denoted, so that neither can
be chosen independently of the other; `hfracLimit` and `hexpLimit` enforce the bounds
`L.maxFrac` and `L.maxExp`. Omitting any one of them would let `NumberText` hold of a text, or
of a decimal, that it ought to exclude. -/
inductive NumberText (L : Limits) : List Char → Decimal → Prop
  | mk (neg : Bool) (int fracPart frac expPart : List Char) (exp : Int)
      (hint : IntText int)
      (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
      (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
      (hfracLimit : Limits.within L.maxFrac frac.length)
      (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat) :
      NumberText L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart)
        (Decimal.ofParts neg int frac exp)

/-- A number text within the limits `L` is one, with the same value, within any weaker limits. -/
theorem NumberText.weaken {L L' : Limits} (hL : Limits.Weaker L L') {cs : List Char}
    {d : Decimal} (h : NumberText L cs d) : NumberText L' cs d := by
  cases h with
  | mk neg int fracPart frac expPart exp hint hfrac hexp hfracLimit hexpLimit =>
    exact .mk neg int fracPart frac expPart exp hint hfrac hexp (hL.2 _ hfracLimit)
      (fun hpos => hL.1 _ (hexpLimit hpos))

end JsonSpec
