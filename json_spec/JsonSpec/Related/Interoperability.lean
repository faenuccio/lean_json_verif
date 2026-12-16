/-
# Numbers that implementations agree on (RFC 8259 §6)

**This file is advice, not grammar.** Nothing here affects which texts are JSON texts or which
number a text denotes, and no definition of the specification uses it. A number that fails the
predicates below is a legal JSON number with an exact value; software that receives it may approximate it
or refuse it.

The RFC says:

"Since software that implements IEEE 754 binary64 (double precision) numbers [IEEE754] is generally
available and widely used, good interoperability can be achieved by implementations that expect no
more precision or range than these provide, in the sense that implementations will approximate JSON
numbers within the expected precision. A JSON number such as 1E400 or
3.141592653589793238462643383279 may indicate potential interoperability problems, since it suggests
that the software that created it expects receiving software to have greater capabilities for
numeric magnitude and precision than is widely available.

Note that when such software is used, numbers that are integers and are in the range [-(2**53)+1,
(2**53)-1] are interoperable in the sense that implementations will agree exactly on their numeric
values."

IEEE 754 is the standard for floating-point arithmetic of the Institute of Electrical and
Electronics Engineers; its format binary64 is the type `double` of most programming languages.

* `Decimal.IsInteroperableInteger`: the integers of the last paragraph.
* `Decimal.InBinary64Range`: the number is not too large for binary64 (`1E400` is).
* `IsBinary64`, `IsNearestBinary64`: the finite binary64 numbers, and the one (or, half-way between
  two, the ones) to which a number is rounded.
* `RoundsToBinary64`: rounding to the nearest binary64 number as IEEE 754 does it by default. A parser or a
  generator may name it in its declaration (`JsonSpec.Spec.Conformance`), and then it has to be read.

The theorem `Decimal.IsInteroperableInteger.nearest_iff` (`JsonSpec.Proofs.Interoperability`) is the
statement of the last paragraph: rounding such an integer to the nearest binary64 number gives the integer
itself and nothing else.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec

/-- The number is an integer in the range [-(2^53)+1, 2^53-1], on whose value implementations that
use binary64 agree exactly (RFC 8259 §6). -/
def Decimal.IsInteroperableInteger (d : Decimal) : Prop :=
  ∃ n : Int, d.toRat = n ∧ -(2 ^ 53) + 1 ≤ n ∧ n ≤ 2 ^ 53 - 1

/-- The rational number `x` is a finite number of the format IEEE 754 binary64: `m · 2^e` with an
integer `m` of at most 53 binary digits and -1074 ≤ e ≤ 971. Infinities and the sign of zero are not
represented. -/
def IsBinary64 (x : Rat) : Prop :=
  ∃ m e : Int, x = m * (2 : Rat) ^ e ∧ m.natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971

/-- The least positive number that rounding to the nearest binary64 number takes to infinity. It is
half-way between the largest finite number, 2^1024 - 2^971, and 2^1024. -/
def binary64Overflow : Nat := 2 ^ 1024 - 2 ^ 970

/-- The number is within the range of binary64: rounding it to the nearest binary64 number does not
give an infinity. A number too close to zero, which is rounded to zero, is within the range. -/
def Decimal.InBinary64Range (d : Decimal) : Prop :=
  -(binary64Overflow : Rat) < d.toRat ∧ d.toRat < (binary64Overflow : Rat)

/-- `x` is a finite binary64 number nearest to `q`. Half-way between two such numbers both are
nearest; which of them an implementation takes is left open. For `q` beyond the range of binary64
this is the largest finite number (or the smallest), where IEEE 754 prescribes an infinity. -/
def IsNearestBinary64 (x q : Rat) : Prop :=
  IsBinary64 x ∧ ∀ y, IsBinary64 y → (q - x).abs ≤ (q - y).abs

/-- `x` is a binary64 number whose last binary digit is 0: it has the form `m · 2^e` of `IsBinary64` with an even
`m`. Of two neighbouring binary64 numbers exactly one is even. -/
def IsEvenBinary64 (x : Rat) : Prop :=
  ∃ k e : Int, x = (2 * k : Int) * (2 : Rat) ^ e ∧ (2 * k).natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971

/-- The decimal `d` is rounded to `d'`, as IEEE 754 prescribes unless another direction is chosen: `d'` is the
nearest binary64 number, and the even one if two are equally near. A number beyond the range of binary64, which
would be rounded to an infinity, is related to nothing. Every other number is related to exactly one
(`RoundsToBinary64.unique`, `exists_roundsToBinary64`, in `JsonSpec.Proofs.Binary64`). -/
def RoundsToBinary64 (d d' : Decimal) : Prop :=
  d.InBinary64Range ∧ IsNearestBinary64 d'.toRat d.toRat ∧
    ∀ y, IsNearestBinary64 y d.toRat → y = d'.toRat ∨ IsEvenBinary64 d'.toRat

end JsonSpec
