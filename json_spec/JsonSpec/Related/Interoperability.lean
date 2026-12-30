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

All but the first are defined in `JsonSpec.Spec.Binary64`, since RFC 8785 requires them; this file imports it.

The theorem `Decimal.IsInteroperableInteger.nearest_iff` (`JsonSpec.Proofs.Interoperability`) is the
statement of the last paragraph: rounding such an integer to the nearest binary64 number gives the integer
itself and nothing else.
-/
module

public import JsonSpec.Spec.Binary64

@[expose] public section

namespace JsonSpec

/-- The number is an integer in the range [-(2^53)+1, 2^53-1], on whose value implementations that
use binary64 agree exactly (RFC 8259 §6). -/
def Decimal.IsInteroperableInteger (d : Decimal) : Prop :=
  ∃ n : Int, d.toRat = n ∧ -(2 ^ 53) + 1 ≤ n ∧ n ≤ 2 ^ 53 - 1

end JsonSpec
