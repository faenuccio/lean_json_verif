/-
# The definitions in which the main theorems are stated

The theorems of this library compare the data of the implementation, `JsonLib.Json`, with the
values of the specification, `JsonSpec.Value`. To know what they say (`JsonLibVerif.Theorems`) one has to
read this file, the specification, `JsonSpec.Spec`, and three short definitions in `JsonLib.Basic`: the
types `Json` and `JsonNumber`, and the bound `JsonNumber.maxExponent`, which enters `implLimits`. This file
contains no theorem; the tactics after
`decreasing_by` only show Lean that a definition terminates.

* `parse`, `compress`: the functions of `JsonLib` that are verified.
* `implLimits`: the limits that the parser places on numbers.
* `implPolicy`: the policy by which it treats lone surrogates and repeated names.
* `Json.toValue`: the value of a datum, with `JsonNumber.toDecimal` for its numbers.
* `Json.WF`: well-formedness of the tree maps that represent objects.
* `implDeclaration`, `view`, `outcome`, `parseBytes`: the declaration with which the library conforms to RFC 8259
  (Request for Comments 8259), what its data mean, and its answers in the form in which
  `JsonSpec.Parser.Conforms` speaks of them.
* `NumberParts`, `numberOfParts`: the parts of a number text, and the `JsonNumber` that the parser makes of
  them, for the theorem `parse_number` only.

`toDecimal` is written with `JsonSpec.Decimal.normalize`, from the checker of the specification. That
function need not be read: `toRat_toDecimal` (`JsonLibVerif.Proofs.Definitions`) says which number
`toDecimal` gives, and no other decimal denotes that number (`JsonSpec.Decimal.toRat_inj`).
-/
module

public import JsonLib
public import JsonLib.TreeMapWf
public import JsonSpec.Checker.Decimal
public import JsonSpec.Spec

@[expose] public section

namespace Verif

open JsonSpec

/-- The parser under verification. -/
abbrev parse := JsonLib.Json.parse

/-- The printer under verification. -/
abbrev compress := JsonLib.Json.compress

/-- The limits (RFC 8259 §6) that the implementation places on numbers: the parser rejects a
fraction part of more than `USize.size` digits (`numWithDecimals`, "too many decimals") and a
non-negative exponent above `JsonLib.JsonNumber.maxExponent` (`exponent`, "exp too large"). -/
def implLimits : Limits := ⟨some JsonLib.JsonNumber.maxExponent, some USize.size⟩

/-- What the parser does where RFC 8259 observes that software differs: each lone surrogate is
replaced by U+FFFD (§8.2), and of the members of an object with the same name the last is kept (§4).
The names are compared after the replacement. See `JsonSpec.Spec.Policy` for the consequences;
in particular `{"\uD800": 1, "\uDC00": 2}` is read as an object with one member. -/
def implPolicy : Policy := ⟨.replace, .keepLast⟩

end Verif

namespace JsonLib.JsonNumber

open JsonSpec

/-- The number that a `JsonLib.JsonNumber` denotes. The number `⟨m, e⟩` stands for `m · 10^(−e)`
(`toRat_toDecimal`); several pairs stand for one number, `⟨10, 1⟩` and `⟨1, 0⟩` for instance, and are
taken to the same decimal. -/
def toDecimal (n : JsonNumber) : Decimal := .normalize n.mantissa (-n.exponent)

end JsonLib.JsonNumber

namespace JsonLib.Json

open JsonSpec

/-- The value of a datum of the implementation. A number `⟨m, e⟩` of `JsonLib.JsonNumber`
denotes `m · 10^(−e)` (`JsonLib.JsonNumber.toDecimal`); a string is taken to its list of scalar
values; the members of an object are those of its tree map, in the order of `toList`, that is,
in increasing order of the keys. -/
def toValue : JsonLib.Json → Value
  | .null => .null
  | .bool b => .bool b
  | .num n => .number n.toDecimal
  | .str s => .string s.toList
  | .arr elems => .array (elems.map toValue).toList
  | .obj kvs => .object (kvs.toList.map fun p => (p.1.toList, toValue p.2))
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf; have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›; omega)

/-- Every tree map inside the datum is well-formed (`Std.TreeMap.Raw.WF`). The type `JsonLib.Json`
stores objects as raw tree maps, which need not be well-formed; an ill-formed map could list a
key twice or out of order. The parser only ever produces well-formed maps, and the printer
theorems assume them. -/
def WF : JsonLib.Json → Prop
  | .null => True
  | .bool _ => True
  | .num _ => True
  | .str _ => True
  | .arr elems => ∀ e ∈ elems, WF e
  | .obj kvs => kvs.WF ∧ ∀ p ∈ kvs.toList, WF p.2
termination_by j => sizeOf j
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf
       simp only [List.unattach_attach] at *
       have := Std.TreeMap.Raw.sizeOf_lt_of_mem_toList ‹_›
       omega)

end JsonLib.Json

namespace Verif

open JsonSpec

/-! ## The declaration of the library

`JsonSpec.Parser.Conforms` and `JsonSpec.Generator.Conforms` say what a parser and a generator are (RFC 8259 §9,
§10). They need from each library the choices that it makes, and what its data mean. -/

/-- **The choices of the parser of `JsonLib`**, for input in the form `e`.

* *Limits.* Only numbers are limited, and only by the way in which they are written (`implLimits`): a fraction has
  at most `USize.size` digits (2^64 on a 64-bit machine), and an exponent without minus sign is at most 4300. So
  `1e4301` is refused, and also `0e4301`, although it denotes 0; the same number as `1e4301`, written with all
  its zeros, is accepted, as is `1e-4301`. No limit on the size, the depth or the strings of a text is declared,
  for the parser as a function has none. The compiled program needs stack for each level of nesting, and at
  a great depth it fails; of this the theorems say nothing.
* *Treatment.* Each lone surrogate is replaced by U+FFFD, and of the members with the same name the last is kept. It
  is the treatment of `implPolicy`.
* *The rest* is not declared: numbers are exact, a byte order mark is not ignored, and there are no
  extensions. -/
def implDeclaration {I : Type} (e : Encoding I) : ParserDeclaration I where
  encoding := e
  limits := { number := fun n d => NumberText implLimits n d }
  treatment := ⟨some .replace, some .keepLast⟩

/-- **What a datum of the library means**: its value `j.toValue`, as a content, that is, with its strings in UTF-16.

For a well-formed datum this is what the operations show. Two things are not visible in it.

* *How a number is represented.* The pairs `⟨10, 1⟩` and `⟨1, 0⟩` both mean the number 1, although `==` distinguishes
  them, and `getNat?` succeeds for the second only. `parse_number` says which pair the parser returns.
* *Whether a datum is well-formed.* One that is not means something too: the list of its members. That the parser
  returns well-formed data only is said by `parse_sound`, and not by conformance. -/
def view (j : JsonLib.Json) : Option Content := some j.toValue.content

/-- The answer of `parse` as an `Outcome`. An error of the library is a message for people. It names the first problem
that the parser met, which does not tell whether the text is JSON: for `1e4301`, a JSON text beyond a limit, and for
`1e4301x` and `[1e4301`, which are none, it is "exp too large". So nothing is claimed about the reason: every error is
`refused`. -/
def outcome : Except String JsonLib.Json → Outcome JsonLib.Json
  | .ok j => .accepted j
  | .error _ => .refused

/-- Reading bytes: they are decoded by Lean's `String.fromUTF8?`, and then parsed. The library has no pure function
that does this. `IO.FS.Stream.readJson` (module `JsonLib.Stream`) does the same two steps on the bytes that it reads
from a stream, and is not treated. Bytes that cannot be decoded are not a JSON text. -/
def parseBytes (b : ByteArray) : Outcome JsonLib.Json :=
  match String.fromUTF8? b with
  | some s => outcome (parse s)
  | none => .notJson

/-! ## The exact number -/

/-- The text `ns` is a `number` production within the limits `L`, with the minus sign `neg`, the
integer digits `int`, the fraction digits `frac` (`[]` if there is no fraction) and the signed
exponent `exp` (`0` if there is none). It is the part of `JsonSpec.NumberText` that concerns the
text (`numberText_iff`). -/
inductive NumberParts (L : Limits) : List Char → Bool → List Char → List Char → Int → Prop
  | mk (neg : Bool) (int fracPart frac expPart : List Char) (exp : Int)
      (hint : IntText int)
      (hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac)
      (hexp : (expPart = [] ∧ exp = 0) ∨ ExpText expPart exp)
      (hfracLimit : Limits.within L.maxFrac frac.length)
      (hexpLimit : 0 ≤ exp → Limits.within L.maxExp exp.toNat) :
      NumberParts L ((if neg then ['-'] else []) ++ int ++ fracPart ++ expPart) neg int frac exp

/-- The `JsonLib.JsonNumber` that the parser returns for a number text with these parts. The
mantissa is `±(digits of int followed by those of frac)` and the exponent `|frac|`, shifted by the
exponent of the text: `e-X` increases the exponent by `X`; `e+X` with `X ≤ |frac|` decreases it by
`X`; `e+X` with `X > |frac|` multiplies the mantissa by `10^(X − |frac|)` and makes the exponent `0`.
So the digits are kept as they are written: `1.0` gives `⟨10, 1⟩`, and `1e3` gives `⟨1000, 0⟩`. -/
def numberOfParts (neg : Bool) (int frac : List Char) (exp : Int) : JsonLib.JsonNumber :=
  let n : Int := digitsVal (int ++ frac)
  let m : Int := if neg then -n else n
  let f := frac.length
  if exp ≤ 0 then ⟨m, f + (-exp).toNat⟩
  else if exp.toNat ≤ f then ⟨m, f - exp.toNat⟩
  else ⟨m * (10 : Int) ^ (exp.toNat - f), 0⟩

end Verif
