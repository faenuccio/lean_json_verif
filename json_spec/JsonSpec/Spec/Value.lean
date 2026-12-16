/-
# JSON values and their equivalence

A value is what software usually returns for a JSON text: `null`, `false`, `true`, a number, a string,
an array or an object (RFC 8259 §3). In comparison with the type `Content`, which represents what a
text says, the strings are sequences of characters (Unicode scalar values) and not of code units, and
objects are used as maps from names to values. A content becomes a value under a policy
(`JsonSpec.Policy`), and the names within every object of the value are then distinct
(`Content.value?_namesDistinct`, in `JsonSpec.Proofs.Properties`).

Numbers are represented exactly, as decimals `coefficient · 10^exponent` in lowest terms
(`JsonSpec.Decimal`), so that equal numbers are equal values. The order of the members of an object is
immaterial (§1: "An object is an unordered collection of zero or more name/value pairs"), which is
expressed by the equivalence `Value.Equiv`.
-/
module

public import JsonSpec.Spec.Decimal

@[expose] public section

namespace JsonSpec

/-- A JSON value. The members of an object are listed with their names, which are pairwise distinct in
every value that a text has. -/
inductive Value where
  | null
  | bool (b : Bool)
  | number (d : Decimal)
  | string (s : List Char)
  | array (elems : List Value)
  | object (members : List (List Char × Value))
  deriving Inhabited

/-- The names of a member list. The names and what they name may be of any type, since contents have members
too. -/
def names {α β : Type} (ms : List (α × β)) : List α := ms.map (·.1)

namespace Value

/-- The value assigned to the name `k` by a member list: that of the first member named `k`. -/
def lookup (ms : List (List Char × Value)) (k : List Char) : Option Value :=
  (ms.find? (fun p => p.1 = k)).map (·.2)

/-- Equivalence of values: numbers are equivalent when they are equal (which is equality of the
rational numbers they denote, `Decimal.toRat_inj`), arrays are compared element by element, and
objects as finite maps from names to values. It is meant for values in which the names within
every object are distinct (`Value.NamesDistinct`, in `JsonSpec.Related.StrictReading`), as they are in
every value that a JSON text has; for these the order of the members is immaterial
(`Value.equiv_of_perm`, in `JsonSpec.Proofs.Properties`). The type `Value` also contains objects with
repeated names. Of such an object `Equiv` sees only the first member with each name, the one that `lookup`
finds, and ignores the others: `{"a": 1, "a": 2}`, as an element of `Value`, is equivalent to
`{"a": 1}`. -/
inductive Equiv : Value → Value → Prop
  | null : Equiv .null .null
  | bool (b : Bool) : Equiv (.bool b) (.bool b)
  | number (d : Decimal) : Equiv (.number d) (.number d)
  | string (s : List Char) : Equiv (.string s) (.string s)
  | array {vs vs' : List Value} (hlen : vs.length = vs'.length)
      (h : ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Equiv vs[i] vs'[i]) :
      Equiv (.array vs) (.array vs')
  | object {ms ms' : List (List Char × Value)}
      (hdom : ∀ k, (lookup ms k).isSome ↔ (lookup ms' k).isSome)
      (h : ∀ k v v', lookup ms k = some v → lookup ms' k = some v' → Equiv v v') :
      Equiv (.object ms) (.object ms')

end Value

end JsonSpec
