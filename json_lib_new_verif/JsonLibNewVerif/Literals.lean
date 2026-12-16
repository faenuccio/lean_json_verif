/-
# Literals

`ofNat_toRat`, `ofScientific_toRat`, `neg_toRat`: a number literal for `JsonNumber` is the number that the same literal is
for `Rat`. `json%` has no theorem, since it is notation: it stands for a term made of the constructors, `Json.mkObj` and
`toJson`, and the theorems about these apply to that term.
-/
module

public import JsonLibNewVerif.Number
public import JsonLibNewVerif.Edit
public import JsonLibNew.Literals

public section

namespace JsonLib

namespace JsonNumber

open JsonSpec

theorem ofNat_toRat (n : Nat) : (OfNat.ofNat n : JsonNumber).decimal.toRat = n := ofInt_toRat n

/-- Exactly the fraction that is written, as for `Rat`. -/
theorem ofScientific_toRat (c : Nat) (neg : Bool) (x : Nat) :
    (OfScientific.ofScientific c neg x : JsonNumber).decimal.toRat = (OfScientific.ofScientific c neg x : Rat) := by
  show (make false c (if neg then -x else x)).decimal.toRat = Rat.ofScientific c neg x
  rw [make_toRat]
  cases neg with
  | true => rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]; simp [Rat.zpow_neg, Rat.div_def, Rat.zpow_natCast, Rat.intCast_natCast]
  | false => rw [Rat.ofScientific_false_def]; simp [Rat.natCast_mul, Rat.zpow_natCast]

theorem neg_toRat (n : JsonNumber) : (-n).decimal.toRat = -n.decimal.toRat := by
  show (make (!n.neg) n.coeff n.exp).decimal.toRat = _
  rw [make_toRat, toRat_sign, sign]
  cases n.neg <;> simp <;> grind

end JsonNumber

namespace Json

/-- Literals for `Json` are those for `JsonNumber`. -/
theorem ofNat_eq (n : Nat) : (OfNat.ofNat n : Json) = .num (OfNat.ofNat n) := rfl

theorem ofScientific_eq (c : Nat) (neg : Bool) (x : Nat) :
    (OfScientific.ofScientific c neg x : Json) = .num (OfScientific.ofScientific c neg x) := rfl

/-- What `json%` stands for, by an example. -/
example (s : String) (n : Nat) : (json% {"a": [1, -2.5, null], (s): (n)}) =
    mkObj [("a", .arr #[.num 1, .num (-2.5), .null]), (s, toJson n)] := rfl

end Json

end JsonLib
