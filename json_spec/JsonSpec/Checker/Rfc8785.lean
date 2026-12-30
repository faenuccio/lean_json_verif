/-
# Computing the canonical text

Functions that compute what `JsonSpec.Spec.Rfc8785` defines, so that it can be run, and evaluated by the kernel:
`Rfc8785.numberText?` for a number and `Rfc8785.canonical?` for a value. `Rfc8785.numberText?_iff`
(`JsonSpec.Proofs.Rfc8785Numbers`) and `Rfc8785.canonical?_iff` (`JsonSpec.Proofs.Rfc8785`) prove that they compute
`Rfc8785.NumberText` and `Rfc8785.Canonical`. They need not be read. The kernel does not see the definitions of
`Nat.toDigits` and `List.mergeSort` from a module, so the checker has its own digits (`decimalDigits`) and its own sort
(`sortBy`), proved equal to or as good as those.

**Numbers.** A positive binary64 number is `M · 2^E` in the form of ECMAScript (ECMA-262 §6.1.6): `M` has 53 binary digits,
or `E` is -1074 (`Normal`). The numbers rounded to it are those between the two half-way points to its neighbours, `below`
and `above`, and at these points too if `M` is even (`roundsTo`). For each number `k` of digits, from 1 on, `candidates`
lists the digits `s` and positions `n` of step 5 of ECMA-262 §7.1.12.1: only four positions can occur, and for each the
digits are a range of integers. The first `k` with a candidate is the least; `pick` takes the nearest candidate, and the
even one of two that are equally near. Exact rational arithmetic is used throughout. No power of ten is computed whose
exponent is that of a decimal beyond the range of binary64.
-/
module

public import JsonSpec.Spec.Rfc8785

@[expose] public section

namespace JsonSpec.Rfc8785

/-! ## Binary64 numbers -/

/-- `M · 2^E` in the form of ECMAScript (ECMA-262 §6.1.6): normalized, with `2^52 ≤ M < 2^53`, or denormalized, with
`M < 2^52` and `E = -1074`. Every positive binary64 number has this form. -/
def Normal (M : Nat) (E : Int) : Prop := 0 < M ∧ M < 2 ^ 53 ∧ -1074 ≤ E ∧ E ≤ 971 ∧ (2 ^ 52 ≤ M ∨ E = -1074)

instance (M : Nat) (E : Int) : Decidable (Normal M E) := by unfold Normal; infer_instance

/-- The number `M · 2^E`. -/
def bin (M : Nat) (E : Int) : Rat := (M : Rat) * 2 ^ E

/-- The point half-way between `M · 2^E` and the next smaller binary64 number. This is nearer if `M` is the least of its
binade, `2^52`. -/
def below (M : Nat) (E : Int) : Rat :=
  if M = 2 ^ 52 ∧ -1074 < E then ((4 * M - 1 : Nat) : Rat) * 2 ^ (E - 2) else ((4 * M - 2 : Nat) : Rat) * 2 ^ (E - 2)

/-- The point half-way between `M · 2^E` and the next greater binary64 number, or 2^1024 above the greatest. -/
def above (M : Nat) (E : Int) : Rat := ((4 * M + 2 : Nat) : Rat) * 2 ^ (E - 2)

/-- Whether `q` is rounded to `M · 2^E`. -/
def roundsTo (M : Nat) (E : Int) (q : Rat) : Bool :=
  decide (below M E < q ∧ q < above M E) || (M % 2 == 0 && (q == below M E || q == above M E))

/-- The form `Normal` that a positive rational number `x` has, if it has one: `x · 2^1074` is an integer `N`, and its
binary digits after the first 53 are moved to the exponent. -/
def normalCandidate (x : Rat) : Nat × Int :=
  let N := (x * 2 ^ 1074).num.toNat
  if N < 2 ^ 53 then (N, -1074) else (N / 2 ^ (N.log2 - 52), -1074 + ((N.log2 - 52 : Nat) : Int))

/-- The form `Normal` of a positive rational number, if it is a binary64 number. -/
def normal? (x : Rat) : Option (Nat × Int) :=
  let r := normalCandidate x
  if Normal r.1 r.2 ∧ bin r.1 r.2 = x then some r else none

/-! ## The digits of step 5 -/

/-- The digit `d`, as `Nat.digitChar` of Lean core. The checker has its own copy, since the kernel does not see the
definition of `Nat.toDigits` from a module. -/
def digitOf (d : Nat) : Char :=
  if d = 0 then '0' else if d = 1 then '1' else if d = 2 then '2' else if d = 3 then '3' else if d = 4 then '4' else
  if d = 5 then '5' else if d = 6 then '6' else if d = 7 then '7' else if d = 8 then '8' else '9'

/-- The decimal digits of `n`, with at most `fuel` digits. -/
def decimalDigitsAux : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n => if n < 10 then [digitOf n] else decimalDigitsAux fuel (n / 10) ++ [digitOf (n % 10)]

/-- The decimal digits of `n`: `Nat.toDigits 10 n` (`Rfc8785.decimalDigits_eq`). -/
def decimalDigits (n : Nat) : List Char := decimalDigitsAux (n + 1) n

/-- `layout` (`JsonSpec.Spec.Rfc8785`), with `decimalDigits` for `Nat.toDigits 10` (`Rfc8785.layout'_eq`). -/
def layout' (n : Int) (k s : Nat) : List Char :=
  if (k : Int) ≤ n ∧ n ≤ 21 then decimalDigits s ++ List.replicate (n - k).toNat '0'
  else if 0 < n ∧ n ≤ 21 then (decimalDigits s).take n.toNat ++ '.' :: (decimalDigits s).drop n.toNat
  else if -6 < n ∧ n ≤ 0 then '0' :: '.' :: List.replicate (-n).toNat '0' ++ decimalDigits s
  else if k = 1 then decimalDigits s ++ 'e' :: exponentSign n :: decimalDigits (n - 1).natAbs
  else (decimalDigits s).take 1 ++ '.' :: (decimalDigits s).drop 1 ++ 'e' :: exponentSign n :: decimalDigits (n - 1).natAbs

/-- The number of decimal digits of `n`. -/
def numDigits (n : Nat) : Nat := (decimalDigits n).length

/-- `M · 2^E` is `numer M E / denom E`. -/
def numer (M : Nat) (E : Int) : Nat := if 0 ≤ E then M * 2 ^ E.toNat else M

/-- See `numer`. -/
def denom (E : Int) : Nat := if 0 ≤ E then 1 else 2 ^ (-E).toNat

/-- The positions `n` that the candidates for `M · 2^E` can have. -/
def positions (M : Nat) (E : Int) : List Int :=
  let D : Int := numDigits (numer M E) - numDigits (denom E)
  [D - 1, D, D + 1, D + 2]

/-- The digits `s` of `k` digits with the position `n` such that `value n k s` is rounded to `M · 2^E`. -/
def digitsAt (M : Nat) (E : Int) (k : Nat) (n : Int) : List Nat :=
  let u : Rat := 10 ^ (n - k)
  let lo : Int := max (below M E / u).ceil ((10 ^ (k - 1) : Nat) : Int)
  let hi : Int := min (above M E / u).floor (((10 ^ k : Nat) : Int) - 1)
  (List.range' lo.toNat (hi + 1 - lo).toNat).filter fun s => roundsTo M E (value n k s)

/-- The candidates of step 5 with `k` digits, as pairs of the position and the digits. -/
def candidates (M : Nat) (E : Int) (k : Nat) : List (Int × Nat) :=
  (positions M E).flatMap fun n => (digitsAt M E k n).map fun s => (n, s)

/-- How far the candidate `c` with `k` digits is from `x`. -/
def distance (x : Rat) (k : Nat) (c : Int × Nat) : Rat := (value c.1 k c.2 - x).abs

/-- Whether `c` is to be preferred to `b`: it is nearer, or as near and even where `b` is not. -/
def better (x : Rat) (k : Nat) (c b : Int × Nat) : Bool :=
  decide (distance x k c < distance x k b) ||
    (decide (distance x k c = distance x k b) && c.2 % 2 == 0 && b.2 % 2 != 0)

/-- The best of `b` and the candidates `cs`. -/
def pick (x : Rat) (k : Nat) (b : Int × Nat) (cs : List (Int × Nat)) : Int × Nat :=
  cs.foldl (fun b c => if better x k c b then c else b) b

/-- Whether the last condition of step 5 holds for `r`: every candidate as near stands for the same number, or `r` is
even. -/
def ties (x : Rat) (k : Nat) (r : Int × Nat) (cs : List (Int × Nat)) : Bool :=
  cs.all fun c => decide (distance x k c ≠ distance x k r) || decide (value c.1 k c.2 = value r.1 k r.2) || r.2 % 2 == 0

/-- The position, the number and the digits of step 5 for `M · 2^E`, trying `k` digits and at most `fuel - 1` more. -/
def search (M : Nat) (E : Int) : Nat → Nat → Option (Int × Nat × Nat)
  | 0, _ => none
  | fuel + 1, k =>
    match candidates M E k with
    | [] => search M E fuel (k + 1)
    | c :: cs =>
      let r := pick (bin M E) k c cs
      if ties (bin M E) k r (c :: cs) then some (r.1, k, r.2) else none

/-- The text of a positive number, if it is a binary64 number. 800 digits are enough for every one
(`Rfc8785.exists_exact`, in `JsonSpec.Proofs.Rfc8785Numbers`). -/
def positiveText? (x : Rat) : Option (List Char) :=
  match normal? x with
  | none => none
  | some (M, E) => (search M E 800 1).map fun r => layout' r.1 r.2.1 r.2.2

/-- The text of a number (`NumberText`), if it is a binary64 number. A decimal whose exponent is below -1074 or above 308
is none, and its value is not computed. -/
def numberText? (d : Decimal) : Option (List Char) :=
  if d.exponent < -1074 ∨ 308 < d.exponent then none
  else if d.coefficient = 0 then some ['0']
  else if d.coefficient < 0 then (positiveText? (-d.toRat)).map ('-' :: ·)
  else positiveText? d.toRat

/-! ## Values -/

/-- Inserts `a` before the first element whose key is not smaller. -/
def insertBy {α : Type} (key : α → List UInt16) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if key a ≤ key b then a :: b :: l else b :: insertBy key a l

/-- Sorts by the key, by insertion. The checker has its own sort, which the kernel evaluates. -/
def sortBy {α : Type} (key : α → List UInt16) : List α → List α
  | [] => []
  | a :: l => insertBy key a (sortBy key l)

/-- The text of an object whose members have the names and texts `ps`: sorted, if no name is repeated. -/
def objectText? (ps : List (List Char × List Char)) : Option (List Char) :=
  let sorted := sortBy (fun p => utf16String p.1) ps
  if sorted.Pairwise (fun a b => utf16String a.1 < utf16String b.1) then
    some ('{' :: List.intercalate [','] (sorted.map fun p => quote p.1 ++ ':' :: p.2) ++ ['}'])
  else none

mutual

/-- The canonical text of a value (`Canonical`), if it has one. -/
def canonical? : Value → Option (List Char)
  | .null => some ['n', 'u', 'l', 'l']
  | .bool true => some ['t', 'r', 'u', 'e']
  | .bool false => some ['f', 'a', 'l', 's', 'e']
  | .number d => numberText? d
  | .string s => some (quote s)
  | .array vs => (elements? vs).map fun ts => '[' :: List.intercalate [','] ts ++ [']']
  | .object ms => (members? ms).bind objectText?

/-- The texts of the elements of an array. -/
def elements? : List Value → Option (List (List Char))
  | [] => some []
  | v :: vs =>
    match canonical? v, elements? vs with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- The names of the members of an object, with the texts of their values. -/
def members? : List (List Char × Value) → Option (List (List Char × List Char))
  | [] => some []
  | (k, v) :: ms =>
    match canonical? v, members? ms with
    | some t, some ps => some ((k, t) :: ps)
    | _, _ => none

end

end JsonSpec.Rfc8785
