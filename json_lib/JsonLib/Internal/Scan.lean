/-
# The inner loops

Each has the form `ByteArray → USize → USize`: from a position to a position. The model of a loop over a
class of bytes is `find`, on natural numbers; that loop and model agree is proved in
`JsonLibVerif.Index`.
-/
module

public import JsonLib.Internal.Machine
public import JsonLib.Internal.Packed

@[expose] public section

namespace JsonLib.Internal

theorem usize_le (a : ByteArray) : a.usize.toNat ≤ a.size := by
  simp only [ByteArray.usize, Nat.toUSize, USize.toNat_ofNat']
  exact Nat.mod_le _ _

theorem lt_size {a : ByteArray} {i : USize} (h : i < a.usize) : i.toNat < a.size :=
  Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) (usize_le a)

theorem toNat_succ {a : ByteArray} {i : USize} (h : i < a.usize) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.1 h
  have := a.usize.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by simp only [USize.size] at *; omega)

/-- The first position from `i` whose byte is not in the class `p`. -/
def find (p : UInt8 → Bool) (a : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size then if p a[i] then find p a (i + 1) else i else i
termination_by a.size - i

/-- The first position from `i` whose byte is not whitespace. -/
def skipWs (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then skipWs a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The first position from `i` whose byte is not a digit. -/
def digitsEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isDigit (a.uget i (lt_size h)) then digitsEnd a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

/-- The first position from `i` whose byte does not stand for itself in a string. -/
def plainEnd (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainEnd a (i + 1) else i else i
termination_by a.size - i.toNat
decreasing_by have := lt_size h; have := toNat_succ h; omega

theorem le_skipWs (a : ByteArray) (i : USize) : i.toNat ≤ (skipWs a i).toNat := by
  fun_induction skipWs a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

theorem le_digitsEnd (a : ByteArray) (i : USize) : i.toNat ≤ (digitsEnd a i).toNat := by
  fun_induction digitsEnd a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

theorem le_plainEnd (a : ByteArray) (i : USize) : i.toNat ≤ (plainEnd a i).toNat := by
  fun_induction plainEnd a i with
  | case1 i h _ ih => have := toNat_succ h; omega
  | _ => exact Nat.le_refl _

end JsonLib.Internal
