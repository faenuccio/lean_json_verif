/-
# The inner loops

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Each has the form `ByteArray → USize → USize`: from a position to a position. The model of a loop over a
class of bytes is `find`, on natural numbers; that loop and model agree is proved in
`JsonLibVerif.Index`.
-/
module

public import JsonLib.Internal.Machine
public import JsonLib.Internal.Packed
public import JsonLib.Internal.Marks

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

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

/-! ## Sixteen bytes at a time

`plainEnd`, `skipWs` and `digitsEnd` are compiled as `plainEndFast`, `skipWsFast` and `digitsEndFast`. These mark in 16 bytes at once where
the loop has to stop (`JsonLib.Internal.Marks`), and go on at the first mark. The last bytes of a text, fewer than 16, are looked at one by one. -/

/-- 1 for a byte that is not plain. Below 0x20 or from 0x80 on is one comparison. -/
@[inline] def notPlain (b : UInt8) : UInt8 := flag (b = 0x22) ||| flag (b = 0x5C) ||| flag (b + 0x80 < 0xA0)
/-- 1 for a byte that is not whitespace. `b &&& 0xFB = 0x09` holds for 0x09 and 0x0D. -/
@[inline] def notWs (b : UInt8) : UInt8 := (flag (b = 0x20) ||| flag (b = 0x0A) ||| flag (b &&& 0xFB = 0x09)) ^^^ 1
/-- 1 for a byte that is not a digit. -/
@[inline] def notDigit (b : UInt8) : UInt8 := flag (b - 0x30 < 10) ^^^ 1

theorem toNat_add {a : ByteArray} {i : USize} {m n : Nat} (hm : m < 2 ^ 32) (h : i < a.usize ∧ .ofNat m ≤ a.usize - i) (hn : n ≤ m) :
    (i + .ofNat n).toNat = i.toNat + n ∧ i.toNat + m ≤ a.usize.toNat := by
  have e : ∀ n ≤ m, (USize.ofNat n).toNat = n := fun n hn => USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by omega) USize.le_size)
  have h2 := USize.le_iff_toNat_le.1 h.2
  rw [USize.toNat_sub_of_le _ _ (USize.le_of_lt h.1), e m (Nat.le_refl _)] at h2
  have h3 := USize.lt_iff_toNat_lt.1 h.1
  have h4 := a.usize.toNat_lt_size
  rw [USize.toNat_add, e n hn, Nat.mod_eq_of_lt (by simp only [USize.size] at h4; omega)]
  omega

theorem add_lt_size {a : ByteArray} {i : USize} {m : Nat} (hm : m < 2 ^ 32) (h : i < a.usize ∧ .ofNat m ≤ a.usize - i) (n : Nat) (hn : n < m) :
    (i + .ofNat n).toNat < a.size := by
  have := toNat_add hm h (Nat.le_of_lt hn); have := usize_le a; omega

/-- The marks of `f` for the 16 bytes from `i`. -/
@[inline] def mark16 (f : UInt8 → UInt8) (a : @& ByteArray) (i : USize) (h : i < a.usize ∧ 16 ≤ a.usize - i) : UInt32 :=
  have at16 := add_lt_size (m := 16) (by decide) h
  marks f (a.uget i (lt_size h.1)) (a.uget (i + 1) (at16 1 (by decide))) (a.uget (i + 2) (at16 2 (by decide)))
    (a.uget (i + 3) (at16 3 (by decide))) (a.uget (i + 4) (at16 4 (by decide))) (a.uget (i + 5) (at16 5 (by decide)))
    (a.uget (i + 6) (at16 6 (by decide))) (a.uget (i + 7) (at16 7 (by decide))) (a.uget (i + 8) (at16 8 (by decide)))
    (a.uget (i + 9) (at16 9 (by decide))) (a.uget (i + 10) (at16 10 (by decide))) (a.uget (i + 11) (at16 11 (by decide)))
    (a.uget (i + 12) (at16 12 (by decide))) (a.uget (i + 13) (at16 13 (by decide))) (a.uget (i + 14) (at16 14 (by decide)))
    (a.uget (i + 15) (at16 15 (by decide)))

/-- The first position from `i` where `f` is 1. If fewer than 16 bytes are left before one is found, `F` goes on. -/
@[specialize] def blocks (f : UInt8 → UInt8) (F : ByteArray → USize → USize) (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize ∧ 16 ≤ a.usize - i then
    let m := mark16 f a i h
    if m = 0 then blocks f F a (i + 16) else i + (lowestBit m.toUInt64).toUSize
  else F a i
termination_by a.size - i.toNat
decreasing_by
  have e : (i + 16).toNat = i.toNat + 16 ∧ i.toNat + 16 ≤ a.usize.toNat := toNat_add (by decide) h (Nat.le_refl _)
  have := usize_le a; omega

/-- `F` goes on as long as the byte is in the class `p`. -/
def LoopOver (p : UInt8 → Bool) (F : ByteArray → USize → USize) : Prop :=
  ∀ a i, F a i = if h : i < a.usize then if p (a.uget i (lt_size h)) then F a (i + 1) else i else i

/-- Bytes of the class can be skipped. -/
theorem LoopOver.skip {p : UInt8 → Bool} {F : ByteArray → USize → USize} (hF : LoopOver p F) {a : ByteArray} {k : USize} (hk : k ≤ a.usize) :
    ∀ (n : Nat) {i : USize}, k.toNat = i.toNat + n → (∀ j, i.toNat ≤ j → j < k.toNat → ∀ hj : j < a.size, p a[j] = true) → F a i = F a k
  | 0, i, e, _ => by rw [show i = k from USize.toNat_inj.1 (by omega)]
  | n + 1, i, e, h => by
    have hi : i < a.usize := USize.lt_of_lt_of_le (USize.lt_iff_toNat_lt.2 (by omega)) hk
    have h1 := toNat_succ hi
    have hp : p (a.uget i (lt_size hi)) = true := h _ (Nat.le_refl _) (by omega) (lt_size hi)
    rw [hF, dite_eq_left hi, ite_eq_left hp]
    exact hF.skip hk n (by omega) fun j hij => h j (by omega)

theorem blocks_eq {p : UInt8 → Bool} {F : ByteArray → USize → USize} (hF : LoopOver p F) {f : UInt8 → UInt8}
    (hf : ∀ b, f b = if p b then 0 else 1) (a : ByteArray) (i : USize) : blocks f F a i = F a i := by
  have h01 : ∀ b, f b = 0 ∨ f b = 1 := fun b => by rw [hf]; split <;> simp
  have t {b c : UInt8} (e : b = c) : decide (f b = 1) = !p c := by rw [e, hf]; cases p c <;> simp
  fun_induction blocks f F a i with
  | case3 => rfl
  | case1 i h m hm ih | case2 i h m hm =>
    have hs := usize_le a
    have at' {n : Nat} (hn : n ≤ 16) : (i + .ofNat n).toNat = i.toNat + n ∧ i.toNat + 16 ≤ a.usize.toNat := toNat_add (by decide) h hn
    have get {n : Nat} (hn : n < 16) (h' : (i + .ofNat n).toNat < a.size) : a.uget (i + .ofNat n) h' = a[i.toNat + n]'(by have := at' (Nat.le_of_lt hn); omega) := by
      show a[(i + .ofNat n).toNat] = _
      simp only [(at' (Nat.le_of_lt hn)).1]
    have bit (k : Nat) (hk : k < 16) : m.toNat.testBit k = !p (a[i.toNat + k]'(by have := at' (Nat.le_of_lt hk); omega)) := by
      rw [show m = mark16 f a i h from rfl, mark16, testBit_marks h01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k hk]
      match k, hk with
      | 0, _ => exact t rfl
      | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => exact t (get (by decide) _)
      | k + 16, hk => omega
    first
    | rw [ih]
      have e : (i + 16).toNat = i.toNat + 16 ∧ _ := at' (Nat.le_refl _)
      refine (hF.skip (USize.le_iff_toNat_le.2 (by omega)) 16 e.1 fun j hij hj hs => ?_).symm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      have := bit k (by omega)
      rw [hm] at this
      simpa using this.symm
    | obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero (x := m.toNat) fun e => hm (UInt32.toNat_inj.1 e)
      have hk' : k < 16 := Nat.lt_of_not_le fun h' => by simp [marks_lt h01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k h', m, mark16] at hk
      obtain ⟨k, hk, h1, h0⟩ := lowest_testBit ⟨k, hk', hk⟩
      have e : (lowestBit m.toUInt64).toUSize = .ofNat k := USize.toNat_inj.1 (by
        have : (lowestBit m.toUInt64).toNat = k := toNat_lowestBit (by omega) (by simpa using h1) (by simpa using h0)
        simp [this])
      have e' := at' (Nat.le_of_lt hk)
      have hi : i + .ofNat k < a.usize := USize.lt_iff_toNat_lt.2 (by omega)
      rw [e, hF.skip (USize.le_of_lt hi) k e'.1 fun j hij hj hs => ?_]
      · rw [hF, dite_eq_left hi, ite_eq_right]
        rw [get hk]; have := bit k hk; rw [h1] at this; simpa using this
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
        have := bit n (by omega); rw [h0 n (by omega)] at this; simpa using this.symm

/-- The end of plain bytes, 16 at a time. -/
def plainBlocks (a : @& ByteArray) (i : USize) : USize := blocks notPlain plainEnd a i
def wsBlocks (a : @& ByteArray) (i : USize) : USize := blocks notWs skipWs a i
def digitBlocks (a : @& ByteArray) (i : USize) : USize := blocks notDigit digitsEnd a i

theorem forall_byte {P : UInt8 → Prop} (h : ∀ n < 256, P (.ofNat n)) (b : UInt8) : P b := by
  rw [← UInt8.ofNat_toNat (x := b)]; exact h _ b.toNat_lt

theorem plainBlocks_eq (a : ByteArray) (i : USize) : plainBlocks a i = plainEnd a i :=
  blocks_eq (p := isPlain) (fun a i => by rw [plainEnd]) (forall_byte (by decide +kernel)) a i
theorem wsBlocks_eq (a : ByteArray) (i : USize) : wsBlocks a i = skipWs a i :=
  blocks_eq (p := isWs) (fun a i => by rw [skipWs]) (forall_byte (by decide +kernel)) a i
theorem digitBlocks_eq (a : ByteArray) (i : USize) : digitBlocks a i = digitsEnd a i :=
  blocks_eq (p := isDigit) (fun a i => by rw [digitsEnd]) (forall_byte (by decide +kernel)) a i

/-! The first four bytes of a run are tested one by one: many runs are that short, and a block of 16 for a run of two or three bytes
takes longer. This is done for plain bytes and whitespace, not for digits, where it costs more than it gains. -/

def plainFourth (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainBlocks a (i + 1) else i else i
def plainThird (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainFourth a (i + 1) else i else i
def plainSecond (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainThird a (i + 1) else i else i
def wsFourth (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then wsBlocks a (i + 1) else i else i
def wsThird (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then wsFourth a (i + 1) else i else i
def wsSecond (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then wsThird a (i + 1) else i else i

/-- `plainEnd`, as it is compiled. The first byte is tested where the function is called, since many runs are empty. -/
@[inline] def plainEndFast (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isPlain (a.uget i (lt_size h)) then plainSecond a (i + 1) else i else i
/-- `skipWs`, as it is compiled. -/
@[inline] def skipWsFast (a : @& ByteArray) (i : USize) : USize :=
  if h : i < a.usize then if isWs (a.uget i (lt_size h)) then wsSecond a (i + 1) else i else i
/-- `digitsEnd`, as it is compiled. -/
@[inline] def digitsEndFast (a : @& ByteArray) (i : USize) : USize := digitBlocks a i

@[csimp] theorem plainEnd_fast : @plainEnd = @plainEndFast := by
  funext a i; rw [plainEnd, plainEndFast]; simp only [plainSecond, plainThird, plainFourth, plainBlocks_eq, ← plainEnd.eq_1]
@[csimp] theorem skipWs_fast : @skipWs = @skipWsFast := by
  funext a i; rw [skipWs, skipWsFast]; simp only [wsSecond, wsThird, wsFourth, wsBlocks_eq, ← skipWs.eq_1]
@[csimp] theorem digitsEnd_fast : @digitsEnd = @digitsEndFast := by
  funext a i; exact (digitBlocks_eq a i).symm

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
