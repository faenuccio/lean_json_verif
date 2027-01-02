/-
# The smaller integers, and `Unit`

`FromJsonSpec` for the readers of `JsonLib/Fixed.lean`: an integer is read exactly if it is in the range of the type,
and for `USize` also the string of its digits.
-/
module

public import JsonLibVerif.Read
public import JsonLib.Fixed

public section

namespace JsonLib

open JsonSpec Internal

theorem Doc.Node.Says.intOfBits? {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {bits : Nat} {signed : Bool}
    {type : String} {i : Int} : n.intOfBits? bits signed type = .ok i ↔
      (∃ x, c = .number x ∧ x.toRat = i ∧ (if signed then -2 ^ bits else 0) ≤ i ∧ i < 2 ^ bits) ∧
        (d.options.integers = .whole ∨ n.WrittenPlain) := by
  have hp : (0 : Int) < 2 ^ bits := Int.pow_pos (by decide)
  have key : ∀ {y : JsonNumber}, (match (Internal.JsonNumber.toIntOfBits? y) bits with
      | some i => if signed = true ∨ 0 ≤ i then .ok i else n.fail (.outOfRange type)
      | none => n.fail (.outOfRange type)) = Except.ok i ↔
        y.decimal.toRat = i ∧ (if signed then -2 ^ bits else 0) ≤ i ∧ i < 2 ^ bits := by
    intro y
    have e := @JsonNumber.toIntOfBits?_eq y bits
    constructor
    · intro h'
      split at h'
      · next j hj =>
        obtain ⟨h1, h2, h3⟩ := e.1 hj
        split at h'
        · next h4 => cases h'; refine ⟨h1, ?_, h3⟩; cases signed <;> simp at h4 ⊢ <;> omega
        · cases h'
      · cases h'
    · rintro ⟨h1, h2, h3⟩
      rw [e.2 ⟨h1, by cases signed <;> simp at h2 <;> omega, h3⟩]
      simp only
      rw [ite_eq_left]
      cases signed <;> simp at h2 ⊢; exact h2
  unfold Doc.Node.intOfBits?
  constructor
  · intro h'
    split at h'
    · cases h'
    · next y hy => obtain ⟨e, hw⟩ := h.intNum?_ok.1 hy; exact ⟨⟨_, e, key.1 h'⟩, hw⟩
  · rintro ⟨⟨x, rfl, hx⟩, hw⟩
    obtain ⟨y, -, rfl⟩ := h.number
    rw [h.intNum?_ok.2 ⟨rfl, hw⟩]; exact key.2 hx

theorem toNat_bits {i : Int} {bits : Nat} (h1 : 0 ≤ i) (h2 : i < 2 ^ bits) :
    i.toNat < 2 ^ bits ∧ (i.toNat : Int) = i :=
  ⟨(Int.toNat_lt h1).2 (by exact_mod_cast h2), Int.toNat_of_nonneg h1⟩

/-- From the integer to the type, with `f` and `g` inverse to each other in the range. -/
theorem read_bits {α : Type} {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {bits : Nat} {signed : Bool}
    {type : String} {f : Int → α} {g : α → Int} {x : α}
    (hr : ∀ x, (if signed then -2 ^ bits else 0) ≤ g x ∧ g x < 2 ^ bits) (hg : ∀ x, f (g x) = x)
    (hf : ∀ i, (if signed then -2 ^ bits else 0) ≤ i → i < 2 ^ bits → g (f i) = i) :
    (n.intOfBits? bits signed type).map f = .ok x ↔
      (∃ y, c = .number y ∧ y.toRat = g x) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) := by
  have key := fun {i} => h.intOfBits? (bits := bits) (signed := signed) (type := type) (i := i)
  constructor
  · intro h'
    cases hi : n.intOfBits? bits signed type with
    | error e => rw [hi] at h'; cases h'
    | ok i =>
      rw [hi] at h'; cases h'
      obtain ⟨⟨y, h1, h2, h3, h4⟩, hw⟩ := key.1 hi
      exact ⟨⟨y, h1, by rw [hf i h3 h4]; exact h2⟩, hw⟩
  · rintro ⟨⟨y, h1, h2⟩, hw⟩
    rw [key.2 ⟨⟨y, h1, h2, hr x⟩, hw⟩, Except.map, hg]

/-- For the types without a sign. -/
theorem natOfBits?_map {α : Type} {d : Doc} {n : d.Node} {bits : Nat} {type : String} {f : Nat → α} :
    (n.natOfBits? bits type).map f = (n.intOfBits? bits false type).map (f ·.toNat) := by
  unfold Doc.Node.natOfBits? Doc.Node.intOfBits?
  split
  · rfl
  · next y _ =>
    cases hk : (Internal.JsonNumber.toNatOfBits? y) bits with
    | some k =>
      obtain ⟨h1, h2⟩ := JsonNumber.toNatOfBits?_eq.1 hk
      have h3 : (k : Int) < 2 ^ bits := by exact_mod_cast h2
      rw [JsonNumber.toIntOfBits?_eq.2 ⟨by rw [h1, Rat.intCast_natCast], by omega, h3⟩]
      simp [Except.map]
    | none =>
      cases hi : (Internal.JsonNumber.toIntOfBits? y) bits with
      | none => rfl
      | some i =>
        obtain ⟨h1, h2, h3⟩ := JsonNumber.toIntOfBits?_eq.1 hi
        by_cases h0 : 0 ≤ i
        · obtain ⟨h4, h5⟩ := toNat_bits h0 h3
          rw [JsonNumber.toNatOfBits?_eq.2 ⟨by rw [h1, ← Rat.intCast_natCast, h5], h4⟩] at hk
          cases hk
        · simp [h0]; rfl

theorem read_uint8 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : UInt8} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  (iff_of_eq (congrArg (· = .ok x) natOfBits?_map)).trans <| read_bits (g := fun x : UInt8 => (x.toNat : Int)) h
    (fun n => ⟨by simp, by have := n.toNat_lt; exact_mod_cast this⟩)
    (fun n => by simp)
    (fun i h1 h2 => by
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [UInt8.toNat_ofNat_of_lt' (toNat_bits h1 h2).1]; exact (toNat_bits h1 h2).2)

instance : JsonMeans UInt8 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)

instance {b : Nat} : FromJsonSpecBelow b UInt8 where
  reads_ok h _ _ hx := ((read_uint8 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_uint8 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_uint16 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : UInt16} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  (iff_of_eq (congrArg (· = .ok x) natOfBits?_map)).trans <| read_bits (g := fun x : UInt16 => (x.toNat : Int)) h
    (fun n => ⟨by simp, by have := n.toNat_lt; exact_mod_cast this⟩)
    (fun n => by simp)
    (fun i h1 h2 => by
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [UInt16.toNat_ofNat_of_lt' (toNat_bits h1 h2).1]; exact (toNat_bits h1 h2).2)

instance : JsonMeans UInt16 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)

instance {b : Nat} : FromJsonSpecBelow b UInt16 where
  reads_ok h _ _ hx := ((read_uint16 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_uint16 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_uint32 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : UInt32} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  (iff_of_eq (congrArg (· = .ok x) natOfBits?_map)).trans <| read_bits (g := fun x : UInt32 => (x.toNat : Int)) h
    (fun n => ⟨by simp, by have := n.toNat_lt; exact_mod_cast this⟩)
    (fun n => by simp)
    (fun i h1 h2 => by
      simp only [Bool.false_eq_true, ite_false] at h1
      rw [UInt32.toNat_ofNat_of_lt' (toNat_bits h1 h2).1]; exact (toNat_bits h1 h2).2)

instance : JsonMeans UInt32 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = (x.toNat : Int)

instance {b : Nat} : FromJsonSpecBelow b UInt32 where
  reads_ok h _ _ hx := ((read_uint32 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_uint32 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_usize {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : USize} :
    FromJson.read n = .ok x ↔ IsNatOrDigits d.options c x.toNat ∧ (∀ y, c = .number y → d.options.integers = .whole ∨ n.WrittenPlain) :=
  h.natOrDigits? System.Platform.numBits_pos JsonNumber.toUSize?_eq USize.toNat_lt_two_pow_numBits (fun _ => USize.ofNat_toNat)
    fun _ h => USize.toNat_ofNat_of_lt' h

instance : JsonMeans USize where
  Means o c x := IsNatOrDigits o c x.toNat

instance {b : Nat} : FromJsonSpecBelow b USize where
  reads_ok h _ _ hx := ((read_usize h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_usize h).2 ⟨hx, hx.plain h hp⟩⟩

theorem read_int8 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : Int8} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = x.toInt) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  read_bits (g := Int8.toInt) h
    (fun n => ⟨n.le_toInt, n.toInt_lt⟩)
    (fun n => by simp)
    (fun i h1 h2 => Int8.toInt_ofInt_of_le h1 h2)

instance : JsonMeans Int8 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = x.toInt

instance {b : Nat} : FromJsonSpecBelow b Int8 where
  reads_ok h _ _ hx := ((read_int8 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_int8 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_int16 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : Int16} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = x.toInt) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  read_bits (g := Int16.toInt) h
    (fun n => ⟨n.le_toInt, n.toInt_lt⟩)
    (fun n => by simp)
    (fun i h1 h2 => Int16.toInt_ofInt_of_le h1 h2)

instance : JsonMeans Int16 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = x.toInt

instance {b : Nat} : FromJsonSpecBelow b Int16 where
  reads_ok h _ _ hx := ((read_int16 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_int16 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_int32 {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : Int32} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = x.toInt) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  read_bits (g := Int32.toInt) h
    (fun n => ⟨n.le_toInt, n.toInt_lt⟩)
    (fun n => by simp)
    (fun i h1 h2 => Int32.toInt_ofInt_of_le h1 h2)

instance : JsonMeans Int32 where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = x.toInt

instance {b : Nat} : FromJsonSpecBelow b Int32 where
  reads_ok h _ _ hx := ((read_int32 h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_int32 h).2 ⟨hx, hp.at h hx⟩⟩

theorem read_isize {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : ISize} :
    FromJson.read n = .ok x ↔ (∃ y, c = .number y ∧ y.toRat = x.toInt) ∧ (d.options.integers = .whole ∨ n.WrittenPlain) :=
  read_bits (g := ISize.toInt) h
    (fun n => ⟨n.two_pow_numBits_le_toInt, n.toInt_lt_two_pow_numBits⟩)
    (fun n => by simp)
    (fun i h1 h2 => ISize.toInt_ofInt_of_two_pow_numBits_le h1 h2)

instance : JsonMeans ISize where
  Means _ c x := ∃ y, c = .number y ∧ y.toRat = x.toInt

instance {b : Nat} : FromJsonSpecBelow b ISize where
  reads_ok h _ _ hx := ((read_isize h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_isize h).2 ⟨hx, hp.at h hx⟩⟩

/-- `{}`, without members. -/
instance : JsonMeans Unit where
  Means _ c _ := c = .object []

instance {b : Nat} : FromJsonSpecBelow b Unit where
  reads_ok {d n c} h _ {x} hx := by
    simp only [FromJson.read] at hx
    cases c with
    | object ms =>
      obtain ⟨ns, h1, h2, _⟩ := h.allMembers?
      rw [h1] at hx
      simp only at hx
      split at hx
      · cases hx
      · rw [List.eq_nil_of_length_eq_zero (show ms.length = 0 by omega)]; rfl
    | bool b =>
      cases b <;> simp [Doc.Node.allMembers?, Doc.Node.foldMembers, h.code, codeOf, kTrue, kFalse, kObject,
        Doc.Node.wrongType, Doc.Node.fail] at hx
    | _ =>
      simp [Doc.Node.allMembers?, Doc.Node.foldMembers, h.code, codeOf, kNumber, kString, kArray, kObject, kNull,
        Doc.Node.wrongType, Doc.Node.fail] at hx
  reads_exists {d n c} h _ _ := by
    rintro ⟨_, rfl⟩
    obtain ⟨ns, h1, h2, _⟩ := h.allMembers?
    refine ⟨(), ?_⟩
    simp only [FromJson.read]
    rw [h1]
    simp only
    rw [dite_eq_right (by rw [h2]; exact Nat.lt_irrefl 0)]

end JsonLib
