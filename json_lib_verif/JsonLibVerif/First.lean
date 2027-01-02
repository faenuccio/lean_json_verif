/-
# The place of a violation is the first

`Doc.parse_limit_first`, `Doc.parse_refused_first`: if a JSON text is over a limit, or refused by an option, then the
reported place is the first at which the text violates any of the limits, or any of the options. The places are those of
nodes of the document that the same text gives without limits and options. `m.start` is the first byte of the text of
the node `m`, and `Internal.position` the line and column there: `Contains.stands` (`JsonLibVerif.Source`) and
`position_text` (`JsonLibVerif.Position`).
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Resume
public import JsonLibVerif.Walk
public import JsonLibVerif.Read

public section

namespace JsonLib
open JsonLib.Internal.Json

open JsonSpec Internal

/-! ## The first of several places -/

namespace Internal

/-- The answer of a search: the first place with the property `P`, with its kind, or nothing if there is none. -/
@[expose] def IsFirst (P : Nat → ParseError.Kind → Prop) : Option (Nat × ParseError.Kind) → Prop
  | some (i, k) => P i k ∧ ∀ i' k', P i' k' → i ≤ i'
  | none => ∀ i k, ¬ P i k

variable {P Q : Nat → ParseError.Kind → Prop}

theorem IsFirst.congr {x : Option (Nat × ParseError.Kind)} (h : IsFirst P x) (e : ∀ i k, P i k ↔ Q i k) : IsFirst Q x := by
  have : P = Q := funext fun i => funext fun k => propext (e i k)
  exact this ▸ h

theorem IsFirst.none (h : ∀ i k, ¬ P i k) : IsFirst P .none := h

theorem IsFirst.earlier {x y : Option (Nat × ParseError.Kind)} (h : IsFirst P x) (h' : IsFirst Q y) :
    IsFirst (fun i k => P i k ∨ Q i k) (earlier x y) := by
  cases x with
  | none =>
    cases y with
    | none => exact fun i k hp => hp.elim (h i k) (h' i k)
    | some y => exact ⟨.inr h'.1, fun i k hp => hp.elim (fun hp => absurd hp (h i k)) (h'.2 i k)⟩
  | some x =>
    cases y with
    | none => exact ⟨.inl h.1, fun i k hp => hp.elim (h.2 i k) (fun hp => absurd hp (h' i k))⟩
    | some y =>
      show IsFirst _ (if y.1 < x.1 then some y else some x)
      split
      · next hlt => exact ⟨.inr h'.1, fun i k hp => hp.elim (fun hp => by have := h.2 i k hp; omega) (h'.2 i k)⟩
      · next hlt => exact ⟨.inl h.1, fun i k hp => hp.elim (h.2 i k) (fun hp => by have := h'.2 i k hp; omega)⟩

end Internal

/-! ## Entries and nodes -/

namespace Doc

variable {d : Doc}

theorem Contains.lt {k : Nat} {m : d.Node} (h : d.Contains k m) : m.slot < d.packed.size := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  obtain ⟨i, h1, h2, _⟩ := h.index hc
  have := (contains_entry hc).1; omega

/-- **Every number below the size of the packed index** is the place of a node of the document, a value or a name; no other is. -/
theorem exists_contains_iff {p : Nat} : (∃ k, d.Contains k (Internal.node d p)) ↔ p < d.packed.size := by
  constructor
  · rintro ⟨k, h⟩; exact h.lt
  · intro hs
    obtain ⟨c, hc⟩ := d.exists_root_says
    obtain ⟨h1, h2⟩ := contains_entry hc
    exact ⟨_, h2 p (by omega)⟩

/-- `node?` gives exactly the nodes of the document, each for its own entry. -/
theorem node?_eq_some {p : Nat} {n : d.Node} : d.node? p = some n ↔ n.entry = p ∧ ∃ k, d.Contains k n := by
  unfold node?
  constructor
  · intro h
    split at h
    · next hp =>
      cases h
      refine ⟨?_, exists_contains_iff.2 hp.2⟩
      unfold Node.entry; simp only [node_slot]; omega
    · cases h
  · rintro ⟨rfl, h⟩
    have e : n.entry / 2 = n.slot := by unfold Node.entry; omega
    rw [e, ite_eq_left ⟨by unfold Node.entry; omega, exists_contains_iff.1 (by rwa [node_eta])⟩, node_eta]

/-- Nodes stand in the order of their entries. -/
theorem Contains.start_le {k : Nat} {m m' : d.Node} (h : d.Contains k m')
    (hle : m.slot ≤ m'.slot) : m.start ≤ m'.start := by
  unfold Node.start
  rcases Nat.lt_or_eq_of_le hle with hlt | e
  · exact Nat.le_of_lt (index_ordered d.small d.valid h.lt hlt)
  · rw [e]; exact Nat.le_refl _

theorem item_kind {T : List Char} {m : d.Node} {x : Item} (h : ItemAt T d.packed m.slot x) :
    x.opens = true ↔ m.kind = .array ∨ m.kind = .object := by
  cases x with
  | name us =>
    have : m.code = kString := m.code_eq.trans h.kind
    rw [Node.kind, this]; simp [Item.opens, kindOf, kNumber, kString]
  | value c =>
    have : m.code = codeOf c := m.code_eq.trans h.code
    rw [Node.kind, this]
    cases c with
    | bool b => cases b <;> decide
    | _ => simp [Item.opens, kindOf, codeOf, kNumber, kString, kArray, kObject, kNull]

/-- The code units of a node, from the text. -/
theorem units?_ok {T : List Char} (hT : d.HasText T) {m : d.Node} {x : Item} (h : ItemAt T d.packed m.slot x)
    {us : List UInt16} : m.units? = .ok us.toArray ↔ StringIn T (unpack d.packed) (2 * m.slot) us := by
  constructor
  · intro hu
    have : ∃ us', StringIn T (unpack d.packed) (2 * m.slot) us' := by
      cases x with
      | name us' => exact ⟨us', h⟩
      | value c =>
        have hc : m.code = codeOf c := m.code_eq.trans h.code
        unfold Node.units? at hu
        split at hu
        · next hk =>
          rw [hc] at hk
          cases c with
          | string us' =>
            obtain ⟨T', hT', h'⟩ := Node.Says.saysString (d := d) (n := m) ⟨T, hT, h⟩
            cases utf8String_inj.1 (hT.trans hT'.symm)
            exact ⟨us', h'⟩
          | bool b => cases b <;> cases hk
          | _ => cases hk
        · cases hu
    obtain ⟨us', h'⟩ := this
    have := Node.SaysString.units? (d := d) (n := m) ⟨T, hT, h'⟩
    rw [hu] at this
    have : us = us' := by simpa using this
    exact this ▸ h'
  · intro h; exact Node.SaysString.units? ⟨T, hT, h⟩

/-! ## Limits -/

/-- `m` is an array or object that stands in at least `n` others. -/
@[expose] def TooDeep (d : Doc) (n : Nat) (m : d.Node) : Prop :=
  ∃ k, n ≤ k ∧ d.Contains k m ∧ (m.kind = .array ∨ m.kind = .object)

/-- `m` is a string or name of more than `n` code units. -/
@[expose] def TooLong (d : Doc) (n : Nat) (m : d.Node) : Prop :=
  ∃ k us, d.Contains k m ∧ m.units? = .ok us ∧ n < us.size

/-- The text up to the character at `i`, this included, has a number with more than `n` digits. So the first such place
is that of the first digit too many. -/
@[expose] def TooManyDigits (d : Doc) (n i : Nat) : Prop :=
  ∃ A x B, d.HasText (A ++ x :: B) ∧ i = (utf8String A).length ∧ ∃ p ∈ numerals (A ++ [x]), n < digitCount p

/-- At the byte `i` the document is over the limit that `k` names. -/
@[expose] def OverLimitAt (d : Doc) (l : Limits) (i : Nat) (k : ParseError.Kind) : Prop :=
  (∃ n, k = .overLimit .depth n ∧ l.maxDepth = some n ∧ ∃ m, d.TooDeep n m ∧ i = m.start) ∨
  (∃ n, k = .overLimit .digits n ∧ l.maxDigits = some n ∧ d.TooManyDigits n i) ∨
  (∃ n, k = .overLimit .stringLength n ∧ l.maxStringLength = some n ∧ ∃ m, d.TooLong n m ∧ i = m.start)

theorem deep?_first {n : Nat} : match deep? d.packed n 0 [] 0 with
    | some p => d.TooDeep n (Internal.node d p) ∧ ∀ m, d.TooDeep n m → p ≤ m.slot
    | none => ∀ m, ¬ d.TooDeep n m := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  obtain ⟨T, c', hT, hj, he⟩ := index_describes d.small d.valid
  cases hc.unique (d.root_says.2 ⟨T, hT, hj⟩)
  obtain ⟨hlen, hcon⟩ := contains_entry hc
  have hd := (deep?_walk (t := d.packed) (p := 0) (n := n) he (by simp) [] (by simp)).2
  have hls := (walk_lists (t := d.packed) (p := 0) he (by simp) 0).2
  have hz := sizeAt_eq (t := d.packed) (p := 0) he (by simp)
  have e : deep? d.packed n (0 + sizeAt d.packed 0) [] ([] : List Nat).length = none := by
    rw [deep?, ite_eq_right (by simp at hz; omega)]
  rw [e] at hd
  have hd : deep? d.packed n 0 [] 0 = _ := hd
  rw [hd]
  have key : ∀ i (h : i < (nodesOf 0 c).length), tooDeep n (nodesOf 0 c)[i] = true ↔ d.TooDeep n (Internal.node d i) := by
    intro i h
    have hk := item_kind (d := d) (m := Internal.node d i) (by have := hls i h; rwa [Nat.zero_add] at this)
    unfold tooDeep
    rw [Bool.and_eq_true, decide_eq_true_eq, hk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h2, hcon i h, h1⟩
    · rintro ⟨k, h1, h2, h3⟩
      obtain ⟨i', h4, h5, h6⟩ := h2.index hc
      cases (show i = i' from h5)
      exact ⟨h3, h6 ▸ h1⟩
  unfold found
  split
  · next p hp =>
    split at hp
    · next i hi =>
      cases hp
      obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      rw [Nat.zero_add]
      refine ⟨(key i h1).1 h2, fun m hm => ?_⟩
      obtain ⟨k, _, h4, _⟩ := id hm
      obtain ⟨i', h5, h6, _⟩ := h4.index hc
      refine Nat.not_lt.1 fun hlt => h3 i' (by omega) ((key i' h5).2 ?_)
      have : m = Internal.node d i' := by cases m; cases h6; rfl
      exact this ▸ hm
    · cases hp
  · next hp =>
    split at hp
    · cases hp
    · next hi =>
      intro m hm
      obtain ⟨k, _, h4, _⟩ := id hm
      obtain ⟨i', h5, h6, _⟩ := h4.index hc
      have : m = Internal.node d i' := by cases m; cases h6; rfl
      have h7 := (key i' h5).2 (this ▸ hm)
      rw [List.findIdx?_eq_none_iff.1 hi _ (List.getElem_mem h5)] at h7
      cases h7

theorem longString?_some {a : ByteArray} {t : Array Nat} {n : Nat} : ∀ (l : Nat) {p q : Nat}, t.size - p ≤ l →
    longString? a t n p = some q → ∃ m, q = p + m ∧ q < t.size ∧ isLong a t n q = true ∧
      ∀ m' < m, isLong a t n (p + m') = false := by
  intro l
  induction l with
  | zero => intro p q hl h; rw [longString?, ite_eq_right (by omega)] at h; cases h
  | succ l ih =>
    intro p q hl h
    by_cases hp : p < t.size
    · rw [longString?_step hp] at h
      split at h
      · next hh => cases h; exact ⟨0, rfl, hp, hh, fun m' h => by omega⟩
      · next hh =>
        obtain ⟨m, rfl, h1, h2, h3⟩ := ih (by omega) h
        refine ⟨m + 1, by omega, h1, h2, fun m' hm' => ?_⟩
        cases m' with
        | zero => exact Bool.eq_false_iff.2 hh
        | succ m' => have := h3 m' (by omega); rwa [show p + (m' + 1) = p + 1 + m' by omega]
    · rw [longString?, ite_eq_right hp] at h; cases h

theorem longString?_first {n : Nat} : match longString? d.bytes d.packed n 0 with
    | some p => d.TooLong n (Internal.node d p) ∧ ∀ m, d.TooLong n m → p ≤ m.slot
    | none => ∀ m, ¬ d.TooLong n m := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  obtain ⟨T, c', hT, hj, he⟩ := index_describes d.small d.valid
  cases hc.unique (d.root_says.2 ⟨T, hT, hj⟩)
  obtain ⟨hlen, hcon⟩ := contains_entry hc
  have hls := (walk_lists (t := d.packed) (p := 0) he (by simp) 0).2
  have key : ∀ i, i < d.packed.size → (isLong d.bytes d.packed n i = true ↔ d.TooLong n (Internal.node d i)) := by
    intro i h
    have hi : i < (nodesOf 0 c).length := by omega
    have hat := hls i hi
    rw [Nat.zero_add] at hat
    constructor
    · intro hl
      have hk : Node.code (d := d) (Internal.node d i) = kString := by
        unfold isLong at hl
        simp only [Bool.and_eq_true] at hl
        exact eq_of_beq hl.1.1
      obtain ⟨us, hu⟩ : ∃ us, Node.units? (d := d) (Internal.node d i) = .ok us :=
        ⟨_, by unfold Node.units?; rw [ite_eq_left hk]⟩
      have hs := (units?_ok (m := Internal.node d i) hT hat (us := us.toList)).1 (by simpa using hu)
      rw [node_slot] at hs
      refine ⟨_, us, hcon i hi, hu, Nat.not_le.1 fun hle => ?_⟩
      rw [(isLong_eq d.small hT hs).2 (by simpa using hle)] at hl; cases hl
    · rintro ⟨_, us, _, hu, hlt⟩
      have hs := (units?_ok (m := Internal.node d i) hT hat (us := us.toList)).1 (by simpa using hu)
      rw [node_slot] at hs
      refine Bool.not_eq_false _ |>.mp fun hf => ?_
      have := (isLong_eq d.small hT hs).1 hf
      simp at this; omega
  split
  · next p hp =>
    obtain ⟨i, rfl, h1, h2, h3⟩ := longString?_some _ (Nat.le_refl _) hp
    simp only [Nat.zero_add] at h1 h2 h3 ⊢
    refine ⟨(key i h1).1 h2, fun m hm => ?_⟩
    obtain ⟨k, _, h4, _⟩ := id hm
    obtain ⟨i', h6⟩ : ∃ i', m.slot = i' := ⟨_, rfl⟩
    have h5 := h6 ▸ h4.lt
    refine Nat.not_lt.1 fun hlt => ?_
    have : m = Internal.node d i' := by cases m; cases h6; rfl
    have h7 := (key i' h5).2 (this ▸ hm)
    rw [h3 i' (by omega)] at h7; cases h7
  · next hp =>
    intro m hm
    obtain ⟨k, _, h4, _⟩ := id hm
    obtain ⟨i', h6⟩ : ∃ i', m.slot = i' := ⟨_, rfl⟩
    have h5 := h6 ▸ h4.lt
    have : m = Internal.node d i' := by cases m; cases h6; rfl
    have h7 := (key i' h5).2 (this ▸ hm)
    have := (longString?_iff _ (Nat.le_refl _)).1 hp i' (by omega)
    rw [Nat.zero_add] at this
    rw [this] at h7; cases h7

/-! ### Digits -/

/-- The search goes through the text from the front: in a beginning of the text it finds the same, if this is in it. -/
theorem longNumber?_take {a b : ByteArray} {n : Nat} (hb : ∃ r, a.data.toList = b.data.toList ++ r) : ∀ (l : Nat)
    {i k : Nat} {q : Bool}, a.size - i ≤ l → longNumber? b n i k q =
      match longNumber? a n i k q with | some j => if j < b.size then some j else none | none => none := by
  have hle : b.size ≤ a.size := by
    obtain ⟨r, hr⟩ := hb
    have := congrArg List.length hr
    simp only [List.length_append, Array.length_toList] at this
    show b.data.size ≤ a.data.size; omega
  have hget : ∀ i (h : i < b.size), b[i] = a[i]'(Nat.lt_of_lt_of_le h hle) := by
    intro i h
    obtain ⟨r, hr⟩ := hb
    show b.data[i] = a.data[i]'(Nat.lt_of_lt_of_le h hle)
    rw [← Array.getElem_toList, ← Array.getElem_toList]
    simp only [hr]
    rw [List.getElem_append_left]
  have hge : ∀ (l : Nat) {i k j : Nat} {q : Bool}, a.size - i ≤ l → longNumber? a n i k q = some j → i ≤ j := by
    intro l
    induction l with
    | zero => intro i k j q hl h; rw [longNumber?, dite_eq_right (by omega)] at h; cases h
    | succ l ih =>
      intro i k j q hl h
      rw [longNumber?] at h
      simp only at h
      repeat' split at h
      all_goals first
        | cases h; done
        | (cases h; exact Nat.le_refl _)
        | (have := ih (by omega) h; omega)
  intro l
  induction l with
  | zero =>
    intro i k q hl
    rw [longNumber?, dite_eq_right (by omega), longNumber?, dite_eq_right (by omega)]
  | succ l ih =>
    intro i k q hl
    by_cases hi : i < b.size
    · rw [longNumber?, dite_eq_left hi, longNumber?.eq_def a, dite_eq_left (Nat.lt_of_lt_of_le hi hle)]
      simp only [hget i hi]
      cases q with
      | true =>
        simp only [ite_true]
        split <;> exact ih (by omega)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases h1 : isDigit (a[i]'(Nat.lt_of_lt_of_le hi hle)) with
        | true =>
          simp only [ite_true]
          by_cases h2 : n ≤ k
          · rw [ite_eq_left h2, ite_eq_left h2]; simp only; rw [ite_eq_left hi]
          · rw [ite_eq_right h2, ite_eq_right h2]; exact ih (by omega)
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          split <;> exact ih (by omega)
    · rw [longNumber?, dite_eq_right hi]
      split
      · next j hj => rw [ite_eq_right]; have := hge _ (Nat.le_refl _) hj; omega
      · rfl

theorem longNumber?_digit {a : ByteArray} {n : Nat} : ∀ (l : Nat) {i k j : Nat} {q : Bool}, a.size - i ≤ l →
    longNumber? a n i k q = some j → ∃ h : j < a.size, isDigit a[j] = true := by
  intro l
  induction l with
  | zero => intro i k j q hl h; rw [longNumber?, dite_eq_right (by omega)] at h; cases h
  | succ l ih =>
    intro i k j q hl h
    rw [longNumber?] at h
    simp only at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (cases h; exact ⟨by assumption, by assumption⟩)
      | exact ih (by omega) h

/-- The character that contains the byte `i`. -/
theorem char_at : ∀ {T : List Char} {i : Nat}, i < (utf8String T).length →
    ∃ A x B, T = A ++ x :: B ∧ (utf8String A).length ≤ i ∧ i < (utf8String A).length + (utf8 x).length
  | [], i, h => by simp at h
  | c :: T, i, h => by
    have e : (utf8String (c :: T)).length = (utf8 c).length + (utf8String T).length := by simp [utf8String]
    by_cases hlt : i < (utf8 c).length
    · exact ⟨[], c, T, rfl, Nat.zero_le _, by simpa using hlt⟩
    · obtain ⟨A, x, B, rfl, h1, h2⟩ := char_at (T := T) (i := i - (utf8 c).length) (by omega)
      have e : (utf8String (c :: A)).length = (utf8 c).length + (utf8String A).length := by simp [utf8String]
      exact ⟨c :: A, x, B, rfl, by omega, by omega⟩

/-- A digit is a character of its own. -/
theorem digit_start {a : ByteArray} {A B : List Char} {x : Char} (hT : utf8String (A ++ x :: B) = a.data.toList) {i : Nat}
    (hi : i < a.size) (hd : isDigit a[i] = true) (h1 : (utf8String A).length ≤ i)
    (h2 : i < (utf8String A).length + (utf8 x).length) : i = (utf8String A).length := by
  have hd := isDigit_toNat.1 hd
  have e : utf8String (A ++ x :: B) = utf8String A ++ (utf8 x ++ utf8String B) := by simp [utf8String]
  have hb : a[i] = (utf8 x)[i - (utf8String A).length]'(by omega) := by
    show a.data[i] = _
    rw [← Array.getElem_toList]
    simp only [← hT, e]
    rw [List.getElem_append_right h1, List.getElem_append_left]
  rcases utf8_classes x with ⟨_, e⟩ | ⟨_, b, r, e, h⟩
  · rw [e] at h2; simp at h2; omega
  · have := h a[i] (by rw [hb, ← e]; exact List.getElem_mem _)
    omega

theorem longNumber?_first {n : Nat} : match longNumber? d.bytes n 0 0 false with
    | some i => d.TooManyDigits n i ∧ ∀ i', d.TooManyDigits n i' → i ≤ i'
    | none => ∀ i, ¬ d.TooManyDigits n i := by
  have key : ∀ {A x B}, d.HasText (A ++ x :: B) → ((∃ p ∈ numerals (A ++ [x]), n < digitCount p) ↔
      ∃ j, longNumber? d.bytes n 0 0 false = some j ∧ j < (utf8String A).length + (utf8 x).length) := by
    intro A x B hT
    let b : ByteArray := ⟨(utf8String (A ++ [x])).toArray⟩
    have hb : utf8String (A ++ [x]) = b.data.toList := rfl
    have hs : b.size = (utf8String A).length + (utf8 x).length := by
      show (utf8String (A ++ [x])).toArray.size = _
      simp [utf8String]
    have h1 := longNumber?_eq (n := n) hb
    have h2 := longNumber?_take (a := d.bytes) (b := b) (n := n)
      ⟨utf8String B, by rw [← hb, ← JsonSpec.utf8String_append, List.append_assoc]; exact hT.symm⟩ _ (i := 0) (k := 0)
      (q := false) (Nat.le_refl _)
    have h3 : (∃ p ∈ numerals (A ++ [x]), n < digitCount p) ↔ longNumber? b n 0 0 false ≠ none := by
      rw [ne_eq, h1]
      constructor
      · rintro ⟨p, hp, h⟩ h'; have := h' p hp; omega
      · intro h; exact Classical.byContradiction fun h' => h fun p hp => Nat.not_lt.1 fun hlt => h' ⟨p, hp, hlt⟩
    rw [h3, h2, hs]
    cases longNumber? d.bytes n 0 0 false with
    | none => simp
    | some j => simp
  split
  · next i hi =>
    obtain ⟨hlt, hd⟩ := longNumber?_digit _ (Nat.le_refl _) hi
    constructor
    · obtain ⟨T, c', hT, _, _⟩ := index_describes d.small d.valid
      have hlt' : i < (utf8String T).length := by rw [hT, Array.length_toList]; exact hlt
      obtain ⟨A, x, B, rfl, h1, h2⟩ := char_at hlt'
      exact ⟨A, x, B, hT, digit_start hT hlt hd h1 h2, (key hT).2 ⟨i, hi, h2⟩⟩
    · rintro _ ⟨A, x, B, hT, rfl, h⟩
      obtain ⟨j, hj, h2⟩ := (key hT).1 h
      rw [hi] at hj; cases hj
      refine Nat.not_lt.1 fun h1 => ?_
      have := digit_start hT hlt hd (Nat.le_of_lt h1) h2
      omega
  · next hi =>
    rintro _ ⟨A, x, B, hT, rfl, h⟩
    obtain ⟨j, hj, _⟩ := (key hT).1 h
    rw [hi] at hj; cases hj

/-- The search for what is over a limit finds the first place. -/
theorem overLimit?_first {l : Limits} : IsFirst (d.OverLimitAt l) (overLimit? d.bytes l d.packed) := by
  unfold overLimit?
  refine (IsFirst.earlier (P := fun i k => ∃ n, k = .overLimit .depth n ∧ l.maxDepth = some n ∧
    ∃ m, d.TooDeep n m ∧ i = m.start) ?_ (IsFirst.earlier (P := fun i k => ∃ n, k = .overLimit .digits n ∧
    l.maxDigits = some n ∧ d.TooManyDigits n i) (Q := fun i k => ∃ n, k = .overLimit .stringLength n ∧
    l.maxStringLength = some n ∧ ∃ m, d.TooLong n m ∧ i = m.start) ?_ ?_)).congr fun i k => Iff.rfl
  · cases l.maxDepth with
    | none => exact fun i k ⟨_, _, h, _⟩ => by cases h
    | some n =>
      have := deep?_first (d := d) (n := n)
      simp only
      cases h : deep? d.packed n 0 [] 0 with
      | none => rw [h] at this; exact fun i k ⟨_, _, h, m, hm, _⟩ => by cases h; exact this m hm
      | some p =>
        rw [h] at this
        obtain ⟨h1, h2⟩ := this
        refine ⟨⟨n, rfl, rfl, Internal.node d p, h1, rfl⟩, ?_⟩
        rintro _ _ ⟨_, _, h, m, hm, rfl⟩
        cases h
        obtain ⟨_, _, h4, _⟩ := id hm
        exact h4.start_le (h2 m hm)
  · cases l.maxDigits with
    | none => exact fun i k ⟨_, _, h, _⟩ => by cases h
    | some n =>
      have := longNumber?_first (d := d) (n := n)
      simp only
      cases h : longNumber? d.bytes n 0 0 false with
      | none => rw [h] at this; exact fun i k ⟨_, _, h, hm⟩ => by cases h; exact this i hm
      | some p =>
        rw [h] at this
        refine ⟨⟨n, rfl, rfl, this.1⟩, ?_⟩
        rintro _ _ ⟨_, _, h, hm⟩
        cases h; exact this.2 _ hm
  · cases l.maxStringLength with
    | none => exact fun i k ⟨_, _, h, _⟩ => by cases h
    | some n =>
      have := longString?_first (d := d) (n := n)
      simp only
      cases h : longString? d.bytes d.packed n 0 with
      | none => rw [h] at this; exact fun i k ⟨_, _, h, m, hm, _⟩ => by cases h; exact this m hm
      | some p =>
        rw [h] at this
        obtain ⟨h1, h2⟩ := this
        refine ⟨⟨n, rfl, rfl, Internal.node d p, h1, rfl⟩, ?_⟩
        rintro _ _ ⟨_, _, h, m, hm, rfl⟩
        cases h
        obtain ⟨_, _, h4, _⟩ := id hm
        exact h4.start_le (h2 m hm)

/-! ## Options -/

/-- The string or name `m` has its first lone surrogate `u` at the byte `i` of the document: what stands in the string
before this byte, `B`, says the code units `us₁`, all of them in characters. -/
@[expose] def LoneAt (d : Doc) (m : d.Node) (u : UInt16) (i : Nat) : Prop :=
  ∃ us₁ us₂ B R, m.units? = .ok (us₁ ++ u :: us₂).toArray ∧
    characters (us₁ ++ u :: us₂) = characters us₁ ++ none :: characters us₂ ∧ none ∉ characters us₁ ∧
    Rfc8259.Matches .string ('"' :: B ++ ['"']) us₁ ∧ d.bytes.data.toList.drop (m.start + 1) = utf8String B ++ R ∧
    i = m.start + 1 + (utf8String B).length

/-- The names `us` and `us'` are equal for the options: after the replacement of lone surrogates if this is asked for. -/
@[expose] def _root_.JsonLib.ReadOptions.SameName (o : ReadOptions) (us us' : List UInt16) : Prop :=
  us = us' ∨ o.loneSurrogates = .replace ∧ o.text us = o.text us'

/-- The name `m` of a member of the object `n` is equal to that of an earlier member; it says `us`. -/
@[expose] def Repeats (d : Doc) (o : ReadOptions) (n m : d.Node) (us : List UInt16) : Prop :=
  ∃ ms, n.allMembers? = .ok ms ∧ ∃ j j', ∃ (hj : j < j') (hj' : j' < ms.size), m = ms[j'].1 ∧
    m.units? = .ok us.toArray ∧ ∃ us', ms[j].1.units? = .ok us'.toArray ∧ o.SameName us' us

/-- At the node `n` the options `o` refuse the document, at the byte `i` and for the reason `k`. A name is shown with
its lone surrogates replaced. -/
@[expose] def RefusedIn (d : Doc) (o : ReadOptions) (n : d.Node) (i : Nat) (k : ParseError.Kind) : Prop :=
  (∃ u, k = .loneSurrogate u ∧ o.loneSurrogates = .reject ∧ d.LoneAt n u i) ∨
  (∃ m us, k = .repeatedName (String.ofList ((characters us).map (·.getD '\uFFFD'))) ∧ o.repeatedNames = .reject ∧
    d.Repeats o n m us ∧ i = m.start)

/-- The same for the whole document. -/
@[expose] def RefusedAt (d : Doc) (o : ReadOptions) (i : Nat) (k : ParseError.Kind) : Prop :=
  ∃ h n, d.Contains h n ∧ d.RefusedIn o n i k

end Doc

namespace Internal

/-! ### Lone surrogates -/

theorem charText_ne_nil {B : List Char} {us : List UInt16} (h : CharText B us) : us ≠ [] := by
  have hu : ∀ c, utf16 c ≠ [] := fun c => by unfold utf16; split <;> simp
  cases h with
  | unescaped | escape => exact hu _
  | unicode => simp

/-- What stands behind a beginning of a string that says `us`. -/
theorem charsText_cancel {B : List Char} {us : List UInt16} (h : CharsText B us) : ∀ {D : List Char} {vs : List UInt16},
    CharsText (B ++ D) vs → ∃ us', vs = us ++ us' ∧ CharsText D us' := by
  induction h with
  | nil => exact fun h => ⟨_, rfl, h⟩
  | @cons x B' ux us' hx _ ih =>
    intro D vs h
    have : ∃ vs', vs = ux ++ vs' ∧ CharsText (B' ++ D) vs' := by
      rw [List.append_assoc] at h
      cases hx with
      | unescaped hc => obtain ⟨_, vs', h1, h2⟩ := (JsonSpec.charsText_cons_iff_isUnescaped hc.2.2).1 h; exact ⟨vs', h1, h2⟩
      | @escape e c he =>
        have hu : e ≠ 'u' := by rintro rfl; exact absurd (simpleEscape_eq he).2.1 (by decide)
        obtain ⟨c', vs', h1, h2, h3⟩ := (JsonSpec.charsText_escape_iff hu).1 h
        refine ⟨vs', ?_, h3⟩
        have e1 := CharsText.cons (.escape he) .nil
        have e2 := CharsText.cons (.escape h1) .nil
        have := e1.unique e2
        simp only [List.append_nil] at this
        rw [this]; exact h2
      | unicode hn => obtain ⟨vs', h1, h2⟩ := (JsonSpec.charsText_unicode_iff hn).1 h; exact ⟨vs', h1, h2⟩
    obtain ⟨vs', rfl, h'⟩ := this
    obtain ⟨us'', rfl, h''⟩ := ih h'
    exact ⟨us'', by simp, h''⟩

theorem charsText_nil {D : List Char} (h : CharsText D []) : D = [] := by
  generalize e : ([] : List UInt16) = us at h
  cases h with
  | nil => rfl
  | cons hx _ => exact absurd (List.append_eq_nil_iff.1 e.symm).1 (charText_ne_nil hx)

/-- The code units before the first lone surrogate. -/
theorem first_lone_unique {us : List UInt16} {u u' : UInt16} {a b a' b' : List UInt16} (e : us = a ++ u :: b)
    (h : characters us = characters a ++ none :: characters b) (hn : none ∉ characters a) (e' : us = a' ++ u' :: b')
    (h' : characters us = characters a' ++ none :: characters b') (hn' : none ∉ characters a') : a = a' := by
  have key : ∀ {l r l' r' : List (Option Char)}, l ++ none :: r = l' ++ none :: r' → none ∉ l → none ∉ l' → l = l' := by
    intro l
    induction l with
    | nil =>
      intro r l' r' h _ hl'
      cases l' with
      | nil => rfl
      | cons x l' => cases h; simp at hl'
    | cons x l ih =>
      intro r l' r' h hl hl'
      cases l' with
      | nil => cases h; simp at hl
      | cons y l' =>
        obtain ⟨rfl, h2⟩ := List.cons.inj h
        rw [ih (r := r) (r' := r') h2 (fun hm => hl (by simp [hm])) (fun hm => hl' (by simp [hm]))]
  have hc := key (h.symm.trans h') hn hn'
  -- strings without lone surrogates are determined by their characters
  have back : ∀ {a : List UInt16}, none ∉ characters a → ∃ S, a = utf16String S ∧ characters a = S.map some := by
    intro a ha
    have : ∃ S : List Char, characters a = S.map some := by
      generalize characters a = l at ha
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons x l ih =>
        cases x with
        | none => simp at ha
        | some c => obtain ⟨S, hS⟩ := ih (fun h => ha (by simp [h])); exact ⟨c :: S, by rw [hS]; rfl⟩
    obtain ⟨S, hS⟩ := this
    exact ⟨S, characters_eq_map_some_iff.1 hS, hS⟩
  obtain ⟨S, rfl, h1⟩ := back hn
  obtain ⟨S', rfl, h2⟩ := back hn'
  rw [h1, h2] at hc
  rw [(List.map_inj_right (fun _ _ h => Option.some.inj h)).1 hc]

end Internal

namespace Doc

/-- The place of the first lone surrogate in a string is determined. -/
theorem loneAt_unique {d : Doc} {m : d.Node} {us : List UInt16} (hu : m.units? = .ok us.toArray) {B : List Char} {R : List UInt8}
    (hB : CharsText B us) (hd : d.bytes.data.toList.drop (m.start + 1) = utf8String B ++ 0x22 :: R) {u u' : UInt16}
    {l i : Nat} (h : LonePlace B us u l) (h' : d.LoneAt m u' i) : i = m.start + 1 + l := by
  obtain ⟨B₁, B₂, us₁, us₂, rfl, e1, h1, h2, h3, rfl⟩ := h
  obtain ⟨vs₁, vs₂, C, R', e2, h4, h5, h6, h7, rfl⟩ := h'
  rw [hu] at e2
  have e2 : us = vs₁ ++ u' :: vs₂ := by simpa using e2
  have e3 := first_lone_unique e1 h1 h2 e2 (e2 ▸ h4) h5
  subst e3
  obtain ⟨C', hC, h6⟩ := JsonSpec.Rfc8259.matches_string_iff.1 h6
  have hC : C = C' := by simpa using hC
  subst hC
  -- the two beginnings say the same, and the shorter is one of the longer
  have same : ∀ {X Y : List Char}, X <+: Y → CharsText X us₁ → CharsText Y us₁ → X = Y := by
    rintro X _ ⟨D, rfl⟩ hX hY
    obtain ⟨w, h, hD⟩ := charsText_cancel hX hY
    have : w = [] := by simpa using h
    subst this
    rw [charsText_nil hD, List.append_nil]
  suffices C = B₁ by rw [this]
  have dec : ∀ (X : List Char) (r : List UInt8), String.Internal.utf8DecodeList (utf8String X ++ r) =
      X ++ String.Internal.utf8DecodeList r := by
    intro X r
    induction X with
    | nil => rfl
    | cons c X ih =>
      have e : utf8String (c :: X) ++ r = String.utf8EncodeChar c ++ (utf8String X ++ r) := by
        simp [utf8String, utf8_eq_utf8EncodeChar]
      rw [e, String.Internal.utf8DecodeList_utf8EncodeChar_append, ih]; rfl
  rw [h7, JsonSpec.utf8String_append, List.append_assoc] at hd
  have hd := congrArg String.Internal.utf8DecodeList hd
  rw [dec, dec] at hd
  rcases List.append_eq_append_iff.1 hd with ⟨D, rfl, _⟩ | ⟨D, rfl, _⟩
  · exact same ⟨D, rfl⟩ h6 h3
  · exact (same ⟨D, rfl⟩ h3 h6).symm

end Doc

namespace Internal

/-! ### Repeated names -/

theorem nameKey_iff {o : ReadOptions} {k k' : List UInt16} : nameKey (o.loneSurrogates == .replace) k =
    nameKey (o.loneSurrogates == .replace) k' ↔ o.SameName k k' := by
  by_cases hr : o.loneSurrogates = .replace
  · have e' : ∀ us, charsOf true us = some ((characters us).map (·.getD '\uFFFD')) := fun _ => rfl
    have hinj : ∀ {a b : List Char}, String.ofList a = String.ofList b ↔ a = b := ofList_inj
    unfold nameKey ReadOptions.SameName ReadOptions.text
    simp only [hr, beq_self_eq_true, e', Sum.inl.injEq, ite_true, true_and, Option.some.injEq, hinj]
    exact ⟨.inr, fun h => h.elim (fun h => by rw [h]) id⟩
  · have hf : (o.loneSurrogates == .replace) = false := beq_eq_false_iff_ne.2 hr
    rw [hf]
    constructor
    · intro h
      left
      unfold nameKey at h
      cases e : charsOf false k with
      | some cs =>
        cases e' : charsOf false k' with
        | some cs' =>
          simp only [e, e', Sum.inl.injEq] at h
          rw [charsOf_false_some e, charsOf_false_some e', h]
        | none => simp only [e, e', reduceCtorEq] at h
      | none =>
        cases e' : charsOf false k' with
        | some cs' => simp only [e, e', reduceCtorEq] at h
        | none =>
          simp only [e, e', Sum.inr.injEq] at h
          exact List.toArray_inj h
    · rintro (rfl | ⟨h, _⟩)
      · rfl
      · exact absurd h hr

/-- The name at `j` repeats one before it, or one that has been seen. -/
@[expose] def Old (seen : NameSet) (ks : List (List Char ⊕ Array UInt16)) (j : Nat) : Prop :=
  ∃ x, ks[j]? = some x ∧ (Seen seen x ∨ ∃ i, i < j ∧ ks[i]? = some x)

theorem old_succ {seen seen' : NameSet} {x : List Char ⊕ Array UInt16} (h : ∀ y, Seen seen' y ↔ x = y ∨ Seen seen y)
    {ks : List (List Char ⊕ Array UInt16)} {j : Nat} : Old seen' ks j ↔ Old seen (x :: ks) (j + 1) := by
  unfold Old
  simp only [List.getElem?_cons_succ, h]
  refine exists_congr fun y => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ((rfl | h) | ⟨i, hi, h⟩)
    · exact .inr ⟨0, by omega, rfl⟩
    · exact .inl h
    · exact .inr ⟨i + 1, by omega, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact .inl (.inr h)
    · cases i with
      | zero => exact .inl (.inl (Option.some.inj h))
      | succ i => exact .inr ⟨i, by omega, h⟩

theorem repeatedName?_first {a : ByteArray} (hs : a.size < USize.size) {T : List Char}
    (hT : utf8String T = a.data.toList) {r : Bool} {t : Array Nat} {stop q : Nat} :
    ∀ {ms : List (List UInt16 × Content)} {p : Nat} {es : List Nat} {seen : NameSet}, Members T (2 * p) es ms →
      es <+: (unpack t).toList.drop (2 * p) → 2 * stop = 2 * p + es.length → repeatedName? a r t p stop seen = some q →
      ∃ j, (memberStarts t p stop)[j]? = some q ∧ Old seen (ms.map fun m => nameKey r m.1) j ∧
        ∀ i < j, ¬ Old seen (ms.map fun m => nameKey r m.1) i := by
  intro ms
  induction ms with
  | nil =>
    intro p es seen h _ hs hq
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · rw [repeatedName?, dite_eq_right (by simp at hs; omega)] at hq; cases hq
    · cases e
  | cons c cs ih =>
    intro p es seen h hl hs' hq
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r', k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    simp only [List.length_cons, List.length_append] at hs'
    have hl1 : e ++ r' <+: (unpack t).toList.drop (2 * (p + 1)) := prefix_tail (l := [k₁, k₂]) hl
    have hl2 := (List.prefix_append e r').trans hl1
    have hp := entryAt_prefix hl (i := 0) (by simp)
    have hp' := entryAt_prefix hl (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero, size_unpack] at hp hp'
    have ha := after_eq (p := p + 1) h1 hl2
    have hl3 := prefix_tail hl1
    rw [← ha] at hl3
    rw [show 2 * p + 2 + e.length = 2 * after t (p + 1) from ha.symm] at h2
    have hin : StringIn T (unpack t) (2 * p) k := by rw [StringIn, hp.2, hp'.2]; exact hk
    have step := fun seen hq => ih (seen := seen) h2 hl3 (by omega) hq
    rw [memberStarts, ite_eq_left (by omega), dite_eq_left ⟨by omega, by omega⟩]
    rw [repeatedName?, dite_eq_left ⟨by omega, by omega⟩] at hq
    simp only [startAt_eq, stringAt_eq hin.kind, hp.2, hp'.2, string?_eq hk hs hT, units_entry hk hs hT,
      show p < after t (p + 1) by omega, dite_true] at hq
    rw [List.map_cons]
    have here : ∀ {x}, Seen seen x → ∀ l : List (List Char ⊕ Array UInt16), Old seen (x :: l) 0 ∧ ∀ i < 0, ¬ Old seen (x :: l) i :=
      fun h l => ⟨⟨_, rfl, .inl h⟩, fun i hi => by omega⟩
    have later : ∀ {x} {seen' : NameSet}, (∀ y, Seen seen' y ↔ x = y ∨ Seen seen y) → ¬ Seen seen x →
        repeatedName? a r t (after t (p + 1)) stop seen' = some q →
        ∃ j, (p :: memberStarts t (after t (p + 1)) stop)[j]? = some q ∧
          Old seen (x :: cs.map fun m => nameKey r m.1) j ∧ ∀ i < j, ¬ Old seen (x :: cs.map fun m => nameKey r m.1) i := by
      intro x seen' hy hx hq
      obtain ⟨j, h3, h4, h5⟩ := step seen' hq
      refine ⟨j + 1, h3, (old_succ hy).1 h4, fun i hi => ?_⟩
      cases i with
      | zero =>
        rintro ⟨y, hy', h | ⟨i, hi, _⟩⟩
        · cases hy'; exact hx h
        · omega
      | succ i => exact fun h => h5 i (by omega) ((old_succ hy).2 h)
    cases hcs : charsOf r k with
    | some s =>
      have ek : nameKey r k = .inl s := by rw [nameKey, hcs]
      simp only [hcs, Option.map_some] at hq
      simp only [ek]
      split at hq
      · next hm => cases hq; exact ⟨0, rfl, here (x := .inl s) hm _⟩
      · next hm =>
        refine later (fun y => ?_) hm hq
        cases y with
        | inl y => simp only [Seen, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, ofList_inj, Sum.inl.injEq]
        | inr y => simp [Seen]
    | none =>
      have ek : nameKey r k = .inr k.toArray := by rw [nameKey, hcs]
      simp only [hcs, Option.map_none] at hq
      simp only [ek]
      split at hq
      · next hm => cases hq; exact ⟨0, rfl, here (x := .inr k.toArray) hm _⟩
      · next hm =>
        refine later (fun y => ?_) hm hq
        cases y with
        | inl y => simp [Seen]
        | inr y => simp only [Seen, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, Sum.inr.injEq]

theorem memberStarts_increase {t : Array Nat} {stop : Nat} : ∀ (n : Nat) {p : Nat}, t.size - p ≤ n →
    (∀ q ∈ memberStarts t p stop, p ≤ q) ∧ (memberStarts t p stop).Pairwise (· < ·) := by
  intro n
  induction n with
  | zero =>
    intro p hn
    rw [memberStarts]
    split
    · rw [dite_eq_right (by omega)]; simp
    · simp
  | succ n ih =>
    intro p hn
    rw [memberStarts]
    split
    · split
      · next h =>
        obtain ⟨h1, h2⟩ := ih (p := after t (p + 1)) (by omega)
        refine ⟨fun q hq => ?_, List.pairwise_cons.2 ⟨fun q hq => by have := h1 q hq; omega, h2⟩⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Nat.le_refl _
        · have := h1 q hq; omega
      · simp
    · simp

/-- The search through all entries: the first of what is found at each. -/
theorem refused?_first {a : ByteArray} {o : ReadOptions} {t : Array Nat} {P : Nat → Nat → ParseError.Kind → Prop}
    {Q : Nat → ParseError.Kind → Prop} : ∀ (n : Nat) {p : Nat} {x : Option (Nat × ParseError.Kind)}, t.size - p ≤ n →
    (∀ m, p + m < t.size → IsFirst (P (p + m)) (refusedAt a o t (p + m))) → IsFirst Q x →
    IsFirst (fun i k => Q i k ∨ ∃ m, p + m < t.size ∧ P (p + m) i k) (refused? a o t p x) := by
  intro n
  induction n generalizing Q with
  | zero =>
    intro p x hn _ hx
    rw [refused?_end (by omega)]
    exact hx.congr fun i k => ⟨.inl, fun h => h.elim id fun ⟨m, hm, _⟩ => by omega⟩
  | succ n ih =>
    intro p x hn hP hx
    by_cases hp : p < t.size
    · rw [refused?_step hp]
      refine (ih (p := p + 1) (by omega) (fun m hm => ?_) (hx.earlier (hP 0 hp))).congr fun i k => ⟨?_, ?_⟩
      · have := hP (m + 1) (by omega)
        rwa [show p + (m + 1) = p + 1 + m by omega] at this
      · rintro ((h | h) | ⟨m, hm, h⟩)
        · exact .inl h
        · exact .inr ⟨0, hp, h⟩
        · exact .inr ⟨m + 1, by omega, by rwa [show p + (m + 1) = p + 1 + m by omega]⟩
      · rintro (h | ⟨m, hm, h⟩)
        · exact .inl (.inl h)
        · cases m with
          | zero => exact .inl (.inr h)
          | succ m => exact .inr ⟨m, by omega, by rwa [show p + (m + 1) = p + 1 + m by omega] at h⟩
    · rw [refused?_end hp]
      exact hx.congr fun i k => ⟨.inl, fun h => h.elim id fun ⟨m, hm, _⟩ => by omega⟩

end Internal

namespace Doc

variable {d : Doc}

/-- At one node. -/
theorem refusedAt_first {o : ReadOptions} {h : Nat} {n : d.Node} (hn : d.Contains h n) {x : Item} {T : List Char}
    (hT : d.HasText T) (hx : ItemAt T d.packed n.slot x) :
    IsFirst (d.RefusedIn o n) (refusedAt d.bytes o d.packed n.slot) := by
  have noLone : (∀ us, n.units? ≠ .ok us) → ∀ u i, ¬ d.LoneAt n u i := fun h u i ⟨_, _, _, _, hu, _⟩ => h _ hu
  have noMembers : (∀ ms, n.allMembers? ≠ .ok ms) → ∀ m us, ¬ d.Repeats o n m us := fun h m us ⟨_, hu, _⟩ => h _ hu
  by_cases hk : n.code = kString
  · -- a string
    have nm := noMembers fun ms h => by
      rw [allMembers?_starts, ite_eq_right (by rw [hk]; decide)] at h; cases h
    obtain ⟨us₀, hu⟩ : ∃ us, n.units? = .ok us := ⟨_, by unfold Node.units?; rw [ite_eq_left hk]⟩
    obtain ⟨us, rfl⟩ : ∃ us : List UInt16, us₀ = us.toArray := ⟨us₀.toList, by simp⟩
    have hs := (units?_ok hT hx).1 hu
    unfold refusedAt
    simp only [show kindAt d.packed n.slot = kString from hk, ite_true, startAt_eq, stringAt_eq hs.kind]
    by_cases ho : o.loneSurrogates = .reject
    · have ho' : (o.loneSurrogates == .reject) = true := by rw [ho]; rfl
      rw [ho', Bool.true_and]
      rcases loneFrom_entry hs d.small hT with ⟨h1, h2⟩ | ⟨h1, j, u, h2, h3, B, R, l, hB, hd, hj, hl⟩
      · have e : (if (entryAt (unpack d.packed) (2 * n.slot + 1) % 2 == 1) = true then
            (loneFrom d.bytes (entryAt (unpack d.packed) (2 * n.slot) / 8 + 1).toUSize
                (entryAt (unpack d.packed) (2 * n.slot + 1) / 2 - 1).toUSize).map
              (fun (j, u) => (j.toNat, ParseError.Kind.loneSurrogate u)) else none) = none := by
          rcases h1 with h1 | h1 <;> rw [h1] <;> simp
        rw [e]
        rintro i k (⟨u, _, _, us₁, us₂, _, _, h3, h4, _⟩ | ⟨m, us, _, _, h3, _⟩)
        · rw [hu] at h3
          have h3 : us = us₁ ++ u :: us₂ := by simpa using h3
          rw [h3, h4] at h2; simp at h2
        · exact nm _ _ h3
      · rw [ite_eq_left h1, h2]
        rw [show entryAt (unpack d.packed) (2 * n.slot) / 8 = n.start from n.start_eq.symm] at hd hj
        obtain ⟨B₁, B₂, us₁, us₂, e1, e2, e3, e4, e5, e6⟩ := id hl
        refine ⟨.inl ⟨u, rfl, ho, us₁, us₂, B₁, utf8String B₂ ++ 0x22 :: R, e2 ▸ hu, e2 ▸ e3, e4,
          JsonSpec.Rfc8259.matches_string_iff.2 ⟨B₁, rfl, e5⟩, ?_, by rw [← e6]; exact hj⟩, ?_⟩
        · show _ = _
          rw [← List.append_assoc, ← JsonSpec.utf8String_append, ← e1]; exact hd
        · rintro i k (⟨u', _, _, h3⟩ | ⟨m, us, _, _, h3, _⟩)
          · rw [loneAt_unique hu hB hd hl h3]; exact Nat.le_of_eq hj
          · exact absurd h3 (nm _ _)
    · have ho' : (o.loneSurrogates == .reject) = false := beq_eq_false_iff_ne.2 ho
      rw [ho', Bool.false_and, ite_eq_right (by simp)]
      rintro i k (⟨u, _, h, _⟩ | ⟨m, us, _, _, h3, _⟩)
      · exact ho h
      · exact nm _ _ h3
  have nl := noLone fun us h => by unfold Node.units? at h; rw [ite_eq_right hk] at h; cases h
  unfold refusedAt
  simp only [show ¬ kindAt d.packed n.slot = kString from hk, ite_false]
  by_cases hk' : n.code = kObject
  · -- an object
    simp only [show kindAt d.packed n.slot = kObject from hk', ite_true]
    by_cases ho : o.repeatedNames = .reject
    · rw [ite_eq_left (by rw [ho]; rfl)]
      obtain ⟨ms, hm⟩ : ∃ ms, x = .value (.object ms) := by
        cases x with
        | name us => have : n.code = kString := n.code_eq.trans hx.kind; exact absurd this hk
        | value c =>
          have hc : n.code = codeOf c := n.code_eq.trans hx.code
          rw [hk'] at hc
          cases c with
          | object ms => exact ⟨ms, rfl⟩
          | bool b => cases b <;> cases hc
          | _ => cases hc
      subst hm
      have hsays : n.Says (.object ms) := ⟨T, hT, hx⟩
      obtain ⟨ns, h1, h2, h3⟩ := hsays.allMembers?
      obtain ⟨es, hl, he⟩ := hx
      obtain ⟨k₁, r, rfl, h4⟩ := he.object_inv
      have hsec : 2 * n.stopSlot = 2 * n.slot + 2 + r.length := (container_eq (t := d.packed) ⟨_, hl, he⟩ (.inr rfl) hl).1
      have hl' : r <+: (unpack d.packed).toList.drop (2 * (n.slot + 1)) := prefix_tail (l := [k₁, _]) hl
      have h5 := allMembers?_starts (d := d) (n := n)
      rw [ite_eq_left hk', h1, Except.ok.injEq] at h5
      have hsorted := (memberStarts_increase (t := d.packed) (stop := n.stopSlot) _ (p := n.slot + 1) (Nat.le_refl _)).2
      -- the member `j`
      have entry : ∀ {j q : Nat}, (memberStarts d.packed (n.slot + 1) n.stopSlot)[j]? = some q →
          ∃ hj : j < ns.size, ns[j].1 = (Internal.node d q) := by
        intro j q hq
        obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hq
        exact ⟨by rw [h5]; simpa using hj, by simp only [h5]; simp [e]⟩
      have key : ∀ {j : Nat} {k : List Char ⊕ Array UInt16},
          (ms.map fun m => nameKey (o.loneSurrogates == .replace) m.1)[j]? = some k →
          ∃ (hj : j < ns.size) (hj' : j < ms.length), nameKey (o.loneSurrogates == .replace) ms[j].1 = k := by
        intro j k hk
        obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hk
        have hj : j < ms.length := by simpa using hj
        exact ⟨by omega, hj, by simpa using e⟩
      have old : ∀ {j : Nat}, Old {} (ms.map fun m => nameKey (o.loneSurrogates == .replace) m.1) j ↔
          ∃ (hj : j < ns.size) (i : Nat) (hi : i < j), ∃ us us', ns[j].1.units? = .ok us.toArray ∧
            ns[i].1.units? = .ok us'.toArray ∧ o.SameName us' us := by
        intro j
        constructor
        · rintro ⟨k, hk, h | ⟨i, hi, hk'⟩⟩
          · cases k <;> simp [Seen] at h
          · obtain ⟨hj, hj', e⟩ := key hk
            obtain ⟨hi', hi'', e'⟩ := key hk'
            exact ⟨hj, i, hi, _, _, (h3 j hj hj').1.units?, (h3 i hi' hi'').1.units?, nameKey_iff.1 (e'.trans e.symm)⟩
        · rintro ⟨hj, i, hi, us, us', e, e', hsame⟩
          have hj' : j < ms.length := by omega
          have hi' : i < ms.length := by omega
          rw [(h3 j hj hj').1.units?] at e
          rw [(h3 i (by omega) hi').1.units?] at e'
          have e : ms[j].1 = us := by simpa using e
          have e' : ms[i].1 = us' := by simpa using e'
          refine ⟨nameKey (o.loneSurrogates == .replace) us, by simp [hj', e], .inr ⟨i, hi, ?_⟩⟩
          rw [← nameKey_iff.2 hsame]; simp [hi', e']
      rw [show stopAt d.packed n.slot = n.stopSlot from rfl]
      cases hr : repeatedName? d.bytes (o.loneSurrogates == .replace) d.packed (n.slot + 1) (n.stopSlot) {} with
      | none =>
        obtain ⟨hnd, _⟩ := (repeatedName?_eq_none d.small hT h4 hl' (by omega)).1 hr
        rintro i k (⟨u, _, _, h⟩ | ⟨m, us, _, _, ⟨ms', h6, j, j', hj, hj', rfl, hu, us', hu', hsame⟩, _⟩)
        · exact nl _ _ h
        · rw [h1] at h6; cases h6
          obtain ⟨k, hk1, h | ⟨i, hi, hk2⟩⟩ := old.2 ⟨hj', j, hj, us, us', hu, hu', hsame⟩
          · cases k <;> simp [Seen] at h
          · obtain ⟨h7, e1⟩ := List.getElem?_eq_some_iff.1 hk1
            obtain ⟨h8, e2⟩ := List.getElem?_eq_some_iff.1 hk2
            exact List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hnd) i j' h8 h7 hi (e2.trans e1.symm)
      | some q =>
        obtain ⟨j, hj, h6, h7⟩ := repeatedName?_first d.small hT h4 hl' (by omega) hr
        obtain ⟨hjn, e⟩ := entry hj
        obtain ⟨_, i, hi, us, us', hu, hu', hsame⟩ := old.1 h6
        have hcj : d.Contains (h + 1) (Internal.node d q) := e ▸ .name hn h1 (Array.getElem_mem hjn)
        have hq : StringIn T (unpack d.packed) (2 * q) us := by
          obtain ⟨c, hc⟩ := d.exists_root_says
          have hs := (h3 j hjn (by omega)).1
          have e' : ms[j].1 = us := by rw [hs.units?] at hu; simpa using hu
          obtain ⟨T', hT', hs⟩ := hs
          cases utf8String_inj.1 (hT.trans hT'.symm)
          rw [e, e'] at hs; exact hs
        have hshow : string? d.bytes true (startAt d.packed q + 1).toUSize (stringAt d.packed q) =
            some (String.ofList ((characters us).map (·.getD '\uFFFD'))) := by
          rw [startAt_eq, stringAt_eq hq.kind, string?_eq hq d.small hT]; rfl
        simp only [Option.map_some, hshow, Option.getD_some]
        refine ⟨.inr ⟨Internal.node d q, us, rfl, ho, ⟨ns, h1, i, j, hi, hjn, e.symm, e ▸ hu, us', hu', hsame⟩, rfl⟩, ?_⟩
        rintro i' k' (⟨u, _, _, h⟩ | ⟨m, vs, _, _, ⟨ms', h8, i₁, j₁, hj₁, hj₁', rfl, hv, vs', hv', hsame'⟩, rfl⟩)
        · exact absurd h (nl _ _)
        · rw [h1] at h8; cases h8
          have hle : j ≤ j₁ := Nat.not_lt.1 fun hlt => h7 j₁ hlt (old.2 ⟨hj₁', i₁, hj₁, vs, vs', hv, hv', hsame'⟩)
          refine Contains.start_le (.name hn h1 (Array.getElem_mem hj₁')) ?_
          have hlen : ns.size = (memberStarts d.packed (n.slot + 1) n.stopSlot).length := by rw [h5]; simp
          have e₁ : ns[j₁].1 = Internal.node d ((memberStarts d.packed (n.slot + 1) n.stopSlot)[j₁]'(by omega)) := by
            simp only [h5]; simp
          rw [e₁]
          obtain ⟨hj2, e2⟩ := List.getElem?_eq_some_iff.1 hj
          show q ≤ _
          rw [← e2]
          rcases Nat.lt_or_eq_of_le hle with hlt | rfl
          · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hsorted j j₁ hj2 (by omega) hlt)
          · exact Nat.le_refl _
    · rw [ite_eq_right (by simpa using ho)]
      rintro i k (⟨u, _, _, h⟩ | ⟨m, us, _, h, _⟩)
      · exact nl _ _ h
      · exact ho h
  · simp only [show ¬ kindAt d.packed n.slot = kObject from hk', ite_false]
    rintro i k (⟨u, _, _, h⟩ | ⟨m, us, _, _, h, _⟩)
    · exact nl _ _ h
    · exact noMembers (fun ms h => by rw [allMembers?_starts, ite_eq_right hk'] at h; cases h) _ _ h

/-- The search for what the options refuse finds the first place. -/
theorem refused?_first {o : ReadOptions} : IsFirst (d.RefusedAt o) (refused? d.bytes o d.packed 0 none) := by
  obtain ⟨c, hc⟩ := d.exists_root_says
  obtain ⟨T, c', hT, hj, he⟩ := index_describes d.small d.valid
  cases hc.unique (d.root_says.2 ⟨T, hT, hj⟩)
  obtain ⟨hlen, hcon⟩ := contains_entry hc
  have hls := (walk_lists (t := d.packed) (p := 0) he (by simp) 0).2
  refine (Internal.refused?_first (P := fun p => d.RefusedIn o (Internal.node d p)) (Q := fun _ _ => False) (x := none) _ (Nat.le_refl _)
    (fun m hm => ?_) (fun _ _ h => h)).congr fun i k => ⟨?_, ?_⟩
  · rw [Nat.zero_add] at hm ⊢
    have hi : m < (nodesOf 0 c).length := by omega
    have := hls m hi
    rw [Nat.zero_add] at this
    exact refusedAt_first (n := Internal.node d m) (hcon m hi) hT this
  · rintro (h | ⟨m, hm, h⟩)
    · exact h.elim
    · rw [Nat.zero_add] at hm h
      exact ⟨_, _, hcon m (by omega), h⟩
  · rintro ⟨h, n, hn, hr⟩
    have hm := hn.lt
    refine .inr ⟨n.slot, by omega, ?_⟩
    rw [Nat.zero_add, node_eta]; exact hr

end Doc

/-! ## Errors of the parser -/

/-- The options that only say whether a byte order mark is skipped: `Doc.parseBytes` then accepts every JSON text. -/
@[expose] def ReadOptions.accepting (o : ReadOptions) : ReadOptions := { skipBom := o.skipBom, repeatedNames := .keepLast }

namespace Doc

/-- The document that the same text gives without limits and options. -/
theorem parse_accepting {a : ByteArray} {o : ReadOptions} {t : Array Nat} (hs : (body a o).size < USize.size)
    (h : Internal.index (body a o) = some t) : ∃ d, parseBytes a o.accepting = .ok d ∧ d.bytes = body a o ∧ d.packed = t ∧
      d.offset = bodyStart a o := by
  have hb : body a o.accepting = body a o := rfl
  obtain ⟨c, T, hT, hj⟩ := (index_isSome hs).1 (by rw [h]; rfl)
  have hsize : JsonSpec.Limits.within o.accepting.limit.size (utf8String T).length := by
    intro m hm
    have hm : some (USize.size - 1) = some m := hm
    cases hm
    have hT : utf8String T = (body a o).data.toList := hT
    rw [hT, Array.length_toList]
    show (body a o).size ≤ _; omega
  have ht : (c.treat? o.accepting.treatment).isSome := by
    show (c.treat? .keepAll).isSome
    rw [Content.treat?_keepAll]; rfl
  obtain ⟨d, hd⟩ := (accepted_iff (o := o.accepting) (declaration_says.2 ⟨hT, hj⟩)).2 ⟨⟨hsize, fun _ h => (nomatch h),
    fun _ _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ht⟩
  obtain ⟨_, h1, h2, _⟩ := parse_says hd
  refine ⟨d, hd, h1, ?_, h2⟩
  have := d.valid
  rw [h1, hb, h] at this
  exact (Option.some.inj this).symm

/-- What stands behind an error that is neither of the syntax nor of the size. -/
theorem parse_objection {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hr : outcome (D := Doc) (.error e) = .refused) (hb : ∀ n, e.kind ≠ .overLimit .bytes n) :
    ∃ d i, parseBytes a o.accepting = .ok d ∧ e.pos = Internal.position d.bytes d.offset i ∧
      objection? d.bytes o d.packed = some (i, e.kind) := by
  have hc := parse_cases a o
  rw [h] at hc
  cases hc with
  | size => exact absurd rfl (hb _)
  | @notJson i k => cases k <;> cases hr
  | @objection t i k h1 h2 h3 =>
    obtain ⟨d, hd, h4, h5, h6⟩ := parse_accepting h1.1 h2
    exact ⟨d, i, hd, by rw [h4, h6], by rw [h4, h5]; exact h3⟩

/-- **Over a limit, the reported place is the first** (the limit on the bytes apart, which is checked before reading: `parse_limit_bytes`). It is
that of the first array or object too deep, the first digit too many, or the first string or name too long, whichever
comes first in the text; line and column belong to the same byte. The places are those in the document `d` that the
text gives without limits. -/
theorem parse_limit_first {a : ByteArray} {o : ReadOptions} {p : Position} {l : LimitKind} {n : Nat}
    (h : parseBytes a o = .error ⟨p, .overLimit l n⟩) (hl : l ≠ .bytes) :
    ∃ d i, parseBytes a o.accepting = .ok d ∧ p = Internal.position d.bytes d.offset i ∧
      d.OverLimitAt o.limits i (.overLimit l n) ∧ ∀ i' k', d.OverLimitAt o.limits i' k' → i ≤ i' := by
  obtain ⟨d, i, h1, h2, h3⟩ := parse_objection h rfl (fun _ e => hl (by cases e; rfl))
  refine ⟨d, i, h1, h2, ?_⟩
  unfold objection? at h3
  have hf := overLimit?_first (d := d) (l := o.limits)
  split at h3
  · next e => cases h3; rw [e] at hf; exact hf
  · split at h3
    · rcases refused?_kind h3 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
    · cases h3

/-- **Over the limit on the bytes, the reported place is the first byte too many.** Only a text as long as `USize.size`, if
`maxBytes` does not refuse it, is reported at the beginning. -/
theorem parse_limit_bytes {a : ByteArray} {o : ReadOptions} {p : Position} {n : Nat}
    (h : parseBytes a o = .error ⟨p, .overLimit .bytes n⟩) : n < (body a o).size ∧
      (o.limits.maxBytes = some n ∧ p = Internal.position (body a o) (bodyStart a o) n ∨
        n = USize.size - 1 ∧ p = ⟨0, 1, 1⟩) := by
  refine ⟨(parse_reason h).1, ?_⟩
  rw [parse_eq] at h
  generalize body a o = a, bodyStart a o = s at h
  have go (h : parseFrom.go a o s = .error ⟨p, .overLimit .bytes n⟩) : n = USize.size - 1 ∧ p = ⟨0, 1, 1⟩ := by
    unfold parseFrom.go at h
    split at h
    · next hs =>
      split at h
      · next hi =>
        obtain ⟨j, k, _, hj⟩ := parseError_eq hs hi s
        rw [hj] at h
        cases k <;> cases h
      · next hi =>
        replace hi := index_complete hi
        split at h
        · next h3 =>
          cases h
          obtain ⟨T, c, hT, hj, he⟩ := index_describes hs hi
          rcases objection?_eq_some h3 with h4 | h4
          · rcases overLimit?_eq_some hs hT he h4 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
          · rcases refused?_kind h4 with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
        · cases h
    · cases h; exact ⟨rfl, rfl⟩
  unfold parseFrom at h
  split at h
  · next m hm =>
    split at h
    · cases h; exact .inl ⟨hm, rfl⟩
    · exact .inr (go h)
  · exact .inr (go h)

/-- **Refused by an option, the reported place is the first**: that of the first lone surrogate, or of the first name that
repeats an earlier one of its object, whichever comes first in the text, and the name shown is that name. A text that
is also over a limit is reported as such instead. -/
theorem parse_refused_first {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hr : outcome (D := Doc) (.error e) = .refused) (hl : ∀ l n, e.kind ≠ .overLimit l n) :
    ∃ d i, parseBytes a o.accepting = .ok d ∧ e.pos = Internal.position d.bytes d.offset i ∧
      d.RefusedAt o i e.kind ∧ (∀ i' k', d.RefusedAt o i' k' → i ≤ i') ∧ ∀ i' k', ¬ d.OverLimitAt o.limits i' k' := by
  obtain ⟨d, i, h1, h2, h3⟩ := parse_objection h hr (hl _)
  refine ⟨d, i, h1, h2, ?_⟩
  unfold objection? at h3
  have hf := overLimit?_first (d := d) (l := o.limits)
  split at h3
  · next e' =>
    cases h3; rw [e'] at hf
    rcases hf.1 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact absurd h (hl _ _)
  · next e' =>
    rw [e'] at hf
    split at h3
    · have := refused?_first (d := d) (o := o)
      rw [h3] at this
      exact ⟨this.1, this.2, hf⟩
    · cases h3

end Doc

namespace Json

/-- The same for a tree. A tree has no place for lone surrogates and repeated names, so `onAccess` and `keepAll` refuse
them like `reject` (`treeOptions`). -/
theorem parse_refused_first {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hd : ∀ e', Doc.parseBytes a o ≠ .error e') :
    ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧ e.pos = Internal.position d.bytes d.offset i ∧
      d.RefusedAt (treeOptions o) i e.kind ∧ ∀ i' k', d.RefusedAt (treeOptions o) i' k' → i ≤ i' := by
  rcases parseBytes_cases a o with ⟨e', h1, _⟩ | ⟨_, _, _, _, h1⟩ | ⟨d, c, p, k, h1, h2, h3, h4, h5, _⟩
  · exact absurd h1 (hd e')
  · rw [h] at h1; cases h1
  · obtain ⟨_, hb, hp, _⟩ := Doc.parse_says h1
    obtain ⟨d', h6, h7, h8, h9⟩ := Doc.parse_accepting (a := a) (o := o) (hb ▸ d.small) (hb ▸ d.valid)
    obtain ⟨e', he'⟩ := (h2.toJson_error).2 (by rw [(Doc.parse_says h1).1]; exact h3)
    have he : e = ⟨p, k⟩ := by rw [h] at h4; exact Except.error.inj h4
    unfold parseBytes at h
    rw [h1] at h
    simp only [he'] at h
    have hf := Doc.refused?_first (d := d') (o := treeOptions o)
    rw [h7, h8, ← hb] at hf
    split at h
    · next i k' hr =>
      cases h
      rw [hr] at hf
      exact ⟨d', i, h6, by rw [h7, h9, hb, hp], hf.1, hf.2⟩
    · next hr =>
      cases h
      cases he
      cases h5

end Json

end JsonLib
