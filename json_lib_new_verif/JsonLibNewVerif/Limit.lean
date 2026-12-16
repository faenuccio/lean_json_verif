/-
# Limits

`overLimit?_eq_none`: the library finds no limit exceeded exactly if the text is within the limits in the sense of the
specification (`ReadOptions.limit`), the size apart. The three searches:

* `deep?_eq`: the depth, from the index;
* `longNumber?_eq`: the digits of the numbers, from the text, as `JsonSpec.numerals` cuts it;
* `longString?_eq`: the lengths of the strings. This one uses that the entries of an index are those of the strings and
  values of the content, each once (`Entry.at`, `Entry.strings`).
-/
module

public import JsonLibNewVerif.Build
public import JsonSpec.Proofs.Conformance
public import JsonSpec.Proofs.Numerals

public section

namespace JsonLib

open JsonSpec

/-- The digits of a number as it is written. -/
@[expose] def digitCount (n : List Char) : Nat := (n.filter fun c => '0' ≤ c ∧ c ≤ '9').length

/-- The limits that are declared: those of the options, and the size that the machine can address. -/
@[expose] def ReadOptions.limit (o : ReadOptions) : JsonSpec.Limits where
  size := some (match o.limits.maxBytes with
    | none => USize.size - 1
    | some n => min n (USize.size - 1))
  depth := o.limits.maxDepth
  number := fun n _ => ∀ m, o.limits.maxDigits = some m → digitCount n ≤ m
  string := fun us => ∀ m, o.limits.maxStringLength = some m → us.length ≤ m

namespace Internal

/-! ## The depth -/

theorem leave_of_lt {p : Nat} {stops : List Nat} {d : Nat} (h : ∀ s ∈ stops.head?, p < s) :
    leave p stops d = (stops, d) := by
  cases stops with
  | nil => rfl
  | cons s r => rw [leave, ite_eq_right (Nat.not_le.2 (h s rfl))]

theorem deep?_leave {t : Array Nat} {n p : Nat} {stops : List Nat} {d : Nat} :
    deep? t n p (p :: stops) (d + 1) = deep? t n p stops d := by
  rw [deep?, deep?.eq_def t n p stops d, leave, ite_eq_left (Nat.le_refl p), Nat.add_sub_cancel]

/-- What the search does for a value of depth `k`: it finds nothing and goes on behind the value, or the value is too
deep, and it finds an entry. -/
@[expose] def Passes (t : Array Nat) (n p q : Nat) (stops : List Nat) (k : Nat) : Prop :=
  (k + stops.length ≤ n ∧ deep? t n p stops stops.length = deep? t n q stops stops.length) ∨
    (n < k + stops.length ∧ ∃ r, deep? t n p stops stops.length = some r)

private def DeepBelow (t : Array Nat) (T : List Char) (n l : Nat) : Prop :=
  ∀ {p : Nat} {es : List Nat} {c : Content}, es.length ≤ l → Entry T p es c → es <+: t.toList.drop p →
    ∀ stops : List Nat, stops.length ≤ n → (∀ s ∈ stops.head?, p < s) → Passes t n p (p + es.length) stops c.depth

private theorem deep_elements {t : Array Nat} {T : List Char} {n l : Nat} (H : DeepBelow t T n l) :
    ∀ {cs : List Content} {p : Nat} {es : List Nat}, es.length ≤ l → Elements T p es cs → es <+: t.toList.drop p →
    ∀ stops : List Nat, stops.length ≤ n → (∀ s ∈ stops.head?, p + es.length ≤ s) →
      Passes t n p (p + es.length) stops (Content.depthElements cs) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _ stops hs _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · exact .inl ⟨by simpa [Content.depthElements] using hs, rfl⟩
    · cases e
  | cons c cs ih =>
    intro p es hn h hl stops hs hh
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    have := h1.two_le
    rw [List.length_append] at hn hh
    rw [Content.depthElements, List.length_append, ← Nat.add_assoc]
    rcases H (by omega) h1 ((List.prefix_append e r).trans hl) stops hs (fun s hm => by have := hh s hm; omega) with
      ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases ih (by omega) h2 (prefix_tail hl) stops hs (fun s hm => by have := hh s hm; omega) with
        ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact .inl ⟨by omega, h4.trans h6⟩
      · exact .inr ⟨by omega, by rw [h4]; exact h6⟩
    · exact .inr ⟨by omega, h4⟩

private theorem deep_members {t : Array Nat} {T : List Char} {n l : Nat} (H : DeepBelow t T n l) :
    ∀ {cs : List (List UInt16 × Content)} {p : Nat} {es : List Nat}, es.length ≤ l → Members T p es cs →
    es <+: t.toList.drop p →
    ∀ stops : List Nat, stops.length ≤ n → (∀ s ∈ stops.head?, p + es.length ≤ s) →
      Passes t n p (p + es.length) stops (Content.depthMembers cs) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _ stops hs _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · exact .inl ⟨by simpa [Content.depthMembers] using hs, rfl⟩
    · cases e
  | cons c cs ih =>
    intro p es hn h hl stops hs hh
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    have := h1.two_le
    have el : p + (k₁ :: k₂ :: (e ++ r)).length = p + 2 + e.length + r.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [el] at hh ⊢
    simp only [List.length_cons, List.length_append] at hn
    have hl1 : e ++ r <+: t.toList.drop (p + 2) := prefix_tail (l := [k₁, k₂]) hl
    have hp := numAt_prefix hl (i := 0) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hp
    have hkind : ¬ (numAt t p % 8 = kArray ∨ numAt t p % 8 = kObject) := by
      obtain ⟨A, x, B, _, _, e, _⟩ := hk
      rw [hp.2, e]; simp only [kString, kArray, kObject]; omega
    have step : deep? t n p stops stops.length = deep? t n (p + 2) stops stops.length := by
      rw [deep?, ite_eq_left hp.1, leave_of_lt (fun s hm => by have := hh s hm; omega)]
      simp only [hkind, ite_false]
    unfold Passes
    rw [Content.depthMembers, step]
    rcases H (by omega) h1 ((List.prefix_append e r).trans hl1) stops hs (fun s hm => by have := hh s hm; omega) with
      ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases ih (by omega) h2 (prefix_tail hl1) stops hs (fun s hm => by have := hh s hm; omega) with
        ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact .inl ⟨by omega, h4.trans h6⟩
      · exact .inr ⟨by omega, by rw [h4]; exact h6⟩
    · exact .inr ⟨by omega, h4⟩

private theorem deepBelow {t : Array Nat} {T : List Char} {n : Nat} : ∀ l, DeepBelow t T n l := by
  intro l
  induction l with
  | zero => intro p es c hn h; have := h.two_le; omega
  | succ l ih =>
    intro p es c hn h hl stops hs hh
    have hk := EntryAt.code ⟨es, hl, h⟩
    have h0 := (numAt_prefix hl (i := 0) (by have := h.two_le; omega)).1
    have h1 := (numAt_prefix hl (i := 1) (by have := h.two_le; omega)).2
    have h0 : p < t.size := h0
    have container : ∀ (r : List Nat) (k : Nat), es.length = 2 + r.length → numAt t (p + 1) = p + 2 + r.length →
        (codeOf c = kArray ∨ codeOf c = kObject) → c.depth = k + 1 →
        (∀ stops' : List Nat, stops'.length ≤ n → (∀ s ∈ stops'.head?, p + 2 + r.length ≤ s) →
          Passes t n (p + 2) (p + 2 + r.length) stops' k) → Passes t n p (p + es.length) stops c.depth := by
      intro r k hes h1 hc hd H
      have step : deep? t n p stops stops.length = if n ≤ stops.length then some p else
          deep? t n (p + 2) ((p + 2 + r.length) :: stops) (stops.length + 1) := by
        rw [deep?, ite_eq_left h0, leave_of_lt hh]
        simp only [hk, hc, ite_true, h1]
      by_cases hle : n ≤ stops.length
      · rw [ite_eq_left hle] at step
        exact .inr ⟨by omega, p, step⟩
      · rw [ite_eq_right hle] at step
        unfold Passes
        rw [step, hd, hes, ← Nat.add_assoc]
        rcases H ((p + 2 + r.length) :: stops) (by simp only [List.length_cons]; omega) (by simp) with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · simp only [List.length_cons] at h3 h4
          exact .inl ⟨by omega, by rw [h4, deep?_leave]⟩
        · simp only [List.length_cons] at h3 h4
          exact .inr ⟨by omega, h4⟩
    have leaf : codeOf c ≠ kArray → codeOf c ≠ kObject → c.depth = 0 → Passes t n p (p + es.length) stops c.depth := by
      intro ha ho hd
      refine .inl ⟨by omega, ?_⟩
      rw [h.leaf ha ho, deep?, ite_eq_left h0, leave_of_lt hh]
      simp only [hk, ha, ho, or_self, ite_false]
    cases c with
    | array cs =>
      obtain ⟨k, r, rfl, h2⟩ := h.array_inv
      simp only [List.length_cons] at hn
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      exact container r _ (by simp only [List.length_cons]; omega) h1 (.inl rfl) rfl fun stops' =>
        deep_elements ih (by omega) h2 (prefix_tail (l := [k, _]) hl) stops'
    | object ms =>
      obtain ⟨k, r, rfl, h2⟩ := h.object_inv
      simp only [List.length_cons] at hn
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      exact container r _ (by simp only [List.length_cons]; omega) h1 (.inr rfl) rfl fun stops' =>
        deep_members ih (by omega) h2 (prefix_tail (l := [k, _]) hl) stops'
    | bool b => exact leaf (by cases b <;> decide) (by cases b <;> decide) rfl
    | null => exact leaf (by decide) (by decide) rfl
    | number => exact leaf (by simp [codeOf, kNumber, kArray]) (by simp [codeOf, kNumber, kObject]) rfl
    | string => exact leaf (by simp [codeOf, kString, kArray]) (by simp [codeOf, kString, kObject]) rfl

theorem deep?_eq {t : Array Nat} {T : List Char} {c : Content} (h : Entry T 0 t.toList c) {n : Nat} :
    deep? t n 0 [] 0 = none ↔ c.depth ≤ n := by
  have e : deep? t n (0 + t.toList.length) [] 0 = none := by
    rw [deep?, ite_eq_right (by simp)]
  rcases deepBelow (t := t) _ (Nat.le_refl _) h (by simp) [] (Nat.zero_le n) (by simp) with ⟨h1, h2⟩ | ⟨h1, r, h2⟩
  · exact ⟨fun _ => h1, fun _ => h2.trans e⟩
  · have h2 : deep? t n 0 [] 0 = some r := h2
    rw [h2]
    exact ⟨fun h => (nomatch h), fun h => absurd h1 (Nat.not_lt.2 h)⟩

/-! ## The digits of numbers -/

/-- No piece of `cs` has more than `n` digits, where `k` digits stand before the first. -/
@[expose] def PiecesFit (n k : Nat) (cs : List Char) : Prop :=
  ∀ p ps, numberPieces cs = p :: ps → k + digitCount p ≤ n ∧ ∀ q ∈ ps, digitCount q ≤ n

theorem piecesFit_nil {n k : Nat} : PiecesFit n k [] ↔ k ≤ n := by
  constructor
  · intro h; have := (h [] [] rfl).1; simpa [digitCount] using this
  · rintro h p ps e; cases e; simpa [digitCount] using h

theorem piecesFit_digit {n k : Nat} {c : Char} {cs : List Char} (h : '0' ≤ c ∧ c ≤ '9') :
    PiecesFit n k (c :: cs) ↔ PiecesFit n (k + 1) cs := by
  have e : ∀ p, digitCount (c :: p) = digitCount p + 1 := fun p => by
    unfold digitCount; rw [List.filter_cons_of_pos (by simpa using h)]; rfl
  unfold PiecesFit
  rw [numberPieces, ite_eq_left (.inl h)]
  cases hp : numberPieces cs with
  | nil => exact absurd hp (numberPieces_ne_nil cs)
  | cons p ps =>
    simp only [List.cons.injEq, and_imp]
    constructor
    · rintro h _ _ rfl rfl; have := h _ _ rfl rfl; rw [e] at this; exact ⟨by omega, this.2⟩
    · rintro h _ _ rfl rfl; have := h _ _ rfl rfl; rw [e]; exact ⟨by omega, this.2⟩

theorem piecesFit_other {n k : Nat} {c : Char} {cs : List Char} (h : IsNumberChar c) (h' : ¬ ('0' ≤ c ∧ c ≤ '9')) :
    PiecesFit n k (c :: cs) ↔ PiecesFit n k cs := by
  have e : ∀ p, digitCount (c :: p) = digitCount p := fun p => by
    unfold digitCount; rw [List.filter_cons_of_neg (by simpa using h')]
  unfold PiecesFit
  rw [numberPieces, ite_eq_left h]
  cases hp : numberPieces cs with
  | nil => exact absurd hp (numberPieces_ne_nil cs)
  | cons p ps =>
    simp only [List.cons.injEq, and_imp]
    constructor
    · rintro h _ _ rfl rfl; have := h _ _ rfl rfl; rw [e] at this; exact this
    · rintro h _ _ rfl rfl; have := h _ _ rfl rfl; rw [e]; exact this

theorem piecesFit_separator {n k : Nat} {c : Char} {cs : List Char} (h : ¬ IsNumberChar c) (hk : k ≤ n) :
    PiecesFit n k (c :: cs) ↔ PiecesFit n 0 cs := by
  unfold PiecesFit
  rw [numberPieces, ite_eq_right h]
  constructor
  · rintro h p ps e
    have := (h _ _ rfl).2
    rw [e] at this
    simpa using this
  · rintro h p ps e
    cases e
    refine ⟨by simpa [digitCount] using hk, ?_⟩
    cases hp : numberPieces cs with
    | nil => simp
    | cons p ps => have := h _ _ hp; simpa using this

/-- The pieces are the numbers: what has no digit does not count. -/
theorem piecesFit_numerals {n : Nat} {T : List Char} :
    PiecesFit n 0 (outsideStrings T) ↔ ∀ m ∈ numerals T, digitCount m ≤ n := by
  have key : ∀ l : List (List Char), (∀ q ∈ l, digitCount q ≤ n) ↔
      ∀ q ∈ l.filter (·.any fun c => '0' ≤ c ∧ c ≤ '9'), digitCount q ≤ n := by
    intro l
    refine ⟨fun h q hq => h q (List.mem_filter.1 hq).1, fun h q hq => ?_⟩
    by_cases e : (q.any fun c => '0' ≤ c ∧ c ≤ '9') = true
    · exact h q (List.mem_filter.2 ⟨hq, e⟩)
    · have : q.filter (fun c => '0' ≤ c ∧ c ≤ '9') = [] := by
        rw [List.filter_eq_nil_iff]; intro c hc hd; exact e (List.any_eq_true.2 ⟨c, hc, hd⟩)
      rw [digitCount, this]; exact Nat.zero_le _
  unfold numerals
  rw [← key]
  unfold PiecesFit
  cases hp : numberPieces (outsideStrings T) with
  | nil => exact absurd hp (numberPieces_ne_nil _)
  | cons p ps => simp

/-- An ASCII character is one byte; every other consists of bytes from 0x80. -/
theorem utf8_classes (c : Char) : (c.toNat < 128 ∧ utf8 c = [UInt8.ofNat c.toNat]) ∨
    (128 ≤ c.toNat ∧ ∃ b r, utf8 c = b :: r ∧ ∀ x ∈ b :: r, 128 ≤ x.toNat) := by
  have hr := (JsonSpec.toNat_range c).2
  have key : ∀ n : Nat, 128 ≤ n → n < 256 → 128 ≤ (UInt8.ofNat n).toNat := by
    intro n h h'; rw [UInt8.toNat_ofNat_of_lt' h']; exact h
  unfold utf8
  simp only
  split
  · exact .inl ⟨by omega, rfl⟩
  · refine .inr ⟨by omega, ?_⟩
    repeat' split
    all_goals
      refine ⟨_, _, rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> exact key _ (by omega) (by omega)

theorem ascii_classes : ∀ n : Fin 128, let b := UInt8.ofNat n.val; let c := Char.ofNat n.val
    (isDigit b = decide ('0' ≤ c ∧ c ≤ '9')) ∧
    ((b = 0x2E ∨ b = 0x2D ∨ b = 0x2B ∨ b = 0x65 ∨ b = 0x45) ↔ IsNumberChar c ∧ ¬ ('0' ≤ c ∧ c ≤ '9')) ∧
    ((b = 0x22) ↔ c = '"') ∧ ((b = 0x5C) ↔ c = '\\') := by decide

variable {a : ByteArray} {n : Nat}

theorem longNumber?_high : ∀ (bs : List UInt8) {i k : Nat} {r : List UInt8} {q : Bool}, bs ≠ [] →
    (∀ x ∈ bs, 128 ≤ x.toNat) → a.data.toList.drop i = bs ++ r →
    longNumber? a n i k q = longNumber? a n (i + bs.length) 0 q ∧ a.data.toList.drop (i + bs.length) = r := by
  intro bs
  induction bs with
  | nil => intro i k r q h; exact absurd rfl h
  | cons b bs ih =>
    intro i k r q _ hb h
    have hi : i < a.size := by
      have := congrArg List.length h
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      show i < a.data.size
      omega
    have hb0 : a[i] = b := by
      have : a.data.toList[i]'(by simpa using hi) = b := by
        have := List.drop_eq_getElem_cons (i := i) (l := a.data.toList) (by simpa using hi)
        rw [h] at this; exact (List.cons.inj this).1.symm
      rw [← this]; exact (Array.getElem_toList _).symm
    have hd : a.data.toList.drop (i + 1) = bs ++ r := by
      rw [← List.drop_drop, h]; rfl
    have hb1 := hb b (by simp)
    have ne : ∀ m : Nat, m < 128 → b ≠ UInt8.ofNat m := by
      rintro m hm rfl; rw [UInt8.toNat_ofNat_of_lt' (Nat.lt_trans hm (by decide))] at hb1; omega
    have hnd : isDigit b = false := by
      have : ¬ b ≤ 0x39 := by rw [UInt8.le_iff_toNat_le]; show ¬ _ ≤ 57; omega
      simp [isDigit, this]
    have step : longNumber? a n i k q = longNumber? a n (i + 1) 0 q := by
      rw [longNumber?, dite_eq_left hi]
      simp only [hb0, hnd, show b ≠ 0x5C from ne 0x5C (by decide), show b ≠ 0x2E from ne 0x2E (by decide),
        show b ≠ 0x2D from ne 0x2D (by decide), show b ≠ 0x2B from ne 0x2B (by decide),
        show b ≠ 0x65 from ne 0x65 (by decide), show b ≠ 0x45 from ne 0x45 (by decide), or_self, ite_false,
        Bool.false_eq_true, bne_iff_ne.2 (show b ≠ 0x22 from ne 0x22 (by decide)),
        beq_eq_false_iff_ne.2 (show b ≠ 0x22 from ne 0x22 (by decide))]
      cases q <;> rfl
    rw [step]
    cases bs with
    | nil => exact ⟨rfl, hd⟩
    | cons b' bs =>
      have := ih (i := i + 1) (k := 0) (q := q) (by simp) (fun x hx => hb x (by simp [hx])) hd
      rw [List.length_cons, show i + ((b' :: bs).length + 1) = i + 1 + (b' :: bs).length by omega]
      exact this

theorem longNumber?_end {i k : Nat} {q : Bool} (h : a.data.toList.drop i = []) : longNumber? a n i k q = none := by
  have : a.size ≤ i := by simpa using h
  rw [longNumber?, dite_eq_right (by omega)]

theorem longNumber?_text : ∀ (l : Nat) {T : List Char} {i : Nat}, T.length ≤ l →
    a.data.toList.drop i = utf8String T →
    (∀ k ≤ n, (longNumber? a n i k false = none ↔ PiecesFit n k (outsideStrings T))) ∧
      (longNumber? a n i 0 true = none ↔ PiecesFit n 0 (afterQuote T)) := by
  intro l
  induction l with
  | zero =>
    intro T i hl h
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    have h : a.data.toList.drop i = [] := h
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [longNumber?_end h, outsideStrings, piecesFit_nil]; simpa using hk
    · rw [longNumber?_end h, afterQuote, piecesFit_nil]; simp
  | succ l ih =>
    intro T i hl h
    cases T with
    | nil => exact ih (Nat.zero_le _) h
    | cons c T =>
      have hT : T.length ≤ l := by simpa using hl
      have h : a.data.toList.drop i = utf8 c ++ utf8String T := by rw [h]; simp [utf8String]
      rcases utf8_classes c with ⟨hc, e⟩ | ⟨hc, b, r, e, hb⟩
      · rw [e] at h
        have hi : i < a.size := by
          have := congrArg List.length h
          simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
          show i < a.data.size
          omega
        have hb0 : a[i] = UInt8.ofNat c.toNat := by
          have : a.data.toList[i]'(by simpa using hi) = UInt8.ofNat c.toNat := by
            have := List.drop_eq_getElem_cons (i := i) (l := a.data.toList) (by simpa using hi)
            rw [h] at this; exact (List.cons.inj this).1.symm
          rw [← this]; exact (Array.getElem_toList _).symm
        have hd : a.data.toList.drop (i + 1) = utf8String T := by rw [← List.drop_drop, h]; rfl
        have cl := ascii_classes ⟨c.toNat, hc⟩
        simp only [Char.ofNat_toNat] at cl
        obtain ⟨c1, c2, c3, c4⟩ := cl
        obtain ⟨h1, h2⟩ := ih hT hd
        constructor
        · intro k hk
          rw [longNumber?, dite_eq_left hi]
          simp only [hb0, Bool.false_eq_true, ite_false, c1, decide_eq_true_eq]
          by_cases hdig : '0' ≤ c ∧ c ≤ '9'
          · have hq : c ≠ '"' := by rintro rfl; revert hdig; decide
            rw [ite_eq_left hdig, outsideStrings, ite_eq_right hq, piecesFit_digit hdig]
            by_cases hn : n ≤ k
            · rw [ite_eq_left hn]
              refine ⟨fun h => (nomatch h), fun h => ?_⟩
              cases hp : numberPieces (outsideStrings T) with
              | nil => exact absurd hp (numberPieces_ne_nil _)
              | cons p ps => have := (h _ _ hp).1; omega
            · rw [ite_eq_right hn]; exact h1 (k + 1) (by omega)
          · rw [ite_eq_right hdig]
            by_cases ho : IsNumberChar c
            · have hq : c ≠ '"' := by rintro rfl; revert ho; decide
              rw [ite_eq_left (c2.2 ⟨ho, hdig⟩), outsideStrings, ite_eq_right hq, piecesFit_other ho hdig]
              exact h1 k hk
            · rw [ite_eq_right (fun h => ho (c2.1 h).1), outsideStrings]
              by_cases hq : c = '"'
              · rw [ite_eq_left hq, piecesFit_separator (by decide) hk, beq_iff_eq.2 (c3.2 hq)]; exact h2
              · rw [ite_eq_right hq, piecesFit_separator ho hk, beq_eq_false_iff_ne.2 (fun h => hq (c3.1 h))]
                exact h1 0 (Nat.zero_le _)
        · rw [longNumber?, dite_eq_left hi]
          simp only [hb0, ite_true]
          by_cases hbs : c = '\\'
          · rw [ite_eq_left (c4.2 hbs)]
            subst hbs
            cases T with
            | nil =>
              rw [longNumber?_end (by rw [show i + 2 = i + 1 + 1 from rfl, ← List.drop_drop, hd]; rfl)]
              simp [afterQuote, piecesFit_nil]
            | cons c' T =>
              have hT : T.length ≤ l := by simp at hT; omega
              rw [afterQuote]
              have hd : a.data.toList.drop (i + 1) = utf8 c' ++ utf8String T := by rw [hd]; simp [utf8String]
              rcases utf8_classes c' with ⟨_, e⟩ | ⟨_, b, r, e, hb⟩
              · have : a.data.toList.drop (i + 2) = utf8String T := by
                  rw [show i + 2 = i + 1 + 1 from rfl, ← List.drop_drop, hd, e]; rfl
                exact (ih hT this).2
              · have h3 : a.data.toList.drop (i + 2) = r ++ utf8String T := by
                  rw [show i + 2 = i + 1 + 1 from rfl, ← List.drop_drop, hd, e]; rfl
                cases r with
                | nil => exact (ih hT h3).2
                | cons b' r =>
                  obtain ⟨h4, h5⟩ := longNumber?_high (n := n) (k := 0) (q := true) (b' :: r) (by simp)
                    (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h3
                  rw [h4]; exact (ih hT h5).2
          · rw [ite_eq_right (fun h => hbs (c4.1 h))]
            have e2 : afterQuote (c :: T) = if c = '"' then outsideStrings T else afterQuote T := by
              rw [afterQuote]
              intro _ _ h; exact absurd h hbs
            rw [e2]
            by_cases hq : c = '"'
            · rw [ite_eq_left hq, show (UInt8.ofNat c.toNat != 0x22) = false by simp [c3.2 hq]]
              exact h1 0 (Nat.zero_le _)
            · rw [ite_eq_right hq, bne_iff_ne.2 (fun h => hq (c3.1 h))]; exact h2
      · rw [e] at h
        have hnum : ¬ IsNumberChar c := by
          intro h
          have : c.toNat < 128 := by
            rcases h with h | rfl | rfl | rfl | rfl | rfl
            · have : c.toNat ≤ 57 := h.2; omega
            all_goals decide
          omega
        have hq : c ≠ '"' := by rintro rfl; revert hc; decide
        have hbs : c ≠ '\\' := by rintro rfl; revert hc; decide
        constructor
        · intro k hk
          obtain ⟨h1, h2⟩ := longNumber?_high (n := n) (k := k) (q := false) (b :: r) (by simp) hb h
          rw [h1, outsideStrings, ite_eq_right hq, piecesFit_separator hnum hk]
          exact (ih hT h2).1 0 (Nat.zero_le _)
        · obtain ⟨h1, h2⟩ := longNumber?_high (n := n) (k := 0) (q := true) (b :: r) (by simp) hb h
          have e2 : afterQuote (c :: T) = if c = '"' then outsideStrings T else afterQuote T := by
            rw [afterQuote]
            intro _ _ h; exact absurd h hbs
          rw [h1, e2, ite_eq_right hq]
          exact (ih hT h2).2

theorem longNumber?_eq {T : List Char} (hT : utf8String T = a.data.toList) :
    longNumber? a n 0 0 false = none ↔ ∀ m ∈ numerals T, digitCount m ≤ n := by
  rw [← piecesFit_numerals]
  exact (longNumber?_text _ (Nat.le_refl _) (by rw [List.drop_zero, hT])).1 0 (Nat.zero_le _)

/-! ## The entries of an index -/

/-- `x` is `c` or stands inside it. -/
inductive Within : Content → Content → Prop
  | refl (c : Content) : Within c c
  | element {c x : Content} {cs : List Content} (h : c ∈ cs) (h' : Within c x) : Within (.array cs) x
  | member {x : Content} {m : List UInt16 × Content} {ms : List (List UInt16 × Content)} (h : m ∈ ms)
      (h' : Within m.2 x) : Within (.object ms) x

/-- Entries of `l` numbers from `p` on, for strings `S` and contents `C`: every entry belongs to one of them, and every
string has one. -/
structure Covers (T : List Char) (t : Array Nat) (p l : Nat) (S : List (List UInt16)) (C : Content → Prop) : Prop where
  at_ : ∀ m, 2 * m < l → (∃ us ∈ S, StringIn T t (p + 2 * m) us) ∨
    ∃ c, C c ∧ EntryAt T t (p + 2 * m) c ∧ codeOf c ≠ kString
  strings : ∀ us ∈ S, ∃ m, 2 * m < l ∧ StringIn T t (p + 2 * m) us

theorem Covers.append {T : List Char} {t : Array Nat} {p l l' : Nat} {S S' : List (List UInt16)} {C C' : Content → Prop}
    (h : Covers T t p l S C) (h' : Covers T t (p + l) l' S' C') (hl : l % 2 = 0) :
    Covers T t p (l + l') (S ++ S') (fun c => C c ∨ C' c) where
  at_ m hm := by
    by_cases hlt : 2 * m < l
    · rcases h.at_ m hlt with ⟨us, h1, h2⟩ | ⟨c, h1, h2⟩
      · exact .inl ⟨us, List.mem_append_left _ h1, h2⟩
      · exact .inr ⟨c, .inl h1, h2⟩
    · have e : p + l + 2 * (m - l / 2) = p + 2 * m := by omega
      rcases h'.at_ (m - l / 2) (by omega) with ⟨us, h1, h2⟩ | ⟨c, h1, h2⟩
      · exact .inl ⟨us, List.mem_append_right _ h1, e ▸ h2⟩
      · exact .inr ⟨c, .inr h1, e ▸ h2⟩
  strings us hus := by
    rcases List.mem_append.1 hus with hus | hus
    · obtain ⟨m, h1, h2⟩ := h.strings us hus; exact ⟨m, by omega, h2⟩
    · obtain ⟨m, h1, h2⟩ := h'.strings us hus
      exact ⟨l / 2 + m, by omega, by rwa [show p + 2 * (l / 2 + m) = p + l + 2 * m by omega]⟩

theorem Covers.mono {T : List Char} {t : Array Nat} {p l : Nat} {S : List (List UInt16)} {C C' : Content → Prop}
    (h : Covers T t p l S C) (hC : ∀ c, C c → C' c) : Covers T t p l S C' :=
  ⟨fun m hm => (h.at_ m hm).imp id fun ⟨c, h1, h2⟩ => ⟨c, hC c h1, h2⟩, h.strings⟩

theorem Covers.string {T : List Char} {t : Array Nat} {p : Nat} {us : List UInt16} (h : StringIn T t p us)
    (C : Content → Prop) : Covers T t p 2 [us] C where
  at_ m hm := by cases (show m = 0 by omega); exact .inl ⟨us, by simp, h⟩
  strings us' h' := by cases List.mem_singleton.1 h'; exact ⟨0, by omega, h⟩

theorem Covers.value {T : List Char} {t : Array Nat} {p : Nat} {c : Content} (h : EntryAt T t p c)
    (hc : codeOf c ≠ kString) : Covers T t p 2 [] (Within c) where
  at_ m hm := by cases (show m = 0 by omega); exact .inr ⟨c, .refl c, h, hc⟩
  strings us' h' := nomatch h'

theorem Covers.nil {T : List Char} {t : Array Nat} {p : Nat} (C : Content → Prop) : Covers T t p 0 [] C :=
  ⟨fun m hm => by omega, fun _ h => nomatch h⟩

mutual
theorem Entry.even {T : List Char} {b : Nat} {es : List Nat} {c : Content} : Entry T b es c → es.length % 2 = 0
  | .null .. | .true_ .. | .false_ .. | .number .. | .string .. => by simp
  | .array _ h => by have := h.even; simp only [List.length_cons]; omega
  | .object _ h => by have := h.even; simp only [List.length_cons]; omega
theorem Elements.even {T : List Char} {b : Nat} {es : List Nat} {cs : List Content} :
    Elements T b es cs → es.length % 2 = 0
  | .nil .. => rfl
  | .snoc h h' => by have := h.even; have := h'.even; simp only [List.length_append]; omega
theorem Members.even {T : List Char} {b : Nat} {es : List Nat} {ms : List (List UInt16 × Content)} :
    Members T b es ms → es.length % 2 = 0
  | .nil .. => rfl
  | .snoc h _ h' => by
    have := h.even; have := h'.even
    simp only [List.length_append, List.length_cons]; omega
end

private def CoversBelow (t : Array Nat) (T : List Char) (l : Nat) : Prop :=
  ∀ {p : Nat} {es : List Nat} {c : Content}, es.length ≤ l → Entry T p es c → es <+: t.toList.drop p →
    Covers T t p es.length c.strings (Within c)

private theorem covers_elements {t : Array Nat} {T : List Char} {l : Nat} (H : CoversBelow t T l) :
    ∀ {cs : List Content} {p : Nat} {es : List Nat}, es.length ≤ l → Elements T p es cs → es <+: t.toList.drop p →
      Covers T t p es.length (Content.stringsElements cs) (fun x => ∃ c ∈ cs, Within c x) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · exact .nil _
    · cases e
  | cons c cs ih =>
    intro p es hn h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    rw [List.length_append] at hn ⊢
    refine ((H (by omega) h1 ((List.prefix_append e r).trans hl)).append (ih (by omega) h2 (prefix_tail hl))
      h1.even).mono ?_
    rintro x (h | ⟨c', h, h'⟩)
    · exact ⟨c, by simp, h⟩
    · exact ⟨c', by simp [h], h'⟩

private theorem covers_members {t : Array Nat} {T : List Char} {l : Nat} (H : CoversBelow t T l) :
    ∀ {cs : List (List UInt16 × Content)} {p : Nat} {es : List Nat}, es.length ≤ l → Members T p es cs →
      es <+: t.toList.drop p →
      Covers T t p es.length (Content.stringsMembers cs) (fun x => ∃ m ∈ cs, Within m.2 x) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · exact .nil _
    · cases e
  | cons c cs ih =>
    intro p es hn h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, c, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    have el : (k₁ :: k₂ :: (e ++ r)).length = 2 + (e.length + r.length) := by
      simp only [List.length_cons, List.length_append]; omega
    rw [el] at hn ⊢
    have hl1 : e ++ r <+: t.toList.drop (p + 2) := prefix_tail (l := [k₁, k₂]) hl
    have hp := numAt_prefix hl (i := 0) (by simp)
    have hp' := numAt_prefix hl (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at hp hp'
    have hk : StringIn T t p k := by rw [StringIn, hp.2, hp'.2]; exact hk
    refine ((Covers.string hk fun _ => False).append ((H (by omega) h1 ((List.prefix_append e r).trans hl1)).append
      (ih (by omega) h2 (prefix_tail hl1)) h1.even) rfl).mono ?_
    rintro x (h | h | ⟨c', h, h'⟩)
    · exact h.elim
    · exact ⟨(k, c), by simp, h⟩
    · exact ⟨c', by simp [h], h'⟩

private theorem coversBelow {t : Array Nat} {T : List Char} : ∀ l, CoversBelow t T l := by
  intro l
  induction l with
  | zero => intro p es c hn h; have := h.two_le; omega
  | succ l ih =>
    intro p es c hn h hl
    have he : EntryAt T t p c := ⟨es, hl, h⟩
    cases c with
    | null => rw [h.leaf (by decide) (by decide)]; exact .value he (by decide)
    | bool b =>
      rw [h.leaf (by cases b <;> decide) (by cases b <;> decide)]; exact .value he (by cases b <;> decide)
    | number d =>
      rw [h.leaf (by simp [codeOf, kNumber, kArray]) (by simp [codeOf, kNumber, kObject])]
      exact .value he (by simp [codeOf, kNumber, kString])
    | string us =>
      obtain ⟨k₁, k₂, rfl, h2⟩ := h.string_inv
      have h0 := (numAt_prefix hl (i := 0) (by simp)).2
      have h1 := (numAt_prefix hl (i := 1) (by simp)).2
      simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
      exact .string (by rw [StringIn, h0, h1]; exact h2) _
    | array cs =>
      obtain ⟨k, r, rfl, h2⟩ := h.array_inv
      simp only [List.length_cons] at hn
      have el : (k :: (p + 2 + r.length) :: r).length = 2 + r.length := by simp only [List.length_cons]; omega
      rw [el]
      refine ((Covers.value he (by simp [codeOf, kArray, kString])).append
        (covers_elements ih (by omega) h2 (prefix_tail (l := [k, _]) hl)) rfl).mono ?_
      rintro x (h | ⟨c, h, h'⟩)
      · exact h
      · exact .element h h'
    | object ms =>
      obtain ⟨k, r, rfl, h2⟩ := h.object_inv
      simp only [List.length_cons] at hn
      have el : (k :: (p + 2 + r.length) :: r).length = 2 + r.length := by simp only [List.length_cons]; omega
      rw [el]
      refine ((Covers.value he (by simp [codeOf, kObject, kString])).append
        (covers_members ih (by omega) h2 (prefix_tail (l := [k, _]) hl)) rfl).mono ?_
      rintro x (h | ⟨c, h, h'⟩)
      · exact h
      · exact .member h h'

/-- The entries of an index are those of the strings and the other values of the content. -/
theorem index_covers {T : List Char} {t : Array Nat} {c : Content} (h : Entry T 0 t.toList c) :
    Covers T t 0 t.size c.strings (Within c) := by
  have := coversBelow (t := t) _ (Nat.le_refl _) h (by simp)
  rwa [Array.length_toList] at this

/-! ## The lengths of strings -/

theorem charsText_length_le {B : List Char} {us : List UInt16} (h : CharsText B us) :
    us.length ≤ (utf8String B).length := by
  induction h with
  | nil => simp
  | @cons x B u us hx _ ih =>
    rw [JsonSpec.utf8String_append, List.length_append, List.length_append]
    refine Nat.add_le_add ?_ ih
    have h1 : ∀ c : Char, 1 ≤ (utf8 c).length := fun c => List.length_pos_iff.2 (utf8_ne_nil c)
    have h2 : ∀ c : Char, (utf16 c).length ≤ 2 := fun c => by unfold utf16; split <;> simp
    cases hx with
    | @unescaped c hc =>
      rw [utf8String_singleton]
      unfold utf16 utf8
      simp only
      repeat' split
      all_goals simp only [List.length_cons, List.length_nil]
      all_goals omega
    | @escape e c he =>
      have := h1 '\\'; have := h1 e; have := h2 c
      simp only [utf8String, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
      omega
    | @unicode _ n hn =>
      obtain ⟨p, q, r, s, rfl, _⟩ := hn
      have := h1 '\\'
      simp only [utf8String, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega

/-- The string of the entry `p` is longer than `n`. -/
@[expose] def isLong (a : ByteArray) (t : Array Nat) (n p : Nat) : Bool :=
  let i := numAt t p / 8 + 1
  let e := numAt t (p + 1) / 2 - 1
  numAt t p % 8 == kString && decide (n < e - i) && decide (n < (unitsFrom a i.toUSize e.toUSize #[]).size)

theorem longString?_step {t : Array Nat} {p : Nat} (h : p < t.size) :
    longString? a t n p = if isLong a t n p then some p else longString? a t n (p + 2) := by
  rw [longString?, ite_eq_left h]; rfl

theorem longString?_iff {t : Array Nat} : ∀ (l : Nat) {p : Nat}, t.size - p ≤ l →
    (longString? a t n p = none ↔ ∀ m, 2 * m < t.size - p → isLong a t n (p + 2 * m) = false) := by
  intro l
  induction l with
  | zero =>
    intro p hl
    rw [longString?, ite_eq_right (by omega)]
    exact ⟨fun _ m hm => by omega, fun _ => rfl⟩
  | succ l ih =>
    intro p hl
    by_cases hp : p < t.size
    · rw [longString?_step hp]
      split
      · next h =>
        refine ⟨fun h => (nomatch h), fun h' => ?_⟩
        have := h' 0 (by omega)
        rw [Nat.mul_zero, Nat.add_zero, h] at this; cases this
      · next h =>
        rw [ih (by omega)]
        refine ⟨fun h' m hm => ?_, fun h' m hm => ?_⟩
        · cases m with
          | zero => exact Bool.eq_false_iff.2 h
          | succ m => have := h' m (by omega); rwa [show p + 2 * (m + 1) = p + 2 + 2 * m by omega]
        · have := h' (m + 1) (by omega); rwa [show p + 2 * (m + 1) = p + 2 + 2 * m by omega] at this
    · rw [longString?, ite_eq_right hp]
      exact ⟨fun _ m hm => by omega, fun _ => rfl⟩

theorem StringIn.kind {T : List Char} {t : Array Nat} {p : Nat} {us : List UInt16} (h : StringIn T t p us) :
    numAt t p % 8 = kString := by
  obtain ⟨A, x, B, _, _, e, _⟩ := h; rw [e]; simp only [kString]; omega

theorem isLong_eq {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {t : Array Nat}
    {p : Nat} {us : List UInt16} (h : StringIn T t p us) : isLong a t n p = false ↔ us.length ≤ n := by
  unfold isLong
  simp only [h.kind, unitsFrom_entry h hs hT, beq_self_eq_true, Bool.true_and, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt, List.size_toArray]
  refine ⟨fun h' => h'.elim (fun h' => ?_) id, .inr⟩
  obtain ⟨B, R, hB, h1, _, _, h4⟩ := h.place hs hT
  have := charsText_length_le hB
  have e : (numAt t p / 8 + 1).toUSize.toNat ≤ numAt t p / 8 + 1 := by
    rw [USize.toNat_ofNat']; exact Nat.mod_le _ _
  have h5 := h1.size
  -- the position is below `USize.size`
  obtain ⟨A, x, C, rfl, hx, e1, e2⟩ := h
  have hlt : numAt t p / 8 + 1 < USize.size := by
    have : (numAt t p / 8) = pos A := by rw [e1]; simp only [kString]; omega
    have hl : pos A + (utf8String x).length ≤ a.size := by
      rw [show a.size = a.data.toList.length from Array.length_toList.symm, ← hT, JsonSpec.utf8String_append,
        JsonSpec.utf8String_append, List.length_append, List.length_append, pos]; omega
    have hx0 : 1 ≤ (utf8String x).length := by
      obtain ⟨B', rfl, _⟩ := JsonSpec.Rfc8259.matches_string_iff.1 hx
      have : 1 ≤ (utf8 '"').length := List.length_pos_iff.2 (utf8_ne_nil _)
      simp only [utf8String, List.cons_append, List.flatMap_cons, List.length_append]; omega
    omega
  rw [USize.toNat_ofNat_of_lt' hlt] at h4
  omega

theorem longString?_eq {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {t : Array Nat}
    {c : Content} (h : Entry T 0 t.toList c) : longString? a t n 0 = none ↔ ∀ us ∈ c.strings, us.length ≤ n := by
  have hc := index_covers h
  rw [longString?_iff _ (Nat.le_refl _), Nat.sub_zero]
  constructor
  · intro h us hus
    obtain ⟨m, h1, h2⟩ := hc.strings us hus
    exact (isLong_eq hs hT h2).1 (h m h1)
  · intro h m hm
    rcases hc.at_ m hm with ⟨us, h1, h2⟩ | ⟨x, _, h2, h3⟩
    · exact (isLong_eq hs hT h2).2 (h us h1)
    · unfold isLong
      simp only [h2.code, beq_eq_false_iff_ne.2 h3, Bool.false_and]

/-! ## All limits -/

theorem earlier_eq_none {x y : Option (Nat × ParseError.Kind)} : earlier x y = none ↔ x = none ∧ y = none := by
  cases x <;> cases y <;> simp [earlier]; split <;> simp

theorem earlier_eq_some {x y : Option (Nat × ParseError.Kind)} {z} (h : earlier x y = some z) :
    x = some z ∨ y = some z := by
  cases x <;> cases y <;> simp only [earlier] at h
  · cases h
  · exact .inr h
  · exact .inl h
  · split at h
    · exact .inr h
    · exact .inl h

/-- **No limit is found exceeded** exactly if the text is within the declared limits, the size apart. -/
theorem overLimit?_eq_none {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList)
    {t : Array Nat} {c : Content} (hj : JsonText T c) (h : Entry T 0 t.toList c) {o : ReadOptions} :
    overLimit? a o.limits t = none ↔ JsonSpec.Limits.within o.limit.depth c.depth ∧
      (∀ n ∈ numerals T, ∀ d, Rfc8259.Matches .number n d → o.limit.number n d) ∧
      ∀ us ∈ c.strings, o.limit.string us := by
  unfold overLimit? ReadOptions.limit JsonSpec.Limits.within
  simp only
  rw [earlier_eq_none, earlier_eq_none]
  refine and_congr ?_ (and_congr ?_ ?_)
  · cases o.limits.maxDepth with
    | none => simp
    | some n => simp [deep?_eq h]
  · cases o.limits.maxDigits with
    | none => simp
    | some n =>
      simp only [Option.map_eq_none_iff, longNumber?_eq hT, Option.some.injEq, forall_eq']
      refine ⟨fun h n hn _ _ => h n hn, fun h n hn => ?_⟩
      obtain ⟨d, _, hd⟩ := (numerals_denote hj).exists_mem.1 n hn
      exact h n hn d hd
  · cases o.limits.maxStringLength with
    | none => simp
    | some n => simp [longString?_eq hs hT h]

/-- What is reported names a limit that is set and that the text exceeds. -/
theorem overLimit?_eq_some {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList)
    {t : Array Nat} {c : Content} (h : Entry T 0 t.toList c) {l : Limits} {i : Nat} {k : ParseError.Kind}
    (e : overLimit? a l t = some (i, k)) :
    (∃ n, k = .overLimit .depth n ∧ l.maxDepth = some n ∧ n < c.depth) ∨
    (∃ n, k = .overLimit .digits n ∧ l.maxDigits = some n ∧ ∃ m ∈ numerals T, n < digitCount m) ∨
    (∃ n, k = .overLimit .stringLength n ∧ l.maxStringLength = some n ∧ ∃ us ∈ c.strings, n < us.length) := by
  have some_ : ∀ {α : Type} {x : Option α} {f : α → Nat × ParseError.Kind} {z}, x.map f = some z → x ≠ none := by
    rintro _ _ _ _ h rfl; cases h
  unfold overLimit? at e
  rcases earlier_eq_some e with e | e
  · cases hl : l.maxDepth with
    | none => rw [hl] at e; cases e
    | some n =>
      rw [hl] at e
      have := some_ e
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact .inl ⟨n, rfl, rfl, by rw [ne_eq, deep?_eq h] at this; omega⟩
  rcases earlier_eq_some e with e | e
  · cases hl : l.maxDigits with
    | none => rw [hl] at e; cases e
    | some n =>
      rw [hl] at e
      have := some_ e
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine .inr (.inl ⟨n, rfl, rfl, Classical.byContradiction fun h' => this ((longNumber?_eq hT).2 fun m hm => ?_)⟩)
      exact Nat.not_lt.1 fun hlt => h' ⟨m, hm, hlt⟩
  · cases hl : l.maxStringLength with
    | none => rw [hl] at e; cases e
    | some n =>
      rw [hl] at e
      have := some_ e
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine .inr (.inr ⟨n, rfl, rfl, Classical.byContradiction fun h' =>
        this ((longString?_eq hs hT h).2 fun m hm => ?_)⟩)
      exact Nat.not_lt.1 fun hlt => h' ⟨m, hm, hlt⟩

end Internal

end JsonLib
