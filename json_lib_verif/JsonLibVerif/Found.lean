/-
# What stands at the place of an error

`Doc.parse_found`, `Json.parse_found`: where it is reported that a text is not JSON, the error names the byte that stands
there, or the end; a control character is one; and what is called invalid UTF-8 is: no text begins with these bytes. Not
proved is that `expected` names what could stand there instead.
-/
module

public import JsonLibVerif.Conforms

public section

namespace JsonLib

open JsonSpec Internal

/-- What an error says about the place `i` of `a`: the byte found there, or that the text ends; a control character; a byte
with which, after those before it, no text in UTF-8 goes on. (Only for the kinds that say that a text is not JSON.) -/
@[expose] def ParseError.Kind.Found (a : ByteArray) (i : Nat) : ParseError.Kind → Prop
  | .unexpected _ found => found = a[i]?
  | .controlCharacter b => a[i]? = some b ∧ b < 0x20
  | .invalidUtf8 => i < a.size ∧ ∀ R T, utf8String T ≠ a.data.toList.take (i + 1) ++ R
  | _ => False

namespace Internal

/-- No character has begun. (The bytes to come of `null`, `true` and `false` are ASCII.) -/
def Control.Whole : Control → Prop
  | .string _ _ (.utf8 ..) => False
  | .literal r => ∀ x ∈ r, x.toNat < 128
  | _ => True

/-- The bytes `r` go on as the state demands: with the rest of a character that has begun, then with characters. -/
def GoesOn (r : List UInt8) (c : Control) : Prop :=
  (c.Whole ∧ ∃ T, r = utf8String T) ∨
  ∃ nm e n lo hi q T, c = .string nm e (.utf8 n lo hi) ∧ r = q ++ utf8String T ∧ Completes n lo hi q

theorem utf8Lead_whole {b : UInt8} {s : StringState} (h : utf8Lead b = some s) : 128 ≤ b.toNat := by
  unfold utf8Lead at h
  simp only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.reduceToNat] at h
  grind

theorem stepValue_whole {i : Nat} {b : UInt8} {x : Expected} {t : Array Nat} {st : Stack} {s' : State}
    (h : stepValue i b x t st = .ok s') : s'.control.Whole := by
  unfold stepValue at h
  repeat' split at h
  all_goals cases h
  all_goals first | trivial | (intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl) <;> decide) | (intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl) <;> decide)

theorem stepAfter_whole {b : UInt8} {t : Array Nat} {st : Stack} {s' : State} (h : stepAfter b t st = .ok s') :
    s'.control.Whole := by
  unfold stepAfter at h
  repeat' split at h
  all_goals cases h
  all_goals trivial

/-- A character of several bytes begins only inside a string. -/
theorem step_begins {i : Nat} {b : UInt8} {s s' : State} (hs : s.control.Whole) (h : step i b s = .ok s') :
    s'.control.Whole ∨ ∃ nm e σ, s.control = .string nm e .plain ∧ utf8Lead b = some σ ∧ s'.control = .string nm e σ := by
  unfold step at h
  repeat' split at h
  all_goals first
    | exact .inl (stepValue_whole h)
    | exact .inl (stepAfter_whole h)
    | (cases h; done)
    | (cases h; exact .inl trivial)
    | (cases h; exact .inl fun x hx => hs x (List.mem_cons_of_mem _ hx))
    | skip
  next nm e σ t st =>
    unfold stepString at h
    repeat' split at h
    all_goals first
      | exact hs.elim
      | (cases h; done)
      | (cases h; exact .inl trivial)
      | (cases h; exact .inl (by split <;> trivial))
      | (next hl => cases h; exact .inr ⟨_, _, _, rfl, hl, rfl⟩)

theorem not_invalid_value {i : Nat} {b : UInt8} {x : Expected} {t : Array Nat} {st : Stack} :
    stepValue i b x t st ≠ .error .invalidUtf8 ∧ stepValue i b x t st ≠ .error .controlCharacter := by
  have key : ∀ {k}, stepValue i b x t st = .error k → k = .unexpected x := by
    intro k h
    unfold stepValue at h
    repeat' split at h
    all_goals cases h
    rfl
  exact ⟨fun h => Kind.noConfusion (key h), fun h => Kind.noConfusion (key h)⟩

theorem not_invalid_after {b : UInt8} {t : Array Nat} {st : Stack} : stepAfter b t st ≠ .error .invalidUtf8 ∧
    stepAfter b t st ≠ .error .controlCharacter := by
  unfold stepAfter
  constructor
  all_goals
    intro h
    repeat' split at h
    all_goals cases h

theorem high_not {b c : UInt8} (hb : 128 ≤ b.toNat) (hc : c.toNat < 128) : b ≠ c := by rintro rfl; omega

/-- What is called invalid UTF-8 is a byte with which no character begins. -/
theorem step_invalid {i : Nat} {b : UInt8} {s : State} (hs : s.control.Whole) (h : step i b s = .error .invalidUtf8) :
    ∃ nm e, s.control = .string nm e .plain ∧ ¬ (isPlain b = true ∨ b = 0x22 ∨ b = 0x5C ∨ b < 0x20) ∧ utf8Lead b = none := by
  unfold step at h
  repeat' split at h
  all_goals first
    | exact absurd h not_invalid_value.1
    | exact absurd h not_invalid_after.1
    | (cases h; done)
    | skip
  next nm e σ t st =>
    unfold stepString at h
    repeat' split at h
    all_goals first
      | exact hs.elim
      | (cases h; done)
      | (next h1 h2 h3 h4 _ hl => exact ⟨_, _, rfl, by simp [h1, h2, h3, h4], hl⟩)

/-- Outside strings no byte from 0x80 is accepted. -/
theorem step_high {i : Nat} {b : UInt8} {s s' : State} (hs : s.control.Whole) (hb : 128 ≤ b.toNat) (h : step i b s = .ok s') :
    ∃ nm e, s.control = .string nm e .plain := by
  have n : ∀ {c : UInt8}, c.toNat < 128 → b ≠ c := high_not hb
  have w : isWs b = false := by simp [isWs, n]
  have d : isDigit b = false := by
    simp only [isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  have x : isHex b = false := by
    simp only [isHex, d, Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      UInt8.le_iff_toNat_le, UInt8.reduceToNat]; omega
  have m : isSimpleEscape b = false := by simp [isSimpleEscape, n]
  have v : ∀ {x t st}, stepValue i b x t st ≠ .ok s' := by intro x t st h; simp [stepValue, n, d] at h
  have a : ∀ {t st}, stepAfter b t st ≠ .ok s' := by
    intro t st h; unfold stepAfter at h; simp only [w] at h; cases st <;> simp [n] at h
  obtain ⟨c, t, st⟩ := s
  cases c with
  | string nm e σ =>
    cases σ with
    | plain => exact ⟨_, _, rfl⟩
    | escape | hex => simp [step, stepString, m, x, n] at h
    | utf8 => exact hs.elim
  | number k =>
    have : k.step b = none := by cases k <;> simp [NumberState.step, d, n]
    simp only [step, this] at h
    split at h
    · exact absurd h a
    · cases h
  | literal r =>
    cases r with
    | nil => cases h
    | cons y r => simp [step, n (hs y List.mem_cons_self)] at h
  | value | valueOrClose | nameOrClose | name | colon | after => simp [step, w, n, v, a] at h

theorem step_aligned {i : Nat} {b : UInt8} {r : List UInt8} {s : State} (h : GoesOn (b :: r) s.control) :
    (∀ s', step i b s = .ok s' → GoesOn r s'.control) ∧ step i b s ≠ .error .invalidUtf8 := by
  rcases h with ⟨hw, T, hT⟩ | ⟨nm, e, n, lo, hi, q, T, hc, hr, hq⟩
  · obtain ⟨c, T', rfl⟩ : ∃ c T', T = c :: T' := by
      cases T with
      | nil => cases hT
      | cons c T' => exact ⟨c, T', rfl⟩
    rw [utf8String, List.flatMap_cons] at hT
    rcases completes_utf8Lead (Rfc3629.utf8Char_utf8 c) with ⟨b', hb, hlt⟩ | ⟨b', q, n, lo, hi, e, hb, hl, hq⟩
    · rw [hb] at hT; cases hT
      have hn : ∀ σ, utf8Lead b ≠ some σ := fun σ h => by have := utf8Lead_whole h; omega
      refine ⟨fun s' h => .inl ⟨(step_begins hw h).resolve_right fun ⟨_, _, σ, _, h, _⟩ => hn σ h, T', rfl⟩, fun h => ?_⟩
      obtain ⟨_, _, hc, h⟩ := step_invalid hw h
      have hp : b < 0x80 := by rw [UInt8.lt_iff_toNat_lt]; exact hlt
      refine h.1 ?_
      simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hp, and_true, UInt8.le_iff_toNat_le,
        UInt8.lt_iff_toNat_lt]
      by_cases h1 : b = 0x22 <;> by_cases h2 : b = 0x5C <;> simp [h1, h2]; omega
    · rw [e] at hT; cases hT
      refine ⟨fun s' h => ?_, fun h => ?_⟩
      · obtain ⟨nm, e', hc⟩ := step_high hw hb h
        rcases step_begins hw h with h' | ⟨nm, e, σ, _, hl', hc'⟩
        · exfalso
          obtain ⟨c, t, st⟩ := s
          cases hc
          have n : ∀ {c : UInt8}, c.toNat < 128 → b ≠ c := high_not hb
          have hp : isPlain b = false := by
            have : ¬ b < 0x80 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 hb
            simp [isPlain, this]
          have n3 : ¬ b < 0x20 := by rw [UInt8.lt_iff_toNat_lt]; exact Nat.not_lt.2 (Nat.le_trans (by decide) hb)
          simp [step, stepString, n, hp, n3, hl] at h
          rw [← h] at h'; exact h'
        · rw [hl] at hl'; cases hl'
          exact .inr ⟨_, _, _, _, _, _, T', hc', rfl, hq⟩
      · obtain ⟨_, _, hc, _, h⟩ := step_invalid hw h
        rw [hl] at h; cases h
  · obtain ⟨c, t, st⟩ := s
    cases hc
    cases n with
    | zero =>
      obtain ⟨b', rfl, h1, h2⟩ := hq
      cases hr
      simp only [step, stepString, h1, h2, and_self, ite_true]
      exact ⟨fun s' h => by cases h; exact .inl ⟨trivial, T, rfl⟩, by intro h; cases h⟩
    | succ n =>
      obtain ⟨b', q', rfl, h1, h2, h3⟩ := hq
      cases hr
      simp only [step, stepString, h1, h2, and_self, ite_true]
      exact ⟨fun s' h => by cases h; exact .inr ⟨_, _, _, _, _, _, T, rfl, rfl, h3⟩, by intro h; cases h⟩

theorem feed_aligned : ∀ {w r : List UInt8} {i : Nat} {s s' : State}, GoesOn (w ++ r) s.control → feed i s w = some s' →
    GoesOn r s'.control
  | [], _, _, _, _, h, hf => by cases hf; exact h
  | b :: w, r, i, s, s', h, hf => by
    rw [feed] at hf
    split at hf
    · next s₁ h1 => exact feed_aligned ((step_aligned h).1 _ h1) hf
    · cases hf

theorem invalid_end {i : Nat} {s : State} : finish i s ≠ .error .invalidUtf8 ∧ finish i s ≠ .error .controlCharacter := by
  unfold finish
  constructor
  all_goals
    intro h
    repeat' split at h
    all_goals cases h

theorem step_control {i : Nat} {b : UInt8} {s : State} (h : step i b s = .error .controlCharacter) : b < 0x20 := by
  unfold step at h
  repeat' split at h
  all_goals first
    | exact absurd h not_invalid_value.2
    | exact absurd h not_invalid_after.2
    | (cases h; done)
    | skip
  unfold stepString at h
  repeat' split at h
  all_goals first | assumption | cases h

/-- **What an error says about its place is true.** -/
theorem run_found {a : ByteArray} {i : Nat} {k : Kind} (h : run a 0 .init = .error (i, k)) : (convertKind a i k).Found a i := by
  obtain ⟨_, hi, s, hf, he⟩ := feed_of_run rfl (Nat.zero_le _) h
  simp only [List.drop_zero, Nat.sub_zero] at hf
  cases k with
  | unexpected x => rfl
  | controlCharacter =>
    split at he
    · next hlt => simp only [convertKind, ParseError.Kind.Found, getElem?_pos a i hlt, Option.getD_some, true_and]; exact step_control he
    · exact absurd he invalid_end.2
  | invalidUtf8 =>
    split at he
    · next hlt =>
      refine ⟨hlt, fun R T hT => ?_⟩
      have h' : i < a.data.toList.length := by rw [Array.length_toList]; exact hlt
      rw [List.take_succ_eq_append_getElem h', List.append_assoc] at hT
      have := feed_aligned (s := .init) (.inl ⟨trivial, T, hT.symm⟩) hf
      have e' : a.data.toList[i] = a[i] := Array.getElem_toList hlt
      rw [e'] at this
      exact (step_aligned this).2 he
    · exact absurd he invalid_end.1

end Internal

/-- **What an error says about its place is true.** If a text is reported not to be JSON, then at the reported offset `i`, not
counting a byte order mark that is skipped, stands what the error names (`ParseError.Kind.Found`). It is the place of
`parse_error`. -/
theorem Doc.parse_found {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hn : outcome (parseBytes a o) = .notJson) : ∃ i, e.pos.offset = bodyStart a o + i ∧ i ≤ (body a o).size ∧
      e.kind.Found (body a o) i := by
  obtain ⟨_, _, i, k, hr, he⟩ := parse_truthful hn
  rw [h] at he
  cases he
  exact ⟨i, rfl, (run_error hr).1, run_found hr⟩

/-- A text that is reported to be invalid UTF-8 is. -/
theorem Doc.parse_invalidUtf8 {a : ByteArray} {o : ReadOptions} {p : Position} (h : parseBytes a o = .error ⟨p, .invalidUtf8⟩)
    (T : List Char) : utf8String T ≠ (body a o).data.toList := by
  obtain ⟨i, _, _, hf⟩ := parse_found h (by rw [h]; rfl)
  intro hT
  exact hf.2 ((body a o).data.toList.drop (i + 1)) T (by rw [List.take_append_drop]; exact hT)

/-- The same for a tree. -/
theorem Json.parse_found {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : parseBytes a o = .error e)
    (hn : outcome (parseBytes a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      e.kind.Found (Doc.body a o) i :=
  have ⟨h1, h2⟩ := parse_error h hn
  Doc.parse_found h1 h2

end JsonLib
