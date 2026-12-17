/-
# The indexer and the specification

* `index_isSome`: the indexer accepts exactly the JSON texts of RFC 8259 in UTF-8.
* `index_describes`: the index that it returns describes what the text says.
* `run_error`: the machine reports an error at the first byte after which no JSON text is possible any more;
  if there is none, at the end of the text, which is then the beginning of a JSON text.
-/
module

public import JsonLibVerif.Complete
public import JsonSpec.Proofs.Bytes

public section

namespace JsonLib.Internal

open JsonSpec

/-! ## Acceptance and content -/

theorem index_isSome {a : ByteArray} (ha : a.size < USize.size) :
    (index a).isSome = true ↔ IsJsonBytes a.data.toList := by
  rw [← Option.isSome_map (f := unpack), index_eq ha]
  constructor
  · intro h
    cases e : run a 0 .init with
    | ok t => obtain ⟨T, c, hT, h, _⟩ := run_sound e; exact ⟨c, T, hT, h⟩
    | error => rw [e] at h; cases h
  · rintro ⟨c, T, hT, h⟩
    obtain ⟨t, e⟩ := run_complete hT h
    rw [e]; rfl

/-- Where the machine gives an error, the text is not JSON. -/
theorem not_isJsonBytes {a : ByteArray} (ha : a.size < USize.size) {e : Nat × Kind} (h : run a 0 .init = .error e) :
    ¬ IsJsonBytes a.data.toList := by
  rw [← index_isSome ha, ← Option.isSome_map (f := unpack), index_eq ha, h]
  simp [Except.toOption]

theorem index_describes {a : ByteArray} (ha : a.size < USize.size) {t : Array Nat} (h : index a = some t) :
    ∃ T c, utf8String T = a.data.toList ∧ JsonText T c ∧ Entry T 0 (unpack t).toList c := by
  have h' := index_eq ha
  rw [h] at h'
  cases e : run a 0 .init with
  | ok t' => rw [e] at h'; cases h'; exact run_sound e
  | error => rw [e] at h'; cases h'

/-- The index describes the content that the specification gives to the text. -/
theorem index_entry {a : ByteArray} (ha : a.size < USize.size) {t : Array Nat} (h : index a = some t)
    {T : List Char} {c : Content} (hT : utf8String T = a.data.toList) (hc : JsonText T c) :
    Entry T 0 (unpack t).toList c := by
  obtain ⟨T', c', hT', hc', he⟩ := index_describes ha h
  cases utf8String_inj.1 (hT.trans hT'.symm)
  cases hc.unique hc'
  exact he

/-! ## The position of an error -/

/-- Closing brackets lead from every stack to the end. -/
theorem exists_close : ∀ st : Stack, ∃ R, Ok .after st R
  | .nil => ⟨[], fun _ t => ⟨t, rfl⟩⟩
  | .array _ st => let ⟨R, h⟩ := exists_close st; ⟨0x5D :: R, h.byte fun _ _ => ⟨_, rfl⟩⟩
  | .object _ st => let ⟨R, h⟩ := exists_close st; ⟨0x7D :: R, h.byte fun _ _ => ⟨_, rfl⟩⟩

theorem exists_value (st : Stack) : ∃ R, Ok .value st R :=
  let ⟨_, h⟩ := exists_close st
  ⟨_, ok_value (L := .none) h .null_⟩

theorem exists_colon (st : Stack) : ∃ R, Ok .colon st R :=
  let ⟨R, h⟩ := exists_value st
  ⟨0x3A :: R, h.byte fun _ _ => ⟨_, rfl⟩⟩

theorem exists_string (nm : Bool) (st : Stack) : ∃ R, InString nm .plain st R := by
  obtain ⟨R, h⟩ : ∃ R, Ok (if nm then .colon else .after) st R := by
    cases nm
    · exact exists_close st
    · exact exists_colon st
  exact ⟨0x22 :: R, fun e => h.byte fun i t => ⟨_, by simp only [step, stepString, ite_true]; rfl⟩⟩

theorem exists_hex (nm : Bool) (st : Stack) : ∀ n, ∃ R, InString nm (.hex n) st R
  | 0 => let ⟨R, h⟩ := exists_string nm st; ⟨0x30 :: R, h.byte fun _ _ e => ⟨e, rfl⟩⟩
  | n + 1 => let ⟨R, h⟩ := exists_hex nm st n; ⟨0x30 :: R, h.byte fun _ _ e => ⟨e, rfl⟩⟩

theorem exists_number (s : NumberState) (st : Stack) : ∃ R, Ok (.number s) st R := by
  obtain ⟨R, h⟩ := exists_close st
  cases hs : s.complete with
  | true => exact ⟨R, number_end hs h⟩
  | false =>
    cases s with
    | minus => exact ⟨0x30 :: R, (number_end (s := .zero) rfl h).numberByte rfl⟩
    | point => exact ⟨0x30 :: R, (number_end (s := .frac) rfl h).numberByte rfl⟩
    | e => exact ⟨0x30 :: R, (number_end (s := .exp) rfl h).numberByte rfl⟩
    | sign => exact ⟨0x30 :: R, (number_end (s := .exp) rfl h).numberByte rfl⟩
    | _ => cases hs

/-- From every state that the machine reaches, some continuation of the text is accepted. -/
theorem Inv.viable {w : List UInt8} {s : State} (h : Inv w s) (i : Nat) : ∃ R, Acc i s R := by
  cases h with
  | value => obtain ⟨R, h⟩ := exists_value _; exact ⟨R, h _ _⟩
  | valueOrClose => obtain ⟨R, h⟩ := exists_value _; exact ⟨R, valueOrClose_of (h _ _)⟩
  | nameOrClose =>
    obtain ⟨R, h⟩ := exists_close _
    exact ⟨0x7D :: R, h.byte (c := .nameOrClose) (st := .object _ _) (fun _ _ => ⟨_, rfl⟩) _ _⟩
  | @name _ _ st =>
    obtain ⟨R, h⟩ := exists_string true st
    exact ⟨0x22 :: R, (h false).byte (c := .name) (fun _ _ => ⟨_, rfl⟩) _ _⟩
  | colon => obtain ⟨R, h⟩ := exists_colon _; exact ⟨R, h _ _⟩
  | after => obtain ⟨R, h⟩ := exists_close _; exact ⟨R, h _ _⟩
  | number => obtain ⟨R, h⟩ := exists_number _ _; exact ⟨R, h _ _⟩
  | literal _ _ hr =>
    obtain ⟨R, h⟩ := exists_close _
    refine ⟨_, ok_literal h ?_ _ _⟩
    intro e; exact hr (utf8String_inj.1 (e.trans rfl))
  | @string _ _ _ _ _ _ st nm _ s _ _ hs =>
    obtain ⟨R, h⟩ : ∃ R, InString nm s st R := by
      obtain ⟨R, h⟩ := exists_string nm st
      cases hs with
      | plain => exact ⟨R, h⟩
      | escape => exact ⟨0x6E :: R, h.byte fun _ _ e => ⟨e, rfl⟩⟩
      | hex => exact exists_hex nm st _
      | utf8 _ hq => obtain ⟨q, hq⟩ := hq; exact ⟨q ++ R, inString_completes h hq⟩
    exact ⟨R, h _ _ _⟩

/-- What the machine accepts as a list. -/
theorem acc_iff {bs : List UInt8} : Acc 0 .init bs ↔ IsJsonBytes bs := by
  constructor
  · intro h
    obtain ⟨t, e⟩ := h.result (a := ⟨bs.toArray⟩) (by simp [ByteArray.size])
    have e' := result_eq_feed ⟨bs.toArray⟩ 0 .init (Nat.zero_le _)
    rw [List.drop_zero, e, result] at e'
    cases hr : run ⟨bs.toArray⟩ 0 .init with
    | ok t => obtain ⟨T, c, hT, h, _⟩ := run_sound hr; exact ⟨c, T, hT, h⟩
    | error => rw [hr] at e'; cases e'
  · rintro ⟨c, T, rfl, h⟩; exact acc_text h

theorem acc_append {bs bs' : List UInt8} : ∀ {i : Nat} {s : State}, Acc i s (bs ++ bs') ↔
    ∃ s', feed i s bs = some s' ∧ Acc (i + bs.length) s' bs' := by
  induction bs with
  | nil => intro i s; simp [feed]
  | cons b bs ih =>
    intro i s
    simp only [List.cons_append, Acc, feed, List.length_cons]
    cases step i b s with
    | ok s' => simp [ih, Nat.add_comm, Nat.add_left_comm]
    | error => simp

/-- The machine stops with an error at position `i`: it has read the bytes before `i`. -/
theorem feed_of_run {a : ByteArray} {k : Kind} {j : Nat} : ∀ {n i : Nat} {s : State}, a.size - i = n → i ≤ a.size →
    run a i s = .error (j, k) → i ≤ j ∧ j ≤ a.size ∧ ∃ s', feed i s ((a.data.toList.drop i).take (j - i)) = some s' ∧
      (if h : j < a.size then step j a[j] s' = .error k else finish j s' = .error k) := by
  intro n
  induction n with
  | zero =>
    intro i s hn hi h
    rw [run, dite_eq_right (by omega)] at h
    cases e : finish i s with
    | ok t => rw [e] at h; cases h
    | error k' =>
      rw [e] at h; cases h
      exact ⟨Nat.le_refl _, hi, s, by simp [feed], by rw [dite_eq_right (by omega)]; exact e⟩
  | succ n ih =>
    intro i s hn hi h
    have hi' : i < a.size := by omega
    rw [run, dite_eq_left hi'] at h
    cases e : step i a[i] s with
    | error k' =>
      simp only [e] at h; cases h
      exact ⟨Nat.le_refl _, hi, s, by simp [feed], by rw [dite_eq_left hi']; exact e⟩
    | ok s₁ =>
      simp only [e] at h
      obtain ⟨h1, h2, s', hf, he⟩ := ih (by omega) (by omega) h
      refine ⟨by omega, h2, s', ?_, he⟩
      have h' : i < a.data.toList.length := by rw [Array.length_toList]; exact hi'
      rw [List.drop_eq_getElem_cons h', show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons, feed]
      have e' : a.data.toList[i] = a[i] := Array.getElem_toList hi'
      rw [e', e]; exact hf

/-- **Where an error is reported.** The bytes before the position can be continued to a JSON text. With
the byte at the position they cannot; or the position is the end, and the text itself is not one. -/
theorem run_error {a : ByteArray} {i : Nat} {k : Kind} (h : run a 0 .init = .error (i, k)) :
    i ≤ a.size ∧ (∃ R, IsJsonBytes (a.data.toList.take i ++ R)) ∧
      (i < a.size → ∀ R, ¬ IsJsonBytes (a.data.toList.take (i + 1) ++ R)) ∧
      (i = a.size → ¬ IsJsonBytes a.data.toList) := by
  obtain ⟨_, hi, s, hf, he⟩ := feed_of_run rfl (Nat.zero_le _) h
  simp only [List.drop_zero, Nat.sub_zero] at hf
  have hlen : a.data.toList.length = a.size := Array.length_toList
  have hl : (a.data.toList.take i).length = i := by rw [List.length_take, hlen]; omega
  refine ⟨hi, ?_, ?_, ?_⟩
  · have hI := Inv.init.feed (by simpa using hf)
    obtain ⟨R, hR⟩ := hI.viable (0 + (a.data.toList.take i).length)
    exact ⟨R, acc_iff.1 (acc_append.2 ⟨s, hf, hR⟩)⟩
  · intro hlt R hR
    have h' : i < a.data.toList.length := by omega
    rw [List.take_succ_eq_append_getElem h', List.append_assoc, ← acc_iff, acc_append] at hR
    obtain ⟨s', hs', s'', hs'', _⟩ := hR
    cases hf.symm.trans hs'
    rw [dite_eq_left hlt] at he
    have e' : a.data.toList[i] = a[i] := Array.getElem_toList hlt
    rw [e', hl, Nat.zero_add, he] at hs''
    cases hs''
  · rintro rfl ⟨c, T, hT, hc⟩
    obtain ⟨t, e⟩ := run_complete hT hc
    rw [h] at e; cases e

end JsonLib.Internal
