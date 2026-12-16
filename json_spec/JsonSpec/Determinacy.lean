/-
# On a strict text, liberal mode gives the same value

In liberal mode a text may denote several values: an unpaired surrogate escape denotes any
character, and an object with repeated names any selection of one member per name
(`JsonSpec.Basic`). The theorem `JsonText.liberal_equiv_of_strict` of this file says that this
freedom is confined to the texts that strict mode excludes: if a text has a value in strict mode,
every value that it has in liberal mode is equivalent to that one. (It is equivalent and not equal,
since the selection of members may list them in another order.)

The proof compares a liberal derivation with the run of the reference checker in strict mode, which
succeeds on the text by completeness: by induction on the derivation, whenever the checker accepts
the text of a production followed by a delimited text, it stops at the end of the production and
returns an equivalent value. The fuel is arbitrary, since acceptance is a hypothesis.
-/
module

public import JsonSpec.Properties

@[expose] public section

namespace JsonSpec

/-! ## Strings -/

theorem consChar_eq_of {c : Char} {X : Option (List Char × List Char)}
    {r : List Char × List Char} {t rest : List Char}
    (h : ∀ r, X = some r → r = (t, rest)) (h' : consChar c X = some r) : r = (c :: t, rest) := by
  obtain ⟨t', rest'⟩ := r
  obtain ⟨t'', e, rfl⟩ := consChar_eq_some.mp h'
  cases h _ e
  rfl

/-- If the checker accepts in strict mode the inside of a string followed by a quotation mark, then
the string has in liberal mode the one value that the checker returns. -/
theorem CharsText.eq_of_checkStringFuel {body t : List Char} (h : CharsText .liberal body t) :
    ∀ (n : Nat) (rest : List Char) {r : List Char × List Char},
      checkStringFuel .strict n (body ++ '"' :: rest) = some r → r = (t, rest) := by
  induction h with
  | nil =>
    intro n rest r h
    cases n with
    | zero => cases h
    | succ n => cases h; rfl
  | unescaped hc _ ih =>
    intro n rest r h
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.cons_append, checkStringFuel_succ_unescaped _ n hc] at h
      exact consChar_eq_of (fun _ => ih n rest) h
  | escape he _ ih =>
    intro n rest r h
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.cons_append, List.cons_append, checkStringFuel_succ_escape _ n he.ne_u,
        simpleEscape?_complete he] at h
      exact consChar_eq_of (fun _ => ih n rest) h
  | unicode hu hn _ ih =>
    intro n rest r h
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    have hhi : ¬ IsHighSurrogate (hex4 a b c d) := fun h => hn (by
      unfold IsHighSurrogate at h; unfold IsSurrogate; omega)
    have hlo : ¬ IsLowSurrogate (hex4 a b c d) := fun h => hn (by
      unfold IsLowSurrogate at h; unfold IsSurrogate; omega)
    cases n with
    | zero => cases h
    | succ n =>
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex,
        ite_eq_right hhi, ite_eq_right hlo] at h
      exact consChar_eq_of (fun _ => ih n rest) h
  | pair hu₁ hu₂ hhi hlo _ ih =>
    intro n rest r h
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu₁
    obtain ⟨a', b', c', d', rfl, hhex', rfl⟩ := uEscape_elim hu₂
    cases n with
    | zero => cases h
    | succ n =>
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex,
        ite_eq_left hhi, ite_eq_left (And.intro hhex'.1 (And.intro hhex'.2.1 (And.intro
          hhex'.2.2.1 (And.intro hhex'.2.2.2 hlo))))] at h
      exact consChar_eq_of (fun _ => ih n rest) h
  | loneHigh _ hu hhi hnot _ ih =>
    intro n rest r h
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    cases n with
    | zero => cases h
    | succ n =>
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex,
        ite_eq_left hhi] at h
      split at h
      case h_1 a' b' c' d' rest' heq =>
        split at h
        case isTrue hc =>
          have hhex' := And.intro hc.1 (And.intro hc.2.1 (And.intro hc.2.2.1 hc.2.2.2.1))
          exact absurd ⟨hex4 a' b' c' d', hc.2.2.2.2, a', b', c', d', take_six_of_hex heq hhex',
            hhex'.1, hhex'.2.1, hhex'.2.2.1, hhex'.2.2.2, rfl⟩ hnot
        case isFalse => cases h
      case h_2 => cases h
  | loneLow _ hu hlo _ ih =>
    intro n rest r h
    obtain ⟨a, b, c, d, rfl, hhex, rfl⟩ := uEscape_elim hu
    have hhi : ¬ IsHighSurrogate (hex4 a b c d) := by
      unfold IsLowSurrogate at hlo; unfold IsHighSurrogate; omega
    cases n with
    | zero => cases h
    | succ n =>
      simp only [List.cons_append, List.nil_append, checkStringFuel, ite_eq_left hhex,
        ite_eq_right hhi, ite_eq_left hlo, loneSurrogate] at h
      cases h

theorem CharsText.eq_of_checkString {body t : List Char} (h : CharsText .liberal body t)
    {rest : List Char} {r : List Char × List Char}
    (hr : checkString .strict (body ++ '"' :: rest) = some r) : r = (t, rest) :=
  h.eq_of_checkStringFuel _ _ hr

/-- A string text that has a value in strict mode has no other value in liberal mode: when a string
is composed of Unicode characters, however escaped, all readers agree on it (RFC 8259 §8.2). -/
theorem StringText.eq_of_strict {cs t t' : List Char} (hs : StringText .strict cs t)
    (hl : StringText .liberal cs t') : t' = t := by
  obtain ⟨body, rfl, hb⟩ := hs
  obtain ⟨body', e, hb'⟩ := hl
  obtain rfl : body = body' := List.append_cancel_right (List.cons.inj e).2
  obtain ⟨t₁, ht₁, h⟩ := checkString_complete hb []
  rw [h rfl] at ht₁
  exact (Prod.mk.inj (hb'.eq_of_checkString ht₁)).1.symm

/-- The escape of a character by its code denotes that character and nothing else, in both modes
(that it does denote it is `unicodeEscape_denotes`). -/
theorem UnicodeEscape.eq_of_charsText {m : Mode} {cs t : List Char} {c : Char}
    (h : UnicodeEscape cs c) (ht : CharsText m cs t) : t = [c] :=
  StringText.eq_of_strict ⟨cs, rfl, unicodeEscape_denotes h⟩
    ⟨cs, rfl, ht.weaken (Mode.le_liberal m)⟩

/-! ## Lists of equivalent values -/

/-- Two lists of values, equivalent position by position. -/
inductive ElementsEquiv : List Value → List Value → Prop
  | nil : ElementsEquiv [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : Value.Equiv v v') (ih : ElementsEquiv vs vs') :
      ElementsEquiv (v :: vs) (v' :: vs')

theorem ElementsEquiv.array {vs vs' : List Value} (h : ElementsEquiv vs vs') :
    Value.Equiv (.array vs) (.array vs') := by
  have key : vs.length = vs'.length ∧
      ∀ i (hi : i < vs.length) (hi' : i < vs'.length), Value.Equiv vs[i] vs'[i] := by
    induction h with
    | nil => exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons h _ ih =>
      refine ⟨congrArg (· + 1) ih.1, fun i hi hi' => ?_⟩
      cases i with
      | zero => exact h
      | succ i => exact ih.2 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
  exact .array key.1 key.2

/-- Two lists of members with the same names and equivalent values, position by position. -/
inductive MembersEquiv : List (List Char × Value) → List (List Char × Value) → Prop
  | nil : MembersEquiv [] []
  | cons {k : List Char} {v v' : Value} {ms ms' : List (List Char × Value)}
      (h : Value.Equiv v v') (ih : MembersEquiv ms ms') :
      MembersEquiv ((k, v) :: ms) ((k, v') :: ms')

theorem MembersEquiv.names_eq {ms ms' : List (List Char × Value)} (h : MembersEquiv ms ms') :
    names ms = names ms' := by
  induction h with
  | nil => rfl
  | @cons k _ _ _ _ _ _ ih => exact congrArg (k :: ·) ih

theorem MembersEquiv.exists_mem {ms ms' : List (List Char × Value)} (h : MembersEquiv ms ms')
    {k : List Char} {v' : Value} (hm : (k, v') ∈ ms') : ∃ v, (k, v) ∈ ms ∧ Value.Equiv v v' := by
  induction h with
  | nil => cases hm
  | cons h _ ih =>
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨v, hv, he⟩ := ih hm
      exact ⟨v, List.mem_cons_of_mem _ hv, he⟩

/-- When the names are distinct, the liberal selection of one member per name is a selection of
all the members, so the object it gives is equivalent to the strict one. -/
theorem MembersEquiv.object_of_select {ms ms₁ ms' : List (List Char × Value)}
    (h : MembersEquiv ms ms') (hsel : Select .liberal ms ms₁) (hnd : (names ms').Nodup) :
    Value.Equiv (.object ms₁) (.object ms') := by
  have hnd₀ : (names ms).Nodup := h.names_eq ▸ hnd
  obtain ⟨hnd₁, hsub, hcov⟩ := hsel
  have hmem : ∀ p, p ∈ ms₁ ↔ p ∈ ms := fun ⟨k, v⟩ => by
    refine ⟨hsub _, fun hp => ?_⟩
    obtain ⟨⟨k', v'⟩, hq, rfl⟩ := hcov _ hp
    have e := (Value.lookup_eq_some_iff hnd₀).mpr hp
    rw [(Value.lookup_eq_some_iff hnd₀).mpr (hsub _ hq)] at e
    cases e
    exact hq
  refine (Value.equiv_of_mem_iff hnd₁ hnd₀ hmem).trans
    (.object (fun k => ?_) fun k v v' hv hv' => ?_)
  · have hk (l : List (List Char × Value)) : (Value.lookup l k).isSome ↔ k ∈ names l := by
      rw [Value.lookup_isSome, names, List.mem_map]
      exact ⟨fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩, fun ⟨⟨_, v⟩, hv, e⟩ => ⟨v, e ▸ hv⟩⟩
    rw [hk, hk, h.names_eq]
  · obtain ⟨w, hw, he⟩ := h.exists_mem (Value.mem_of_lookup_eq_some hv')
    rw [(Value.lookup_eq_some_iff hnd₀).mpr hw] at hv
    cases hv
    exact he

/-! ## Values -/

theorem MembersText.skipWs_ne_close {m : Mode} {L : Limits} {inner : List Char}
    {ms : List (List Char × Value)} (h : MembersText m L inner ms) (X rest' : List Char) :
    skipWs (inner ++ X) ≠ '}' :: rest' := by
  obtain ⟨hskip, inner', hinner⟩ := h.skipWs_append X
  rw [hskip, hinner]
  exact fun e => absurd (List.cons.inj e).1 (by decide)

mutual

/-- If the checker accepts in strict mode a `value` production followed by a delimited text, it
stops at the end of the production and returns a value equivalent to every one that the production
has in liberal mode. -/
theorem ValueText.equiv_of_checkValue {L : Limits} : ∀ {body : List Char} {v : Value},
    ValueText .liberal L body v → ∀ (rest : List Char) (fuel : Nat), Delimited rest →
    ∀ r : Value × List Char, checkValue .strict L fuel (body ++ rest) = some r →
    r.2 = skipWs rest ∧ Value.Equiv v r.1
  | _, _, .false_ => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n => cases h; exact ⟨rfl, .refl _⟩
  | _, _, .null_ => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n => cases h; exact ⟨rfl, .refl _⟩
  | _, _, .true_ => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n => cases h; exact ⟨rfl, .refl _⟩
  | _, _, .number hn => fun _ fuel hd _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨c, cs, rfl, hc⟩ := hn.head
      rw [List.cons_append, checkValue_succ_number _ L n _ hc, ← List.cons_append,
        checkNumber_complete hn hd] at h
      cases h
      exact ⟨rfl, .refl _⟩
  | _, _, .string hs => fun rest fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      obtain ⟨body, rfl, hb⟩ := hs
      simp only [List.cons_append, List.append_assoc, List.nil_append] at h
      rw [checkValue_succ_string] at h
      cases hc : checkString .strict (body ++ '"' :: rest) with
      | none => rw [hc] at h; cases h
      | some r =>
        rw [hc, hb.eq_of_checkString hc] at h
        cases h
        exact ⟨rfl, .refl _⟩
  | _, _, .arrayEmpty h₁ h₂ h₃ h₄ => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at h
      rw [checkValue_ws_append _ L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂,
        skipWs_append_cons_of_not_ws h₃ (by decide)] at h
      cases h
      exact ⟨skipWs_append_of_ws h₄ _, .refl _⟩
  | _, _, .array h₁ h₂ h₃ h₄ he => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at h
      rw [checkValue_ws_append _ L _ h₁, checkValue_succ_array, skipWs_append_of_ws h₂] at h
      split at h
      case h_1 heq => exact absurd heq (he.skipWs_ne_close _ _)
      case h_2 =>
        rw [checkElements_skipWs] at h
        split at h
        case h_1 heq =>
          obtain ⟨e₁, e₂⟩ := ElementsText.equiv_of_checkElements he _ _ _ _ h₃ _ heq
          cases e₁
          cases h
          exact ⟨skipWs_append_of_ws h₄ _, e₂.array⟩
        case h_2 => cases h
  | _, _, .objectEmpty h₁ h₂ h₃ h₄ => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at h
      rw [checkValue_ws_append _ L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂,
        skipWs_append_cons_of_not_ws h₃ (by decide)] at h
      cases h
      exact ⟨skipWs_append_of_ws h₄ _, .refl _⟩
  | _, _, .object h₁ h₂ h₃ h₄ hm hsel => fun _ fuel _ _ h => by
    cases fuel with
    | zero => cases h
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at h
      rw [checkValue_ws_append _ L _ h₁, checkValue_succ_object, skipWs_append_of_ws h₂] at h
      split at h
      case h_1 heq => exact absurd heq (hm.skipWs_ne_close _ _)
      case h_2 =>
        rw [checkMembers_skipWs] at h
        split at h
        case h_1 ms' _ heq =>
          obtain ⟨e₁, e₂⟩ := MembersText.equiv_of_checkMembers hm _ _ _ _ h₃ _ heq
          cases e₁
          by_cases hnd : (names ms').Nodup
          · rw [selectMembers, ite_eq_left hnd] at h
            cases h
            exact ⟨skipWs_append_of_ws h₄ _, e₂.object_of_select hsel hnd⟩
          · rw [selectMembers, ite_eq_right hnd] at h
            cases h
        case h_2 => cases h

theorem ElementsText.equiv_of_checkElements {L : Limits} : ∀ {inner : List Char}
    {vs : List Value}, ElementsText .liberal L inner vs →
    ∀ (w rest : List Char) (fuel n : Nat), Ws w → ∀ r : List Value × List Char,
    checkElements (checkValue .strict L fuel) n (inner ++ (w ++ ']' :: rest)) = some r →
    r.2 = ']' :: rest ∧ ElementsEquiv vs r.1
  | inner, _, .single hv => fun w rest fuel n hw _ h => by
    cases n with
    | zero => cases h
    | succ n =>
      rw [checkElements.eq_2] at h
      cases hc : checkValue .strict L fuel (inner ++ (w ++ ']' :: rest)) with
      | none => rw [hc] at h; cases h
      | some r =>
        obtain ⟨v', rest'⟩ := r
        obtain ⟨e₁, e₂⟩ :=
          ValueText.equiv_of_checkValue hv _ _ ((Delimited.closeArray rest).ws_append hw) _ hc
        rw [skipWs_append_cons_of_not_ws hw (by decide)] at e₁
        cases e₁
        rw [hc] at h
        cases h
        exact ⟨rfl, .cons e₂ .nil⟩
  | _, _, @ElementsText.cons _ _ cs w₁ w₂ inner' _ _ hv h₁ h₂ he =>
    fun w rest fuel n hw _ h => by
    cases n with
    | zero => cases h
    | succ n =>
      simp only [List.append_assoc, List.cons_append] at h
      rw [checkElements.eq_2] at h
      cases hc : checkValue .strict L fuel
          (cs ++ (w₁ ++ ',' :: (w₂ ++ (inner' ++ (w ++ ']' :: rest))))) with
      | none => rw [hc] at h; cases h
      | some r =>
        obtain ⟨v', rest'⟩ := r
        obtain ⟨e₁, e₂⟩ :=
          ValueText.equiv_of_checkValue hv _ _ ((Delimited.comma _).ws_append h₁) _ hc
        rw [skipWs_append_cons_of_not_ws h₁ (by decide)] at e₁
        cases e₁
        rw [hc] at h
        simp only [checkElements_ws_append _ L fuel n h₂] at h
        cases hcs : checkElements (checkValue .strict L fuel) n
            (inner' ++ (w ++ ']' :: rest)) with
        | none => rw [hcs] at h; cases h
        | some r' =>
          obtain ⟨e₃, e₄⟩ := ElementsText.equiv_of_checkElements he _ _ _ _ hw _ hcs
          rw [hcs] at h
          cases h
          exact ⟨e₃, .cons e₂ e₄⟩

theorem MembersText.equiv_of_checkMembers {L : Limits} : ∀ {inner : List Char}
    {ms : List (List Char × Value)}, MembersText .liberal L inner ms →
    ∀ (w rest : List Char) (fuel n : Nat), Ws w → ∀ r : List (List Char × Value) × List Char,
    checkMembers .strict (checkValue .strict L fuel) n (inner ++ (w ++ '}' :: rest)) = some r →
    r.2 = '}' :: rest ∧ MembersEquiv ms r.1
  | _, _, @MembersText.single _ _ _ _ w₁ w₂ cs _ hk h₁ h₂ hv => fun w rest fuel n hw _ h => by
    cases n with
    | zero => cases h
    | succ n =>
      obtain ⟨kb, rfl, hkb⟩ := hk
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)] at h
      cases hs : checkString .strict
          (kb ++ '"' :: (w₁ ++ ':' :: (w₂ ++ (cs ++ (w ++ '}' :: rest))))) with
      | none => simp only [hs] at h; cases h
      | some r =>
        simp only [hs, hkb.eq_of_checkString hs, skipWs_append_cons_of_not_ws h₁ (c := ':')
          (by decide), checkValue_ws_append _ L fuel h₂] at h
        cases hc : checkValue .strict L fuel (cs ++ (w ++ '}' :: rest)) with
        | none => rw [hc] at h; cases h
        | some r =>
          obtain ⟨v', rest'⟩ := r
          obtain ⟨e₁, e₂⟩ :=
            ValueText.equiv_of_checkValue hv _ _ ((Delimited.closeObject rest).ws_append hw) _ hc
          rw [skipWs_append_cons_of_not_ws hw (by decide)] at e₁
          cases e₁
          rw [hc] at h
          cases h
          exact ⟨rfl, .cons e₂ .nil⟩
  | _, _, @MembersText.cons _ _ _ _ w₁ w₂ cs w₃ w₄ inner' _ _ hk h₁ h₂ hv h₃ h₄ hm =>
    fun w rest fuel n hw _ h => by
    cases n with
    | zero => cases h
    | succ n =>
      obtain ⟨kb, rfl, hkb⟩ := hk
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h
      rw [checkMembers.eq_2, skipWs_cons_of_not_ws (by decide)] at h
      cases hs : checkString .strict (kb ++ '"' :: (w₁ ++ ':' :: (w₂ ++
          (cs ++ (w₃ ++ ',' :: (w₄ ++ (inner' ++ (w ++ '}' :: rest)))))))) with
      | none => simp only [hs] at h; cases h
      | some r =>
        simp only [hs, hkb.eq_of_checkString hs, skipWs_append_cons_of_not_ws h₁ (c := ':')
          (by decide), checkValue_ws_append _ L fuel h₂] at h
        cases hc : checkValue .strict L fuel
            (cs ++ (w₃ ++ ',' :: (w₄ ++ (inner' ++ (w ++ '}' :: rest))))) with
        | none => rw [hc] at h; cases h
        | some r =>
          obtain ⟨v', rest'⟩ := r
          obtain ⟨e₁, e₂⟩ :=
            ValueText.equiv_of_checkValue hv _ _ ((Delimited.comma _).ws_append h₃) _ hc
          rw [skipWs_append_cons_of_not_ws h₃ (by decide)] at e₁
          cases e₁
          rw [hc] at h
          simp only [checkMembers_ws_append _ L fuel n h₄] at h
          cases hcs : checkMembers .strict (checkValue .strict L fuel) n
              (inner' ++ (w ++ '}' :: rest)) with
          | none => rw [hcs] at h; cases h
          | some r' =>
            obtain ⟨e₃, e₄⟩ := MembersText.equiv_of_checkMembers hm _ _ _ _ hw _ hcs
            rw [hcs] at h
            cases h
            exact ⟨e₃, .cons e₂ e₄⟩

end

/-- **Liberal mode agrees with strict mode on strict texts.** If a text denotes the value `v` in
strict mode, then every value that it denotes in liberal mode is equivalent to `v`. The limits of
the two derivations are unrelated. -/
theorem JsonText.liberal_equiv_of_strict {L L' : Limits} {cs : List Char} {v v' : Value}
    (hs : JsonText .strict L cs v) (hl : JsonText .liberal L' cs v') : Value.Equiv v' v := by
  have hc := check_eq_of_strict hs.of_limits
  obtain ⟨w₁, body, w₂, h₁, h₂, rfl, hb⟩ := hl.of_limits
  rw [check] at hc
  split at hc
  case h_1 heq =>
    cases hc
    rw [List.append_assoc, checkValue_ws_append _ _ _ h₁] at heq
    exact (hb.equiv_of_checkValue _ _ (Delimited.of_ws h₂) _ heq).2
  case h_2 => cases hc

end JsonSpec
