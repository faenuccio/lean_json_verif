/-
# What the options refuse

`refused?_eq_none`: the search for lone surrogates and repeated names finds nothing exactly if the treatment that
belongs to the options (`ReadOptions.treatment`) refuses nothing of what the text says.
-/
module

public import JsonLibNewVerif.Limit
public import JsonSpec.Proofs.Conformance

public section

namespace JsonLib

open JsonSpec

/-- The treatment of a document: what an option `reject` names is refused, and lone surrogates are replaced if
the option says so. Everything else is kept; `keepFirst` and `keepLast` choose when a name is looked up. -/
@[expose] def ReadOptions.treatment (o : ReadOptions) : Treatment where
  loneSurrogates := match o.loneSurrogates with
    | .onAccess => none
    | .reject => some .reject
    | .replace => some .replace
  repeatedNames := if o.repeatedNames == .reject then some .reject else none

namespace Internal

/-! ## Lone surrogates -/

/-- The first lone surrogate of `us` is `u`. -/
@[expose] def FirstLone (us : List UInt16) (u : UInt16) : Prop :=
  ∃ S us', us = utf16String S ++ u :: us' ∧ characters us = S.map some ++ none :: characters us'

theorem characters_append_utf16String (S : List Char) (us : List UInt16) :
    characters (utf16String S ++ us) = S.map some ++ characters us := by
  induction S with
  | nil => rfl
  | cons c S ih =>
    rw [utf16String, List.flatMap_cons, List.append_assoc, characters_utf16_append]
    exact congrArg (some c :: ·) ih

theorem FirstLone.append {us : List UInt16} {u : UInt16} (h : FirstLone us u) (S : List Char) :
    FirstLone (utf16String S ++ us) u := by
  obtain ⟨S', us', rfl, h⟩ := h
  refine ⟨S ++ S', us', by simp [utf16String], ?_⟩
  rw [characters_append_utf16String, h]; simp

theorem CharsText.append {B C : List Char} {us vs : List UInt16} (h : CharsText B us) (h' : CharsText C vs) :
    CharsText (B ++ C) (us ++ vs) := by
  induction h with
  | nil => exact h'
  | cons hx _ ih => rw [List.append_assoc, List.append_assoc]; exact .cons hx ih

/-- The string `us`, written as `B`, has its first lone surrogate `u` after `l` bytes: what stands before says `us₁`. -/
@[expose] def LonePlace (B : List Char) (us : List UInt16) (u : UInt16) (l : Nat) : Prop :=
  ∃ B₁ B₂ us₁ us₂, B = B₁ ++ B₂ ∧ us = us₁ ++ u :: us₂ ∧ characters us = characters us₁ ++ none :: characters us₂ ∧
    none ∉ characters us₁ ∧ CharsText B₁ us₁ ∧ l = (utf8String B₁).length

theorem LonePlace.append {B : List Char} {us : List UInt16} {u : UInt16} {l : Nat} (h : LonePlace B us u l)
    {P : List Char} (S : List Char) (hP : CharsText P (utf16String S)) :
    LonePlace (P ++ B) (utf16String S ++ us) u ((utf8String P).length + l) := by
  obtain ⟨B₁, B₂, us₁, us₂, rfl, rfl, h1, h2, h3, rfl⟩ := h
  refine ⟨P ++ B₁, B₂, utf16String S ++ us₁, us₂, by simp, by simp, ?_, ?_, CharsText.append hP h3, by
    rw [JsonSpec.utf8String_append, List.length_append]⟩
  · rw [characters_append_utf16String, h1, characters_append_utf16String, List.append_assoc]
  · rw [characters_append_utf16String]; simpa using h2

theorem loneFrom_eq {a : ByteArray} {e : USize} {R : List UInt8} (he : Rest a e (0x22 :: R)) : ∀ (n : Nat)
    {B : List Char} {us : List UInt16} {i : USize}, (utf8String B).length ≤ n → CharsText B us →
    Rest a i (utf8String B ++ 0x22 :: R) →
    (loneFrom a i e = none ∧ none ∉ characters us) ∨ ∃ j u, loneFrom a i e = some (j, u) ∧ FirstLone us u ∧
      ∃ l, j.toNat = i.toNat + l ∧ LonePlace B us u l := by
  intro n
  induction n with
  | zero | succ n ih => ?_
  all_goals
    intro B us i hn hB h
    obtain ⟨P, B', us', rfl, rfl, hB', hP, hB2⟩ := split_escape hB
    rw [JsonSpec.utf8String_append, List.append_assoc] at h
    rw [JsonSpec.utf8String_append, List.length_append] at hn
    have hPP := charsText_plain hB hP
    have hj := escapeStart_eq he (no_reverse_solidus_string hP) h (by
      rcases hB2 with rfl | ⟨B'', rfl⟩
      · exact .inl rfl
      · refine .inr ⟨utf8String B'' ++ 0x22 :: R, rfl, ?_⟩
        have : (utf8String ('\\' :: B'')).length = 1 + (utf8String B'').length := by
          simp [utf8String]; rfl
        simp; omega)
    rw [loneFrom]
    generalize escapeStart a i e = j at *
    rcases hB2 with rfl | ⟨B'', rfl⟩
    · cases JsonSpec.charsText_nil_iff.1 hB'
      have hi : ¬ j < e := by
        have := hj.size; have := he.size
        rw [USize.lt_iff_toNat_lt]; simp at *; omega
      refine .inl ⟨by simp only [hi, ite_false], ?_⟩
      rw [characters_append_utf16String]; simp [characters]
    · have hpos : (utf8String ('\\' :: B'')).length = 1 + (utf8String B'').length := by
        simp [utf8String]; rfl
      first
      | omega
      | obtain ⟨B3, us3, h1, h2, h3, h4, h5, h5'⟩ := escapeAt_eq hB' hj
        have hje : j < e := Rest.lt_of_length hj he (by simp; omega)
        have hij' : j.toNat = i.toNat + (utf8String P).length := by have := h.size; have := hj.size; simp at *; omega
        have hij : i.toNat ≤ j.toNat := by omega
        have hik : i < (escapeAt a j).2 := by rw [USize.lt_iff_toNat_lt] at h4 ⊢; omega
        have hia : i < a.usize := h.lt (by simp; omega)
        simp only [hje, ite_true, hik, hia, and_self, dite_true]
        generalize escapeAt a j = x at *
        obtain ⟨x, k⟩ := x
        cases x with
        | char c =>
          simp only at h5 h3 h4 ⊢
          obtain ⟨X, e2, h5'⟩ := h5' c rfl
          have hX : CharsText X (utf16String [c]) := by simpa [utf16String] using h5'
          have e3 : k.toNat = j.toNat + (utf8String X).length := by
            have s1 := hj.size; have s2 := h3.size
            rw [e2, JsonSpec.utf8String_append] at s1
            simp only [List.length_append] at s1 s2; omega
          have e1 : us' = utf16String [c] ++ us3 := by rw [h5]; simp [utf16String]
          rcases ih (by omega) h1 h3 with ⟨h6, h7⟩ | ⟨j', u, h6, h7, l, h8, h9⟩
          · refine .inl ⟨h6, ?_⟩
            rw [e1, characters_append_utf16String, characters_append_utf16String]
            simpa using h7
          · refine .inr ⟨j', u, h6, (e1 ▸ h7.append [c] : FirstLone us' u).append P,
              (utf8String P).length + ((utf8String X).length + l), by omega, ?_⟩
            rw [e2, e1]
            exact (h9.append [c] hX).append P hPP
        | lone u =>
          simp only at h5 ⊢
          refine .inr ⟨j, u, rfl, FirstLone.append ⟨[], us3, h5.1, h5.2⟩ P, (utf8String P).length + 0, hij', ?_⟩
          exact LonePlace.append ⟨[], _, [], us3, rfl, h5.1, h5.2, by simp [characters], .nil, rfl⟩ P hPP

theorem loneFrom_entry {a : ByteArray} {T : List Char} {k₁ k₂ : Nat} {us : List UInt16} (h : StringEntry T k₁ k₂ us)
    (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) :
    ((k₂ % 2 == 1) = false ∨ loneFrom a (k₁ / 8 + 1).toUSize (k₂ / 2 - 1).toUSize = none) ∧ none ∉ characters us ∨
    (k₂ % 2 == 1) = true ∧ ∃ j u, loneFrom a (k₁ / 8 + 1).toUSize (k₂ / 2 - 1).toUSize = some (j, u) ∧
      FirstLone us u ∧ ∃ B R l, CharsText B us ∧ a.data.toList.drop (k₁ / 8 + 1) = utf8String B ++ 0x22 :: R ∧
        j.toNat = k₁ / 8 + 1 + l ∧ LonePlace B us u l := by
  have hk : (k₁ / 8 + 1).toUSize.toNat = k₁ / 8 + 1 := by
    obtain ⟨A, x, C, rfl, hx, rfl, _⟩ := h
    obtain ⟨B, rfl, _⟩ := JsonSpec.Rfc8259.matches_string_iff.1 hx
    have e : a.size = a.data.toList.length := Array.length_toList.symm
    rw [← hT] at e
    simp only [JsonSpec.utf8String_append, List.length_append] at e
    have e' : 2 ≤ (utf8String ('"' :: B ++ ['"'])).length := by
      have e1 : utf8String ('"' :: B ++ ['"']) = 0x22 :: (utf8String B ++ [0x22]) := by simp [utf8String]; rfl
      rw [e1]; simp
    have hlt : (8 * pos A + kString) / 8 + 1 < USize.size := by
      simp only [JsonSpec.utf8String_append, List.length_append] at e'
      simp only [pos, kString]; omega
    simp only [Nat.toUSize, USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt hlt
  obtain ⟨B, R, hB, h1, h2, h3, _⟩ := h.place hs hT
  by_cases hm : '\\' ∈ B
  · have e : (k₂ % 2 == 1) = true := by rw [h3]; simp [hm]
    rcases loneFrom_eq h2 _ (Nat.le_refl _) hB h1 with ⟨h4, h5⟩ | ⟨j, u, h4, h5, l, h6, h7⟩
    · exact .inl ⟨.inr h4, h5⟩
    · exact .inr ⟨e, j, u, h4, h5, B, R, l, hB, by rw [← hk]; exact h1.drop, by rw [h6, hk], h7⟩
  · have e : (k₂ % 2 == 1) = false := by rw [h3]; simp [hm]
    refine .inl ⟨.inl e, ?_⟩
    rw [units_of_no_escape hB hm, characters_utf16String]; simp

theorem FirstLone.mem {us : List UInt16} {u : UInt16} (h : FirstLone us u) : none ∈ characters us := by
  obtain ⟨S, us', _, h⟩ := h; rw [h]; simp

theorem string_reject {us : List UInt16} :
    JsonSpec.LoneSurrogates.reject.apply us = none ↔ none ∈ characters us := by
  show (characters us).mapM id = none ↔ _
  generalize characters us = l
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x with
    | none => simp
    | some c =>
      rw [List.mapM_cons]
      cases h : l.mapM id with
      | none => simpa [h] using ih
      | some => simpa [h] using ih

/-! ## Repeated names -/

/-- What names are compared by: the string, or the code units if there is none. -/
@[expose] def nameKey (r : Bool) (us : List UInt16) : List Char ⊕ List Nat :=
  match charsOf r us with
  | some cs => .inl cs
  | none => .inr (us.map UInt16.toNat)

@[expose] def Seen (seen : NameSet) : List Char ⊕ List Nat → Prop
  | .inl cs => String.ofList cs ∈ seen.strings
  | .inr l => l ∈ seen.others

theorem ofList_inj {a b : List Char} : String.ofList a = String.ofList b ↔ a = b :=
  ⟨fun h => by rw [← String.toList_ofList (l := a), h, String.toList_ofList], congrArg _⟩

theorem repeatedName?_eq_none {a : ByteArray} (hs : a.size < USize.size) {T : List Char}
    (hT : utf8String T = a.data.toList) {r : Bool} {t : Array Nat} {stop : Nat} :
    ∀ {ms : List (List UInt16 × Content)} {p : Nat} {es : List Nat} {seen : NameSet}, Members T p es ms →
      es <+: t.toList.drop p → stop = p + es.length →
      (repeatedName? a r t p stop seen = none ↔
        (ms.map fun m => nameKey r m.1).Nodup ∧ ∀ m ∈ ms, ¬ Seen seen (nameKey r m.1)) := by
  intro ms
  induction ms with
  | nil =>
    intro p es seen h _ hs
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · rw [repeatedName?, dite_eq_right (by simp [hs])]; simp
    · cases e
  | cons c cs ih =>
    intro p es seen h hl hs'
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r', k, _, _, rfl, hc, hk, h1, h2⟩
    · cases e
    cases hc
    simp only [List.length_cons, List.length_append] at hs'
    have hl1 : e ++ r' <+: t.toList.drop (p + 2) := prefix_tail (l := [k₁, k₂]) hl
    have hl2 := (List.prefix_append e r').trans hl1
    have hp := numAt_prefix hl (i := 0) (by simp)
    have hp' := numAt_prefix hl (i := 1) (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at hp hp'
    have step := fun seen => ih (seen := seen) h2 (prefix_tail hl1) (by omega)
    rw [repeatedName?, dite_eq_left ⟨by omega, hp.1⟩]
    simp only [hp.2, hp'.2, after_eq h1 hl2, string?_eq hk hs hT, unitsFrom_entry hk hs hT, List.map_cons,
      List.nodup_cons, List.forall_mem_cons, show p < p + 2 + e.length by omega, dite_true]
    have aux : ∀ {x : List Char ⊕ List Nat} {seen' : NameSet}, (∀ y, Seen seen' y ↔ x = y ∨ Seen seen y) →
        ¬ Seen seen x →
        (((cs.map fun m => nameKey r m.1).Nodup ∧ ∀ m ∈ cs, ¬ Seen seen' (nameKey r m.1)) ↔
          ((x ∉ cs.map fun m => nameKey r m.1) ∧ (cs.map fun m => nameKey r m.1).Nodup) ∧ ¬ Seen seen x ∧
            ∀ m ∈ cs, ¬ Seen seen (nameKey r m.1)) := by
      intro x seen' hy hx
      simp only [hy, not_or, List.mem_map, not_exists, not_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun m hm e => (h2 m hm).1 e.symm, h1⟩, hx, fun m hm => (h2 m hm).2⟩
      · rintro ⟨⟨h1, h2⟩, _, h3⟩
        exact ⟨h2, fun m hm => ⟨fun e => h1 m hm e.symm, h3 m hm⟩⟩
    cases hcs : charsOf r k with
    | some s =>
      have ek : nameKey r k = .inl s := by rw [nameKey, hcs]
      simp only [Option.map_some, ek]
      split
      · next hm =>
        simp only [reduceCtorEq, false_iff]
        exact fun h => h.2.1 hm
      · next hm =>
        rw [step]
        refine aux (fun y => ?_) hm
        cases y with
        | inl y => simp only [Seen, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, ofList_inj, Sum.inl.injEq]
        | inr y => simp [Seen]
    | none =>
      have ek : nameKey r k = .inr (k.map UInt16.toNat) := by rw [nameKey, hcs]
      simp only [Option.map_none, ek]
      split
      · next hm =>
        simp only [reduceCtorEq, false_iff]
        exact fun h => h.2.1 hm
      · next hm =>
        rw [step]
        refine aux (fun y => ?_) hm
        cases y with
        | inl y => simp [Seen]
        | inr y => simp only [Seen, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, Sum.inr.injEq]

theorem charsOf_false_some {us : List UInt16} {cs : List Char} (h : charsOf false us = some cs) :
    us = utf16String cs := by
  rw [charsOf_false] at h
  refine characters_eq_map_some_iff.1 ?_
  generalize characters us = l at h
  induction l generalizing cs with
  | nil => cases h; rfl
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some c =>
      rw [List.mapM_cons] at h
      cases e : l.mapM id with
      | none => rw [e] at h; cases h
      | some cs' => rw [e] at h; cases h; rw [ih e]; rfl

/-- Names are compared as the treatment leaves them. -/
theorem nameKey_inj {o : ReadOptions} {k k' s s' : List UInt16} (h : o.treatment.string k = some s)
    (h' : o.treatment.string k' = some s') :
    nameKey (o.loneSurrogates == .replace) k = nameKey (o.loneSurrogates == .replace) k' ↔ s = s' := by
  have hn : ∀ {l l' : List UInt16}, l.map UInt16.toNat = l'.map UInt16.toNat → l = l' := fun h =>
    (List.map_inj_right fun _ _ => UInt16.toNat_inj.1).1 h
  unfold Treatment.string ReadOptions.treatment at h h'
  unfold nameKey
  cases hl : o.loneSurrogates with
  | onAccess =>
    simp only [hl] at h h'
    cases h; cases h'
    simp only [show (LoneSurrogates.onAccess == LoneSurrogates.replace) = false from rfl]
    cases e : charsOf false k with
    | some cs =>
      cases e' : charsOf false k' with
      | some cs' =>
        simp only [Sum.inl.injEq]
        rw [charsOf_false_some e, charsOf_false_some e', utf16String_inj]
      | none =>
        simp only [reduceCtorEq, false_iff]; rintro rfl; rw [e] at e'; cases e'
    | none =>
      cases e' : charsOf false k' with
      | some cs' =>
        simp only [reduceCtorEq, false_iff]; rintro rfl; rw [e] at e'; cases e'
      | none => simp only [Sum.inr.injEq]; exact ⟨hn, fun h => by rw [h]⟩
  | reject =>
    simp only [hl] at h h'
    simp only [show (LoneSurrogates.reject == LoneSurrogates.replace) = false from rfl]
    have e : ∀ us, charsOf false us = JsonSpec.LoneSurrogates.reject.apply us := fun _ => rfl
    rw [e, e]
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h'
    rw [hc, hc']; simp [utf16String_inj]
  | replace =>
    simp only [hl] at h h'
    simp only [show (LoneSurrogates.replace == LoneSurrogates.replace) = true from rfl]
    have e : ∀ us, charsOf true us = JsonSpec.LoneSurrogates.replace.apply us := fun _ => rfl
    rw [e, e]
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h'
    rw [hc, hc']; simp [utf16String_inj]

theorem treatMembers?_cons {P : Treatment} {k : List UInt16} {c : Content} {ms ms' : List (List UInt16 × Content)} :
    Content.treatMembers? P ((k, c) :: ms) = some ms' ↔ ∃ s c' ms'', P.string k = some s ∧ c.treat? P = some c' ∧
      Content.treatMembers? P ms = some ms'' ∧ ms' = (s, c') :: ms'' := by
  rw [Content.treatMembers?]
  cases P.string k <;> cases c.treat? P <;> cases Content.treatMembers? P ms <;> simp [eq_comm]

theorem nodup_nameKey {o : ReadOptions} : ∀ {ms ms' : List (List UInt16 × Content)},
    Content.treatMembers? o.treatment ms = some ms' →
    ((ms.map fun m => nameKey (o.loneSurrogates == .replace) m.1).Nodup ↔ (names ms').Nodup) := by
  have key : ∀ {k s : List UInt16}, o.treatment.string k = some s → ∀ {ms ms' : List (List UInt16 × Content)},
      Content.treatMembers? o.treatment ms = some ms' →
      (nameKey (o.loneSurrogates == .replace) k ∈ (ms.map fun m => nameKey (o.loneSurrogates == .replace) m.1) ↔
        s ∈ names ms') := by
    intro k s hk ms
    induction ms with
    | nil => intro ms' h; cases h; simp [names]
    | cons m ms ih =>
      intro ms' h
      obtain ⟨s', c', ms'', h1, _, h3, rfl⟩ := treatMembers?_cons.1 h
      have := ih h3
      simp only [names, List.map_cons, List.mem_cons] at this ⊢
      rw [nameKey_inj hk h1, this]
  intro ms
  induction ms with
  | nil => intro ms' h; cases h; simp [names]
  | cons m ms ih =>
    intro ms' h
    obtain ⟨s', c', ms'', h1, _, h3, rfl⟩ := treatMembers?_cons.1 h
    have e := key h1 h3
    have := ih h3
    simp only [names, List.map_cons, List.nodup_cons] at e this ⊢
    rw [e, this]

/-! ## The search through the index -/

/-- What is refused at the entry `p`. -/
@[expose] def refusedAt (a : ByteArray) (o : ReadOptions) (t : Array Nat) (p : Nat) : Option (Nat × ParseError.Kind) :=
  let i := numAt t p / 8
  let v := numAt t (p + 1)
  let k := numAt t p % 8
  let replace := o.loneSurrogates == .replace
  if k = kString then
    if o.loneSurrogates == .reject && v % 2 == 1 then
      (loneFrom a (i + 1).toUSize (v / 2 - 1).toUSize).map fun (j, u) => (j.toNat, .loneSurrogate u)
    else none
  else if k = kObject then
    if o.repeatedNames == .reject then
      (repeatedName? a replace t (p + 2) v {}).map fun q =>
        let name := string? a true (numAt t q / 8 + 1).toUSize (numAt t (q + 1))
        (numAt t q / 8, .repeatedName (name.getD ""))
    else none
  else none

variable {a : ByteArray} {o : ReadOptions} {t : Array Nat}

theorem refused?_step {p : Nat} (h : p < t.size) (found : Option (Nat × ParseError.Kind)) :
    refused? a o t p found = refused? a o t (p + 2) (earlier found (refusedAt a o t p)) := by
  rw [refused?.eq_def, ite_eq_left h]; rfl

theorem refused?_end {p : Nat} (h : ¬ p < t.size) (found : Option (Nat × ParseError.Kind)) :
    refused? a o t p found = found := by
  rw [refused?.eq_def, ite_eq_right h]

/-- The entries of `l` numbers from `p` on contain nothing that is refused. -/
@[expose] def Clean (a : ByteArray) (o : ReadOptions) (t : Array Nat) (p l : Nat) : Prop :=
  ∀ m, 2 * m < l → refusedAt a o t (p + 2 * m) = none

theorem refused?_eq_none_iff : ∀ (n : Nat) {p : Nat} {found : Option (Nat × ParseError.Kind)}, t.size - p ≤ n →
    (refused? a o t p found = none ↔ found = none ∧ Clean a o t p (t.size - p)) := by
  intro n
  induction n with
  | zero =>
    intro p found hn
    rw [refused?_end (by omega)]
    exact ⟨fun h => ⟨h, fun m hm => by omega⟩, fun h => h.1⟩
  | succ n ih =>
    intro p found hn
    by_cases hp : p < t.size
    · rw [refused?_step hp, ih (by omega), earlier_eq_none, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ m hm => ?_, fun h => ⟨h 0 (by omega), fun m hm => ?_⟩⟩
      · cases m with
        | zero => exact h1
        | succ m => have := h2 m (by omega); rwa [show p + 2 * (m + 1) = p + 2 + 2 * m by omega]
      · have := h (m + 1) (by omega); rwa [show p + 2 * (m + 1) = p + 2 + 2 * m by omega] at this
    · rw [refused?_end hp]
      exact ⟨fun h => ⟨h, fun m hm => by omega⟩, fun h => h.1⟩

theorem refused?_eq_some : ∀ (n : Nat) {p : Nat} {found : Option (Nat × ParseError.Kind)} {z}, t.size - p ≤ n →
    refused? a o t p found = some z → found = some z ∨
      ∃ m, 2 * m < t.size - p ∧ refusedAt a o t (p + 2 * m) = some z := by
  intro n
  induction n with
  | zero => intro p found z hn h; rw [refused?_end (by omega)] at h; exact .inl h
  | succ n ih =>
    intro p found z hn h
    by_cases hp : p < t.size
    · rw [refused?_step hp] at h
      rcases ih (by omega) h with h | h
      · rcases earlier_eq_some h with h | h
        · exact .inl h
        · exact .inr ⟨0, by omega, h⟩
      · obtain ⟨m, hm, h⟩ := h
        exact .inr ⟨m + 1, by omega, by rwa [show p + 2 * (m + 1) = p + 2 + 2 * m by omega]⟩
    · rw [refused?_end hp] at h; exact .inl h

/-- A refusal is for a lone surrogate or a repeated name, and only if the option says `reject`. -/
theorem refused?_kind {p i : Nat} {k : ParseError.Kind} (h : refused? a o t p none = some (i, k)) :
    (∃ u, k = .loneSurrogate u ∧ o.loneSurrogates = .reject) ∨
      ∃ s, k = .repeatedName s ∧ o.repeatedNames = .reject := by
  rcases refused?_eq_some _ (Nat.le_refl _) h with h | ⟨q, _, h⟩
  · cases h
  unfold refusedAt at h
  simp only at h
  split at h
  · split at h
    · next hl =>
      rw [Bool.and_eq_true] at hl
      obtain ⟨⟨j, u⟩, _, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact .inl ⟨u, rfl, eq_of_beq hl.1⟩
    · cases h
  · split at h
    · split at h
      · next hl =>
        obtain ⟨q', _, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact .inr ⟨_, rfl, eq_of_beq hl⟩
      · cases h
    · cases h

theorem Clean.append {p l l' : Nat} (hl : l % 2 = 0) :
    Clean a o t p (l + l') ↔ Clean a o t p l ∧ Clean a o t (p + l) l' := by
  constructor
  · refine fun h => ⟨fun m hm => h m (by omega), fun m hm => ?_⟩
    have := h (l / 2 + m) (by omega)
    rwa [show p + 2 * (l / 2 + m) = p + l + 2 * m by omega] at this
  · rintro ⟨h1, h2⟩ m hm
    by_cases h : 2 * m < l
    · exact h1 m h
    · have := h2 (m - l / 2) (by omega)
      rwa [show p + l + 2 * (m - l / 2) = p + 2 * m by omega] at this

theorem Clean.two {p : Nat} : Clean a o t p 2 ↔ refusedAt a o t p = none :=
  ⟨fun h => h 0 (by omega), fun h m hm => by cases (show m = 0 by omega); exact h⟩

/-- The entry of a string is refused exactly if the treatment refuses the string. -/
theorem refusedAt_string {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {p : Nat}
    {us : List UInt16} (h : StringIn T t p us) : refusedAt a o t p = none ↔ (o.treatment.string us).isSome := by
  have hk : numAt t p % 8 = kString := by
    obtain ⟨A, x, B, _, _, e, _⟩ := h; rw [e]; simp only [kString]; omega
  have hl := loneFrom_entry h hs hT
  unfold refusedAt Treatment.string ReadOptions.treatment
  simp only [hk, ite_true]
  cases ho : o.loneSurrogates with
  | onAccess => simp [show (LoneSurrogates.onAccess == LoneSurrogates.reject) = false from rfl]
  | replace => simp [show (LoneSurrogates.replace == LoneSurrogates.reject) = false from rfl, JsonSpec.LoneSurrogates.apply]
  | reject =>
    have hr := string_reject (us := us)
    simp only [show (LoneSurrogates.reject == LoneSurrogates.reject) = true from rfl, Bool.true_and, Option.isSome_map]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, j, u, h2, h3, _⟩
    · have h3 : (JsonSpec.LoneSurrogates.reject.apply us).isSome := by
        rw [Option.isSome_iff_ne_none]; exact fun h => h2 (hr.1 h)
      simp only [h3, iff_true]
      rcases h1 with h1 | h1 <;> rw [h1] <;> simp
    · have h4 := hr.2 h3.mem
      rw [h1, h2, h4]; simp

private def CleanBelow (a : ByteArray) (o : ReadOptions) (t : Array Nat) (T : List Char) (n : Nat) : Prop :=
  ∀ {p : Nat} {es : List Nat} {c : Content}, es.length ≤ n → Entry T p es c → es <+: t.toList.drop p →
    (Clean a o t p es.length ↔ (c.treat? o.treatment).isSome)

private theorem clean_elements {T : List Char} {n : Nat} (H : CleanBelow a o t T n) :
    ∀ {cs : List Content} {p : Nat} {es : List Nat}, es.length ≤ n → Elements T p es cs → es <+: t.toList.drop p →
    (Clean a o t p es.length ↔ (Content.treatElements? o.treatment cs).isSome) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, e, _⟩
    · exact ⟨fun _ => rfl, fun _ m hm => by simp at hm⟩
    · cases e
  | cons c cs ih =>
    intro p es hn h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨e, r, _, _, rfl, hc, h1, h2⟩
    · cases e
    cases hc
    rw [List.length_append] at hn ⊢
    rw [Clean.append h1.even, H (by omega) h1 ((List.prefix_append e r).trans hl), ih (by omega) h2 (prefix_tail hl),
      Content.treatElements?]
    cases c.treat? o.treatment <;> cases Content.treatElements? o.treatment cs <;> simp

private theorem clean_members {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) {n : Nat}
    (H : CleanBelow a o t T n) :
    ∀ {cs : List (List UInt16 × Content)} {p : Nat} {es : List Nat}, es.length ≤ n → Members T p es cs →
    es <+: t.toList.drop p →
    (Clean a o t p es.length ↔ (Content.treatMembers? o.treatment cs).isSome) := by
  intro cs
  induction cs with
  | nil =>
    intro p es _ h _
    rcases h.uncons with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · exact ⟨fun _ => rfl, fun _ m hm => by simp at hm⟩
    · cases e
  | cons c cs ih =>
    intro p es hn h hl
    rcases h.uncons with ⟨_, e⟩ | ⟨k₁, k₂, e, r, k, _, _, rfl, hc, hk, h1, h2⟩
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
    rw [Clean.append rfl, Clean.two, refusedAt_string hs hT hk, Clean.append h1.even,
      H (by omega) h1 ((List.prefix_append e r).trans hl1), ih (by omega) h2 (prefix_tail hl1), Content.treatMembers?]
    cases o.treatment.string k <;> cases Content.treat? o.treatment _ <;>
      cases Content.treatMembers? o.treatment cs <;> simp

private theorem cleanBelow {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList) :
    ∀ n, CleanBelow a o t T n := by
  intro n
  induction n with
  | zero => intro p es c hn h; have := h.two_le; omega
  | succ n ih =>
    intro p es c hn h hl
    have hk := EntryAt.code ⟨es, hl, h⟩
    have h1 := (numAt_prefix hl (i := 1) (by have := h.two_le; omega)).2
    have other : codeOf c ≠ kString → codeOf c ≠ kObject → refusedAt a o t p = none := by
      intro h1 h2
      unfold refusedAt
      simp only [hk, h1, h2, ite_false]
    cases c with
    | null =>
      rw [h.leaf (by decide) (by decide), Clean.two, other (by decide) (by decide)]
      simp [Content.treat?]
    | bool b =>
      rw [h.leaf (by cases b <;> decide) (by cases b <;> decide), Clean.two,
        other (by cases b <;> decide) (by cases b <;> decide)]
      simp [Content.treat?]
    | number d =>
      rw [h.leaf (by simp [codeOf, kNumber, kArray]) (by simp [codeOf, kNumber, kObject]), Clean.two,
        other (by simp [codeOf, kNumber, kString]) (by simp [codeOf, kNumber, kObject])]
      simp [Content.treat?]
    | string us =>
      obtain ⟨k₁, k₂, rfl, h2⟩ := h.string_inv
      have h0 := (numAt_prefix hl (i := 0) (by simp)).2
      simp only [Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1
      have h2 : StringIn T t p us := by rw [StringIn, h0, h1]; exact h2
      show Clean a o t p 2 ↔ _
      rw [Clean.two, refusedAt_string hs hT h2]
      simp [Content.treat?]
    | array cs =>
      obtain ⟨k, r, rfl, h2⟩ := h.array_inv
      simp only [List.length_cons] at hn
      have el : (k :: (p + 2 + r.length) :: r).length = 2 + r.length := by simp only [List.length_cons]; omega
      rw [el, Clean.append rfl, Clean.two, other (by simp [codeOf, kArray, kString]) (by simp [codeOf, kArray, kObject]),
        clean_elements ih (by omega) h2 (prefix_tail (l := [k, _]) hl)]
      simp [Content.treat?]
    | object ms =>
      obtain ⟨k, r, rfl, h2⟩ := h.object_inv
      simp only [List.length_cons] at hn
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
      have el : (k :: (p + 2 + r.length) :: r).length = 2 + r.length := by simp only [List.length_cons]; omega
      have hl' := prefix_tail (l := [k, _]) hl
      rw [el, Clean.append rfl, Clean.two, clean_members hs hT ih (by omega) h2 hl', Content.treat?]
      have hr := repeatedName?_eq_none hs hT (r := o.loneSurrogates == .replace) (t := t) (seen := {}) h2 hl' rfl
      have hseen : ∀ x, ¬ Seen {} x := by intro x; cases x <;> simp [Seen]
      have hat : refusedAt a o t p = none ↔ ((o.repeatedNames == .reject) = true →
          (ms.map fun m => nameKey (o.loneSurrogates == .replace) m.1).Nodup) := by
        unfold refusedAt
        simp only [hk, h1, show codeOf (.object ms) = kObject from rfl,
          show (kObject = kString) = False by simp [kObject, kString], ite_false, ite_true]
        split
        · next hh => rw [Option.map_eq_none_iff, hr]; exact ⟨fun h _ => h.1, fun h => ⟨h hh, fun _ _ => hseen _⟩⟩
        · next hh => exact ⟨fun _ h => absurd h hh, fun _ => rfl⟩
      rw [hat]
      cases hm : Content.treatMembers? o.treatment ms with
      | none => simp
      | some ms' =>
        have hn := nodup_nameKey hm
        rw [hn]
        simp only [Option.isSome_some, and_true, Option.bind_some, Option.isSome_map, Treatment.members,
          ReadOptions.treatment]
        cases o.repeatedNames == .reject with
        | false => simp
        | true =>
          simp only [ite_true, true_implies, JsonSpec.RepeatedNames.apply]
          split <;> simp [*]

/-- **The options refuse a text** exactly if the treatment that belongs to them refuses what it says. -/
theorem refused?_eq_none {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList)
    {c : Content} (h : Entry T 0 t.toList c) : refused? a o t 0 none = none ↔ (c.treat? o.treatment).isSome := by
  rw [refused?_eq_none_iff _ (Nat.le_refl _), ← cleanBelow (t := t) hs hT _ (Nat.le_refl _) h (by simp)]
  simp

/-! ## Why something is refused -/

/-- Names that are equal for the search are equal under the treatment. -/
theorem nameKey_eq {o : ReadOptions} {k k' : List UInt16}
    (h : nameKey (o.loneSurrogates == .replace) k = nameKey (o.loneSurrogates == .replace) k') :
    o.treatment.string k = o.treatment.string k' := by
  by_cases hr : o.loneSurrogates = .replace
  · have e : ∀ us, o.treatment.string us = some (utf16String ((characters us).map (·.getD '\uFFFD'))) := by
      intro us; unfold Treatment.string ReadOptions.treatment; simp only [hr]; rfl
    have e' : ∀ us, charsOf true us = some ((characters us).map (·.getD '\uFFFD')) := fun _ => rfl
    unfold nameKey at h
    simp only [hr, beq_self_eq_true, e', Sum.inl.injEq] at h
    rw [e, e, h]
  · have hf : (o.loneSurrogates == .replace) = false := beq_eq_false_iff_ne.2 hr
    rw [hf] at h
    suffices k = k' by rw [this]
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
        exact (List.map_inj_right fun _ _ => UInt16.toNat_inj.1).1 h

/-- **The reason is true.** If a lone surrogate is reported, it is the first one of a string or name of the text. If a
repeated name is reported, the text has an object in which two names are equal after the treatment of lone
surrogates. -/
theorem refused?_reason {T : List Char} (hs : a.size < USize.size) (hT : utf8String T = a.data.toList)
    {c : Content} (h : Entry T 0 t.toList c) {i : Nat} {k : ParseError.Kind}
    (hr : refused? a o t 0 none = some (i, k)) :
    (∃ u, k = .loneSurrogate u ∧ o.loneSurrogates = .reject ∧ ∃ us ∈ c.strings, FirstLone us u) ∨
    ∃ s, k = .repeatedName s ∧ o.repeatedNames = .reject ∧
      ∃ ms, Within c (.object ms) ∧ ¬ (ms.map fun m => o.treatment.string m.1).Nodup := by
  rcases refused?_eq_some _ (Nat.le_refl _) hr with hr | ⟨m, hm, hr⟩
  · cases hr
  rcases (index_covers h).at_ m (by omega) with ⟨us, h1, h2⟩ | ⟨x, h1, h2, h3⟩
  · refine .inl ?_
    unfold refusedAt at hr
    simp only [h2.kind, ite_true] at hr
    split at hr
    · next hl =>
      rw [Bool.and_eq_true] at hl
      rcases loneFrom_entry h2 hs hT with ⟨h4, _⟩ | ⟨_, j, u, h4, h5, _⟩
      · rcases h4 with h4 | h4
        · rw [hl.2] at h4; cases h4
        · rw [h4] at hr; cases hr
      · rw [h4] at hr; cases hr
        exact ⟨u, rfl, eq_of_beq hl.1, us, h1, h5⟩
    · cases hr
  · refine .inr ?_
    have hk := h2.code
    unfold refusedAt at hr
    simp only [hk, h3, ite_false] at hr
    split at hr
    · next hc =>
      split at hr
      · next hl =>
        obtain ⟨q, h4, h5⟩ := Option.map_eq_some_iff.1 hr
        cases h5
        refine ⟨_, rfl, eq_of_beq hl, ?_⟩
        cases x with
        | object ms =>
          refine ⟨ms, h1, fun hn => ?_⟩
          obtain ⟨es, hl', he⟩ := h2
          have h1' := (numAt_prefix hl' (i := 1) (by have := he.two_le; omega)).2
          obtain ⟨k, r, rfl, h6⟩ := he.object_inv
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1'
          have := (repeatedName?_eq_none hs hT (r := o.loneSurrogates == .replace) (t := t) (seen := {}) h6
            (prefix_tail (l := [k, _]) hl') rfl).2 ⟨?_, fun m _ => ?_⟩
          · rw [h1', this] at h4; cases h4
          · rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn ⊢
            exact hn.imp fun h e => h (nameKey_eq e)
          · cases nameKey (o.loneSurrogates == .replace) m.1 <;> simp [Seen]
        | null => simp [codeOf, kObject, kNull] at hc
        | bool b => cases b <;> simp [codeOf, kObject, kTrue, kFalse] at hc
        | number => simp [codeOf, kObject, kNumber] at hc
        | string => simp [codeOf, kObject, kString] at hc
        | array => simp [codeOf, kObject, kArray] at hc
      · cases hr
    · cases hr

end Internal

end JsonLib
