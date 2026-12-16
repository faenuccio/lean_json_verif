/-
# Parsers and generators: proofs

About the definitions of `JsonSpec.Spec.Treatment`, `JsonSpec.Spec.DeclaredLimits` and
`JsonSpec.Spec.Conformance`:

* a treatment made from a policy returns the value that the policy gives (`Content.treat?_ofPolicy`), and every
  treatment returns a content that the strict one does not refuse as it is (`Content.treat?_of_strict`);
* parsers with the same declaration agree (`Parser.Conforms.agree`), and without limits and extensions they
  accept the same inputs (`Parser.Conforms.accepted_iff`);
* what a strict parser accepts, every other parser reads in the same way (`Parser.Conforms.agree_of_strict`);
* what is written is read again as the same datum (`roundTrip`, `roundTrip_rounded`), and what is read and written
  again says the same (`rewrite`);
* a parser or a generator for strings, used with a decoder or an encoder, conforms for bytes
  (`Parser.Conforms.onBytes`, `Generator.Conforms.onBytes`);
* the definitions can be satisfied (`referenceParse_conforms`, `exists_generator_conforms`). Programs that do
  not satisfy them are in `JsonSpec.Tests.Conformance`.
-/
module

public import JsonSpec.Checker.Conformance
public import JsonSpec.Proofs.Complete
public import JsonSpec.Proofs.Properties
public import JsonSpec.Proofs.Bytes
public import JsonSpec.Proofs.Numerals
public import JsonSpec.Proofs.Binary64

@[expose] public section

namespace JsonSpec

/-! ## What is returned -/

theorem Content.mem_of_mem_named {k : List UInt16} {ms : List (List UInt16 × Content)} {c : Content}
    (h : c ∈ named k ms) : (k, c) ∈ ms := by
  obtain ⟨⟨k', c'⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨h, e⟩ := List.mem_filter.mp hm
  exact of_decide_eq_true e ▸ h

/-- Every content matches itself, if a number may be returned as it is. -/
theorem Content.Matches.refl {R : Decimal → Decimal → Prop} (hR : ∀ d, R d d) :
    ∀ c : Content, c.Matches R c
  | .null => .null
  | .bool b => .bool b
  | .number d => .number (hR d)
  | .string us => .string us
  | .array es => .array rfl fun i hi _ => refl hR es[i]
  | .object ms => .object (fun _ => rfl) fun k i hi _ =>
    have := List.sizeOf_lt_of_mem (mem_of_mem_named (List.getElem_mem hi))
    refl hR (named k ms)[i]
termination_by c => sizeOf c
decreasing_by
  · have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
    simp only [array.sizeOf_spec]; omega
  · simp only [object.sizeOf_spec, Prod.mk.sizeOf_spec] at *; omega

theorem Content.Matches.symm {R : Decimal → Decimal → Prop} {a b : Content} (h : a.Matches R b) :
    b.Matches (fun d d' => R d' d) a := by
  induction h with
  | null => exact .null
  | bool b => exact .bool b
  | number h => exact .number h
  | string us => exact .string us
  | array hlen _ ih => exact .array hlen.symm fun i hi hi' => ih i hi' hi
  | object hlen _ ih => exact .object (fun k => (hlen k).symm) fun k i hi hi' => ih k i hi' hi

/-- Two steps of rounding and reordering are one, in which the numbers are rounded twice. -/
theorem Content.Matches.trans {R S : Decimal → Decimal → Prop} {a b c : Content} (h : a.Matches R b)
    (h' : b.Matches S c) : a.Matches (fun d d'' => ∃ d', R d d' ∧ S d' d'') c := by
  induction h generalizing c with
  | null => cases h'; exact .null
  | bool b => cases h'; exact .bool b
  | number h => cases h' with | number h' => exact .number ⟨_, h, h'⟩
  | string us => cases h'; exact .string us
  | array hlen _ ih =>
    cases h' with
    | array hlen' h' =>
      exact .array (hlen.trans hlen') fun i hi hi' => ih i hi (hlen ▸ hi) (h' i (hlen ▸ hi) hi')
  | object hlen _ ih =>
    cases h' with
    | object hlen' h' =>
      exact .object (fun k => (hlen k).trans (hlen' k)) fun k i hi hi' =>
        ih k i hi (hlen k ▸ hi) (h' k i (hlen k ▸ hi) hi')

theorem Content.mem_numbersElements {d : Decimal} {es : List Content} :
    d ∈ numbersElements es ↔ ∃ c ∈ es, d ∈ c.numbers := by
  induction es with
  | nil => simp [numbersElements]
  | cons c es ih => simp [numbersElements, ih]

theorem Content.mem_numbersMembers {d : Decimal} {ms : List (List UInt16 × Content)} :
    d ∈ numbersMembers ms ↔ ∃ m ∈ ms, d ∈ m.2.numbers := by
  induction ms with
  | nil => simp [numbersMembers]
  | cons m ms ih => simp [numbersMembers, ih]

theorem Content.mem_named {k : List UInt16} {c : Content} {ms : List (List UInt16 × Content)}
    (h : (k, c) ∈ ms) : c ∈ named k ms :=
  List.mem_map.mpr ⟨(k, c), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

theorem Content.Matches.mono_of_mem {R S : Decimal → Decimal → Prop} {a b : Content} (h : a.Matches R b)
    (hRS : ∀ d ∈ a.numbers, ∀ d', R d d' → S d d') : a.Matches S b := by
  induction h with
  | null => exact .null
  | bool b => exact .bool b
  | number h => exact .number (hRS _ (by simp [numbers]) _ h)
  | string us => exact .string us
  | array hlen _ ih =>
    exact .array hlen fun i hi hi' => ih i hi hi' fun d hd =>
      hRS d (mem_numbersElements.mpr ⟨_, List.getElem_mem hi, hd⟩)
  | object hlen _ ih =>
    exact .object hlen fun k i hi hi' => ih k i hi hi' fun d hd =>
      hRS d (mem_numbersMembers.mpr ⟨_, mem_of_mem_named (List.getElem_mem hi), hd⟩)

theorem Content.Matches.mono {R S : Decimal → Decimal → Prop} (hRS : ∀ d d', R d d' → S d d')
    {a b : Content} (h : a.Matches R b) : a.Matches S b :=
  h.mono_of_mem fun d _ => hRS d

/-- Every number has been rounded to some number. -/
theorem Content.Matches.exists_of_mem_numbers {R : Decimal → Decimal → Prop} {a b : Content}
    (h : a.Matches R b) {d : Decimal} (hd : d ∈ a.numbers) : ∃ d', R d d' := by
  induction h with
  | null | bool | string => cases hd
  | number h => cases List.mem_singleton.mp hd; exact ⟨_, h⟩
  | array hlen _ ih =>
    obtain ⟨c, hc, hd⟩ := mem_numbersElements.mp hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ih i hi (hlen ▸ hi) hd
  | object hlen _ ih =>
    obtain ⟨⟨k, c⟩, hm, hd⟩ := mem_numbersMembers.mp hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_named hm)
    exact ih k i hi (hlen k ▸ hi) hd

/-! ## Treatments and policies -/

theorem Value.memberContents_eq_map (ms : List (List Char × Value)) :
    memberContents ms = ms.map fun m => (utf16String m.1, m.2.content) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [memberContents, ih]; rfl

section Select

variable {α β α' β' : Type} {f : α → α'} (g : β → β')

theorem mem_names_map (hf : ∀ a b, f a = f b → a = b) {k : α} {ms : List (α × β)} :
    f k ∈ names (ms.map fun m => (f m.1, g m.2)) ↔ k ∈ names ms := by
  simp only [names, List.map_map, List.mem_map, Function.comp_apply]
  exact ⟨fun ⟨m, h, e⟩ => ⟨m, h, hf _ _ e⟩, fun ⟨m, h, e⟩ => ⟨m, h, congrArg f e⟩⟩

theorem nodup_names_map (hf : ∀ a b, f a = f b → a = b) (ms : List (α × β)) :
    (names (ms.map fun m => (f m.1, g m.2))).Nodup ↔ (names ms).Nodup := by
  induction ms with
  | nil => exact iff_of_true .nil .nil
  | cons m ms ih =>
    have e : names (m :: ms) = m.1 :: names ms := rfl
    have e' : names ((m :: ms).map fun m => (f m.1, g m.2)) =
      f m.1 :: names (ms.map fun m => (f m.1, g m.2)) := rfl
    rw [e, e', List.nodup_cons, List.nodup_cons, ih, mem_names_map g hf]

variable [DecidableEq α] [DecidableEq α']

theorem selectFirst_map (hf : ∀ a b, f a = f b → a = b) (ms : List (α × β)) :
    selectFirst (ms.map fun m => (f m.1, g m.2)) = (selectFirst ms).map fun m => (f m.1, g m.2) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, selectFirst, ih, List.filter_map]
    congr 2
    refine List.filter_congr fun q _ => ?_
    simp only [Function.comp_apply, ne_eq, decide_eq_decide]
    exact not_congr ⟨hf _ _, congrArg f⟩

theorem selectLast_map (hf : ∀ a b, f a = f b → a = b) (ms : List (α × β)) :
    selectLast (ms.map fun m => (f m.1, g m.2)) = (selectLast ms).map fun m => (f m.1, g m.2) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, selectLast, mem_names_map g hf, ih]
    split <;> rfl

theorem RepeatedNames.apply_map (hf : ∀ a b, f a = f b → a = b) (r : RepeatedNames)
    (ms : List (α × β)) : r.apply (ms.map fun m => (f m.1, g m.2)) =
      (r.apply ms).map (List.map fun m => (f m.1, g m.2)) := by
  cases r with
  | reject => simp only [apply, nodup_names_map g hf]; split <;> rfl
  | keepFirst => exact congrArg some (selectFirst_map g hf ms)
  | keepLast => exact congrArg some (selectLast_map g hf ms)

end Select

mutual

/-- Under a treatment whose two choices are those of a policy, the value that the policy gives is returned,
with its strings in UTF-16. -/
theorem Content.treat?_ofPolicy (p : Policy) : ∀ c : Content,
    c.treat? p.treatment = (c.value? p).map Value.content
  | .null => rfl
  | .bool _ => rfl
  | .number _ => rfl
  | .string us => by
    simp only [treat?, value?, Treatment.string, Policy.treatment, Option.map_map]
    rfl
  | .array es => by
    simp only [treat?, value?, treatElements?_ofPolicy p es, Option.map_map]
    rfl
  | .object ms => by
    simp only [treat?, value?, treatMembers?_ofPolicy p ms, Option.map_map]
    cases members? p ms with
    | none => rfl
    | some ms' =>
      simp only [Option.map_some, Option.bind_some, Treatment.members, Policy.treatment]
      rw [Value.memberContents_eq_map, RepeatedNames.apply_map _ fun _ _ => utf16String_inj.mp]
      cases p.repeatedNames.apply ms' with
      | none => rfl
      | some ms'' =>
        simp only [Option.map_some, Function.comp_apply, Value.content, Value.memberContents_eq_map]

theorem Content.treatElements?_ofPolicy (p : Policy) : ∀ es : List Content,
    treatElements? p.treatment es = (values? p es).map Value.contents
  | [] => rfl
  | c :: es => by
    rw [treatElements?, values?, treat?_ofPolicy p c, treatElements?_ofPolicy p es]
    cases c.value? p <;> cases values? p es <;> rfl

theorem Content.treatMembers?_ofPolicy (p : Policy) : ∀ ms : List (List UInt16 × Content),
    treatMembers? p.treatment ms = (members? p ms).map Value.memberContents
  | [] => rfl
  | (k, c) :: ms => by
    rw [treatMembers?, members?, treat?_ofPolicy p c, treatMembers?_ofPolicy p ms]
    simp only [Treatment.string, Policy.treatment]
    cases p.loneSurrogates.apply k <;> cases c.value? p <;> cases members? p ms <;> rfl

end

theorem Treatment.string_utf16String (t : Treatment) (s : List Char) :
    t.string (utf16String s) = some (utf16String s) := by
  unfold string
  split
  · rfl
  · rw [LoneSurrogates.apply_utf16String]; rfl

theorem Value.treatElements?_contents {t : Treatment} {vs : List Value}
    (h : ∀ v ∈ vs, v.content.treat? t = some v.content) :
    Content.treatElements? t (contents vs) = some (contents vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [contents, Content.treatElements?, h v (by simp), ih fun w hw => h w (by simp [hw])]

theorem Value.treatMembers?_memberContents {t : Treatment} {ms : List (List Char × Value)}
    (h : ∀ m ∈ ms, m.2.content.treat? t = some m.2.content) :
    Content.treatMembers? t (memberContents ms) = some (memberContents ms) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    rw [memberContents, Content.treatMembers?, t.string_utf16String, h (k, v) (by simp),
      ih fun w hw => h w (by simp [hw])]

theorem Value.NamesDistinct.treat?_content {v : Value} (h : v.NamesDistinct) (t : Treatment) :
    v.content.treat? t = some v.content := by
  induction h with
  | null | bool | number => rfl
  | string s => simp only [content, Content.treat?, t.string_utf16String, Option.map_some]
  | array _ ih =>
    simp only [content, Content.treat?, treatElements?_contents ih, Option.map_some]
  | object hnd _ ih =>
    simp only [content, Content.treat?, treatMembers?_memberContents ih, Option.bind_some]
    unfold Treatment.members
    split
    · rfl
    · rw [memberContents_eq_map, RepeatedNames.apply_map _ fun _ _ => utf16String_inj.mp,
        RepeatedNames.apply_of_nodup _ hnd]
      rfl

/-- A content that the strict treatment does not refuse is returned as it is by every treatment. -/
theorem Content.treat?_of_strict {c : Content} (h : c.treat? .strict ≠ none) (t : Treatment) :
    c.treat? t = some c := by
  have e := c.treat?_ofPolicy .strict
  cases hv : c.value? .strict with
  | none => rw [hv] at e; exact (h e).elim
  | some v =>
    rw [eq_content_of_value? hv]
    exact (value?_namesDistinct hv).treat?_content t

/-! ## Contents that are values -/

theorem Value.contents_eq_map (vs : List Value) : contents vs = vs.map content := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [contents, ih]; rfl

theorem Value.exists_of_mem_contents {vs : List Value} {c : Content} (h : c ∈ contents vs) :
    ∃ v ∈ vs, v.content = c :=
  List.mem_map.mp (contents_eq_map vs ▸ h)

theorem Value.exists_of_mem_memberContents {ms : List (List Char × Value)} {k : List UInt16} {c : Content}
    (h : (k, c) ∈ memberContents ms) : ∃ m ∈ ms, utf16String m.1 = k ∧ m.2.content = c :=
  let ⟨m, hm, e⟩ := List.mem_map.mp (memberContents_eq_map ms ▸ h)
  ⟨m, hm, Prod.mk.inj e⟩

theorem Content.named_cons (k : List UInt16) (m : List UInt16 × Content) (ms : List (List UInt16 × Content)) :
    named k (m :: ms) = if m.1 = k then m.2 :: named k ms else named k ms := by
  simp only [named, List.filter_cons, decide_eq_true_eq]
  split <;> rfl

theorem Content.named_eq_nil {k : List UInt16} {ms : List (List UInt16 × Content)} (h : k ∉ names ms) :
    named k ms = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hc => h (List.mem_map.mpr ⟨_, mem_of_mem_named hc, rfl⟩)

/-- If names are distinct, at most one member has a given name: the one that `lookup` finds. -/
theorem Value.named_memberContents {ms : List (List Char × Value)} (h : (names ms).Nodup) (k : List Char) :
    Content.named (utf16String k) (memberContents ms) = ((lookup ms k).map content).toList := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hm, h⟩ := List.nodup_cons.mp h
    rw [memberContents, Content.named_cons, lookup_cons, ih h]
    by_cases e : m.1 = k
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl, lookup_eq_none_iff.mpr hm]; rfl
    · rw [ite_eq_right fun h => e (utf16String_inj.mp h), ite_eq_right e]

theorem Value.named_memberContents_other {ms : List (List Char × Value)} {k : List UInt16}
    (h : ∀ s, k ≠ utf16String s) : Content.named k (memberContents ms) = [] := by
  refine Content.named_eq_nil fun hk => ?_
  rw [memberContents_eq_map] at hk
  obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hk
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hm
  exact h m.1 rfl

/-- **For values, `Content.Matches` is `Value.Equiv`**, if the names within each object are distinct. -/
theorem Value.content_matches_iff {v w : Value} (hv : v.NamesDistinct) (hw : w.NamesDistinct) :
    v.content.Matches (fun a b => a = b) w.content ↔ Value.Equiv v w := by
  induction v using inductionOn generalizing w with
  | null | bool | number | string =>
    constructor
    · intro h
      generalize hc : w.content = c at h
      cases h <;> cases w <;> simp only [content, reduceCtorEq, Content.bool.injEq, Content.number.injEq,
        Content.string.injEq, utf16String_inj] at hc
      all_goals try subst hc
      all_goals first
        | exact .null
        | exact .bool _
        | exact .string _
        | (rename_i h; exact h ▸ .number _)
    · intro h
      cases h
      exact .refl (fun _ => rfl) _
  | array vs ih =>
    cases hv with
    | array hv =>
    constructor
    · intro h
      cases w <;> simp only [content] at h <;> cases h
      rename_i ws hlen h
      cases hw with
      | array hw =>
      simp only [contents_eq_map, List.length_map] at hlen h
      refine .array hlen fun i hi hi' => ?_
      have := h i hi hi'
      simp only [List.getElem_map] at this
      exact (ih _ (List.getElem_mem hi) (hv _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi'))).mp this
    · intro h
      cases h with
      | array hlen h =>
      cases hw with
      | array hw =>
      simp only [content, contents_eq_map]
      refine .array (by simpa only [List.length_map] using hlen) fun i hi hi' => ?_
      simp only [List.length_map] at hi hi'
      simp only [List.getElem_map]
      exact (ih _ (List.getElem_mem hi) (hv _ (List.getElem_mem hi)) (hw _ (List.getElem_mem hi'))).mpr
        (h i hi hi')
  | object ms ih =>
    cases hv with
    | object hnd hv =>
    constructor
    · intro h
      cases w <;> simp only [content] at h <;> cases h
      rename_i ms' hlen h
      cases hw with
      | object hnd' hw =>
      refine .object (fun k => ?_) fun k v v' e e' => ?_
      · have := hlen (utf16String k)
        rw [named_memberContents hnd, named_memberContents hnd'] at this
        cases e : lookup ms k <;> cases e' : lookup ms' k <;> simp [e, e'] at this ⊢
      · have hn := named_memberContents hnd k
        have hn' := named_memberContents hnd' k
        rw [e] at hn
        rw [e'] at hn'
        have := h (utf16String k) 0 (by rw [hn]; exact Nat.zero_lt_one) (by rw [hn']; exact Nat.zero_lt_one)
        simp only [hn, hn', Option.map_some, Option.toList_some, List.getElem_cons_zero] at this
        have m := mem_of_lookup_eq_some e
        have m' := mem_of_lookup_eq_some e'
        exact (ih _ m (hv _ m) (hw _ m')).mp this
    · intro h
      cases h with
      | @object _ ms' hdom h =>
      cases hw with
      | object hnd' hw =>
      simp only [content]
      have key : ∀ k, (∃ s v v', k = utf16String s ∧ lookup ms s = some v ∧ lookup ms' s = some v' ∧
          Content.named k (memberContents ms) = [v.content] ∧
          Content.named k (memberContents ms') = [v'.content]) ∨
          (Content.named k (memberContents ms) = [] ∧ Content.named k (memberContents ms') = []) := by
        intro k
        by_cases hk : ∃ s, k = utf16String s
        · obtain ⟨s, rfl⟩ := hk
          rw [named_memberContents hnd, named_memberContents hnd']
          have hd := hdom s
          cases e : lookup ms s with
          | none =>
            rw [e] at hd
            have : lookup ms' s = none := by
              simpa only [Option.isSome_none, Bool.false_eq_true, false_iff, Bool.not_eq_true,
                Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hd
            exact .inr ⟨rfl, by rw [this]; rfl⟩
          | some v =>
            rw [e] at hd
            obtain ⟨v', e'⟩ := Option.isSome_iff_exists.mp (hd.mp rfl)
            exact .inl ⟨s, v, v', rfl, e, e', rfl, by rw [e']; rfl⟩
        · have hk : ∀ s, k ≠ utf16String s := fun s e => hk ⟨s, e⟩
          exact .inr ⟨named_memberContents_other hk, named_memberContents_other hk⟩
      refine .object (fun k => ?_) fun k i hi hi' => ?_
      · rcases key k with ⟨_, _, _, -, -, -, e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> rfl
      · rcases key k with ⟨s, v, v', -, l, l', e, e'⟩ | ⟨e, e'⟩
        · simp only [e, e', List.getElem_singleton]
          have m := mem_of_lookup_eq_some l
          exact (ih _ m (hv _ m) (hw _ (mem_of_lookup_eq_some l'))).mpr (h s v v' l l')
        · rw [e] at hi; exact (Nat.not_lt_zero _ hi).elim

/-! ## Contents that a treatment leaves as they are -/

/-- Names are distinct if no name has two members. -/
theorem Content.nodup_names_iff {ms : List (List UInt16 × Content)} :
    (names ms).Nodup ↔ ∀ k, (named k ms).length ≤ 1 := by
  induction ms with
  | nil => exact iff_of_true .nil fun _ => Nat.zero_le _
  | cons m ms ih =>
    have e : names (m :: ms) = m.1 :: names ms := rfl
    rw [e, List.nodup_cons, ih]
    constructor
    · rintro ⟨hm, h⟩ k
      rw [named_cons]; split
      · rename_i hk; rw [named_eq_nil (hk ▸ hm)]; exact Nat.le_refl _
      · exact h k
    · refine fun h => ⟨fun hm => ?_, fun k => Nat.le_trans ?_ (h k)⟩
      · obtain ⟨⟨k, c⟩, hc, e⟩ := List.mem_map.mp hm
        obtain rfl : k = m.1 := e
        have := h m.1
        rw [named_cons, ite_eq_left rfl, List.length_cons] at this
        have := List.length_pos_of_mem (mem_named hc)
        omega
      · rw [named_cons]; split
        · exact Nat.le_succ _
        · exact Nat.le_refl _

theorem Content.treatElements?_eq_self {t : Treatment} {es : List Content} :
    treatElements? t es = some es ↔ ∀ c ∈ es, c.treat? t = some c := by
  induction es with
  | nil => simp [treatElements?]
  | cons c es ih =>
    rw [treatElements?]
    simp only [List.mem_cons, forall_eq_or_imp, ← ih]
    cases c.treat? t <;> cases treatElements? t es <;> simp

theorem Content.treatMembers?_eq_self {t : Treatment} {ms : List (List UInt16 × Content)} :
    treatMembers? t ms = some ms ↔ ∀ m ∈ ms, t.string m.1 = some m.1 ∧ m.2.treat? t = some m.2 := by
  induction ms with
  | nil => simp [treatMembers?]
  | cons m ms ih =>
    obtain ⟨k, c⟩ := m
    rw [treatMembers?]
    simp only [List.mem_cons, forall_eq_or_imp, ← ih]
    cases t.string k <;> cases c.treat? t <;> cases treatMembers? t ms <;> simp [and_assoc]

theorem Content.length_treatMembers? {t : Treatment} {ms ms' : List (List UInt16 × Content)}
    (h : treatMembers? t ms = some ms') : ms'.length = ms.length := by
  induction ms generalizing ms' with
  | nil => cases h; rfl
  | cons m ms ih =>
    unfold treatMembers? at h
    split at h <;> cases h
    exact congrArg (· + 1) (ih ‹_›)

theorem Content.treat?_array_eq_self {t : Treatment} {es : List Content} :
    (array es).treat? t = some (array es) ↔ ∀ c ∈ es, c.treat? t = some c := by
  rw [treat?, ← treatElements?_eq_self]
  cases treatElements? t es <;> simp

/-- An object is left as it is if its parts are, and if its names are distinct or repeated names are kept. -/
theorem Content.treat?_object_eq_self {t : Treatment} {ms : List (List UInt16 × Content)} :
    (object ms).treat? t = some (object ms) ↔
      (∀ m ∈ ms, t.string m.1 = some m.1 ∧ m.2.treat? t = some m.2) ∧
        (t.repeatedNames = none ∨ (names ms).Nodup) := by
  rw [treat?, ← treatMembers?_eq_self]
  constructor
  · intro h
    obtain ⟨_, h, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨ms', h, hm⟩ := Option.bind_eq_some_iff.mp h
    unfold Treatment.members at hm
    split at hm
    · cases hm; exact ⟨h, .inl ‹_›⟩
    · cases (RepeatedNames.apply_sublist hm).eq_of_length (length_treatMembers? h).symm
      exact ⟨h, .inr (RepeatedNames.apply_nodup hm).1⟩
  · rintro ⟨h, h'⟩
    rw [h, Option.bind_some, Treatment.members]
    split
    · rfl
    · rename_i e
      rw [RepeatedNames.apply_of_nodup _ (h'.resolve_left (by rw [e]; exact nofun))]; rfl

/-- The treatment that returns all that a text says changes nothing. -/
theorem Content.treat?_keepAll (c : Content) : c.treat? .keepAll = some c := by
  induction c using Content.inductionOn with
  | null | bool | number | string => rfl
  | array es ih => exact treat?_array_eq_self.mpr ih
  | object ms ih => exact treat?_object_eq_self.mpr ⟨fun m hm => ⟨rfl, ih m hm⟩, .inl rfl⟩

/-- **Reordering and rounding do not matter to a treatment**: if it leaves the one content as it is, then also
the other. -/
theorem Content.Matches.treat?_eq_self {R : Decimal → Decimal → Prop} {c v : Content} (h : c.Matches R v)
    {t : Treatment} (hv : v.treat? t = some v) : c.treat? t = some c := by
  induction h with
  | null | bool | number => rfl
  | string => exact hv
  | array hlen _ ih =>
    refine treat?_array_eq_self.mpr fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ih i hi (hlen ▸ hi) (treat?_array_eq_self.mp hv _ (List.getElem_mem _))
  | object hlen _ ih =>
    obtain ⟨hp, hn⟩ := treat?_object_eq_self.mp hv
    refine treat?_object_eq_self.mpr ⟨fun ⟨k, c⟩ hm => ?_, hn.imp_right fun hn => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_named hm)
      have hi' := hlen k ▸ hi
      have := hp _ (mem_of_mem_named (List.getElem_mem hi'))
      exact ⟨this.1, ih k i hi hi' this.2⟩
    · exact nodup_names_iff.mpr fun k => (hlen k).symm ▸ nodup_names_iff.mp hn k

/-! ## Depth and strings do not depend on the order of members -/

theorem Content.depthElements_le {es : List Content} {n : Nat} :
    depthElements es ≤ n ↔ ∀ c ∈ es, c.depth ≤ n := by
  induction es with
  | nil => simp [depthElements]
  | cons c es ih => simp [depthElements, Nat.max_le, ih]

theorem Content.depthMembers_le {ms : List (List UInt16 × Content)} {n : Nat} :
    depthMembers ms ≤ n ↔ ∀ m ∈ ms, m.2.depth ≤ n := by
  induction ms with
  | nil => simp [depthMembers]
  | cons m ms ih => simp [depthMembers, Nat.max_le, ih]

theorem Content.Matches.depth_le {R : Decimal → Decimal → Prop} {c v : Content} (h : c.Matches R v) :
    c.depth ≤ v.depth := by
  induction h with
  | null | bool | number | string => exact Nat.le_refl _
  | array hlen _ ih =>
    refine Nat.succ_le_succ (depthElements_le.mpr fun c hc => ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact Nat.le_trans (ih i hi (hlen ▸ hi)) (depthElements_le.mp (Nat.le_refl _) _ (List.getElem_mem _))
  | object hlen _ ih =>
    refine Nat.succ_le_succ (depthMembers_le.mpr fun ⟨k, c⟩ hm => ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_named hm)
    have hi' := hlen k ▸ hi
    exact Nat.le_trans (ih k i hi hi')
      (depthMembers_le.mp (Nat.le_refl _) _ (mem_of_mem_named (List.getElem_mem hi')))

theorem Content.mem_stringsElements {us : List UInt16} {es : List Content} :
    us ∈ stringsElements es ↔ ∃ c ∈ es, us ∈ c.strings := by
  induction es with
  | nil => simp [stringsElements]
  | cons c es ih => simp [stringsElements, ih]

theorem Content.mem_stringsMembers {us : List UInt16} {ms : List (List UInt16 × Content)} :
    us ∈ stringsMembers ms ↔ ∃ m ∈ ms, us = m.1 ∨ us ∈ m.2.strings := by
  induction ms with
  | nil => simp [stringsMembers]
  | cons m ms ih => simp only [stringsMembers, List.cons_append, List.mem_cons, List.mem_append, ih,
      exists_eq_or_imp, or_assoc]

theorem Content.Matches.mem_strings {R : Decimal → Decimal → Prop} {c v : Content} (h : c.Matches R v)
    {us : List UInt16} (hu : us ∈ c.strings) : us ∈ v.strings := by
  induction h with
  | null | bool | number | string => exact hu
  | array hlen _ ih =>
    obtain ⟨c, hc, hu⟩ := mem_stringsElements.mp hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact mem_stringsElements.mpr ⟨_, List.getElem_mem (hlen ▸ hi), ih i hi (hlen ▸ hi) hu⟩
  | object hlen _ ih =>
    obtain ⟨⟨k, c⟩, hm, hu⟩ := mem_stringsMembers.mp hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_named hm)
    have hi' := hlen k ▸ hi
    exact mem_stringsMembers.mpr ⟨_, mem_of_mem_named (List.getElem_mem hi'), hu.imp_right (ih k i hi hi')⟩

/-! ## What an input says -/

/-- Different texts have different forms. -/
theorem Encoding.encode_inj {I : Type} {e : Encoding I} {cs cs' : List Char}
    (h : e.encode cs = e.encode cs') : cs = cs' := by
  cases e with
  | characters => exact h
  | string => exact String.ofList_injective h
  | utf8 => exact utf8String_inj.mp h
  | utf8Array => exact utf8String_inj.mp (Array.toList_inj.mpr (congrArg ByteArray.data h) : _)

/-- An input is at most one text and says at most one thing, also if a byte order mark is ignored. -/
theorem ParserDeclaration.Says.unique {I : Type} {P Q : ParserDeclaration I} (he : P.encoding = Q.encoding)
    {i : I} {cs cs' : List Char} {c c' : Content} (h : P.Says i cs c) (h' : Q.Says i cs' c') :
    cs = cs' ∧ c = c' := by
  obtain ⟨h, hc⟩ := h
  obtain ⟨h', hc'⟩ := h'
  rw [← he] at h'
  have e : cs = cs' := by
    rcases h with h | ⟨-, h⟩ <;> rcases h' with h' | ⟨-, h'⟩ <;> have e := Encoding.encode_inj (h.trans h'.symm)
    · exact e
    · exact (not_isJsonText_cons_mark ⟨c, e ▸ hc⟩).elim
    · exact (not_isJsonText_cons_mark ⟨c', e ▸ hc'⟩).elim
    · exact (List.cons.inj e).2
  subst e
  exact ⟨rfl, hc.unique hc'⟩

/-! ## What conformance entails -/

/-- **Parsers with the same declaration agree.** If both accept an input that is a JSON text, their results mean
the same, up to the order of members with different names. Rounding has to be determined by the number, as
`RoundsToBinary64` is. That both accept the input is certain within the limits (`Parser.Conforms.accepts`). -/
theorem Parser.Conforms.agree {I D₁ D₂ : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁} {parse₂ : I → Outcome D₂}
    (h₁ : Parser.Conforms P view₁ parse₁) (h₂ : Parser.Conforms P view₂ parse₂)
    (hr : ∀ d a b, P.rounding d a → P.rounding d b → a = b) {i : I} (hi : P.IsJson i) {d₁ : D₁} {d₂ : D₂}
    (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ i = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧ v₁.Matches (fun a b => a = b) v₂ := by
  obtain ⟨cs, c, hi⟩ := hi
  obtain ⟨c₁, v₁, t₁, w₁, m₁⟩ := h₁.returns hi e₁
  obtain ⟨c₂, v₂, t₂, w₂, m₂⟩ := h₂.returns hi e₂
  cases t₁.symm.trans t₂
  exact ⟨v₁, v₂, w₁, w₂, (m₁.symm.trans m₂).mono fun _ _ ⟨d, h, h'⟩ => hr d _ _ h h'⟩

/-- **What a strict parser accepts, every parser reads in the same way.** If a parser with the strict treatment
accepts a JSON text, then any other parser that accepts it, whatever its treatment, limits and extensions,
returns the same: both results are the content of the text, each rounded as its parser declares. The two
may take the text in different forms, for instance a checker its bytes and the parser behind it a `String`; it is
enough that the two inputs say the same content. -/
theorem Parser.Conforms.agree_of_strict {I J D₁ D₂ : Type} {P₁ : ParserDeclaration I} {P₂ : ParserDeclaration J}
    {view₁ : D₁ → Option Content} {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁}
    {parse₂ : J → Outcome D₂} (h₁ : Parser.Conforms P₁ view₁ parse₁) (h₂ : Parser.Conforms P₂ view₂ parse₂)
    (hs : P₁.treatment = .strict) {i : I} {j : J} {cs cs' : List Char} {c : Content} (hi : P₁.Says i cs c)
    (hj : P₂.Says j cs' c) {d₁ : D₁} {d₂ : D₂} (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ j = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧
      v₁.Matches (fun a b => ∃ d, P₁.rounding d a ∧ P₂.rounding d b) v₂ := by
  obtain ⟨c₁, v₁, t₁, w₁, m₁⟩ := h₁.returns hi e₁
  obtain ⟨c₂, v₂, t₂, w₂, m₂⟩ := h₂.returns hj e₂
  have hn : c.treat? .strict ≠ none := by rw [← hs, t₁]; exact nofun
  cases t₁.symm.trans (c.treat?_of_strict hn P₁.treatment)
  cases t₂.symm.trans (c.treat?_of_strict hn P₂.treatment)
  exact ⟨v₁, v₂, w₁, w₂, m₁.symm.trans m₂⟩

/-- What the theorems about writing and reading rest upon, for any treatment of the generator: if the treatment
of the parser leaves the datum as it is, the text that is written says a content `c` that matches the datum,
and this is what the parser returns, rounded. Only the size of the text and its numbers have to be assumed to be
within the limits of the parser, since the datum does not determine them. -/
theorem Generator.Conforms.read {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂} {t : Treatment}
    {R : Decimal → Decimal → Prop} (hw : Generator.Conforms P.encoding view₁ write t R)
    (hp : Parser.Conforms P view₂ parse) {d : D₁} {o : I} {v : Content} (hd : write d = some o)
    (hv : view₁ d = some v) (ht : v.treat? P.treatment = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (htext : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length ∧
      ∀ n ∈ numerals cs, ∀ x, NumberText Limits.none n x → P.limits.number n x) :
    ∃ (c : Content) (d' : D₂) (v' : Content), parse o = .accepted d' ∧ view₂ d' = some v' ∧
      c.Matches R v ∧ c.Matches P.rounding v' := by
  obtain ⟨cs, c, v₀, he, hc, hv₀, -, hm⟩ := hw.writes hd
  cases hv.symm.trans hv₀
  have ht := hm.treat?_eq_self ht
  have says : P.Says o cs c := ⟨.inl he, hc⟩
  obtain ⟨d', hd'⟩ := hp.accepts says ⟨(htext cs he).1, fun n hn => Nat.le_trans hm.depth_le (hdepth n hn),
    (htext cs he).2, fun us hu => hstring us (hm.mem_strings hu)⟩ ht
  obtain ⟨c', v', ht', hv', hm'⟩ := hp.returns says hd'
  cases ht.symm.trans ht'
  exact ⟨c, d', v', hd', hv', hm, hm'⟩

/-- A datum that a generator writes by default has neither lone surrogates nor repeated names, and no treatment
changes it. -/
theorem Generator.Conforms.treat?_eq_self {D O : Type} {e : Encoding O} {view : D → Option Content}
    {write : D → Option O} {R : Decimal → Decimal → Prop} (hw : Generator.Conforms e view write .strict R)
    {d : D} {o : O} {v : Content} (hd : write d = some o) (hv : view d = some v) (t : Treatment) :
    v.treat? t = some v := by
  obtain ⟨_, _, _, _, _, hv₀, hs, _⟩ := hw.writes hd
  cases hv.symm.trans hv₀
  exact v.treat?_of_strict (by rw [hs]; exact nofun) t

/-- **What is written is read again as the same datum**, up to the rounding of the parser. The condition is
that the datum and the text that was written are within the limits of the parser. The generator writes neither
lone surrogates nor repeated names, and numbers exactly. Whatever else the parser declares, its treatment and
its extensions included, does not matter. (For a generator that declares another treatment there is
`Generator.Conforms.read`.) -/
theorem roundTrip {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write) (hp : Parser.Conforms P view₂ parse)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (htext : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length ∧
      ∀ n ∈ numerals cs, ∀ x, NumberText Limits.none n x → P.limits.number n x) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches P.rounding v' := by
  obtain ⟨c, d', v', hd', hv', hm, hm'⟩ :=
    hw.read hp hd hv (hw.treat?_eq_self hd hv _) hdepth hstring htext
  exact ⟨d', v', hd', hv', (hm.symm.trans hm').mono fun _ _ ⟨_, e, h⟩ => e ▸ h⟩

/-- The same for data with rounded numbers, if generator and parser round in the same way and the rounding is
determined by the number: the datum is read again exactly. -/
theorem roundTrip_rounded {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write .strict P.rounding) (hp : Parser.Conforms P view₂ parse)
    (hr : ∀ d a b, P.rounding d a → P.rounding d b → a = b)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (htext : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length ∧
      ∀ n ∈ numerals cs, ∀ x, NumberText Limits.none n x → P.limits.number n x) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches (fun a b => a = b) v' := by
  obtain ⟨c, d', v', hd', hv', hm, hm'⟩ :=
    hw.read hp hd hv (hw.treat?_eq_self hd hv _) hdepth hstring htext
  exact ⟨d', v', hd', hv', (hm.symm.trans hm').mono fun _ _ ⟨x, h, h'⟩ => hr x _ _ h h'⟩

/-- **A text that is read and written again says the same**, after the treatment and the rounding of the parser.
The form of the output may be another than that of the input. -/
theorem rewrite {D I O : Type} {P : ParserDeclaration I} {view : D → Option Content} {e : Encoding O}
    {parse : I → Outcome D} {write : D → Option O} {t : Treatment} (hp : Parser.Conforms P view parse)
    (hw : Generator.Conforms e view write t) {i : I} {cs : List Char} {c : Content} (hi : P.Says i cs c)
    {d : D} {o : O} (hd : parse i = .accepted d) (ho : write d = some o) :
    ∃ c' cs₂ c₂, c.treat? P.treatment = some c' ∧ e.encode cs₂ = o ∧ JsonText Limits.none cs₂ c₂ ∧
      c'.Matches P.rounding c₂ := by
  obtain ⟨c', v, ht, hv, m⟩ := hp.returns hi hd
  obtain ⟨cs₂, c₂, v', he, hj, hv', -, m'⟩ := hw.writes ho
  cases hv.symm.trans hv'
  exact ⟨c', cs₂, c₂, ht, he, hj, (m.trans m'.symm).mono fun _ _ ⟨_, h, h'⟩ => h' ▸ h⟩

/-- **Data that are read as values.** If the treatment of a conforming parser is that of the policy `p`, and the
datum that it returns for a JSON text means a value with distinct names, then this is the value that `p` gives to the
text. Nothing is asked of the data that it does not return. -/
theorem Parser.Conforms.value {D I : Type} {P : ParserDeclaration I} {toValue : D → Value}
    {parse : I → Outcome D} (h : Parser.Conforms P (fun d => some (toValue d).content) parse) {p : Policy}
    (hp : P.treatment = p.treatment) (hr : P.rounding = fun a b => a = b)
    {i : I} {cs : List Char} {c : Content} {d : D} (hn : (toValue d).NamesDistinct)
    (hi : P.Says i cs c) (hd : parse i = .accepted d) :
    ∃ v, HasValue p Limits.none cs v ∧ Value.Equiv v (toValue d) := by
  obtain ⟨c', w, ht, hw, hm⟩ := h.returns hi hd
  cases hw
  rw [hp, Content.treat?_ofPolicy] at ht
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [hr] at hm
  exact ⟨v, ⟨c, hi.2, hv⟩, (Value.content_matches_iff (Content.value?_namesDistinct hv) hn).mp hm⟩

/-- Without limits and extensions, what is accepted is determined: the JSON texts that the treatment does not
refuse. -/
theorem Parser.Conforms.accepted_iff {I D : Type} {P : ParserDeclaration I} {view : D → Option Content}
    {parse : I → Outcome D} (h : Parser.Conforms P view parse) (hl : P.limits = {})
    (hr : P.readsAs = fun _ _ => False) (hx : P.extension = fun _ _ => False) {i : I} :
    (∃ d, parse i = .accepted d) ↔ ∃ cs c c', P.Says i cs c ∧ c.treat? P.treatment = some c' := by
  constructor
  · rintro ⟨d, hd⟩
    by_cases hi : P.IsJson i
    · obtain ⟨cs, c, hi⟩ := hi
      obtain ⟨c', _, ht, -⟩ := h.returns hi hd
      exact ⟨cs, c, c', hi, ht⟩
    · have := h.extends_ hi hd
      rw [hr, hx] at this
      exact this.elim (fun ⟨_, _, h, _⟩ => h.elim) False.elim
  · rintro ⟨cs, c, c', hi, ht⟩
    refine h.accepts hi ?_ ht
    rw [hl]
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ => trivial, fun _ _ => trivial⟩

/-- A parser may declare narrower limits than it has. So whoever needs a parser can ask for conformance to
the limits that are needed. -/
theorem Parser.Conforms.narrow {I D : Type} {P : ParserDeclaration I} {view : D → Option Content}
    {parse : I → Outcome D} (h : Parser.Conforms P view parse) {L : DeclaredLimits}
    (hL : ∀ cs c, L.Admits cs c → P.limits.Admits cs c) :
    Parser.Conforms { P with limits := L } view parse where
  accepts := fun hi ha ht => h.accepts hi (hL _ _ ha) ht
  returns := h.returns
  extends_ := h.extends_
  truthful := h.truthful

/-- For bytes, with the byte order mark ignored, the texts are those of `JsonBytesIgnoringMark`. -/
theorem exists_says_iff_ignoringMark {P : ParserDeclaration (List UInt8)} (he : P.encoding = .utf8)
    (hm : P.ignoresMark = true) {bs : List UInt8} {c : Content} :
    (∃ cs, P.Says bs cs c) ↔ JsonBytesIgnoringMark Limits.none bs c := by
  simp only [ParserDeclaration.Says, he, hm, Encoding.encode, true_and, JsonBytesIgnoringMark, JsonBytes,
    MarkedJsonBytes]
  constructor
  · rintro ⟨cs, rfl | rfl, h⟩
    · exact .inl ⟨cs, rfl, h⟩
    · exact .inr ⟨_, rfl, cs, rfl, h⟩
  · rintro (⟨cs, e, h⟩ | ⟨_, rfl, cs, rfl, h⟩)
    · exact ⟨cs, .inl e, h⟩
    · exact ⟨cs, .inr rfl, h⟩

/-- For bytes, without that, they are those of `JsonBytes`. -/
theorem exists_says_iff {P : ParserDeclaration (List UInt8)} (he : P.encoding = .utf8)
    (hm : P.ignoresMark = false) {bs : List UInt8} {c : Content} :
    (∃ cs, P.Says bs cs c) ↔ JsonBytes Limits.none bs c := by
  simp [ParserDeclaration.Says, he, hm, Encoding.encode, JsonBytes]

/-! ## The reference parser conforms -/

theorem DeclaredLimits.admitsNumber_iff {L : DeclaredLimits} [h : L.Decides] {n : List Char} :
    L.admitsNumber n = true ↔ ∀ d, NumberText Limits.none n d → L.number n d := by
  have hdel : Delimited ([] : List Char) := fun _ h => nomatch h
  unfold admitsNumber
  constructor
  · intro e d hd
    have := checkNumber_complete hd hdel
    rw [List.append_nil] at this
    rw [this] at e
    exact @of_decide_eq_true _ (h.number n d) e
  · intro e
    split
    · rename_i d hd
      obtain ⟨ns, rfl, hns⟩ := checkNumber_sound hd
      exact @decide_eq_true _ (h.number _ d) (e d ((List.append_nil ns).symm ▸ hns))
    · rfl

theorem DeclaredLimits.admits_iff {L : DeclaredLimits} [L.Decides] {cs : List Char} {c : Content} :
    L.admits cs c = true ↔ L.Admits cs c := by
  simp only [admits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, admitsNumber_iff]
  exact ⟨fun ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩⟩

/-- The declaration of a parser for characters that has limits and a treatment and is otherwise strict. -/
abbrev referenceDeclaration (L : DeclaredLimits) (t : Treatment) : ParserDeclaration (List Char) :=
  { encoding := .characters, limits := L, treatment := t }

theorem referenceDeclaration_says {L : DeclaredLimits} {t : Treatment} {i cs : List Char} {c : Content} :
    (referenceDeclaration L t).Says i cs c ↔ i = cs ∧ JsonText Limits.none cs c := by
  simp [ParserDeclaration.Says, Encoding.encode, eq_comm]

/-- **The definition can be satisfied**, for any limits that can be decided and any treatment: by
the reference parser, whose data are contents and mean themselves. -/
theorem referenceParse_conforms (L : DeclaredLimits) [L.Decides] (t : Treatment) :
    Parser.Conforms (referenceDeclaration L t) some (referenceParse L t) where
  accepts := by
    intro i cs c c' h hL ht
    obtain ⟨rfl, h⟩ := referenceDeclaration_says.mp h
    refine ⟨c', ?_⟩
    simp only [referenceParse, check_iff.mpr h]
    rw [ite_eq_left (DeclaredLimits.admits_iff.mpr hL), ht]
  returns := by
    intro i cs c d h hd
    obtain ⟨rfl, h⟩ := referenceDeclaration_says.mp h
    simp only [referenceParse, check_iff.mpr h] at hd
    split at hd
    · split at hd
      · rename_i c' ht
        cases hd
        exact ⟨_, _, ht, rfl, .refl (fun _ => rfl) _⟩
      · cases hd
    · cases hd
  extends_ := by
    intro i d hn hd
    unfold referenceParse at hd
    split at hd
    · cases hd
    · rename_i c hc
      exact (hn ⟨i, c, referenceDeclaration_says.mpr ⟨rfl, check_iff.mp hc⟩⟩).elim
  truthful := by
    rintro i hd ⟨cs, c, h⟩
    obtain ⟨rfl, h⟩ := referenceDeclaration_says.mp h
    simp only [referenceParse, check_iff.mpr h] at hd
    split at hd
    · split at hd <;> cases hd
    · cases hd

/-- The declaration of a parser for bytes that has limits and a treatment, may ignore a byte order mark, and is
otherwise strict. -/
abbrev referenceDeclarationBytes (L : DeclaredLimits) (t : Treatment) (mark : Bool) :
    ParserDeclaration (List UInt8) :=
  { encoding := .utf8, ignoresMark := mark, limits := L, treatment := t }

theorem referenceDeclarationBytes_says {L : DeclaredLimits} {t : Treatment} {mark : Bool} {bs : List UInt8}
    {cs : List Char} {c : Content} : (referenceDeclarationBytes L t mark).Says bs cs c ↔
      decodeUtf8 (if mark then dropMark bs else bs) = some cs ∧ JsonText Limits.none cs c := by
  simp only [ParserDeclaration.Says, Encoding.encode, decodeUtf8_iff]
  refine and_congr_left fun hc => ?_
  cases mark with
  | false => simp
  | true =>
    simp only [true_and, ite_true]
    constructor
    · rintro (rfl | rfl)
      · rcases dropMark_cases (utf8String cs) with e | e
        · exact (not_isJsonBytes_byteOrderMark_append ⟨c, cs, e, hc⟩).elim
        · exact e.symm
      · exact (dropMark_append (utf8String cs)).symm
    · intro e
      rcases dropMark_cases bs with e' | e'
      · exact .inr (by rw [e', ← e]; rfl)
      · exact .inl (e.trans e')

/-- **The reference parser for bytes conforms**, with or without ignoring a byte order mark. -/
theorem referenceParseBytes_conforms (L : DeclaredLimits) [L.Decides] (t : Treatment) (mark : Bool) :
    Parser.Conforms (referenceDeclarationBytes L t mark) some (referenceParseBytes L t mark) := by
  have h := referenceParse_conforms L t
  have run : ∀ {bs cs}, decodeUtf8 (if mark then dropMark bs else bs) = some cs →
      referenceParseBytes L t mark bs = referenceParse L t cs := fun e => by
    simp only [referenceParseBytes, e]
  have says : ∀ {cs c}, JsonText Limits.none cs c → (referenceDeclaration L t).Says cs cs c :=
    fun hc => referenceDeclaration_says.mpr ⟨rfl, hc⟩
  refine ⟨fun hi hL ht => ?_, fun hi hd => ?_, fun {bs d} hn hd => ?_, fun {bs} hd => ?_⟩
  · obtain ⟨e, hc⟩ := referenceDeclarationBytes_says.mp hi
    rw [run e]; exact h.accepts (says hc) hL ht
  · obtain ⟨e, hc⟩ := referenceDeclarationBytes_says.mp hi
    rw [run e] at hd; exact h.returns (says hc) hd
  · cases e : decodeUtf8 (if mark then dropMark bs else bs) with
    | none => simp only [referenceParseBytes, e] at hd; cases hd
    | some cs =>
      rw [run e] at hd
      refine h.extends_ (i := cs) (fun ⟨cs', c, hc⟩ => hn ?_) hd
      obtain ⟨rfl, hc⟩ := referenceDeclaration_says.mp hc
      exact ⟨cs, c, referenceDeclarationBytes_says.mpr ⟨e, hc⟩⟩
  · rintro ⟨cs, c, hi⟩
    obtain ⟨e, hc⟩ := referenceDeclarationBytes_says.mp hi
    rw [run e] at hd; exact h.truthful hd ⟨cs, c, says hc⟩

/-- The reference parser enforces its limits. -/
theorem referenceParse_enforces (L : DeclaredLimits) [L.Decides] (t : Treatment) :
    Parser.Enforces (referenceDeclaration L t) (referenceParse L t) := by
  intro i cs c d h hd
  obtain ⟨rfl, h⟩ := referenceDeclaration_says.mp (h.resolve_right (·.2.1))
  simp only [referenceParse, check_iff.mpr h] at hd
  split at hd
  · exact DeclaredLimits.admits_iff.mp ‹_›
  · cases hd

/-! ## Every declaration can be satisfied -/

mutual

/-- A treatment makes no new numbers. -/
theorem Content.mem_numbers_of_treat? {t : Treatment} {d : Decimal} : ∀ {c c' : Content},
    c.treat? t = some c' → d ∈ c'.numbers → d ∈ c.numbers
  | .null, _, h, hd | .bool _, _, h, hd | .number _, _, h, hd => by cases h; exact hd
  | .string _, _, h, hd => by
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hd
  | .array es, _, h, hd => by
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact mem_numbers_of_treatElements? h' hd
  | .object ms, _, h, hd => by
    obtain ⟨ms'', h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ms', h', hm⟩ := Option.bind_eq_some_iff.mp h'
    refine mem_numbers_of_treatMembers? h' ?_
    obtain ⟨m, hms, hd⟩ := mem_numbersMembers.mp hd
    refine mem_numbersMembers.mpr ⟨m, ?_, hd⟩
    unfold Treatment.members at hm
    split at hm
    · cases hm; exact hms
    · exact (RepeatedNames.apply_nodup hm).2 m hms

theorem Content.mem_numbers_of_treatElements? {t : Treatment} {d : Decimal} : ∀ {es es' : List Content},
    treatElements? t es = some es' → d ∈ numbersElements es' → d ∈ numbersElements es
  | [], _, h, hd => by cases h; exact hd
  | c :: es, _, h, hd => by
    unfold treatElements? at h
    split at h <;> cases h
    exact List.mem_append.mpr ((List.mem_append.mp hd).imp (mem_numbers_of_treat? ‹_›)
      (mem_numbers_of_treatElements? ‹_›))

theorem Content.mem_numbers_of_treatMembers? {t : Treatment} {d : Decimal} :
    ∀ {ms ms' : List (List UInt16 × Content)},
      treatMembers? t ms = some ms' → d ∈ numbersMembers ms' → d ∈ numbersMembers ms
  | [], _, h, hd => by cases h; exact hd
  | (k, c) :: ms, _, h, hd => by
    unfold treatMembers? at h
    split at h <;> cases h
    exact List.mem_append.mpr ((List.mem_append.mp hd).imp (mem_numbers_of_treat? ‹_›)
      (mem_numbers_of_treatMembers? ‹_›))

end

/-- If every number of a content is related to some number, the content can be rounded. -/
theorem Content.exists_matches {R : Decimal → Decimal → Prop} (c : Content) :
    (∀ d ∈ c.numbers, ∃ d', R d d') → ∃ v, c.Matches R v := by
  classical
  induction c using Content.inductionOn with
  | null => exact fun _ => ⟨_, .null⟩
  | bool b => exact fun _ => ⟨_, .bool b⟩
  | number d => exact fun h => (h d (by simp [numbers])).elim fun d' h => ⟨_, .number h⟩
  | string us => exact fun _ => ⟨_, .string us⟩
  | array es ih =>
    intro h
    let g (c : Content) : Content := if h : ∃ v, c.Matches R v then h.choose else c
    refine ⟨.array (es.map g), .array (by simp) fun i hi hi' => ?_⟩
    have hm := List.getElem_mem hi
    have := ih _ hm fun d hd => h d (mem_numbersElements.mpr ⟨_, hm, hd⟩)
    rw [List.getElem_map]
    simp only [g, dite_eq_left this]
    exact this.choose_spec
  | object ms ih =>
    intro h
    let g (c : Content) : Content := if h : ∃ v, c.Matches R v then h.choose else c
    have hn : ∀ k, named k (ms.map fun m => (m.1, g m.2)) = (named k ms).map g := fun k => by
      simp only [named, List.filter_map, List.map_map]; rfl
    refine ⟨.object (ms.map fun m => (m.1, g m.2)), .object (fun k => by rw [hn, List.length_map])
      fun k i hi hi' => ?_⟩
    have hm := mem_of_mem_named (List.getElem_mem hi)
    have := ih _ hm fun d hd => h d (mem_numbersMembers.mpr ⟨_, hm, hd⟩)
    simp only [hn, List.getElem_map]
    simp only [g, dite_eq_left this]
    exact this.choose_spec

/-- **Every declaration can be satisfied** in which each number within the limits is rounded to some number. The
parser may even enforce its limits. This one cannot be run; `referenceParse` can. -/
theorem exists_parser_conforms {I : Type} (P : ParserDeclaration I)
    (hR : ∀ n d, P.limits.number n d → ∃ d', P.rounding d d') :
    ∃ parse : I → Outcome Content, Parser.Conforms P some parse ∧ Parser.Enforces P parse := by
  classical
  let Right (i : I) (v : Content) : Prop := ∃ cs c c', P.Says i cs c ∧ P.limits.Admits cs c ∧
    c.treat? P.treatment = some c' ∧ c'.Matches P.rounding v
  let parse (i : I) : Outcome Content :=
    if h : ∃ v, Right i v then .accepted h.choose else if P.IsJson i then .refused else .notJson
  have right : ∀ {i v}, parse i = .accepted v → Right i v := fun {i v} h => by
    simp only [parse] at h
    split at h
    · cases h; exact Exists.choose_spec ‹_›
    · split at h <;> cases h
  refine ⟨parse, ⟨fun {i cs c c'} hi hL ht => ?_, fun hi hd => ?_, fun hn hd => ?_, fun {i} hd hi => ?_⟩,
    fun hi hd => ?_⟩
  · have hnum := (numerals_denote hi.2).exists_mem.2
    obtain ⟨v, hv⟩ := c'.exists_matches fun d hd => by
      obtain ⟨n, hn, h⟩ := hnum d (Content.mem_numbers_of_treat? ht hd)
      exact hR n d (hL.number n hn d h)
    exact ⟨_, dite_eq_left (show ∃ v, Right i v from ⟨v, cs, c, c', hi, hL, ht, hv⟩)⟩
  · obtain ⟨cs, c, c', hi', -, ht, hv⟩ := right hd
    obtain ⟨rfl, rfl⟩ := hi.unique rfl hi'
    exact ⟨c', _, ht, rfl, hv⟩
  · obtain ⟨cs, c, c', hi, -⟩ := right hd
    exact (hn ⟨cs, c, hi⟩).elim
  · simp only [parse] at hd
    split at hd
    · cases hd
    · cases hd
  · obtain ⟨cs, c, c', hi', hL, -⟩ := right hd
    obtain ⟨rfl, rfl⟩ := (hi.resolve_right fun h => h.1 ⟨_, _, hi'⟩).unique rfl hi'
    exact hL

/-- **For data of every kind there is a generator that conforms**, in every encoding and with every treatment. If
it declares rounding, the numbers of the data have to be rounded to themselves, as binary64 numbers are
(`roundsToBinary64_self_iff`). -/
theorem exists_generator_conforms {D O : Type} (e : Encoding O) (view : D → Option Content) (t : Treatment)
    {R : Decimal → Decimal → Prop} (hR : ∀ d v, view d = some v → ∀ x ∈ v.numbers, R x x) :
    ∃ write : D → Option O, Generator.Conforms e view write t R := by
  classical
  let Right (d : D) (o : O) : Prop := ∃ cs v, e.encode cs = o ∧ JsonText Limits.none cs v ∧ view d = some v ∧
    v.treat? t = some v
  refine ⟨fun d => if h : ∃ o, Right d o then some h.choose else none, ⟨fun {d o} h => ?_, fun {d v} hv ht => ?_⟩⟩
  · split at h <;> cases h
    rename_i h
    obtain ⟨cs, v, he, hc, hv, ht⟩ := h.choose_spec
    exact ⟨cs, v, v, he, hc, hv, ht, (Content.Matches.refl (R := fun a b => a = b) (fun _ => rfl) v).mono_of_mem
      fun x hx _ h => h ▸ hR d v hv x hx⟩
  · obtain ⟨cs, hc⟩ := v.exists_jsonText Limits.none
    exact ⟨_, dite_eq_left (show ∃ o, Right d o from ⟨_, cs, v, rfl, hc, hv, ht⟩)⟩

/-! ## Rounding to binary64 -/

/-- Two parsers that round to binary64 agree. -/
theorem Parser.Conforms.agree_binary64 {I D₁ D₂ : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {parse₁ : I → Outcome D₁} {parse₂ : I → Outcome D₂}
    (h₁ : Parser.Conforms P view₁ parse₁) (h₂ : Parser.Conforms P view₂ parse₂)
    (hr : P.rounding = RoundsToBinary64) {i : I} (hi : P.IsJson i) {d₁ : D₁} {d₂ : D₂}
    (e₁ : parse₁ i = .accepted d₁) (e₂ : parse₂ i = .accepted d₂) :
    ∃ v₁ v₂, view₁ d₁ = some v₁ ∧ view₂ d₂ = some v₂ ∧ v₁.Matches (fun a b => a = b) v₂ :=
  h₁.agree h₂ (by rw [hr]; exact fun _ _ _ => RoundsToBinary64.unique) hi e₁ e₂

/-- **Data with binary64 numbers are read again exactly.** The generator may write any number that is rounded to the
number of the datum, for instance `0.1`. The numbers of the text are then within the range, and only its size has
to be assumed to be within the limits. -/
theorem roundTrip_binary64 {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write .strict RoundsToBinary64) (hp : Parser.Conforms P view₂ parse)
    (hr : P.rounding = RoundsToBinary64) (hn : P.limits.number = fun _ d => d.InBinary64Range)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hdepth : Limits.within P.limits.depth v.depth) (hstring : ∀ us ∈ v.strings, P.limits.string us)
    (hsize : ∀ cs, P.encoding.encode cs = o → Limits.within P.limits.size (utf8String cs).length) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches (fun a b => a = b) v' := by
  refine roundTrip_rounded (hr ▸ hw) hp (by rw [hr]; exact fun _ _ _ => RoundsToBinary64.unique) hd hv hdepth hstring
    fun cs he => ⟨hsize cs he, ?_⟩
  obtain ⟨cs', c, v', he', hc, -, -, hm⟩ := hw.writes hd
  cases Encoding.encode_inj (he.trans he'.symm)
  rw [hn]
  exact (forall_numerals_iff hc).mpr fun x hx => (hm.exists_of_mem_numbers hx).elim fun _ h => h.1

/-! ## From strings to bytes

A parser that takes a `String` is often used behind a decoder, and a generator that returns one in front of an
encoder. If they conform for strings, the two together conform for bytes. This is proved for bytes in a `ByteArray`
only (`Encoding.utf8Array`), the type of `String.fromUTF8?` and `String.toByteArray`, and not for lists of bytes
(`Encoding.utf8`). -/

theorem encode_string_iff {cs : List Char} {s : String} : Encoding.string.encode cs = s ↔ cs = s.toList :=
  ⟨fun h => h ▸ String.toList_ofList.symm, fun h => h ▸ String.ofList_toList⟩

theorem encode_utf8Array (cs : List Char) : Encoding.utf8Array.encode cs = (String.ofList cs).toByteArray := by
  refine ByteArray.ext (Array.toList_inj.mp ?_)
  have := utf8String_toList (String.ofList cs)
  rwa [String.toList_ofList] at this

/-- The declaration of a parser for strings, for bytes that are decoded before they are parsed. -/
def ParserDeclaration.onBytes (P : ParserDeclaration String) : ParserDeclaration ByteArray where
  encoding := .utf8Array
  ignoresMark := P.ignoresMark
  limits := P.limits
  treatment := P.treatment
  rounding := P.rounding
  readsAs b cs := ∃ s : String, s.toByteArray = b ∧ P.readsAs s cs
  extension b v := ∃ s : String, s.toByteArray = b ∧ P.extension s v

theorem ParserDeclaration.onBytes_says {P : ParserDeclaration String} (he : P.encoding = .string) {b : ByteArray}
    {cs : List Char} {c : Content} :
    P.onBytes.Says b cs c ↔ ∃ s : String, s.toByteArray = b ∧ P.Says s cs c := by
  simp only [ParserDeclaration.Says, onBytes, he, encode_utf8Array]
  constructor
  · rintro ⟨h | ⟨hm, h⟩, hc⟩
    · exact ⟨_, h, .inl rfl, hc⟩
    · exact ⟨_, h, .inr ⟨hm, rfl⟩, hc⟩
  · rintro ⟨s, rfl, rfl | ⟨hm, rfl⟩, hc⟩
    · exact ⟨.inl rfl, hc⟩
    · exact ⟨.inr ⟨hm, rfl⟩, hc⟩

/-- **A parser for strings conforms for bytes**, if they are decoded by `String.fromUTF8?` first. Bytes that cannot be
decoded are not a JSON text; they must not be accepted, and may be reported as not JSON. -/
theorem Parser.Conforms.onBytes {D : Type} {P : ParserDeclaration String} (he : P.encoding = .string)
    {view : D → Option Content} {parse : String → Outcome D} (h : Parser.Conforms P view parse)
    {read : ByteArray → Outcome D} (hs : ∀ s : String, read s.toByteArray = parse s)
    (hn : ∀ b, String.fromUTF8? b = none → ∀ d, read b ≠ .accepted d) : Parser.Conforms P.onBytes view read := by
  have isJson : ∀ {s : String}, P.IsJson s → P.onBytes.IsJson s.toByteArray := fun ⟨cs, c, hi⟩ =>
    ⟨cs, c, (ParserDeclaration.onBytes_says he).mpr ⟨_, rfl, hi⟩⟩
  refine ⟨fun hi hL ht => ?_, fun hi hd => ?_, fun {b d} hj hd => ?_, fun {b} hd hj => ?_⟩
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs]; exact h.accepts hi' hL ht
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h.returns hi' hd
  · cases hb : String.fromUTF8? b with
    | none => exact (hn b hb d hd).elim
    | some s =>
      obtain rfl := fromUTF8?_eq_some_iff.mp hb
      rw [hs] at hd
      exact (h.extends_ (fun hi => hj (isJson hi)) hd).imp
        (fun ⟨cs, c, hr, hc⟩ => ⟨cs, c, ⟨s, rfl, hr⟩, hc⟩) fun hx => ⟨s, rfl, hx⟩
  · obtain ⟨cs, c, hi⟩ := hj
    obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h.truthful hd ⟨cs, c, hi'⟩

/-- The limits that a parser enforces for strings it enforces for bytes. -/
theorem Parser.Enforces.onBytes {D : Type} {P : ParserDeclaration String} (he : P.encoding = .string)
    {parse : String → Outcome D} (h : Parser.Enforces P parse) {read : ByteArray → Outcome D}
    (hs : ∀ s : String, read s.toByteArray = parse s) : Parser.Enforces P.onBytes read := by
  intro b cs c d hi hd
  rcases hi with hi | ⟨hj, ⟨s, rfl, hr⟩, hc⟩
  · obtain ⟨s, rfl, hi'⟩ := (ParserDeclaration.onBytes_says he).mp hi
    rw [hs] at hd; exact h (.inl hi') hd
  · rw [hs] at hd
    exact h (.inr ⟨fun ⟨cs, c, hi⟩ => hj ⟨cs, c, (ParserDeclaration.onBytes_says he).mpr ⟨s, rfl, hi⟩⟩, hr, hc⟩) hd

/-- **A generator of strings conforms for bytes**, if it writes the bytes of the string. -/
theorem Generator.Conforms.onBytes {D : Type} {view : D → Option Content} {write : D → Option String}
    {t : Treatment} {R : Decimal → Decimal → Prop} (h : Generator.Conforms .string view write t R) :
    Generator.Conforms .utf8Array view (fun d => (write d).map String.toByteArray) t R where
  writes := fun hd => by
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨cs, c, v, rfl, h⟩ := h.writes hs
    exact ⟨cs, c, v, encode_utf8Array cs, h⟩
  total := fun hv ht => (h.total hv ht).imp' String.toByteArray fun _ h => by rw [h]; rfl

end JsonSpec
