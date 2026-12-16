/-
# Parsers and generators: proofs

About the definitions of `JsonSpec.Spec.Treatment`, `JsonSpec.Spec.DeclaredLimits` and
`JsonSpec.Spec.Conformance`:

* a treatment made from a policy returns the value that the policy gives (`Content.treat?_ofPolicy`), and every
  treatment returns a content that the strict one does not refuse as it is (`Content.treat?_of_strict`);
* parsers with the same declaration agree (`Parser.Conforms.agree`), and without limits and extensions they
  accept the same inputs (`Parser.Conforms.accepted_iff`);
* the definitions can be satisfied (`referenceParse_conforms`, `exists_generator_conforms`). Programs that do
  not satisfy them are in `JsonSpec.Tests.Conformance`.
-/
module

public import JsonSpec.Checker.Conformance
public import JsonSpec.Proofs.Complete
public import JsonSpec.Proofs.Properties
public import JsonSpec.Proofs.Bytes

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

theorem Content.Matches.mono {R S : Decimal → Decimal → Prop} (hRS : ∀ d d', R d d' → S d d')
    {a b : Content} (h : a.Matches R b) : a.Matches S b := by
  induction h with
  | null => exact .null
  | bool b => exact .bool b
  | number h => exact .number (hRS _ _ h)
  | string us => exact .string us
  | array hlen _ ih => exact .array hlen ih
  | object hlen _ ih => exact .object hlen ih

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

/-! ## Contents that the strict treatment does not refuse -/

theorem Content.exists_contents {es : List Content}
    (h : ∀ e ∈ es, ∃ v : Value, e = v.content ∧ v.NamesDistinct) :
    ∃ vs, es = Value.contents vs ∧ ∀ v ∈ vs, v.NamesDistinct := by
  induction es with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons e es ih =>
    obtain ⟨v, rfl, hv⟩ := h e (by simp)
    obtain ⟨vs, rfl, hvs⟩ := ih fun e he => h e (by simp [he])
    exact ⟨v :: vs, rfl, List.forall_mem_cons.mpr ⟨hv, hvs⟩⟩

theorem Content.exists_memberContents {ms : List (List UInt16 × Content)}
    (h : ∀ m ∈ ms, ∃ (s : List Char) (v : Value), m = (utf16String s, v.content) ∧ v.NamesDistinct) :
    ∃ ms', ms = Value.memberContents ms' ∧ ∀ m ∈ ms', m.2.NamesDistinct := by
  induction ms with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons m ms ih =>
    obtain ⟨s, v, rfl, hv⟩ := h m (by simp)
    obtain ⟨ms', rfl, hms⟩ := ih fun m hm => h m (by simp [hm])
    exact ⟨(s, v) :: ms', rfl, List.forall_mem_cons.mpr ⟨hv, hms⟩⟩

theorem Content.mem_named {k : List UInt16} {c : Content} {ms : List (List UInt16 × Content)}
    (h : (k, c) ∈ ms) : c ∈ named k ms :=
  List.mem_map.mpr ⟨(k, c), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩

theorem Content.nodup_of_named {ms : List (List UInt16 × Content)}
    (h : ∀ k, (named k ms).length ≤ 1) : (names ms).Nodup := by
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun k => Nat.le_trans ?_ (h k)⟩
    · obtain ⟨⟨k, c⟩, hc, e⟩ := List.mem_map.mp hm
      obtain rfl : k = m.1 := e
      have := h m.1
      rw [named_cons, ite_eq_left rfl, List.length_cons] at this
      have := List.length_pos_of_mem (mem_named hc)
      omega
    · rw [named_cons]; split
      · exact Nat.le_succ _
      · exact Nat.le_refl _

/-- Reordering and rounding do not make a lone surrogate or a repeated name, nor remove one. -/
theorem Content.Matches.exists_value {R : Decimal → Decimal → Prop} {a b : Content} (h : a.Matches R b) :
    ∀ w : Value, b = w.content → w.NamesDistinct → ∃ v : Value, a = v.content ∧ v.NamesDistinct := by
  induction h with
  | null => exact fun _ _ _ => ⟨.null, rfl, .null⟩
  | bool b => exact fun _ _ _ => ⟨.bool b, rfl, .bool b⟩
  | number => exact fun _ _ _ => ⟨.number _, rfl, .number _⟩
  | string us => exact fun w e hw => ⟨w, e, hw⟩
  | @array es _ hlen _ ih =>
    intro w e hw
    cases w <;> simp only [Value.content] at e <;> cases e
    cases hw with
    | array hw =>
    have : ∀ e ∈ es, ∃ v : Value, e = v.content ∧ v.NamesDistinct := fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hi' := hlen ▸ hi
      obtain ⟨v, hv, e⟩ := Value.exists_of_mem_contents (List.getElem_mem hi')
      exact ih i hi hi' v e.symm (hw v hv)
    obtain ⟨vs, rfl, hvs⟩ := exists_contents this
    exact ⟨.array vs, rfl, .array hvs⟩
  | @object ms _ hlen _ ih =>
    intro w e hw
    cases w <;> simp only [Value.content] at e <;> cases e
    rename_i ws _
    cases hw with
    | object hnd hw =>
    have hone : ∀ k, (Content.named k (Value.memberContents ws)).length ≤ 1 := fun k => by
      by_cases hk : ∃ s, k = utf16String s
      · obtain ⟨s, rfl⟩ := hk
        rw [Value.named_memberContents hnd]
        cases Value.lookup ws s <;> simp
      · rw [Value.named_memberContents_other fun s e => hk ⟨s, e⟩]; exact Nat.zero_le _
    have : ∀ m ∈ ms, ∃ (s : List Char) (v : Value), m = (utf16String s, v.content) ∧ v.NamesDistinct := by
      rintro ⟨k, c⟩ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_named hm)
      have hi' := hlen k ▸ hi
      obtain ⟨m, hm, ek, e⟩ :=
        Value.exists_of_mem_memberContents (mem_of_mem_named (List.getElem_mem hi'))
      obtain ⟨v, hv, hd⟩ := ih k i hi hi' m.2 e.symm (hw m hm)
      exact ⟨m.1, v, by rw [hv, ek], hd⟩
    obtain ⟨ms', rfl, hms⟩ := exists_memberContents this
    refine ⟨.object ms', rfl, .object ?_ hms⟩
    have := nodup_of_named fun k => Nat.le_trans (Nat.le_of_eq (hlen k)) (hone k)
    rw [Value.memberContents_eq_map] at this
    exact (nodup_names_map _ (fun _ _ => utf16String_inj.mp) ms').mp this

theorem Content.treat?_strict_iff {c : Content} :
    c.treat? .strict ≠ none ↔ ∃ v : Value, c = v.content ∧ v.NamesDistinct := by
  constructor
  · intro h
    have e := c.treat?_ofPolicy .strict
    cases hv : c.value? .strict with
    | none => rw [hv] at e; exact (h e).elim
    | some v => exact ⟨v, Content.value?_strict_iff.mp hv⟩
  · rintro ⟨v, rfl, hv⟩ h
    exact nomatch (hv.treat?_content .strict).symm.trans h

/-! ## What conformance entails -/

/-- **Parsers with the same declaration agree.** If both accept an input that is a JSON text, their results mean
the same, up to the order of members with different names. Rounding has to be determined by the number. That
both accept it is certain within the limits (`Parser.Conforms.accepts`). -/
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

/-- What both theorems about writing and reading rest upon: the text that is written says a content `c` that
matches the datum, and this is what the parser returns, rounded. -/
theorem Generator.Conforms.read {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    {R : Decimal → Decimal → Prop} (hw : Generator.Conforms P.encoding view₁ write R)
    (hp : Parser.Conforms P view₂ parse) {d : D₁} {o : I} {v : Content} (hd : write d = some o)
    (hv : view₁ d = some v) (hs : v.treat? .strict ≠ none)
    (hL : ∀ cs c, P.encoding o cs → JsonText Limits.none cs c → P.limits.Admits cs c) :
    ∃ (c : Content) (d' : D₂) (v' : Content), parse o = .accepted d' ∧ view₂ d' = some v' ∧ c.Matches R v ∧ c.Matches P.rounding v' := by
  obtain ⟨cs, c, v₀, he, hc, hv₀, hm⟩ := hw.writes hd
  cases hv.symm.trans hv₀
  obtain ⟨w, rfl, hwd⟩ := Content.treat?_strict_iff.mp hs
  have ht := Content.treat?_of_strict (Content.treat?_strict_iff.mpr (hm.exists_value w rfl hwd)) P.treatment
  have says : P.Says o cs c := ⟨.inl he, hc⟩
  obtain ⟨d', hd'⟩ := hp.accepts says (hL cs c he hc) ht
  obtain ⟨c', v', ht', hv', hm'⟩ := hp.returns says hd'
  cases ht.symm.trans ht'
  exact ⟨c, d', v', hd', hv', hm, hm'⟩

/-- **What is written is read again as the same datum**, up to the rounding of the parser. The conditions: the
datum has no lone surrogate and no repeated name, and the text that was written is within the limits of
the parser. The generator writes numbers exactly. Whatever the parser declares, extensions and treatment
included, does not matter. -/
theorem roundTrip {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write) (hp : Parser.Conforms P view₂ parse)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hs : v.treat? .strict ≠ none)
    (hL : ∀ cs c, P.encoding o cs → JsonText Limits.none cs c → P.limits.Admits cs c) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches P.rounding v' := by
  obtain ⟨c, d', v', hd', hv', hm, hm'⟩ := hw.read hp hd hv hs hL
  exact ⟨d', v', hd', hv', (hm.symm.trans hm').mono fun _ _ ⟨_, e, h⟩ => e ▸ h⟩

/-- The same for data with rounded numbers, if generator and parser round in the same way and the rounding is
determined by the number: the datum is read again exactly. -/
theorem roundTrip_rounded {D₁ D₂ I : Type} {P : ParserDeclaration I} {view₁ : D₁ → Option Content}
    {view₂ : D₂ → Option Content} {write : D₁ → Option I} {parse : I → Outcome D₂}
    (hw : Generator.Conforms P.encoding view₁ write P.rounding) (hp : Parser.Conforms P view₂ parse)
    (hr : ∀ d a b, P.rounding d a → P.rounding d b → a = b)
    {d : D₁} {o : I} {v : Content} (hd : write d = some o) (hv : view₁ d = some v)
    (hs : v.treat? .strict ≠ none)
    (hL : ∀ cs c, P.encoding o cs → JsonText Limits.none cs c → P.limits.Admits cs c) :
    ∃ d' v', parse o = .accepted d' ∧ view₂ d' = some v' ∧ v.Matches (fun a b => a = b) v' := by
  obtain ⟨c, d', v', hd', hv', hm, hm'⟩ := hw.read hp hd hv hs hL
  exact ⟨d', v', hd', hv', (hm.symm.trans hm').mono fun _ _ ⟨x, h, h'⟩ => hr x _ _ h h'⟩

/-- **Data that are read as values.** If the data of a conforming parser mean values with distinct names, and
its treatment is that of the policy `p`, then what it returns for a JSON text is the value that `p` gives to
the text. -/
theorem Parser.Conforms.value {D I : Type} {P : ParserDeclaration I} {toValue : D → Value}
    {parse : I → Outcome D} (h : Parser.Conforms P (fun d => some (toValue d).content) parse) {p : Policy}
    (hp : P.treatment = p.treatment) (hr : P.rounding = fun a b => a = b)
    (hn : ∀ d, (toValue d).NamesDistinct) {i : I} {cs : List Char} {c : Content} {d : D}
    (hi : P.Says i cs c) (hd : parse i = .accepted d) :
    ∃ v, HasValue p Limits.none cs v ∧ Value.Equiv v (toValue d) := by
  obtain ⟨c', w, ht, hw, hm⟩ := h.returns hi hd
  cases hw
  rw [hp, Content.treat?_ofPolicy] at ht
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ht
  rw [hr] at hm
  exact ⟨v, ⟨c, hi.2, hv⟩, (Value.content_matches_iff (Content.value?_namesDistinct hv) (hn d)).mp hm⟩

/-- Without limits and extensions, what is accepted is determined: the JSON texts that the treatment does not
refuse. -/
theorem Parser.Conforms.accepted_iff {I D : Type} {P : ParserDeclaration I} {view : D → Option Content}
    {parse : I → Outcome D} (h : Parser.Conforms P view parse) (hl : P.limits = {})
    (hx : P.extension = fun _ _ => False) {i : I} :
    (∃ d, parse i = .accepted d) ↔ ∃ cs c c', P.Says i cs c ∧ c.treat? P.treatment = some c' := by
  constructor
  · rintro ⟨d, hd⟩
    by_cases hi : P.IsJson i
    · obtain ⟨cs, c, hi⟩ := hi
      obtain ⟨c', _, ht, -⟩ := h.returns hi hd
      exact ⟨cs, c, c', hi, ht⟩
    · have := h.extends_ hi hd
      rw [hx] at this
      exact this.elim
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
theorem exists_says_iff_ignoringMark {P : ParserDeclaration (List UInt8)} (he : P.encoding = asUtf8)
    (hm : P.ignoresMark = true) {bs : List UInt8} {c : Content} :
    (∃ cs, P.Says bs cs c) ↔ JsonBytesIgnoringMark Limits.none bs c := by
  simp only [ParserDeclaration.Says, he, hm, asUtf8, true_and, JsonBytesIgnoringMark, JsonBytes,
    MarkedJsonBytes]
  constructor
  · rintro ⟨cs, rfl | rfl, h⟩
    · exact .inl ⟨cs, rfl, h⟩
    · exact .inr ⟨_, rfl, cs, rfl, h⟩
  · rintro (⟨cs, e, h⟩ | ⟨_, rfl, cs, rfl, h⟩)
    · exact ⟨cs, .inl e, h⟩
    · exact ⟨cs, .inr rfl, h⟩

/-- For bytes, without that, they are those of `JsonBytes`. -/
theorem exists_says_iff {P : ParserDeclaration (List UInt8)} (he : P.encoding = asUtf8)
    (hm : P.ignoresMark = false) {bs : List UInt8} {c : Content} :
    (∃ cs, P.Says bs cs c) ↔ JsonBytes Limits.none bs c := by
  simp [ParserDeclaration.Says, he, hm, asUtf8, JsonBytes]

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
  { encoding := asCharacters, limits := L, treatment := t }

theorem referenceDeclaration_says {L : DeclaredLimits} {t : Treatment} {i cs : List Char} {c : Content} :
    (referenceDeclaration L t).Says i cs c ↔ i = cs ∧ JsonText Limits.none cs c := by
  simp [ParserDeclaration.Says, asCharacters]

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
  { encoding := asUtf8, ignoresMark := mark, limits := L, treatment := t }

theorem referenceDeclarationBytes_says {L : DeclaredLimits} {t : Treatment} {mark : Bool} {bs : List UInt8}
    {cs : List Char} {c : Content} : (referenceDeclarationBytes L t mark).Says bs cs c ↔
      decodeUtf8 (if mark then dropMark bs else bs) = some cs ∧ JsonText Limits.none cs c := by
  simp only [ParserDeclaration.Says, asUtf8, decodeUtf8_iff]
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

/-- A generator can conform: there is one for contents, which refuses nothing. -/
theorem exists_generator_conforms :
    ∃ write : Content → Option (List Char), Generator.Conforms asCharacters some write :=
  ⟨fun c => some (c.exists_jsonText Limits.none).choose, {
    writes := by
      intro d o h
      cases h
      exact ⟨_, d, d, rfl, (d.exists_jsonText Limits.none).choose_spec, rfl, .refl (fun _ => rfl) d⟩
    total := fun _ _ => ⟨_, rfl⟩ }⟩

end JsonSpec
