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
