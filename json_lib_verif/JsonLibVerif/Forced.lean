/-
# The declared choices are the ones that the parsers make

`Doc.parse_conforms` says that `Doc.parseBytes` conforms to `Doc.declaration`. Could it conform to another declaration too, so that
the declared choices say less than they seem to? For options whose limits admit two short texts:

* `Doc.choices_forced`, `Json.choices_forced`: with another treatment of lone surrogates or repeated names, or another choice on
  the byte order mark, in the declaration, the parser does not conform to it.
* `Doc.limits_forced`, `Json.limits_forced`: if it conforms with other limits and enforces them, then they admit the same texts, of
  those that the treatment does not refuse. Conformance alone does not determine the limits, since a parser may always
  declare narrower ones (`JsonSpec.Parser.Conforms.narrow`).

The two go together only in this way: a parser that refuses lone surrogates can declare this as its treatment or, without a
treatment, as a limit on strings.
-/
module

public import JsonLibVerif.Conforms

public section

namespace JsonLib

open JsonSpec

/-- The limits of `o` admit `"\uD800"` and `{"a":"x","a":"y"}`. -/
structure ReadOptions.AdmitsShort (o : ReadOptions) : Prop where
  bytes : ∀ n, o.limits.maxBytes = some n → 17 ≤ n
  depth : o.limits.maxDepth ≠ some 0
  string : o.limits.maxStringLength ≠ some 0

namespace Forced

/-- The text `"\uD800"`. -/
def loneText : List Char := "\"\\uD800\"".toList
def loneContent : Content := .string [0xD800]
/-- The text `{"a":"x","a":"y"}`. -/
def twiceText : List Char := "{\"a\":\"x\",\"a\":\"y\"}".toList
def twiceContent : Content := .object [([97], .string [120]), ([97], .string [121])]

theorem lone_text : JsonText loneText loneContent := check_iff.1 rfl
theorem twice_text : JsonText twiceText twiceContent := check_iff.1 rfl

theorem admits {o : ReadOptions} (h : o.AdmitsShort) {T : List Char} {c : Content} (hs : (utf8String T).length ≤ 17)
    (hd : c.depth ≤ 1) (hn : numerals T = []) (hu : ∀ us ∈ c.strings, us.length ≤ 1) : o.limit.Admits T c where
  size m hm := by
    have := USize.le_size
    have hm : (match o.limits.maxBytes with | none => USize.size - 1 | some n => min n (USize.size - 1)) = m := Option.some.inj hm
    subst hm
    split
    · omega
    · next n hn => have := h.bytes n hn; omega
  depth m hm := by
    have hm : o.limits.maxDepth = some m := hm
    have : m ≠ 0 := fun h0 => h.depth (h0 ▸ hm)
    omega
  number n hm := by rw [hn] at hm; cases hm
  string us hm m h' := by
    have := hu us hm
    have : m ≠ 0 := fun h0 => h.string (h0 ▸ h')
    omega

/-- What one parser returns is right for both treatments. -/
theorem same {D : Type} {P : ParserDeclaration ByteArray} {view : D → Option Content} {parse : ByteArray → Outcome D}
    {m : Bool} {t : Treatment} (h : Parser.Conforms P view parse)
    (h' : Parser.Conforms { P with ignoresMark := m, treatment := t } view parse) {T : List Char} {c : Content}
    (hT : JsonText T c) (ha : P.limits.Admits T c) :
    (c.treat? P.treatment = none ∧ c.treat? t = none) ∨ ∃ c₁ c₂ w, c.treat? P.treatment = some c₁ ∧ c.treat? t = some c₂ ∧
      c₁.Matches P.rounding w ∧ c₂.Matches P.rounding w := by
  have s : P.Says (P.encoding.encode T) T c := ⟨.inl rfl, hT⟩
  have s' : { P with ignoresMark := m, treatment := t }.Says (P.encoding.encode T) T c := ⟨.inl rfl, hT⟩
  have right {d} (hd : parse (P.encoding.encode T) = .accepted d) : ∃ c₁ c₂ w, c.treat? P.treatment = some c₁ ∧
      c.treat? t = some c₂ ∧ c₁.Matches P.rounding w ∧ c₂.Matches P.rounding w := by
    obtain ⟨c₁, w, h1, hw, m1⟩ := h.returns s hd
    obtain ⟨c₂, w', h2, hw', m2⟩ := h'.returns s' hd
    cases hw.symm.trans hw'
    exact ⟨c₁, c₂, w, h1, h2, m1, m2⟩
  cases h1 : c.treat? P.treatment with
  | some c₁ => obtain ⟨d, hd⟩ := h.accepts s ha h1; exact .inr (h1 ▸ right hd)
  | none =>
    cases h2 : c.treat? t with
    | none => exact .inl ⟨rfl, rfl⟩
    | some c₂ =>
      obtain ⟨d, hd⟩ := h'.accepts s' ha h2
      obtain ⟨_, _, _, h3, _⟩ := right hd
      rw [h1] at h3; cases h3

/-- The two texts tell all treatments apart. -/
theorem treatment_eq {R : Decimal → Decimal → Prop} {t t' : Treatment}
    (h : ∀ c, c = loneContent ∨ c = twiceContent → (c.treat? t = none ∧ c.treat? t' = none) ∨
      ∃ c₁ c₂ w, c.treat? t = some c₁ ∧ c.treat? t' = some c₂ ∧ c₁.Matches R w ∧ c₂.Matches R w) : t' = t := by
  obtain ⟨l, n⟩ := t
  obtain ⟨l', n'⟩ := t'
  have hl := h _ (.inl rfl)
  have hn := h _ (.inr rfl)
  have e1 : l' = l := by
    rcases hl with ⟨h1, h2⟩ | ⟨c₁, c₂, w, h1, h2, m1, m2⟩
    · rcases l with _ | _ | _ <;> rcases l' with _ | _ | _ <;> first | rfl | (cases h1; done) | (cases h2; done)
    · rcases l with _ | _ | _ <;> rcases l' with _ | _ | _ <;> first
        | rfl
        | (cases h1; done)
        | (cases h2; done)
        | (have e := m1.trans m2.symm; cases h1; cases h2; cases e)
  subst e1
  congr 1
  rcases hn with ⟨h1, h2⟩ | ⟨c₁, c₂, w, h1, h2, m1, m2⟩
  · rcases n with _ | _ | _ | _ <;> rcases n' with _ | _ | _ | _ <;> rcases l' with _ | _ | _ <;>
      first | rfl | (cases h1; done) | (cases h2; done)
  · have e := m1.trans m2.symm
    rcases n with _ | _ | _ | _ <;> rcases n' with _ | _ | _ | _ <;> rcases l' with _ | _ | _ <;> first
      | rfl
      | (cases h1; done)
      | (cases h2; done)
      | (cases h1; cases h2; cases e with
        | object len _ => exact absurd (len [97]) (by decide))
      | (cases h1; cases h2; cases e with
        | object _ h => cases h [97] 0 (by decide) (by decide))

/-- Of two parsers that do the same, not only one ignores a byte order mark. -/
theorem mark {D : Type} {P Q : ParserDeclaration ByteArray} {view : D → Option Content} {parse : ByteArray → Outcome D}
    (hP : Parser.Conforms P view parse) (hQ : Parser.Conforms Q view parse) (eP : P.encoding = .utf8Array)
    (eQ : Q.encoding = .utf8Array) (mP : P.ignoresMark = true) (mQ : Q.ignoresMark = false) (hr : ∀ i cs, ¬ Q.readsAs i cs)
    (hx : ∀ i v, ¬ Q.extension i v) (ha : P.limits.Admits "\"\"".toList (.string [])) : False := by
  have hT : JsonText "\"\"".toList (.string []) := check_iff.1 rfl
  have ht : (Content.string []).treat? P.treatment = some (.string []) := by
    obtain ⟨l, n⟩ := P.treatment
    rcases l with _ | _ | _ <;> rfl
  obtain ⟨d, hd⟩ := hP.accepts (i := Encoding.utf8Array.encode ('\uFEFF' :: "\"\"".toList)) ⟨.inr ⟨mP, by rw [eP]⟩, hT⟩ ha ht
  refine (hQ.extends_ ?_ hd).elim (fun ⟨_, _, h, _⟩ => hr _ _ h) (hx _ _)
  rintro ⟨T, c, h | ⟨h, _⟩, hj⟩
  · rw [eQ] at h
    obtain rfl := Encoding.encode_inj h
    exact not_isJsonBytes_byteOrderMark_append (bs := utf8String "\"\"".toList)
      ⟨c, '\uFEFF' :: "\"\"".toList, by simp [utf8String, byteOrderMark], hj⟩
  · rw [mQ] at h; cases h

theorem choices {D : Type} {o : ReadOptions} (ho : o.AdmitsShort) {P : ParserDeclaration ByteArray} {view : D → Option Content}
    {parse : ByteArray → Outcome D} (hP : Parser.Conforms P view parse) (eP : P.encoding = .utf8Array) (eL : P.limits = o.limit)
    (hr : ∀ i cs, ¬ P.readsAs i cs) (hx : ∀ i v, ¬ P.extension i v) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { P with ignoresMark := m, treatment := t } view parse) : m = P.ignoresMark ∧ t = P.treatment := by
  have ha : P.limits.Admits "\"\"".toList (.string []) := eL ▸ admits ho (by decide) (by decide) (by decide) (by decide)
  constructor
  · cases m <;> cases hm : P.ignoresMark
    · rfl
    · exact (mark hP h eP eP hm rfl hr hx ha).elim
    · exact (mark h hP eP eP rfl hm hr hx ha).elim
    · rfl
  · refine treatment_eq (R := P.rounding) fun c hc => ?_
    rcases hc with rfl | rfl
    · exact same hP h lone_text (eL ▸ admits ho (by decide) (by decide) (by decide) (by decide))
    · exact same hP h twice_text (eL ▸ admits ho (by decide) (by decide) (by decide) (by decide))

theorem limits {D : Type} {P : ParserDeclaration ByteArray} {view : D → Option Content} {parse : ByteArray → Outcome D}
    (hP : Parser.Conforms P view parse) (eP : Parser.Enforces P parse) {L : JsonSpec.Limits}
    (hL : Parser.Conforms { P with limits := L } view parse) (eL : Parser.Enforces { P with limits := L } parse)
    {T : List Char} {c : Content} (hT : JsonText T c) (ht : (c.treat? P.treatment).isSome) :
    L.Admits T c ↔ P.limits.Admits T c := by
  obtain ⟨c', ht⟩ := Option.isSome_iff_exists.1 ht
  have s : P.Says (P.encoding.encode T) T c := ⟨.inl rfl, hT⟩
  have s' : { P with limits := L }.Says (P.encoding.encode T) T c := ⟨.inl rfl, hT⟩
  constructor
  · intro h; obtain ⟨_, hd⟩ := hL.accepts s' h ht; exact eP (.inl s) hd
  · intro h; obtain ⟨_, hd⟩ := hP.accepts s h ht; exact eL (.inl s') hd

end Forced

/-- **The declared choices of `Doc.parseBytes` are forced**: it does not conform to a declaration with others. -/
theorem Doc.choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { declaration o with ignoresMark := m, treatment := t } view (fun a => outcome (parseBytes a o))) :
    m = o.skipBom ∧ t = o.treatment :=
  Forced.choices ho (parse_conforms o) rfl rfl (fun _ _ => id) (fun _ _ => id) h

/-- **The declared limits of `Doc.parseBytes` are forced**, for what the treatment does not refuse, if they are enforced. -/
theorem Doc.limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { declaration o with limits := L } view (fun a => outcome (parseBytes a o)))
    (h' : Parser.Enforces { declaration o with limits := L } (fun a => outcome (parseBytes a o))) {T : List Char} {c : Content}
    (hT : JsonText T c) (ht : (c.treat? o.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c :=
  Forced.limits (parse_conforms o) (parse_enforces o) h h' hT ht

/-- The same for `Json.parseBytes`. -/
theorem Json.choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { declaration o with ignoresMark := m, treatment := t } (fun j => some j.value.content)
      (fun a => outcome (parseBytes a o))) : m = o.skipBom ∧ t = o.policy.treatment :=
  Forced.choices ho (parse_conforms o) rfl rfl (fun _ _ => id) (fun _ _ => id) h

theorem Json.limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { declaration o with limits := L } (fun j => some j.value.content) (fun a => outcome (parseBytes a o)))
    (h' : Parser.Enforces { declaration o with limits := L } (fun a => outcome (parseBytes a o))) {T : List Char} {c : Content}
    (hT : JsonText T c) (ht : (c.treat? o.policy.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c :=
  Forced.limits (parse_conforms o) (parse_enforces o) h h' hT ht

end JsonLib
