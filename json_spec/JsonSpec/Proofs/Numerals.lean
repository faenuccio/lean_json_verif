/-
# The function `numerals` finds the numbers of a text

For a JSON text that says `c`, the pieces that `numerals` returns are the numbers that `c` contains, as they are
written and in order (`numerals_denote`). It follows that the limits on numbers that the relations carry are
limits in the sense of `Limits` (`jsonTextWithin_iff`).

The proof follows the grammar. A value is *closed*: outside its strings, what stands after it is read as if
it stood alone. And the numbers of two pieces of text with a structural character or whitespace between them are
those of the first and then those of the second.
-/
module

public import JsonSpec.Related.Numerals
public import JsonSpec.Spec.Limits
public import JsonSpec.Proofs.Properties

@[expose] public section

namespace JsonSpec

/-! ## Pieces -/

/-- The numbers among the pieces of a text without strings. -/
def digitPieces (cs : List Char) : List (List Char) :=
  (numberPieces cs).filter (·.any (fun c => '0' ≤ c ∧ c ≤ '9'))

theorem numerals_eq (cs : List Char) : numerals cs = digitPieces (outsideStrings cs) := rfl

theorem numberPieces_ne_nil : ∀ cs : List Char, numberPieces cs ≠ []
  | [] => by simp [numberPieces]
  | c :: cs => by
    rw [numberPieces]
    split
    · split <;> simp
    · simp

theorem numberPieces_append_cons {s : Char} (hs : ¬ IsNumberChar s) (b : List Char) :
    ∀ a : List Char, numberPieces (a ++ s :: b) = numberPieces a ++ numberPieces b
  | [] => by simp [numberPieces, hs]
  | c :: a => by
    have ih := numberPieces_append_cons hs b a
    have hne := numberPieces_ne_nil a
    rw [List.cons_append, numberPieces, numberPieces, ih]
    split
    · cases h : numberPieces a with
      | nil => exact (hne h).elim
      | cons p ps => rfl
    · rfl

theorem digitPieces_append_cons {s : Char} (hs : ¬ IsNumberChar s) (a b : List Char) :
    digitPieces (a ++ s :: b) = digitPieces a ++ digitPieces b := by
  rw [digitPieces, numberPieces_append_cons hs, List.filter_append]; rfl

theorem digitPieces_nil : digitPieces [] = [] := rfl

/-- Between two texts stands at least one character, and none that occurs in numbers. -/
theorem digitPieces_append_separator {s : List Char} (hs : ∀ c ∈ s, ¬ IsNumberChar c) (hne : s ≠ [])
    (a b : List Char) : digitPieces (a ++ s ++ b) = digitPieces a ++ digitPieces b := by
  induction s generalizing a with
  | nil => exact (hne rfl).elim
  | cons c s ih =>
    rw [List.append_assoc, List.cons_append, digitPieces_append_cons (hs c (by simp))]
    by_cases h : s = []
    · subst h; rfl
    · have := ih (fun c hc => hs c (by simp [hc])) h []
      rw [List.nil_append, digitPieces_nil, List.nil_append] at this
      rw [this]

theorem digitPieces_separator_append {s : List Char} (hs : ∀ c ∈ s, ¬ IsNumberChar c) (b : List Char) :
    digitPieces (s ++ b) = digitPieces b := by
  by_cases h : s = []
  · subst h; rfl
  · exact digitPieces_append_separator hs h [] b

theorem digitPieces_append_separator_end {s : List Char} (hs : ∀ c ∈ s, ¬ IsNumberChar c) (a : List Char) :
    digitPieces (a ++ s) = digitPieces a := by
  by_cases h : s = []
  · subst h; rw [List.append_nil]
  · have := digitPieces_append_separator hs h a []
    rwa [List.append_nil, digitPieces_nil, List.append_nil] at this

theorem numberPieces_of_forall {cs : List Char} (h : ∀ c ∈ cs, IsNumberChar c) : numberPieces cs = [cs] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [numberPieces, ite_eq_left (h c (by simp)), ih fun c hc => h c (by simp [hc])]

/-! ## Outside strings -/

/-- What stands after `cs` is read as if it stood alone. -/
def Closed (cs : List Char) : Prop :=
  ∀ b, outsideStrings (cs ++ b) = outsideStrings cs ++ outsideStrings b

theorem Closed.append {a b : List Char} (ha : Closed a) (hb : Closed b) : Closed (a ++ b) := fun c => by
  rw [List.append_assoc, ha, ha, hb, List.append_assoc]

theorem outsideStrings_append {a : List Char} (h : ∀ c ∈ a, c ≠ '"') (b : List Char) :
    outsideStrings (a ++ b) = a ++ outsideStrings b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [List.cons_append, outsideStrings, ite_eq_right (h c (by simp)), ih fun c hc => h c (by simp [hc])]
    rfl

theorem outsideStrings_eq_self {a : List Char} (h : ∀ c ∈ a, c ≠ '"') : outsideStrings a = a := by
  have := outsideStrings_append h []
  simpa only [outsideStrings, List.append_nil] using this

theorem Closed.of_forall {a : List Char} (h : ∀ c ∈ a, c ≠ '"') : Closed a := fun b => by
  rw [outsideStrings_append h, outsideStrings_eq_self h]

theorem afterQuote_cons {c : Char} (h : c ≠ '\\') (h' : c ≠ '"') (cs : List Char) :
    afterQuote (c :: cs) = afterQuote cs := by
  rw [afterQuote, ite_eq_right h']
  rintro _ _ rfl; exact (h rfl).elim

theorem IsHexDig.not_special {c : Char} (h : IsHexDig c) : c ≠ '\\' ∧ c ≠ '"' := by
  constructor <;> rintro rfl <;> exact absurd h (by decide)

theorem CharText.afterQuote {cs : List Char} {us : List UInt16} (h : CharText cs us) (b : List Char) :
    afterQuote (cs ++ b) = JsonSpec.afterQuote b := by
  cases h with
  | unescaped h => exact afterQuote_cons h.2.2 h.2.1 b
  | escape h => rfl
  | unicode h =>
    obtain ⟨x, y, z, w, rfl, hx, hy, hz, hw, -⟩ := h
    change JsonSpec.afterQuote (x :: y :: z :: w :: b) = _
    rw [afterQuote_cons hx.not_special.1 hx.not_special.2, afterQuote_cons hy.not_special.1 hy.not_special.2,
      afterQuote_cons hz.not_special.1 hz.not_special.2, afterQuote_cons hw.not_special.1 hw.not_special.2]

theorem CharsText.afterQuote {cs : List Char} {us : List UInt16} (h : CharsText cs us) (b : List Char) :
    afterQuote (cs ++ b) = JsonSpec.afterQuote b := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.append_assoc, h.afterQuote, ih]

theorem StringText.outsideStrings {cs : List Char} {us : List UInt16} (h : StringText cs us) (b : List Char) :
    outsideStrings (cs ++ b) = '"' :: JsonSpec.outsideStrings b := by
  obtain ⟨body, rfl, h⟩ := h
  rw [List.cons_append, List.cons_append, JsonSpec.outsideStrings, ite_eq_left rfl, List.append_assoc,
    h.afterQuote]
  rfl

theorem StringText.outsideStrings_self {cs : List Char} {us : List UInt16} (h : StringText cs us) :
    JsonSpec.outsideStrings cs = ['"'] := by
  have := h.outsideStrings []
  rwa [List.append_nil] at this

theorem StringText.closed {cs : List Char} {us : List UInt16} (h : StringText cs us) : Closed cs := fun b => by
  rw [h.outsideStrings, h.outsideStrings_self]; rfl

/-! ## Separators -/

theorem IsWs.not_special {c : Char} (h : IsWs c) : ¬ IsNumberChar c ∧ c ≠ '"' := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- A structural character with the whitespace around it. -/
theorem Structural.separator {c : Char} {s : List Char} (h : Structural c s) (hc : ¬ IsNumberChar c)
    (hq : c ≠ '"') : s ≠ [] ∧ (∀ c ∈ s, ¬ IsNumberChar c) ∧ ∀ c ∈ s, c ≠ '"' := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := h
  refine ⟨by simp, fun x hx => ?_, fun x hx => ?_⟩ <;>
    rcases List.mem_append.mp hx with hx | hx
  · exact (hw x hx).not_special.1
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact (hw' x hx).not_special.1
  · exact (hw x hx).not_special.2
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hq
    · exact (hw' x hx).not_special.2

/-- The numbers of two closed texts with a separator between them. -/
theorem numerals_append_separator {a s b : List Char} (ha : Closed a) (hne : s ≠ [])
    (hs : ∀ c ∈ s, ¬ IsNumberChar c) (hq : ∀ c ∈ s, c ≠ '"') :
    numerals (a ++ s ++ b) = numerals a ++ numerals b := by
  rw [numerals_eq, List.append_assoc, ha, outsideStrings_append hq, ← List.append_assoc,
    digitPieces_append_separator hs hne]
  rfl

theorem numerals_separator_append {s b : List Char} (hs : ∀ c ∈ s, ¬ IsNumberChar c) (hq : ∀ c ∈ s, c ≠ '"') :
    numerals (s ++ b) = numerals b := by
  rw [numerals_eq, outsideStrings_append hq, digitPieces_separator_append hs]; rfl

theorem numerals_append_separator_end {a s : List Char} (ha : Closed a) (hs : ∀ c ∈ s, ¬ IsNumberChar c)
    (hq : ∀ c ∈ s, c ≠ '"') : numerals (a ++ s) = numerals a := by
  rw [numerals_eq, ha, outsideStrings_eq_self hq, digitPieces_append_separator_end hs]; rfl

/-! ## Numbers -/

theorem isDigit_of_isDigit19 {c : Char} (h : IsDigit19 c) : IsDigit c := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsDigit, IsDigit19, le, Char.reduceToNat] at *
  omega

theorem IsNumberChar.ne_quote {c : Char} (h : IsNumberChar c) : c ≠ '"' := by
  rintro rfl; exact absurd h (by decide)

theorem IntText.digits {cs : List Char} (h : IntText cs) : cs ≠ [] ∧ ∀ c ∈ cs, IsDigit c := by
  cases h with
  | zero => exact ⟨by simp, by simp [IsDigit]⟩
  | nonzero hd hds =>
    exact ⟨by simp, fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isDigit_of_isDigit19 hd
      · exact hds c hc⟩

theorem ExpText.numberChars {cs : List Char} {x : Int} (h : ExpText cs x) : ∀ c ∈ cs, IsNumberChar c := by
  have he : ∀ {e : Char}, e = 'e' ∨ e = 'E' → IsNumberChar e := by rintro _ (rfl | rfl) <;> decide
  cases h with
  | plain h _ hds =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact he h
    · exact .inl (hds c hc)
  | plus h _ hds | minus h _ hds =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact he h
    · rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact .inl (hds c hc)

theorem NumberText.numberChars {L : NumberLimits} {cs : List Char} {d : Decimal} (h : NumberText L cs d) :
    (∀ c ∈ cs, IsNumberChar c) ∧ ∃ c ∈ cs, IsDigit c := by
  cases h with
  | mk neg int fracPart frac expPart exp d hint hfrac hexp _ _ _ =>
    obtain ⟨hne, hd⟩ := hint.digits
    constructor
    · intro c hc
      simp only [List.mem_append] at hc
      rcases hc with ((hc | hc) | hc) | hc
      · cases neg with
        | false => cases hc
        | true => cases List.mem_singleton.mp hc; decide
      · exact .inl (hd c hc)
      · rcases hfrac with ⟨rfl, -⟩ | ⟨rfl, -, hds⟩
        · cases hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · decide
          · exact .inl (hds c hc)
      · rcases hexp with ⟨rfl, -⟩ | h
        · cases hc
        · exact h.numberChars c hc
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨c, by simp [hc], hd c hc⟩

theorem NumberText.closed {L : NumberLimits} {cs : List Char} {d : Decimal} (h : NumberText L cs d) : Closed cs :=
  .of_forall fun c hc => (h.numberChars.1 c hc).ne_quote

theorem NumberText.numerals {L : NumberLimits} {cs : List Char} {d : Decimal} (h : NumberText L cs d) :
    numerals cs = [cs] := by
  obtain ⟨h₁, c, hc, hd⟩ := h.numberChars
  rw [numerals_eq, outsideStrings_eq_self fun c hc => (h₁ c hc).ne_quote, digitPieces,
    numberPieces_of_forall h₁]
  have : cs.any (fun c => '0' ≤ c ∧ c ≤ '9') = true := List.any_eq_true.mpr ⟨c, hc, decide_eq_true hd⟩
  simp only [List.filter, this]

/-- A number is within no limits at all. -/
theorem NumberText.of_limits {L : NumberLimits} {cs : List Char} {d : Decimal} (h : NumberText L cs d) :
    NumberText NumberLimits.none cs d :=
  h.weaken (NumberLimits.weaker_none L)

/-- What a number denotes does not depend on the limits. -/
theorem NumberText.unique' {L L' : NumberLimits} {cs : List Char} {d d' : Decimal} (h : NumberText L cs d)
    (h' : NumberText L' cs d') : d = d' :=
  h.of_limits.unique h'.of_limits

/-! ## Along the grammar -/

/-- The pieces of text `ns` are numbers within the limits `L`, one for each of `ds`, and denote these in order. -/
inductive DenoteWithin (L : NumberLimits) : List (List Char) → List Decimal → Prop
  | nil : DenoteWithin L [] []
  | cons {n : List Char} {d : Decimal} {ns : List (List Char)} {ds : List Decimal} (h : NumberText L n d)
      (ih : DenoteWithin L ns ds) : DenoteWithin L (n :: ns) (d :: ds)

theorem DenoteWithin.denote {L : NumberLimits} {ns : List (List Char)} {ds : List Decimal}
    (h : DenoteWithin L ns ds) : Denote ns ds := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (Rfc8259.matches_number_iff.mpr h.of_limits) ih

theorem DenoteWithin.append {L : NumberLimits} {ns ns' : List (List Char)} {ds ds' : List Decimal}
    (h : DenoteWithin L ns ds) (h' : DenoteWithin L ns' ds') : DenoteWithin L (ns ++ ns') (ds ++ ds') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

theorem DenoteWithin.exists_of_mem {L : NumberLimits} {ns : List (List Char)} {ds : List Decimal}
    (h : DenoteWithin L ns ds) : ∀ n ∈ ns, ∃ d, NumberText L n d := by
  induction h with
  | nil => intro n hn; cases hn
  | cons h _ ih =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨_, h⟩
    · exact ih n hn

/-- What is shown for each production: it is closed, its numbers are those of what it says, and it is within
other limits too if all of them are. -/
structure Numbered (L : NumberLimits) (cs : List Char) (ds : List Decimal) (P : NumberLimits → Prop) : Prop where
  closed : Closed cs
  denote : DenoteWithin L (numerals cs) ds
  relimit : ∀ L', (∀ n ∈ numerals cs, ∃ d, NumberText L' n d) → P L'

/-- Two productions with a separator between them. -/
theorem Numbered.append {L : NumberLimits} {a s b : List Char} {ds ds' : List Decimal} {P Q R : NumberLimits → Prop}
    (ha : Numbered L a ds P) (hb : Numbered L b ds' Q) {c : Char} (hs : Structural c s)
    (hc : ¬ IsNumberChar c) (hq : c ≠ '"') (hR : ∀ L', P L' → Q L' → R L') :
    Numbered L (a ++ s ++ b) (ds ++ ds') R := by
  obtain ⟨hne, hs, hq⟩ := hs.separator hc hq
  have e := numerals_append_separator (b := b) ha.closed hne hs hq
  refine ⟨(ha.closed.append (.of_forall hq)).append hb.closed, e ▸ ha.denote.append hb.denote, fun L' h => ?_⟩
  rw [e] at h
  exact hR L' (ha.relimit L' fun n hn => h n (by simp [hn])) (hb.relimit L' fun n hn => h n (by simp [hn]))

/-- A production between two brackets. -/
theorem Numbered.bracket {L : NumberLimits} {b cs e : List Char} {ds : List Decimal} {P Q : NumberLimits → Prop}
    (h : Numbered L cs ds P) {o c : Char} (hb : Structural o b) (he : Structural c e)
    (ho : ¬ IsNumberChar o) (ho' : o ≠ '"') (hc : ¬ IsNumberChar c) (hc' : c ≠ '"')
    (hQ : ∀ L', P L' → Q L') : Numbered L (b ++ cs ++ e) ds Q := by
  obtain ⟨-, hb, hb'⟩ := hb.separator ho ho'
  obtain ⟨-, he, he'⟩ := he.separator hc hc'
  have hcl := (Closed.of_forall hb').append h.closed
  have e' : numerals (b ++ cs ++ e) = numerals cs := by
    rw [numerals_append_separator_end hcl he he', numerals_separator_append hb hb']
  exact ⟨hcl.append (.of_forall he'), e' ▸ h.denote, fun L' hn => hQ L' (h.relimit L' (e' ▸ hn))⟩

/-- A text without numbers and quotation marks. -/
theorem Numbered.of_nil {L : NumberLimits} {cs : List Char} {P : NumberLimits → Prop} (hq : ∀ c ∈ cs, c ≠ '"')
    (hn : numerals cs = []) (hP : ∀ L', P L') : Numbered L cs [] P :=
  ⟨.of_forall hq, hn ▸ .nil, fun L' _ => hP L'⟩

theorem Numbered.of_brackets {L : NumberLimits} {b e : List Char} {P : NumberLimits → Prop} {o c : Char}
    (hb : Structural o b) (he : Structural c e) (ho : ¬ IsNumberChar o) (ho' : o ≠ '"')
    (hc : ¬ IsNumberChar c) (hc' : c ≠ '"') (hP : ∀ L', P L') : Numbered L (b ++ e) [] P := by
  have := Numbered.bracket (L := L) (cs := []) (ds := []) (P := fun _ => True)
    (.of_nil (fun _ h => nomatch h) rfl fun _ => trivial) hb he ho ho' hc hc' fun L' _ => hP L'
  rwa [List.append_nil] at this

mutual

theorem ValueText.numbered {L : NumberLimits} : ∀ {cs : List Char} {c : Content}, ValueText L cs c →
    Numbered L cs c.numbers (fun L' => ValueText L' cs c)
  | _, _, .false_ => .of_nil (by decide) (by decide) fun _ => .false_
  | _, _, .null_ => .of_nil (by decide) (by decide) fun _ => .null_
  | _, _, .true_ => .of_nil (by decide) (by decide) fun _ => .true_
  | _, _, .object h =>
    have ih := ObjectText.numbered h
    ⟨ih.closed, ih.denote, fun L' hn => .object (ih.relimit L' hn)⟩
  | _, _, .array h =>
    have ih := ArrayText.numbered h
    ⟨ih.closed, ih.denote, fun L' hn => .array (ih.relimit L' hn)⟩
  | _, _, .number (d := d) h =>
    ⟨h.closed, h.numerals ▸ .cons h .nil, fun L' hn => by
      obtain ⟨d', h'⟩ := hn _ (by rw [h.numerals]; exact List.mem_singleton.mpr rfl)
      cases h.unique' h'
      exact .number h'⟩
  | _, _, .string h =>
    ⟨h.closed, by rw [numerals_eq, h.outsideStrings_self]; exact .nil, fun _ _ => .string h⟩

theorem ObjectText.numbered {L : NumberLimits} : ∀ {cs : List Char} {ms : List (List UInt16 × Content)},
    ObjectText L cs ms → Numbered L cs (Content.numbersMembers ms) (fun L' => ObjectText L' cs ms)
  | _, _, .empty hb he =>
    .of_brackets hb he (by decide) (by decide) (by decide) (by decide) fun _ => .empty hb he
  | _, _, .members hb h he =>
    (MembersText.numbered h).bracket hb he (by decide) (by decide) (by decide) (by decide)
      fun _ h => .members hb h he

theorem MembersText.numbered {L : NumberLimits} : ∀ {cs : List Char} {ms : List (List UInt16 × Content)},
    MembersText L cs ms → Numbered L cs (Content.numbersMembers ms) (fun L' => MembersText L' cs ms)
  | _, _, .single (m := (_, c)) h =>
    have ih := MemberText.numbered h
    ⟨ih.closed, by rw [Content.numbersMembers, Content.numbersMembers, List.append_nil]; exact ih.denote,
      fun L' hn => .single (ih.relimit L' hn)⟩
  | _, _, .cons (m := (_, _)) h hs ih =>
    (MemberText.numbered h).append (MembersText.numbered ih) hs (by decide) (by decide)
      fun _ h ih => .cons h hs ih

theorem MemberText.numbered {L : NumberLimits} : ∀ {cs : List Char} {m : List UInt16 × Content},
    MemberText L cs m → Numbered L cs m.2.numbers (fun L' => MemberText L' cs m)
  | _, _, .mk hk hs h =>
    have name : Numbered L _ [] (fun _ => True) :=
      ⟨hk.closed, by rw [numerals_eq, hk.outsideStrings_self]; exact .nil, fun _ _ => trivial⟩
    name.append (ValueText.numbered h) hs (by decide) (by decide) fun _ _ h => .mk hk hs h

theorem ArrayText.numbered {L : NumberLimits} : ∀ {cs : List Char} {es : List Content},
    ArrayText L cs es → Numbered L cs (Content.numbersElements es) (fun L' => ArrayText L' cs es)
  | _, _, .empty hb he =>
    .of_brackets hb he (by decide) (by decide) (by decide) (by decide) fun _ => .empty hb he
  | _, _, .elements hb h he =>
    (ElementsText.numbered h).bracket hb he (by decide) (by decide) (by decide) (by decide)
      fun _ h => .elements hb h he

theorem ElementsText.numbered {L : NumberLimits} : ∀ {cs : List Char} {es : List Content},
    ElementsText L cs es → Numbered L cs (Content.numbersElements es) (fun L' => ElementsText L' cs es)
  | _, _, .single h =>
    have ih := ValueText.numbered h
    ⟨ih.closed, by rw [Content.numbersElements, Content.numbersElements, List.append_nil]; exact ih.denote,
      fun L' hn => .single (ih.relimit L' hn)⟩
  | _, _, .cons h hs ih =>
    (ValueText.numbered h).append (ElementsText.numbered ih) hs (by decide) (by decide)
      fun _ h ih => .cons h hs ih

end

/-! ## Texts -/

theorem JsonTextWithin.numbered {L : NumberLimits} {cs : List Char} {c : Content} (h : JsonTextWithin L cs c) :
    DenoteWithin L (numerals cs) c.numbers ∧
      ∀ L', (∀ n ∈ numerals cs, ∃ d, NumberText L' n d) → JsonTextWithin L' cs c := by
  obtain ⟨w, body, w', hw, hw', rfl, h⟩ := h
  have ih := h.numbered
  have sep : ∀ {w}, Ws w → (∀ c ∈ w, ¬ IsNumberChar c) ∧ ∀ c ∈ w, c ≠ '"' := fun hw =>
    ⟨fun c hc => (hw c hc).not_special.1, fun c hc => (hw c hc).not_special.2⟩
  have e : numerals (w ++ body ++ w') = numerals body := by
    rw [numerals_append_separator_end ((Closed.of_forall (sep hw).2).append ih.closed) (sep hw').1 (sep hw').2,
      numerals_separator_append (sep hw).1 (sep hw).2]
  rw [e]
  exact ⟨ih.denote, fun L' hn => ⟨w, body, w', hw, hw', rfl, ih.relimit L' hn⟩⟩

theorem JsonTextWithin.numerals_denote {L : NumberLimits} {cs : List Char} {c : Content}
    (h : JsonTextWithin L cs c) : DenoteWithin L (numerals cs) c.numbers :=
  h.numbered.1

/-- **The function `numerals` finds the numbers of a text**: for a JSON text that says `c` these are exactly the
numbers that `c` contains, as they are written and in their order. -/
theorem numerals_denote {cs : List Char} {c : Content} (h : JsonText cs c) : Denote (numerals cs) c.numbers :=
  (jsonText_iff.mp h).numerals_denote.denote

/-! ## The limits that the relations carry -/

/-- A number text within limits is a number text whose parts respect them. -/
theorem numberText_within_iff {L : NumberLimits} {n : List Char} {d : Decimal} :
    NumberText L n d ↔ Rfc8259.Matches .number n d ∧ L.Admits n := by
  rw [Rfc8259.matches_number_iff]
  simp only [NumberLimits.Admits, NumberParts, Rfc8259.matches_int_iff, Rfc8259.matches_frac_iff,
    Rfc8259.matches_exp_iff]
  constructor
  · intro h
    refine ⟨h.of_limits, ?_⟩
    cases h with
    | mk neg int fracPart frac expPart exp _ hint hfrac hexp hfracLimit hexpLimit _ =>
      exact ⟨neg, int, frac, exp, ⟨fracPart, expPart, rfl, ⟨_, hint, rfl⟩,
        hfrac.imp id fun h => ⟨h.1, _, _, h, rfl⟩, hexp⟩, hfracLimit, hexpLimit⟩
  · rintro ⟨h, neg, int, frac, exp, ⟨fracPart, expPart, rfl, ⟨_, hint, _⟩, hfrac, hexp⟩, hfracLimit, hexpLimit⟩
    have hfrac : (fracPart = [] ∧ frac = []) ∨ FracText fracPart frac :=
      hfrac.imp id fun ⟨e, _, ds, h, _⟩ => by
        obtain rfl := (List.cons.inj (h.1.symm.trans e)).2
        exact h
    have h' := NumberText.ofParts (L := L) neg int fracPart frac expPart exp hint hfrac hexp hfracLimit hexpLimit
    exact h.unique' h' ▸ h'

/-- **The limits that the relations carry are limits of the specification.** A text is a JSON text within the
limits `L` in the sense of the relations exactly when it is a JSON text and is within the limits `L.toLimits`. -/
theorem jsonTextWithin_iff {L : NumberLimits} {cs : List Char} {c : Content} :
    JsonTextWithin L cs c ↔ JsonText cs c ∧ L.toLimits.Admits cs c := by
  constructor
  · intro h
    refine ⟨h.jsonText, fun _ h => (nomatch h), fun _ h => (nomatch h), fun n hn d _ => ?_, fun _ _ => trivial⟩
    obtain ⟨_, hd⟩ := h.numerals_denote.exists_of_mem n hn
    exact (numberText_within_iff.mp hd).2
  · rintro ⟨h, hL⟩
    have h := jsonText_iff.mp h
    refine h.numbered.2 L fun n hn => ?_
    obtain ⟨d, hd⟩ := h.numerals_denote.exists_of_mem n hn
    have hd := Rfc8259.matches_number_iff.mpr hd
    exact ⟨d, numberText_within_iff.mpr ⟨hd, hL.number n hn d hd⟩⟩

/-- The same for the value under a policy. -/
theorem hasValueWithin_iff {p : Policy} {L : NumberLimits} {cs : List Char} {v : Value} :
    HasValueWithin p L cs v ↔ ∃ c, JsonText cs c ∧ L.toLimits.Admits cs c ∧ c.value? p = some v := by
  simp only [HasValueWithin, jsonTextWithin_iff, and_assoc]

/-- Every content is said by a text within any limits on the way in which numbers are written: they can be written
without a fraction and without a positive exponent. -/
theorem Content.exists_jsonText_within (L : NumberLimits) (c : Content) :
    ∃ cs, JsonText cs c ∧ L.toLimits.Admits cs c :=
  (c.exists_jsonTextWithin L).imp fun _ => jsonTextWithin_iff.mp

theorem Denote.exists_mem {ns : List (List Char)} {ds : List Decimal} (h : Denote ns ds) :
    (∀ n ∈ ns, ∃ d ∈ ds, Rfc8259.Matches .number n d) ∧ ∀ d ∈ ds, ∃ n ∈ ns, Rfc8259.Matches .number n d := by
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | cons h _ ih =>
    exact ⟨List.forall_mem_cons.mpr ⟨⟨_, by simp, h⟩, fun n hn => (ih.1 n hn).imp fun _ => .imp_left (by simp [·])⟩,
      List.forall_mem_cons.mpr ⟨⟨_, by simp, h⟩, fun d hd => (ih.2 d hd).imp fun _ => .imp_left (by simp [·])⟩⟩

/-- A text denotes at most one number. -/
theorem Rfc8259.matches_number_unique {n : List Char} {d d' : Decimal} (h : Rfc8259.Matches .number n d)
    (h' : Rfc8259.Matches .number n d') : d = d' :=
  (Rfc8259.matches_number_iff.mp h).unique (Rfc8259.matches_number_iff.mp h')

/-- A limit that depends only on the numbers denoted, and not on how they are written, is one on the numbers of
the content. -/
theorem forall_numerals_iff {cs : List Char} {c : Content} (h : JsonText cs c) {Q : Decimal → Prop} :
    (∀ n ∈ numerals cs, ∀ d, Rfc8259.Matches .number n d → Q d) ↔ ∀ d ∈ c.numbers, Q d := by
  obtain ⟨h₁, h₂⟩ := (numerals_denote h).exists_mem
  constructor
  · intro hQ d hd
    obtain ⟨n, hn, h⟩ := h₂ d hd
    exact hQ n hn d h
  · intro hQ n hn d h
    obtain ⟨d', hd', h'⟩ := h₁ n hn
    exact Rfc8259.matches_number_unique h' h ▸ hQ d' hd'

end JsonSpec
