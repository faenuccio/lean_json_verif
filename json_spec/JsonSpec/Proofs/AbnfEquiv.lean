/-
# The relations of `JsonSpec.Relations.Grammar` admit exactly the texts of the grammar of RFC 8259

`JsonSpec.Related.Abnf` transcribes the grammar of RFC 8259 (Request for Comments 8259), written there in
Augmented Backus–Naur Form (ABNF, RFC 5234), as data. This file proves that the texts it generates
are those that the relations admit without limits, from which `isJsonText_iff_abnf`
(`JsonSpec.Proofs.Rfc8259`) follows:

  `isJsonTextWithin_iff_abnf : IsJsonTextWithin NumberLimits.none cs ↔ Abnf.Matches (.rule .«JSON-text») cs`

The proof goes rule by rule, and the intermediate theorems state the correspondence for each:
`matches_ws`, `matches_number`, `matches_string`, `matches_value` and so on. For the rule `value`,
which is recursive, the passage from the ABNF to `ValueText` is by induction on the length of the
text, every value nested in an array or an object being shorter than it.
-/
module

public import JsonSpec.Related.Abnf
public import JsonSpec.Proofs.Complete

@[expose] public section

namespace JsonSpec.Abnf

open Element

/-! ## What each element matches -/

theorem matches_rule {r : Rule} {cs : List Char} :
    Matches (.rule r) cs ↔ Matches (definition r) cs :=
  ⟨fun | .rule h => h, .rule⟩

theorem matches_chars {codes : List Nat} {cs : List Char} :
    Matches (.chars codes) cs ↔ cs.map Char.toNat = codes :=
  ⟨fun | .chars h => h, .chars⟩

theorem matches_range {first last : Nat} {cs : List Char} :
    Matches (.range first last) cs ↔ ∃ c, cs = [c] ∧ first ≤ c.toNat ∧ c.toNat ≤ last :=
  ⟨fun | .range h₁ h₂ => ⟨_, rfl, h₁, h₂⟩, fun ⟨_, e, h₁, h₂⟩ => e ▸ .range h₁ h₂⟩

theorem matches_quoted {c : Char} {cs : List Char} :
    Matches (.quoted c) cs ↔ ∃ d, cs = [d] ∧ d.toLower = c.toLower :=
  ⟨fun | .quoted h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ .quoted h⟩

theorem matches_concat {a b : Element} {cs : List Char} :
    Matches (a ⬝ b) cs ↔ ∃ x y, cs = x ++ y ∧ Matches a x ∧ Matches b y :=
  ⟨fun | .concat h₁ h₂ => ⟨_, _, rfl, h₁, h₂⟩, fun ⟨_, _, e, h₁, h₂⟩ => e ▸ .concat h₁ h₂⟩

theorem matches_alt {a b : Element} {cs : List Char} :
    Matches (a // b) cs ↔ Matches a cs ∨ Matches b cs :=
  ⟨fun | .altLeft h => .inl h | .altRight h => .inr h, fun h => h.elim .altLeft .altRight⟩

theorem matches_opt {a : Element} {cs : List Char} :
    Matches (.opt a) cs ↔ cs = [] ∨ Matches a cs :=
  ⟨fun | .optNone => .inl rfl | .optSome h => .inr h, fun h => h.elim (· ▸ .optNone) .optSome⟩

theorem map_toNat_injective : ∀ {cs ds : List Char},
    cs.map Char.toNat = ds.map Char.toNat → cs = ds
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rw [Char.toNat_inj.mp h₁, map_toNat_injective h₂]

/-- The characters given by their codes are the text `ds`. -/
theorem matches_text (codes : List Nat) (ds : List Char) (h : ds.map Char.toNat = codes)
    {cs : List Char} : Matches (.chars codes) cs ↔ cs = ds := by
  subst h
  exact matches_chars.trans ⟨map_toNat_injective, fun e => e ▸ rfl⟩

/-- A repetition of an element that matches single characters matches the sequences of such
characters. -/
theorem matches_many_of_char {a : Element} {P : Char → Prop}
    (h : ∀ cs, Matches a cs ↔ ∃ c, cs = [c] ∧ P c) {cs : List Char} :
    Matches (.many a) cs ↔ ∀ c ∈ cs, P c := by
  constructor
  · intro hm
    generalize he : Element.many a = b at hm
    induction hm with
    | manyNil => exact fun _ hc => nomatch hc
    | manyCons h₁ _ _ ih =>
      cases he
      obtain ⟨c, rfl, hc⟩ := (h _).mp h₁
      exact List.forall_mem_cons.mpr ⟨hc, ih rfl⟩
    | _ => cases he
  · intro hm
    induction cs with
    | nil => exact .manyNil
    | cons c cs ih =>
      obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp hm
      exact .manyCons (cs := [c]) ((h _).mpr ⟨c, rfl, hc⟩) (ih hcs)

/-- Induction on a repetition, from its first element on. -/
theorem many_induction {a : Element} {P : List Char → Prop} (nil : P [])
    (cons : ∀ {x y}, Matches a x → Matches (.many a) y → P y → P (x ++ y)) {cs : List Char}
    (h : Matches (.many a) cs) : P cs := by
  generalize he : Element.many a = b at h
  induction h with
  | manyNil => exact nil
  | manyCons h₁ h₂ _ ih => cases he; exact cons h₁ h₂ (ih rfl)
  | _ => cases he

/-! ## §2: whitespace and the structural characters -/

theorem matches_ws {cs : List Char} : Matches (.rule .ws) cs ↔ Ws cs := by
  refine matches_rule.trans (matches_many_of_char fun cs => ?_)
  simp only [matches_alt, matches_text [0x20] [' '] rfl, matches_text [0x09] ['\t'] rfl,
    matches_text [0x0A] ['\n'] rfl, matches_text [0x0D] ['\x0d'] rfl, IsWs]
  constructor
  · rintro (h | h | h | h) <;> exact ⟨_, h, by simp⟩
  · rintro ⟨c, rfl, h⟩
    simpa using h

/-- The form `ws %xNN ws` of the six structural characters. -/
theorem matches_structural {r : Rule} {n : Nat} (c : Char)
    (hr : definition r = (Element.rule .ws ⬝ .chars [n] ⬝ Element.rule .ws)) (hc : c.toNat = n)
    {cs : List Char} : Matches (.rule r) cs ↔ Structural c cs := by
  have ht : [c].map Char.toNat = [n] := congrArg (fun k => [k]) hc
  simp only [matches_rule (r := r), hr, matches_concat, matches_ws, matches_text [n] [c] ht]
  constructor
  · rintro ⟨w, _, rfl, hw, _, w', rfl, rfl, hw'⟩
    exact ⟨w, w', rfl, hw, hw'⟩
  · rintro ⟨w, w', rfl, hw, hw'⟩
    exact ⟨w, _, rfl, hw, [c], w', rfl, rfl, hw'⟩

theorem matches_beginArray {cs : List Char} : Matches (.rule .«begin-array») cs ↔ BeginArray cs :=
  matches_structural '[' rfl rfl

theorem matches_beginObject {cs : List Char} : Matches (.rule .«begin-object») cs ↔ BeginObject cs :=
  matches_structural '{' rfl rfl

theorem matches_endArray {cs : List Char} : Matches (.rule .«end-array») cs ↔ EndArray cs :=
  matches_structural ']' rfl rfl

theorem matches_endObject {cs : List Char} : Matches (.rule .«end-object») cs ↔ EndObject cs :=
  matches_structural '}' rfl rfl

theorem matches_nameSeparator {cs : List Char} : Matches (.rule .«name-separator») cs ↔ NameSeparator cs :=
  matches_structural ':' rfl rfl

theorem matches_valueSeparator {cs : List Char} : Matches (.rule .«value-separator») cs ↔ ValueSeparator cs :=
  matches_structural ',' rfl rfl

/-! ## §3: the literal names -/

theorem matches_false {cs : List Char} :
    Matches (.rule .false) cs ↔ cs = ['f', 'a', 'l', 's', 'e'] :=
  matches_rule.trans (matches_text [0x66, 0x61, 0x6C, 0x73, 0x65] _ rfl)

theorem matches_null {cs : List Char} : Matches (.rule .null) cs ↔ cs = ['n', 'u', 'l', 'l'] :=
  matches_rule.trans (matches_text [0x6E, 0x75, 0x6C, 0x6C] _ rfl)

theorem matches_true {cs : List Char} : Matches (.rule .true) cs ↔ cs = ['t', 'r', 'u', 'e'] :=
  matches_rule.trans (matches_text [0x74, 0x72, 0x75, 0x65] _ rfl)

/-! ## §6: numbers -/

theorem matches_DIGIT {cs : List Char} :
    Matches (.rule .DIGIT) cs ↔ ∃ c, cs = [c] ∧ IsDigit c :=
  matches_rule.trans matches_range

theorem matches_digit19 {cs : List Char} :
    Matches (.rule .«digit1-9») cs ↔ ∃ c, cs = [c] ∧ IsDigit19 c :=
  matches_rule.trans matches_range

theorem matches_many_DIGIT {cs : List Char} :
    Matches (.many (.rule .DIGIT)) cs ↔ ∀ c ∈ cs, IsDigit c :=
  matches_many_of_char fun _ => matches_DIGIT

theorem matches_many1_DIGIT {cs : List Char} :
    Matches (many1 (.rule .DIGIT)) cs ↔ cs ≠ [] ∧ ∀ c ∈ cs, IsDigit c := by
  simp only [many1, matches_concat, matches_DIGIT, matches_many_DIGIT]
  constructor
  · rintro ⟨_, y, rfl, ⟨c, rfl, hc⟩, hy⟩
    exact ⟨List.cons_ne_nil _ _, List.forall_mem_cons.mpr ⟨hc, hy⟩⟩
  · rintro ⟨hne, h⟩
    cases cs with
    | nil => exact absurd rfl hne
    | cons c cs =>
      obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp h
      exact ⟨[c], cs, rfl, ⟨c, rfl, hc⟩, hcs⟩

theorem matches_minus {cs : List Char} : Matches (.rule .minus) cs ↔ cs = ['-'] :=
  matches_rule.trans (matches_text [0x2D] _ rfl)

theorem matches_plus {cs : List Char} : Matches (.rule .plus) cs ↔ cs = ['+'] :=
  matches_rule.trans (matches_text [0x2B] _ rfl)

theorem matches_zero {cs : List Char} : Matches (.rule .zero) cs ↔ cs = ['0'] :=
  matches_rule.trans (matches_text [0x30] _ rfl)

theorem matches_decimalPoint {cs : List Char} :
    Matches (.rule .«decimal-point») cs ↔ cs = ['.'] :=
  matches_rule.trans (matches_text [0x2E] _ rfl)

theorem matches_e {cs : List Char} :
    Matches (.rule .e) cs ↔ ∃ c, cs = [c] ∧ (c = 'e' ∨ c = 'E') := by
  simp only [matches_rule (r := .e), definition, matches_alt, matches_text [0x65] ['e'] rfl,
    matches_text [0x45] ['E'] rfl]
  constructor
  · rintro (h | h)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  · rintro ⟨c, rfl, rfl | rfl⟩
    · exact .inl rfl
    · exact .inr rfl

theorem matches_int {cs : List Char} : Matches (.rule .int) cs ↔ IntText cs := by
  simp only [matches_rule (r := .int), definition, matches_alt, matches_concat, matches_zero,
    matches_digit19, matches_many_DIGIT]
  constructor
  · rintro (rfl | ⟨_, ds, rfl, ⟨d, rfl, hd⟩, hds⟩)
    · exact .zero
    · exact .nonzero hd hds
  · intro h
    cases h with
    | zero => exact .inl rfl
    | nonzero hd hds => exact .inr ⟨[_], _, rfl, ⟨_, rfl, hd⟩, hds⟩

theorem matches_frac {cs : List Char} : Matches (.rule .frac) cs ↔ ∃ ds, FracText cs ds := by
  simp only [matches_rule (r := .frac), definition, matches_concat, matches_decimalPoint,
    matches_many1_DIGIT]
  constructor
  · rintro ⟨_, ds, rfl, rfl, hds⟩
    exact ⟨ds, rfl, hds⟩
  · rintro ⟨ds, rfl, hds⟩
    exact ⟨['.'], ds, rfl, rfl, hds⟩

theorem matches_exp {cs : List Char} : Matches (.rule .exp) cs ↔ ∃ x, ExpText cs x := by
  simp only [matches_rule (r := .exp), definition, matches_concat, matches_opt, matches_alt,
    matches_e, matches_minus, matches_plus, matches_many1_DIGIT]
  constructor
  · rintro ⟨_, _, rfl, ⟨c, rfl, hc⟩, _, ds, rfl, rfl | rfl | rfl, hne, hds⟩
    · exact ⟨_, .plain hc hne hds⟩
    · exact ⟨_, .minus hc hne hds⟩
    · exact ⟨_, .plus hc hne hds⟩
  · rintro ⟨x, h⟩
    cases h with
    | plain hc hne hds => exact ⟨[_], _, rfl, ⟨_, rfl, hc⟩, [], _, rfl, .inl rfl, hne, hds⟩
    | plus hc hne hds =>
      exact ⟨[_], _, rfl, ⟨_, rfl, hc⟩, ['+'], _, rfl, .inr (.inr rfl), hne, hds⟩
    | minus hc hne hds =>
      exact ⟨[_], _, rfl, ⟨_, rfl, hc⟩, ['-'], _, rfl, .inr (.inl rfl), hne, hds⟩

/-- The rule `number` generates the texts to which `NumberText` without limits assigns a
decimal. -/
theorem matches_number {cs : List Char} :
    Matches (.rule .number) cs ↔ ∃ d, NumberText NumberLimits.none cs d := by
  simp only [matches_rule (r := .number), definition, matches_concat, matches_opt, matches_minus,
    matches_int, matches_frac, matches_exp]
  constructor
  · rintro ⟨sign, _, rfl, hsign, int, _, rfl, hint, fracPart, expPart, rfl, hfrac, hexp⟩
    obtain ⟨neg, rfl⟩ : ∃ neg : Bool, sign = if neg then ['-'] else [] :=
      hsign.elim (fun h => ⟨.false, h⟩) (fun h => ⟨.true, h⟩)
    obtain ⟨frac, hfrac⟩ : ∃ ds, (fracPart = [] ∧ ds = []) ∨ FracText fracPart ds :=
      hfrac.elim (fun h => ⟨[], .inl ⟨h, rfl⟩⟩) (fun ⟨ds, h⟩ => ⟨ds, .inr h⟩)
    obtain ⟨x, hexp⟩ : ∃ x, (expPart = [] ∧ x = 0) ∨ ExpText expPart x :=
      hexp.elim (fun h => ⟨0, .inl ⟨h, rfl⟩⟩) (fun ⟨x, h⟩ => ⟨x, .inr h⟩)
    refine ⟨Decimal.ofParts neg int frac x, ?_⟩
    simp only [← List.append_assoc]
    exact .ofParts neg int fracPart frac expPart x hint hfrac hexp (Limits.within_none _)
      (fun _ => Limits.within_none _)
  · rintro ⟨d, h⟩
    cases h with
    | mk neg int fracPart frac expPart x _ hint hfrac hexp _ _ _ =>
      refine ⟨if neg then ['-'] else [], int ++ (fracPart ++ expPart),
        by simp only [List.append_assoc], by cases neg <;> simp, int, _, rfl, hint, fracPart,
        expPart, rfl, ?_, ?_⟩
      · exact hfrac.elim (fun h => .inl h.1) (fun h => .inr ⟨_, h⟩)
      · exact hexp.elim (fun h => .inl h.1) (fun h => .inr ⟨_, h⟩)

/-! ## §7: strings -/

theorem toNat_toLower (c : Char) :
    c.toLower.toNat = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat + 32 else c.toNat := by
  have hA : 'A'.val.toNat = 65 := rfl
  have hZ : 'Z'.val.toNat = 90 := rfl
  have hd : ('a'.val - 'A'.val).toNat = 32 := rfl
  simp only [Char.toLower, Char.toNat, ge_iff_le, UInt32.le_iff_toNat_le, hA, hZ]
  by_cases h : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90
  · rw [dite_eq_left h, ite_eq_left h, UInt32.toNat_add, hd]
    omega
  · rw [dite_eq_right h, ite_eq_right h]

theorem isHexDig_iff (c : Char) : IsHexDig c ↔
    IsDigit c ∨ c.toLower = 'a' ∨ c.toLower = 'b' ∨ c.toLower = 'c' ∨ c.toLower = 'd' ∨
      c.toLower = 'e' ∨ c.toLower = 'f' := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsHexDig, le, ← Char.toNat_inj, toNat_toLower, Char.reduceToNat]
  refine or_congr Iff.rfl ?_
  split <;> omega

theorem matches_HEXDIG {cs : List Char} :
    Matches (.rule .HEXDIG) cs ↔ ∃ c, cs = [c] ∧ IsHexDig c := by
  simp only [matches_rule (r := .HEXDIG), definition, matches_alt, matches_DIGIT, matches_quoted,
    isHexDig_iff, ← exists_or, ← and_or_left]
  rfl

theorem matches_escape {cs : List Char} : Matches (.rule .escape) cs ↔ cs = ['\\'] :=
  matches_rule.trans (matches_text [0x5C] _ rfl)

theorem matches_quotationMark {cs : List Char} :
    Matches (.rule .«quotation-mark») cs ↔ cs = ['"'] :=
  matches_rule.trans (matches_text [0x22] _ rfl)

theorem matches_unescaped {cs : List Char} :
    Matches (.rule .unescaped) cs ↔ ∃ c, cs = [c] ∧ IsUnescaped c := by
  simp only [matches_rule (r := .unescaped), definition, matches_alt, matches_range, ← exists_or,
    ← and_or_left]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  have h₁ : c ≠ '"' ↔ c.toNat ≠ 0x22 := not_congr (Char.toNat_inj (d := '"')).symm
  have h₂ : c ≠ '\\' ↔ c.toNat ≠ 0x5C := not_congr (Char.toNat_inj (d := '\\')).symm
  have h₃ : c.toNat ≤ 0x10FFFF := (toNat_range c).2
  rw [IsUnescaped, h₁, h₂]
  omega

/-- The rule `char` generates the texts to which `CharText` assigns code units. -/
theorem matches_char {cs : List Char} : Matches (.rule .char) cs ↔ ∃ us, CharText cs us := by
  have alternatives : (∃ us, CharText cs us) ↔ (∃ c, cs = [c] ∧ IsUnescaped c) ∨
      (∃ e c, cs = ['\\', e] ∧ SimpleEscape e c) ∨ ∃ n, UEscape cs n := by
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | unescaped h => exact .inl ⟨_, rfl, h⟩
      | escape h => exact .inr (.inl ⟨_, _, rfl, h⟩)
      | unicode h => exact .inr (.inr ⟨_, h⟩)
    · rintro (⟨_, rfl, h⟩ | ⟨_, _, rfl, h⟩ | ⟨_, h⟩)
      · exact ⟨_, .unescaped h⟩
      · exact ⟨_, .escape h⟩
      · exact ⟨_, .unicode h⟩
  rw [alternatives]
  simp only [matches_rule (r := .char), definition, four, matches_alt, matches_concat,
    matches_unescaped, matches_escape, matches_HEXDIG, matches_text [0x22] ['"'] rfl,
    matches_text [0x5C] ['\\'] rfl, matches_text [0x2F] ['/'] rfl, matches_text [0x62] ['b'] rfl,
    matches_text [0x66] ['f'] rfl, matches_text [0x6E] ['n'] rfl, matches_text [0x72] ['r'] rfl,
    matches_text [0x74] ['t'] rfl, matches_text [0x75] ['u'] rfl]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨_, _, rfl, rfl, h | h | h | h | h | h | h | h |
      ⟨_, _, rfl, rfl, _, _, rfl, ⟨a, rfl, ha⟩, _, _, rfl, ⟨b, rfl, hb⟩, _, _, rfl, ⟨c, rfl, hc⟩,
        d, rfl, hd⟩⟩
    iterate 8 exact .inl ⟨_, _, congrArg (['\\'] ++ ·) h, by simp [SimpleEscape]; rfl⟩
    exact .inr ⟨_, a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩
  · rintro (⟨e, c, rfl, h⟩ | ⟨n, a, b, c, d, rfl, ha, hb, hc, hd, -⟩)
    · refine ⟨['\\'], [e], rfl, rfl, ?_⟩
      rcases h with h | h | h | h | h | h | h | h <;> simp [h.1]
    · refine ⟨['\\'], _, rfl, rfl, ?_⟩
      iterate 8 right
      exact ⟨['u'], _, rfl, rfl, [a], _, rfl, ⟨a, rfl, ha⟩, [b], _, rfl, ⟨b, rfl, hb⟩,
        [c], [d], rfl, ⟨c, rfl, hc⟩, d, rfl, hd⟩

theorem matches_many_char {cs : List Char} :
    Matches (.many (.rule .char)) cs ↔ ∃ us, CharsText cs us := by
  constructor
  · refine many_induction (P := fun cs => ∃ us, CharsText cs us) ⟨[], .nil⟩ fun hx _ ih => ?_
    obtain ⟨us', ih⟩ := ih
    obtain ⟨us, h⟩ := matches_char.mp hx
    exact ⟨us ++ us', .cons h ih⟩
  · rintro ⟨us, h⟩
    induction h with
    | nil => exact .manyNil
    | cons h _ ih => exact .manyCons (matches_char.mpr ⟨_, h⟩) ih

/-- The rule `string` generates the texts to which `StringText` assigns code units. -/
theorem matches_string {cs : List Char} :
    Matches (.rule .string) cs ↔ ∃ us, StringText cs us := by
  simp only [matches_rule (r := .string), definition, matches_concat, matches_quotationMark,
    matches_many_char]
  constructor
  · rintro ⟨_, _, rfl, rfl, body, _, rfl, ⟨us, h⟩, rfl⟩
    exact ⟨us, body, rfl, h⟩
  · rintro ⟨us, body, rfl, h⟩
    exact ⟨['"'], _, rfl, rfl, body, ['"'], rfl, ⟨us, h⟩, rfl⟩

/-! ## §3 to §5: values, objects and arrays -/

theorem matches_value {cs : List Char} : Matches (.rule .value) cs ↔
    Matches (.rule .false) cs ∨ Matches (.rule .null) cs ∨ Matches (.rule .true) cs ∨
    Matches (.rule .object) cs ∨ Matches (.rule .array) cs ∨ Matches (.rule .number) cs ∨
    Matches (.rule .string) cs := by
  simp only [matches_rule (r := .value), definition, matches_alt]

theorem matches_member {cs : List Char} : Matches (.rule .member) cs ↔
    ∃ ks k s body, cs = ks ++ s ++ body ∧ StringText ks k ∧ NameSeparator s ∧
      Matches (.rule .value) body := by
  simp only [matches_rule (r := .member), definition, matches_concat, matches_string,
    matches_nameSeparator]
  constructor
  · rintro ⟨ks, _, rfl, ⟨k, hk⟩, s, body, rfl, hs, hb⟩
    exact ⟨ks, k, s, body, (List.append_assoc ..).symm, hk, hs, hb⟩
  · rintro ⟨ks, k, s, body, rfl, hk, hs, hb⟩
    exact ⟨ks, _, List.append_assoc .., ⟨k, hk⟩, s, body, rfl, hs, hb⟩

/-- An array or an object, `open [ first *( value-separator next ) ] close`. -/
theorem matches_bracketed {r left right item : Rule}
    (hr : definition r = (Element.rule left ⬝ .opt (Element.rule item ⬝
      .many (Element.rule .«value-separator» ⬝ Element.rule item)) ⬝ Element.rule right))
    {cs : List Char} :
    Matches (.rule r) cs ↔ ∃ b inner e, cs = b ++ inner ++ e ∧ Matches (.rule left) b ∧
      Matches (.rule right) e ∧ (inner = [] ∨ ∃ x y, inner = x ++ y ∧ Matches (.rule item) x ∧
        Matches (.many (Element.rule .«value-separator» ⬝ Element.rule item)) y) := by
  simp only [matches_rule (r := r), hr, matches_concat, matches_opt]
  constructor
  · rintro ⟨b, _, rfl, hb, inner, e, rfl, hi, he⟩
    exact ⟨b, inner, e, (List.append_assoc ..).symm, hb, he, hi⟩
  · rintro ⟨b, inner, e, rfl, hb, he, hi⟩
    exact ⟨b, _, List.append_assoc .., hb, inner, e, rfl, hi, he⟩

/-! ### From the ABNF to the relations -/

/-- The induction hypothesis of `exists_valueText_of_matches`: the texts of length less than `n`
generated by `value` are admitted by `ValueText`. -/
def ValueBelow (n : Nat) : Prop := ∀ cs : List Char, cs.length < n →
  Matches (.rule .value) cs → ∃ c, ValueText NumberLimits.none cs c

theorem ValueBelow.elements {n : Nat} (ih : ValueBelow n) {x y : List Char}
    (hy : Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .value)) y)
    (hx : Matches (.rule .value) x) (hn : (x ++ y).length < n) :
    ∃ es, ElementsText NumberLimits.none (x ++ y) es := by
  revert x
  refine many_induction (P := fun y => ∀ {x}, Matches (.rule .value) x → (x ++ y).length < n →
    ∃ es, ElementsText NumberLimits.none (x ++ y) es) ?_ ?_ hy
  · intro x hx hn
    rw [List.append_nil] at hn ⊢
    obtain ⟨c, hc⟩ := ih x hn hx
    exact ⟨[c], .single hc⟩
  · intro t y' ht _ ihy x hx hn
    obtain ⟨s, x', rfl, hs, hx'⟩ := matches_concat.mp ht
    simp only [List.length_append] at hn
    obtain ⟨c, hc⟩ := ih x (by omega) hx
    obtain ⟨es, hes⟩ := ihy hx' (by rw [List.length_append]; omega)
    exact ⟨c :: es, by simpa using ElementsText.cons hc (matches_valueSeparator.mp hs) hes⟩

theorem ValueBelow.member {n : Nat} (ih : ValueBelow n) {x : List Char}
    (hx : Matches (.rule .member) x) (hn : x.length < n) : ∃ m, MemberText NumberLimits.none x m := by
  obtain ⟨ks, k, s, body, rfl, hk, hs, hb⟩ := matches_member.mp hx
  simp only [List.length_append] at hn
  obtain ⟨c, hc⟩ := ih body (by omega) hb
  exact ⟨(k, c), .mk hk hs hc⟩

theorem ValueBelow.members {n : Nat} (ih : ValueBelow n) {x y : List Char}
    (hy : Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .member)) y)
    (hx : Matches (.rule .member) x) (hn : (x ++ y).length < n) :
    ∃ ms, MembersText NumberLimits.none (x ++ y) ms := by
  revert x
  refine many_induction (P := fun y => ∀ {x}, Matches (.rule .member) x → (x ++ y).length < n →
    ∃ ms, MembersText NumberLimits.none (x ++ y) ms) ?_ ?_ hy
  · intro x hx hn
    rw [List.append_nil] at hn ⊢
    obtain ⟨m, hm⟩ := ih.member hx hn
    exact ⟨[m], .single hm⟩
  · intro t y' ht _ ihy x hx hn
    obtain ⟨s, x', rfl, hs, hx'⟩ := matches_concat.mp ht
    simp only [List.length_append] at hn
    obtain ⟨m, hm⟩ := ih.member hx (by omega)
    obtain ⟨ms, hms⟩ := ihy hx' (by rw [List.length_append]; omega)
    exact ⟨m :: ms, by simpa using MembersText.cons hm (matches_valueSeparator.mp hs) hms⟩

theorem exists_valueText_of_matches : ∀ (n : Nat), ValueBelow n := by
  intro n
  induction n with
  | zero => exact fun _ hn => absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro cs hn h
    rcases matches_value.mp h with h | h | h | h | h | h | h
    · exact ⟨_, (matches_false.mp h).symm ▸ ValueText.false_⟩
    · exact ⟨_, (matches_null.mp h).symm ▸ ValueText.null_⟩
    · exact ⟨_, (matches_true.mp h).symm ▸ ValueText.true_⟩
    · obtain ⟨b, inner, e, rfl, hb, he, hi⟩ := (matches_bracketed rfl).mp h
      have hb := matches_beginObject.mp hb
      have he := matches_endObject.mp he
      rcases hi with rfl | ⟨x, y, rfl, hx, hy⟩
      · exact ⟨.object [], by simpa using ValueText.object (.empty hb he)⟩
      · obtain ⟨ms, hms⟩ := ih.members hy hx (by
          obtain ⟨_, _, rfl, -⟩ := hb
          simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        exact ⟨_, .object (.members hb hms he)⟩
    · obtain ⟨b, inner, e, rfl, hb, he, hi⟩ := (matches_bracketed rfl).mp h
      have hb := matches_beginArray.mp hb
      have he := matches_endArray.mp he
      rcases hi with rfl | ⟨x, y, rfl, hx, hy⟩
      · exact ⟨.array [], by simpa using ValueText.array (.empty hb he)⟩
      · obtain ⟨es, hes⟩ := ih.elements hy hx (by
          obtain ⟨_, _, rfl, -⟩ := hb
          simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        exact ⟨_, .array (.elements hb hes he)⟩
    · obtain ⟨d, hd⟩ := matches_number.mp h
      exact ⟨_, .number hd⟩
    · obtain ⟨us, hus⟩ := matches_string.mp h
      exact ⟨_, .string hus⟩

/-! ### From the relations to the ABNF -/

mutual

theorem matches_of_valueText {L : NumberLimits} : ∀ {cs : List Char} {c : Content},
    ValueText L cs c → Matches (.rule .value) cs
  | _, _, .false_ => matches_value.mpr (.inl (matches_false.mpr rfl))
  | _, _, .null_ => matches_value.mpr (.inr (.inl (matches_null.mpr rfl)))
  | _, _, .true_ => matches_value.mpr (.inr (.inr (.inl (matches_true.mpr rfl))))
  | _, _, .object h => matches_value.mpr (.inr (.inr (.inr (.inl (matches_of_objectText h)))))
  | _, _, .array h => matches_value.mpr (.inr (.inr (.inr (.inr (.inl (matches_of_arrayText h))))))
  | _, _, .number h => matches_value.mpr (.inr (.inr (.inr (.inr (.inr (.inl
      (matches_number.mpr ⟨_, h.weaken (NumberLimits.weaker_none L)⟩)))))))
  | _, _, .string h => matches_value.mpr (.inr (.inr (.inr (.inr (.inr (.inr
      (matches_string.mpr ⟨_, h⟩)))))))

theorem matches_of_objectText {L : NumberLimits} : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, ObjectText L cs ms → Matches (.rule .object) cs
  | _, _, .empty hb he => (matches_bracketed rfl).mpr
      ⟨_, [], _, by rw [List.append_nil], matches_beginObject.mpr hb, matches_endObject.mpr he,
        .inl rfl⟩
  | _, _, .members hb h he => (matches_bracketed rfl).mpr
      ⟨_, _, _, rfl, matches_beginObject.mpr hb, matches_endObject.mpr he,
        .inr (matches_of_membersText h)⟩

theorem matches_of_membersText {L : NumberLimits} : ∀ {cs : List Char}
    {ms : List (List UInt16 × Content)}, MembersText L cs ms →
    ∃ x y, cs = x ++ y ∧ Matches (.rule .member) x ∧
      Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .member)) y
  | _, _, .single h => ⟨_, [], (List.append_nil _).symm, matches_of_memberText h, .manyNil⟩
  | _, _, .cons h hs ih =>
    let ⟨_, _, e, hx, hy⟩ := matches_of_membersText ih
    ⟨_, _, by rw [e]; simp only [List.append_assoc], matches_of_memberText h,
      .manyCons (.concat (matches_valueSeparator.mpr hs) hx) hy⟩

theorem matches_of_memberText {L : NumberLimits} : ∀ {cs : List Char} {m : List UInt16 × Content},
    MemberText L cs m → Matches (.rule .member) cs
  | _, _, .mk hk hs h =>
    matches_member.mpr ⟨_, _, _, _, rfl, hk, hs, matches_of_valueText h⟩

theorem matches_of_arrayText {L : NumberLimits} : ∀ {cs : List Char} {es : List Content},
    ArrayText L cs es → Matches (.rule .array) cs
  | _, _, .empty hb he => (matches_bracketed rfl).mpr
      ⟨_, [], _, by rw [List.append_nil], matches_beginArray.mpr hb, matches_endArray.mpr he,
        .inl rfl⟩
  | _, _, .elements hb h he => (matches_bracketed rfl).mpr
      ⟨_, _, _, rfl, matches_beginArray.mpr hb, matches_endArray.mpr he,
        .inr (matches_of_elementsText h)⟩

theorem matches_of_elementsText {L : NumberLimits} : ∀ {cs : List Char} {es : List Content},
    ElementsText L cs es → ∃ x y, cs = x ++ y ∧ Matches (.rule .value) x ∧
      Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .value)) y
  | _, _, .single h => ⟨_, [], (List.append_nil _).symm, matches_of_valueText h, .manyNil⟩
  | _, _, .cons h hs ih =>
    let ⟨_, _, e, hx, hy⟩ := matches_of_elementsText ih
    ⟨_, _, by rw [e]; simp only [List.append_assoc], matches_of_valueText h,
      .manyCons (.concat (matches_valueSeparator.mpr hs) hx) hy⟩

end

/-- The rule `value` generates the texts to which `ValueText` assigns, without limits, a
content. -/
theorem matches_value_iff {cs : List Char} :
    Matches (.rule .value) cs ↔ ∃ c, ValueText NumberLimits.none cs c :=
  ⟨exists_valueText_of_matches _ cs (Nat.lt_succ_self _), fun ⟨_, h⟩ => matches_of_valueText h⟩

end JsonSpec.Abnf

namespace JsonSpec

/-- **The texts admitted by the specification are those of the grammar of RFC 8259.** A text is a
JSON text in the sense of `IsJsonTextWithin` without limits exactly when it is derived from the rule
`JSON-text` of the grammar of the RFC, as transcribed in `JsonSpec.Related.Abnf`. -/
theorem isJsonTextWithin_iff_abnf {cs : List Char} :
    IsJsonTextWithin NumberLimits.none cs ↔ Abnf.Matches (.rule .«JSON-text») cs := by
  simp only [Abnf.matches_rule (r := .«JSON-text»), Abnf.definition, Abnf.matches_concat,
    Abnf.matches_ws, Abnf.matches_value_iff]
  constructor
  · rintro ⟨v, w₁, body, w₂, h₁, h₂, rfl, h⟩
    exact ⟨w₁, _, List.append_assoc .., h₁, body, w₂, rfl, ⟨v, h⟩, h₂⟩
  · rintro ⟨w₁, _, rfl, h₁, body, w₂, rfl, ⟨v, h⟩, h₂⟩
    exact ⟨v, w₁, body, w₂, h₁, h₂, (List.append_assoc ..).symm, h⟩

end JsonSpec
