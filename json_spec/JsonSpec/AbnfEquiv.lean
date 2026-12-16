/-
# The relations of `JsonSpec.Grammar` admit exactly the texts of the grammar of RFC 8259

`JsonSpec.Abnf` transcribes the grammar of RFC 8259 (Request for Comments 8259), written there in
Augmented Backus–Naur Form (ABNF, RFC 5234), as data. This file proves that the texts it generates
are those that the specification admits in liberal mode without limits:

  `isJsonText_iff_abnf : IsJsonText Limits.none cs ↔ Abnf.Matches (.rule .«JSON-text») cs`

The proof goes rule by rule, and the intermediate theorems state the correspondence for each:
`matches_ws`, `matches_number`, `matches_string`, `matches_value` and so on. For the rule `value`,
which is recursive, the passage from the ABNF to `ValueText` is by induction on the length of the
text, every value nested in an array or an object being shorter than it.
-/
module

public import JsonSpec.Abnf
public import JsonSpec.Complete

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
    {cs : List Char} :
    Matches (.rule r) cs ↔ ∃ w w', cs = w ++ c :: w' ∧ Ws w ∧ Ws w' := by
  have ht : [c].map Char.toNat = [n] := congrArg (fun k => [k]) hc
  simp only [matches_rule (r := r), hr, matches_concat, matches_ws, matches_text [n] [c] ht]
  constructor
  · rintro ⟨w, _, rfl, hw, _, w', rfl, rfl, hw'⟩
    exact ⟨w, w', rfl, hw, hw'⟩
  · rintro ⟨w, w', rfl, hw, hw'⟩
    exact ⟨w, _, rfl, hw, [c], w', rfl, rfl, hw'⟩

theorem matches_beginArray {cs : List Char} :
    Matches (.rule .«begin-array») cs ↔ ∃ w w', cs = w ++ '[' :: w' ∧ Ws w ∧ Ws w' :=
  matches_structural '[' rfl rfl

theorem matches_beginObject {cs : List Char} :
    Matches (.rule .«begin-object») cs ↔ ∃ w w', cs = w ++ '{' :: w' ∧ Ws w ∧ Ws w' :=
  matches_structural '{' rfl rfl

theorem matches_endArray {cs : List Char} :
    Matches (.rule .«end-array») cs ↔ ∃ w w', cs = w ++ ']' :: w' ∧ Ws w ∧ Ws w' :=
  matches_structural ']' rfl rfl

theorem matches_endObject {cs : List Char} :
    Matches (.rule .«end-object») cs ↔ ∃ w w', cs = w ++ '}' :: w' ∧ Ws w ∧ Ws w' :=
  matches_structural '}' rfl rfl

theorem matches_nameSeparator {cs : List Char} :
    Matches (.rule .«name-separator») cs ↔ ∃ w w', cs = w ++ ':' :: w' ∧ Ws w ∧ Ws w' :=
  matches_structural ':' rfl rfl

theorem matches_valueSeparator {cs : List Char} :
    Matches (.rule .«value-separator») cs ↔ ∃ w w', cs = w ++ ',' :: w' ∧ Ws w ∧ Ws w' :=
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
    Matches (.rule .number) cs ↔ ∃ d, NumberText Limits.none cs d := by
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

/-- The rule `char` generates an unescaped character, a two-character escape, or `\uXXXX`. -/
theorem matches_char {cs : List Char} :
    Matches (.rule .char) cs ↔ (∃ c, cs = [c] ∧ IsUnescaped c) ∨
      (∃ e c, cs = ['\\', e] ∧ SimpleEscape e c) ∨ ∃ n, UEscape cs n := by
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

/-- A sequence of `char`s that begins with a `\uXXXX` escape remains one without it. -/
theorem matches_many_char_drop {cs : List Char} {n : Nat}
    (h : Matches (.many (.rule .char)) cs) (hu : UEscape (cs.take 6) n) :
    Matches (.many (.rule .char)) (cs.drop 6) := by
  obtain ⟨a, b, c, d, hcs, -⟩ := hu
  cases h with
  | manyNil => cases hcs
  | manyCons hx hy =>
    rcases matches_char.mp hx with ⟨c', rfl, hc'⟩ | ⟨e, c', rfl, he⟩ | ⟨m, _, _, _, _, rfl, -⟩
    · exact absurd (List.cons.inj hcs).1 hc'.2.2
    · exact absurd (List.cons.inj (List.cons.inj hcs).2).1 he.ne_u
    · exact hy

/-- A sequence of `char`s denotes, in liberal mode, some sequence of scalar values. The induction
is on the length, since two escapes may form one surrogate pair. -/
theorem exists_charsText_of_matches : ∀ (n : Nat) {cs : List Char}, cs.length ≤ n →
    Matches (.many (.rule .char)) cs → ∃ t, CharsText .liberal cs t := by
  intro n
  induction n with
  | zero =>
    intro cs hn _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
    exact ⟨[], .nil⟩
  | succ n ih =>
    intro cs hn h
    cases h with
    | manyNil => exact ⟨[], .nil⟩
    | @manyCons _ x y hx hy =>
      rw [List.length_append] at hn
      rcases matches_char.mp hx with ⟨c, rfl, hc⟩ | ⟨e, c, rfl, he⟩ | ⟨m, hu⟩
      · obtain ⟨t, ht⟩ := ih (by simp only [List.length_singleton] at hn; omega) hy
        exact ⟨c :: t, .unescaped hc ht⟩
      · obtain ⟨t, ht⟩ := ih (by simp only [List.length_cons] at hn; omega) hy
        exact ⟨c :: t, .escape he ht⟩
      · have hx6 : x.length = 6 := by obtain ⟨_, _, _, _, rfl, -⟩ := hu; rfl
        obtain ⟨t, ht⟩ := ih (by omega) hy
        by_cases hhi : IsHighSurrogate m
        · by_cases hlow : StartsWithLowSurrogateEscape y
          · obtain ⟨lo, hlo, hu'⟩ := hlow
            obtain ⟨t', ht'⟩ := ih (by rw [List.length_drop]; omega)
              (matches_many_char_drop hy hu')
            have := CharsText.pair hu hu' hhi hlo ht'
            rw [List.append_assoc, List.take_append_drop] at this
            exact ⟨_, this⟩
          · exact ⟨'\uFFFD' :: t, .loneHigh rfl hu hhi hlow ht⟩
        · by_cases hlo : IsLowSurrogate m
          · exact ⟨'\uFFFD' :: t, .loneLow rfl hu hlo ht⟩
          · exact ⟨_, .unicode hu (not_isSurrogate hhi hlo) ht⟩

theorem matches_of_charsText {m : Mode} {cs t : List Char} (h : CharsText m cs t) :
    Matches (.many (.rule .char)) cs := by
  have uni {u : List Char} {n : Nat} (hu : UEscape u n) : Matches (.rule .char) u :=
    matches_char.mpr (.inr (.inr ⟨n, hu⟩))
  induction h with
  | nil => exact .manyNil
  | unescaped h _ ih => exact .manyCons (cs := [_]) (matches_char.mpr (.inl ⟨_, rfl, h⟩)) ih
  | escape h _ ih =>
    exact .manyCons (cs := ['\\', _]) (matches_char.mpr (.inr (.inl ⟨_, _, rfl, h⟩))) ih
  | unicode h _ _ ih => exact .manyCons (uni h) ih
  | pair h₁ h₂ _ _ _ ih =>
    rw [List.append_assoc]
    exact .manyCons (uni h₁) (.manyCons (uni h₂) ih)
  | loneHigh _ h _ _ _ ih => exact .manyCons (uni h) ih
  | loneLow _ h _ _ ih => exact .manyCons (uni h) ih

/-- The rule `string` generates the texts to which `StringText` assigns, in liberal mode, some
sequence of scalar values. -/
theorem matches_string {cs : List Char} :
    Matches (.rule .string) cs ↔ ∃ t, StringText .liberal cs t := by
  simp only [matches_rule (r := .string), definition, matches_concat, matches_quotationMark]
  constructor
  · rintro ⟨_, _, rfl, rfl, body, _, rfl, hb, rfl⟩
    obtain ⟨t, ht⟩ := exists_charsText_of_matches _ (Nat.le_refl _) hb
    exact ⟨t, body, rfl, ht⟩
  · rintro ⟨t, body, rfl, ht⟩
    exact ⟨['"'], _, rfl, rfl, body, ['"'], rfl, matches_of_charsText ht, rfl⟩

/-! ## §3 to §5: values, objects and arrays -/

theorem matches_value {cs : List Char} : Matches (.rule .value) cs ↔
    Matches (.rule .false) cs ∨ Matches (.rule .null) cs ∨ Matches (.rule .true) cs ∨
    Matches (.rule .object) cs ∨ Matches (.rule .array) cs ∨ Matches (.rule .number) cs ∨
    Matches (.rule .string) cs := by
  simp only [matches_rule (r := .value), definition, matches_alt]

theorem matches_member {cs : List Char} : Matches (.rule .member) cs ↔
    ∃ ks k w₁ w₂ body, cs = ks ++ w₁ ++ ':' :: w₂ ++ body ∧ StringText .liberal ks k ∧ Ws w₁ ∧
      Ws w₂ ∧ Matches (.rule .value) body := by
  simp only [matches_rule (r := .member), definition, matches_concat, matches_string,
    matches_nameSeparator]
  constructor
  · rintro ⟨ks, _, rfl, ⟨k, hk⟩, _, body, rfl, ⟨w₁, w₂, rfl, h₁, h₂⟩, hb⟩
    exact ⟨ks, k, w₁, w₂, body, by simp, hk, h₁, h₂, hb⟩
  · rintro ⟨ks, k, w₁, w₂, body, rfl, hk, h₁, h₂, hb⟩
    exact ⟨ks, _, by simp, ⟨k, hk⟩, w₁ ++ ':' :: w₂, body, rfl, ⟨w₁, w₂, rfl, h₁, h₂⟩, hb⟩

/-- An array or an object, `open [ first *( value-separator next ) ] close`. -/
theorem matches_bracketed {r left right item : Rule} {a b : Char}
    (hr : definition r = (Element.rule left ⬝ .opt (Element.rule item ⬝
      .many (Element.rule .«value-separator» ⬝ Element.rule item)) ⬝ Element.rule right))
    (hleft : ∀ {cs}, Matches (.rule left) cs ↔ ∃ w w', cs = w ++ a :: w' ∧ Ws w ∧ Ws w')
    (hright : ∀ {cs}, Matches (.rule right) cs ↔ ∃ w w', cs = w ++ b :: w' ∧ Ws w ∧ Ws w')
    {cs : List Char} :
    Matches (.rule r) cs ↔ ∃ w₁ w₂ inner w₃ w₄, cs = w₁ ++ a :: w₂ ++ inner ++ w₃ ++ b :: w₄ ∧
      Ws w₁ ∧ Ws w₂ ∧ Ws w₃ ∧ Ws w₄ ∧ (inner = [] ∨ ∃ x y, inner = x ++ y ∧
        Matches (.rule item) x ∧
        Matches (.many (Element.rule .«value-separator» ⬝ Element.rule item)) y) := by
  simp only [matches_rule (r := r), hr, matches_concat, matches_opt, hleft, hright]
  constructor
  · rintro ⟨_, _, rfl, ⟨w₁, w₂, rfl, h₁, h₂⟩, inner, _, rfl, hi, w₃, w₄, rfl, h₃, h₄⟩
    exact ⟨w₁, w₂, inner, w₃, w₄, by simp, h₁, h₂, h₃, h₄, hi⟩
  · rintro ⟨w₁, w₂, inner, w₃, w₄, rfl, h₁, h₂, h₃, h₄, hi⟩
    exact ⟨w₁ ++ a :: w₂, _, by simp, ⟨w₁, w₂, rfl, h₁, h₂⟩, inner, w₃ ++ b :: w₄, rfl, hi,
      w₃, w₄, rfl, h₃, h₄⟩

/-! ### From the ABNF to the relations -/

/-- The induction hypothesis of `exists_valueText_of_matches`: the texts of length less than `n`
generated by `value` are admitted by `ValueText`. -/
def ValueBelow (n : Nat) : Prop := ∀ cs : List Char, cs.length < n →
  Matches (.rule .value) cs → ∃ v, ValueText .liberal Limits.none cs v

theorem ValueBelow.elements {n : Nat} (ih : ValueBelow n) {x y : List Char}
    (hy : Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .value)) y)
    (hx : Matches (.rule .value) x) (hn : (x ++ y).length < n) :
    ∃ vs, ElementsText .liberal Limits.none (x ++ y) vs := by
  revert x
  refine many_induction (P := fun y => ∀ {x}, Matches (.rule .value) x → (x ++ y).length < n →
    ∃ vs, ElementsText .liberal Limits.none (x ++ y) vs) ?_ ?_ hy
  · intro x hx hn
    rw [List.append_nil] at hn ⊢
    obtain ⟨v, hv⟩ := ih x hn hx
    exact ⟨[v], .single hv⟩
  · intro s y' hs _ ihy x hx hn
    obtain ⟨_, x', rfl, hsep, hx'⟩ := matches_concat.mp hs
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := matches_valueSeparator.mp hsep
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨v, hv⟩ := ih x (by omega) hx
    obtain ⟨vs, hvs⟩ := ihy hx' (by rw [List.length_append]; omega)
    exact ⟨v :: vs, by simpa using ElementsText.cons hv h₁ h₂ hvs⟩

theorem ValueBelow.members {n : Nat} (ih : ValueBelow n) {x y : List Char}
    (hy : Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .member)) y)
    (hx : Matches (.rule .member) x) (hn : (x ++ y).length < n) :
    ∃ ms, MembersText .liberal Limits.none (x ++ y) ms := by
  revert x
  refine many_induction (P := fun y => ∀ {x}, Matches (.rule .member) x → (x ++ y).length < n →
    ∃ ms, MembersText .liberal Limits.none (x ++ y) ms) ?_ ?_ hy
  · intro x hx hn
    rw [List.append_nil] at hn ⊢
    obtain ⟨ks, k, w₁, w₂, body, rfl, hk, h₁, h₂, hb⟩ := matches_member.mp hx
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨v, hv⟩ := ih body (by omega) hb
    exact ⟨[(k, v)], .single hk h₁ h₂ hv⟩
  · intro s y' hs _ ihy x hx hn
    obtain ⟨_, x', rfl, hsep, hx'⟩ := matches_concat.mp hs
    obtain ⟨w₃, w₄, rfl, h₃, h₄⟩ := matches_valueSeparator.mp hsep
    obtain ⟨ks, k, w₁, w₂, body, rfl, hk, h₁, h₂, hb⟩ := matches_member.mp hx
    simp only [List.length_append, List.length_cons] at hn
    obtain ⟨v, hv⟩ := ih body (by omega) hb
    obtain ⟨ms, hms⟩ := ihy hx' (by rw [List.length_append]; omega)
    exact ⟨(k, v) :: ms, by simpa using MembersText.cons hk h₁ h₂ hv h₃ h₄ hms⟩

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
    · obtain ⟨w₁, w₂, inner, w₃, w₄, rfl, h₁, h₂, h₃, h₄, hi⟩ :=
        (matches_bracketed rfl matches_beginObject matches_endObject).mp h
      rcases hi with rfl | ⟨x, y, rfl, hx, hy⟩
      · exact ⟨.object [], by simpa using ValueText.objectEmpty h₁ h₂ h₃ h₄⟩
      · obtain ⟨ms, hms⟩ := ih.members hy hx
          (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        exact ⟨_, .object h₁ h₂ h₃ h₄ hms (select_selectLast ms)⟩
    · obtain ⟨w₁, w₂, inner, w₃, w₄, rfl, h₁, h₂, h₃, h₄, hi⟩ :=
        (matches_bracketed rfl matches_beginArray matches_endArray).mp h
      rcases hi with rfl | ⟨x, y, rfl, hx, hy⟩
      · exact ⟨.array [], by simpa using ValueText.arrayEmpty h₁ h₂ h₃ h₄⟩
      · obtain ⟨vs, hvs⟩ := ih.elements hy hx
          (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)
        exact ⟨_, .array h₁ h₂ h₃ h₄ hvs⟩
    · obtain ⟨d, hd⟩ := matches_number.mp h
      exact ⟨_, .number hd⟩
    · obtain ⟨t, ht⟩ := matches_string.mp h
      exact ⟨_, .string ht⟩

/-! ### From the relations to the ABNF -/

mutual

theorem matches_of_valueText {m : Mode} {L : Limits} : ∀ {cs : List Char} {v : Value},
    ValueText m L cs v → Matches (.rule .value) cs
  | _, _, .false_ => matches_value.mpr (.inl (matches_false.mpr rfl))
  | _, _, .null_ => matches_value.mpr (.inr (.inl (matches_null.mpr rfl)))
  | _, _, .true_ => matches_value.mpr (.inr (.inr (.inl (matches_true.mpr rfl))))
  | _, _, .number h => matches_value.mpr (.inr (.inr (.inr (.inr (.inr (.inl
      (matches_number.mpr ⟨_, h.weaken (Limits.weaker_none L)⟩)))))))
  | _, _, .string h => matches_value.mpr (.inr (.inr (.inr (.inr (.inr (.inr
      (matches_string.mpr ⟨_, h.weaken (Mode.le_liberal m)⟩)))))))
  | _, _, .arrayEmpty h₁ h₂ h₃ h₄ => matches_value.mpr (.inr (.inr (.inr (.inr (.inl
      ((matches_bracketed rfl matches_beginArray matches_endArray).mpr
        ⟨_, _, [], _, _, by simp, h₁, h₂, h₃, h₄, .inl rfl⟩))))))
  | _, _, .array h₁ h₂ h₃ h₄ h => matches_value.mpr (.inr (.inr (.inr (.inr (.inl
      ((matches_bracketed rfl matches_beginArray matches_endArray).mpr
        ⟨_, _, _, _, _, rfl, h₁, h₂, h₃, h₄, .inr (matches_of_elementsText h)⟩))))))
  | _, _, .objectEmpty h₁ h₂ h₃ h₄ => matches_value.mpr (.inr (.inr (.inr (.inl
      ((matches_bracketed rfl matches_beginObject matches_endObject).mpr
        ⟨_, _, [], _, _, by simp, h₁, h₂, h₃, h₄, .inl rfl⟩)))))
  | _, _, .object h₁ h₂ h₃ h₄ h _ => matches_value.mpr (.inr (.inr (.inr (.inl
      ((matches_bracketed rfl matches_beginObject matches_endObject).mpr
        ⟨_, _, _, _, _, rfl, h₁, h₂, h₃, h₄, .inr (matches_of_membersText h)⟩)))))

theorem matches_of_elementsText {m : Mode} {L : Limits} : ∀ {cs : List Char} {vs : List Value},
    ElementsText m L cs vs → ∃ x y, cs = x ++ y ∧ Matches (.rule .value) x ∧
      Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .value)) y
  | cs, _, .single h => ⟨cs, [], (List.append_nil cs).symm, matches_of_valueText h, .manyNil⟩
  | _, _, .cons h h₁ h₂ ih =>
    let ⟨x, y, e, hx, hy⟩ := matches_of_elementsText ih
    ⟨_, _, by rw [e]; simp only [List.append_assoc, List.cons_append],
      matches_of_valueText h,
      .manyCons (.concat (matches_valueSeparator.mpr ⟨_, _, rfl, h₁, h₂⟩) hx) hy⟩

theorem matches_of_membersText {m : Mode} {L : Limits} : ∀ {cs : List Char}
    {ms : List (List Char × Value)}, MembersText m L cs ms →
    ∃ x y, cs = x ++ y ∧ Matches (.rule .member) x ∧
      Matches (.many (Element.rule .«value-separator» ⬝ Element.rule .member)) y
  | _, _, .single hk h₁ h₂ h => ⟨_, [], (List.append_nil _).symm,
      matches_member.mpr ⟨_, _, _, _, _, rfl, hk.weaken (Mode.le_liberal m), h₁, h₂,
        matches_of_valueText h⟩, .manyNil⟩
  | _, _, .cons hk h₁ h₂ h h₃ h₄ ih =>
    let ⟨x, y, e, hx, hy⟩ := matches_of_membersText ih
    ⟨_, _, by rw [e]; simp only [List.append_assoc, List.cons_append],
      matches_member.mpr ⟨_, _, _, _, _, rfl, hk.weaken (Mode.le_liberal m), h₁, h₂,
        matches_of_valueText h⟩,
      .manyCons (.concat (matches_valueSeparator.mpr ⟨_, _, rfl, h₃, h₄⟩) hx) hy⟩

end

/-- The rule `value` generates the texts to which `ValueText` assigns, in liberal mode and without
limits, some value. -/
theorem matches_value_iff {cs : List Char} :
    Matches (.rule .value) cs ↔ ∃ v, ValueText .liberal Limits.none cs v :=
  ⟨exists_valueText_of_matches _ cs (Nat.lt_succ_self _), fun ⟨_, h⟩ => matches_of_valueText h⟩

end JsonSpec.Abnf

namespace JsonSpec

/-- **The texts admitted by the specification are those of the grammar of RFC 8259.** A text is a
JSON text in the sense of `IsJsonText` without limits exactly when it is derived from the rule
`JSON-text` of the grammar of the RFC, as transcribed in `JsonSpec.Abnf`. -/
theorem isJsonText_iff_abnf {cs : List Char} :
    IsJsonText Limits.none cs ↔ Abnf.Matches (.rule .«JSON-text») cs := by
  simp only [Abnf.matches_rule (r := .«JSON-text»), Abnf.definition, Abnf.matches_concat,
    Abnf.matches_ws, Abnf.matches_value_iff]
  constructor
  · rintro ⟨v, w₁, body, w₂, h₁, h₂, rfl, h⟩
    exact ⟨w₁, _, List.append_assoc .., h₁, body, w₂, rfl, ⟨v, h⟩, h₂⟩
  · rintro ⟨w₁, _, rfl, h₁, body, w₂, rfl, ⟨v, h⟩, h₂⟩
    exact ⟨v, w₁, body, w₂, h₁, h₂, (List.append_assoc ..).symm, h⟩

end JsonSpec
