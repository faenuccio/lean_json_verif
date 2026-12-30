/-
# The annotated grammar and the relations say the same

`JsonSpec.Spec.Rfc8259` contains the grammar of RFC 8259 (Request for Comments 8259) with the meaning of every
rule beside it. This file proves:

* `jsonText_iff`: it gives every text the same content as the relation `JsonTextWithin` of
  `JsonSpec.Relations.Grammar` without limits, and the same for numbers and strings (`matches_number_iff`,
  `matches_string_iff`);
* `Rfc8259.erase_rule`: without the meanings it is, rule for rule, the plain transcription of the grammar in
  `JsonSpec.Related.Abnf`, and so the JSON texts are those of that grammar (`isJsonText_iff_abnf`).

**The proof.** `Reading a cs m` states by means of the relations that the text `cs` matches the element `a` with
the meaning `m`: for the name of a rule it is the relation for that rule, and for the other elements what
`Matches` says. The theorem `reading_definition` is the comparison of the two rule by rule: the right-hand side
of each rule reads as the relation for the rule does. From it follow both directions: one by induction on a proof of
`Matches`, the other by induction on the length of the text.
-/
module

public import JsonSpec.Spec.Rfc8259
public import JsonSpec.Proofs.AbnfEquiv

@[expose] public section

namespace JsonSpec.Rfc8259

open Rfc5234.Element Element

/-! ## The readings -/

/-- The text `cs` is a sequence of texts which are related by `R` to the elements of the list, in order. -/
def Repeated {α : Type} (R : List Char → α → Prop) : List Char → List α → Prop
  | cs, [] => cs = []
  | cs, x :: xs => ∃ y z, cs = y ++ z ∧ R y x ∧ Repeated R z xs

/-- What `Matches` says, with the relations of `JsonSpec.Relations` for the names of the rules. -/
def Reading {α : Type} : Element α → List Char → α → Prop
  | .rule .«JSON-text», cs, c => JsonTextWithin NumberLimits.none cs c
  | .rule .«begin-array», cs, _ => BeginArray cs
  | .rule .«begin-object», cs, _ => BeginObject cs
  | .rule .«end-array», cs, _ => EndArray cs
  | .rule .«end-object», cs, _ => EndObject cs
  | .rule .«name-separator», cs, _ => NameSeparator cs
  | .rule .«value-separator», cs, _ => ValueSeparator cs
  | .rule .ws, cs, _ => Ws cs
  | .rule .value, cs, c => ValueText NumberLimits.none cs c
  | .rule .false, cs, c => cs = ['f', 'a', 'l', 's', 'e'] ∧ c = .bool Bool.false
  | .rule .null, cs, c => cs = ['n', 'u', 'l', 'l'] ∧ c = .null
  | .rule .true, cs, c => cs = ['t', 'r', 'u', 'e'] ∧ c = .bool Bool.true
  | .rule .object, cs, ms => ObjectText NumberLimits.none cs ms
  | .rule .member, cs, m => MemberText NumberLimits.none cs m
  | .rule .array, cs, es => ArrayText NumberLimits.none cs es
  | .rule .number, cs, d => NumberText NumberLimits.none cs d
  | .rule .«decimal-point», cs, _ => cs = ['.']
  | .rule .«digit1-9», cs, n => ∃ c, cs = [c] ∧ IsDigit19 c ∧ n = digitVal c
  | .rule .e, cs, _ => ∃ c, cs = [c] ∧ (c = 'e' ∨ c = 'E')
  | .rule .exp, cs, x => ExpText cs x
  | .rule .frac, cs, q => ∃ ds, FracText cs ds ∧ q = (digitsVal ds : Rat) / (10 : Rat) ^ ds.length
  | .rule .int, cs, n => IntText cs ∧ n = digitsVal cs
  | .rule .minus, cs, s => cs = ['-'] ∧ s = -1
  | .rule .plus, cs, s => cs = ['+'] ∧ s = 1
  | .rule .zero, cs, n => cs = ['0'] ∧ n = 0
  | .rule .string, cs, us => StringText cs us
  | .rule .char, cs, us => CharText cs us
  | .rule .escape, cs, _ => cs = ['\\']
  | .rule .«quotation-mark», cs, _ => cs = ['"']
  | .rule .unescaped, cs, c => cs = [c] ∧ IsUnescaped c
  | .rule .DIGIT, cs, n => ∃ c, cs = [c] ∧ IsDigit c ∧ n = digitVal c
  | .rule .HEXDIG, cs, n => ∃ c, cs = [c] ∧ IsHexDig c ∧ n = hexVal c
  | .chars codes, cs, _ => cs.map Char.toNat = codes
  | .range first last, cs, c => cs = [c] ∧ first ≤ c.toNat ∧ c.toNat ≤ last
  | .quoted c, cs, _ => ∃ d, cs = [d] ∧ d.toLower = c.toLower
  | .concat a b, cs, m => ∃ y z, cs = y ++ z ∧ Reading a y m.1 ∧ Reading b z m.2
  | .alt a b, cs, m => Reading a cs m ∨ Reading b cs m
  | .many a, cs, ms => Repeated (Reading a) cs ms
  | .opt a, cs, m => (cs = [] ∧ m = none) ∨ ∃ x, Reading a cs x ∧ m = some x
  | .means a f, cs, m => ∃ x, Reading a cs x ∧ m = f x
  | .meansDecimal a f, cs, d => ∃ x, Reading a cs x ∧ d.toRat = f x

/-! ## Lemmas about texts, repetitions and digits -/

/-- The characters given by their codes are the text `ds`. -/
theorem map_toNat_iff (codes : List Nat) (ds : List Char) (h : ds.map Char.toNat = codes) {cs : List Char} :
    cs.map Char.toNat = codes ↔ cs = ds :=
  ⟨fun e => Abnf.map_toNat_injective (e.trans h.symm), fun e => e ▸ h⟩

/-- A repetition of something that concerns single characters concerns the sequences of them. -/
theorem repeated_of_char {α : Type} {R : List Char → α → Prop} {P : Char → Prop} {f : Char → α}
    (h : ∀ {cs x}, R cs x ↔ ∃ c, cs = [c] ∧ P c ∧ x = f c) {cs : List Char} {xs : List α} :
    Repeated R cs xs ↔ (∀ c ∈ cs, P c) ∧ xs = cs.map f := by
  induction xs generalizing cs with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨nofun, rfl⟩
    · rintro ⟨-, e⟩
      exact List.map_eq_nil_iff.mp e.symm
  | cons x xs ih =>
    constructor
    · rintro ⟨_, z, rfl, hx, hz⟩
      obtain ⟨c, rfl, hc, rfl⟩ := h.mp hx
      obtain ⟨hzs, rfl⟩ := ih.mp hz
      exact ⟨List.forall_mem_cons.mpr ⟨hc, hzs⟩, rfl⟩
    · rintro ⟨hcs, e⟩
      cases cs with
      | nil => nomatch e
      | cons c cs =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp hcs
        exact ⟨[c], cs, rfl, h.mpr ⟨c, rfl, hc, rfl⟩, ih.mpr ⟨hcs, rfl⟩⟩

theorem ofDigits_map (ds : List Char) : ofDigits 10 (ds.map digitVal) = digitsVal ds := by
  rw [ofDigits, List.foldl_map, digitsVal]

theorem reading_many1 {α : Type} {a : Element α} {cs : List Char} {xs : List α} :
    Reading (many1 a) cs xs ↔ xs ≠ [] ∧ Repeated (Reading a) cs xs := by
  simp only [many1, Reading]
  constructor
  · rintro ⟨⟨x, xs⟩, h, rfl⟩
    exact ⟨List.cons_ne_nil _ _, h⟩
  · rintro ⟨hne, h⟩
    cases xs with
    | nil => exact absurd rfl hne
    | cons x xs => exact ⟨(x, xs), h, rfl⟩

theorem repeated_DIGIT {cs : List Char} {ns : List Nat} :
    Repeated (Reading .DIGIT) cs ns ↔ (∀ c ∈ cs, IsDigit c) ∧ ns = cs.map digitVal :=
  repeated_of_char Iff.rfl

theorem reading_many1_DIGIT {cs : List Char} {ns : List Nat} :
    Reading (many1 Element.DIGIT) cs ns ↔ cs ≠ [] ∧ (∀ c ∈ cs, IsDigit c) ∧ ns = cs.map digitVal := by
  rw [reading_many1, repeated_DIGIT]
  constructor
  · rintro ⟨h, h', rfl⟩
    exact ⟨fun e => h (e ▸ rfl), h', rfl⟩
  · rintro ⟨h, h', rfl⟩
    exact ⟨fun e => h (List.map_eq_nil_iff.mp e), h', rfl⟩

/-! ## The comparison, rule by rule -/

/-- The form `ws %xNN ws` of the six structural characters. -/
theorem reading_structural {n : Nat} (c : Char) (hc : c.toNat = n) {cs : List Char} {u : Unit} :
    Reading (Element.ws ⬝ .chars [n] ⬝ Element.ws ⟹ nothing) cs u ↔ Structural c cs := by
  simp only [Reading, map_toNat_iff [n] [c] (congrArg (fun k => [k]) hc)]
  constructor
  · rintro ⟨_, ⟨w, _, rfl, hw, _, w', rfl, rfl, hw'⟩, -⟩
    exact ⟨w, w', rfl, hw, hw'⟩
  · rintro ⟨w, w', rfl, hw, hw'⟩
    exact ⟨((), (), ()), ⟨w, _, rfl, hw, [c], w', rfl, rfl, hw'⟩, trivial⟩

theorem reading_ws {cs : List Char} {u : Unit} : Reading (definition _ .ws) cs u ↔ Ws cs := by
  simp only [definition, Reading]
  have h : ∀ {cs : List Char} {u : Unit}, (cs.map Char.toNat = [0x20] ∨ cs.map Char.toNat = [0x09] ∨
      cs.map Char.toNat = [0x0A] ∨ cs.map Char.toNat = [0x0D]) ↔ ∃ c, cs = [c] ∧ IsWs c ∧ u = nothing c := by
    intro cs u
    rw [map_toNat_iff [0x20] [' '] rfl, map_toNat_iff [0x09] ['\t'] rfl, map_toNat_iff [0x0A] ['\n'] rfl,
      map_toNat_iff [0x0D] ['\x0d'] rfl]
    constructor
    · rintro (h | h | h | h) <;> exact ⟨_, h, by simp [IsWs], rfl⟩
    · rintro ⟨c, rfl, h, -⟩
      simpa [IsWs] using h
  constructor
  · rintro ⟨us, hus, -⟩
    exact ((repeated_of_char h).mp hus).1
  · exact fun hcs => ⟨_, (repeated_of_char h).mpr ⟨hcs, rfl⟩, trivial⟩

theorem reading_literal (codes : List Nat) (ds : List Char) (h : ds.map Char.toNat = codes) {α : Type} (x : α)
    {cs : List Char} {m : α} : Reading (.chars codes ⟹ always x) cs m ↔ cs = ds ∧ m = x := by
  simp only [Reading, map_toNat_iff codes ds h]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-! ### §6: numbers -/

/-- A range of characters with a meaning given by a function. -/
theorem reading_range {α : Type} {first last : Nat} {f : Char → α} {cs : List Char} {m : α} :
    Reading (.range first last ⟹ f) cs m ↔ ∃ c, cs = [c] ∧ (first ≤ c.toNat ∧ c.toNat ≤ last) ∧ m = f c :=
  exists_congr fun _ => and_assoc

theorem reading_digit19 {cs : List Char} {n : Nat} :
    Reading (definition _ .«digit1-9») cs n ↔ Reading .«digit1-9» cs n := reading_range

theorem reading_DIGIT {cs : List Char} {n : Nat} :
    Reading (definition _ .DIGIT) cs n ↔ Reading .DIGIT cs n := reading_range

theorem reading_e {cs : List Char} {u : Unit} : Reading (definition _ .e) cs u ↔ Reading .e cs u := by
  simp only [definition, Reading, map_toNat_iff [0x65] ['e'] rfl, map_toNat_iff [0x45] ['E'] rfl]
  constructor
  · rintro (h | h)
    · exact ⟨_, h, .inl rfl⟩
    · exact ⟨_, h, .inr rfl⟩
  · rintro ⟨c, rfl, rfl | rfl⟩
    · exact .inl rfl
    · exact .inr rfl

theorem reading_int {cs : List Char} {n : Nat} : Reading (definition _ .int) cs n ↔ Reading .int cs n := by
  simp only [definition, Reading]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨⟨_, _⟩, ⟨_, ds, rfl, ⟨d, rfl, hd, rfl⟩, h⟩, rfl⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨hds, rfl⟩ := repeated_DIGIT.mp h
      exact ⟨.nonzero hd hds, ofDigits_map (d :: ds)⟩
  · rintro ⟨h, rfl⟩
    cases h with
    | zero => exact .inl ⟨rfl, rfl⟩
    | @nonzero d ds hd hds =>
      exact .inr ⟨(_, _), ⟨[d], ds, rfl, ⟨d, rfl, hd, rfl⟩, repeated_DIGIT.mpr ⟨hds, rfl⟩⟩,
        (ofDigits_map (d :: ds)).symm⟩

theorem reading_frac {cs : List Char} {q : Rat} :
    Reading (definition _ .frac) cs q ↔ Reading .frac cs q := by
  simp only [definition, Reading, reading_many1_DIGIT]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨_, ds, rfl, rfl, hne, hds, rfl⟩, rfl⟩
    exact ⟨ds, ⟨rfl, hne, hds⟩, by simp only [ofDigits_map, List.length_map]⟩
  · rintro ⟨ds, ⟨rfl, hne, hds⟩, rfl⟩
    exact ⟨((), _), ⟨['.'], ds, rfl, rfl, hne, hds, rfl⟩, by simp only [ofDigits_map, List.length_map]⟩

theorem reading_exp {cs : List Char} {x : Int} : Reading (definition _ .exp) cs x ↔ ExpText cs x := by
  simp only [definition, Reading, reading_many1_DIGIT]
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨_, _, rfl, ⟨c, rfl, hc⟩, _, ds, rfl, hs, hne, hds, rfl⟩, rfl⟩
    simp only [ofDigits_map] at hs ⊢
    obtain ⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ := hs
    · simpa using ExpText.plain hc hne hds
    · simpa using ExpText.minus hc hne hds
    · simpa using ExpText.plus hc hne hds
  · intro h
    cases h with
    | @plain c ds hc hne hds =>
      exact ⟨((), none, _), ⟨[c], _, rfl, ⟨c, rfl, hc⟩, [], ds, rfl, .inl ⟨rfl, rfl⟩, hne, hds, rfl⟩,
        by simp [ofDigits_map]⟩
    | @plus c ds hc hne hds =>
      exact ⟨((), some 1, _), ⟨[c], _, rfl, ⟨c, rfl, hc⟩, ['+'], ds, rfl,
        .inr ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩, hne, hds, rfl⟩, by simp [ofDigits_map]⟩
    | @minus c ds hc hne hds =>
      exact ⟨((), some (-1), _), ⟨[c], _, rfl, ⟨c, rfl, hc⟩, ['-'], ds, rfl,
        .inr ⟨_, .inl ⟨rfl, rfl⟩, rfl⟩, hne, hds, rfl⟩, by simp [ofDigits_map]⟩

theorem reading_number {cs : List Char} {d : Decimal} :
    Reading (definition _ .number) cs d ↔ NumberText NumberLimits.none cs d := by
  simp only [definition, Reading]
  constructor
  · rintro ⟨⟨s, i, f, x⟩, ⟨sign, _, rfl, hsign, int, _, rfl, ⟨hint, rfl⟩, fracPart, expPart, rfl, hfrac, hexp⟩, hd⟩
    simp only at hsign hfrac hexp hd
    obtain ⟨neg, rfl, rfl⟩ : ∃ neg : Bool, sign = (if neg then ['-'] else []) ∧ s = if neg then some (-1) else none :=
      hsign.elim (fun h => ⟨.false, h⟩) fun ⟨_, ⟨h, h'⟩, h''⟩ => ⟨.true, h, h' ▸ h''⟩
    obtain ⟨frac, hfrac, hf⟩ : ∃ ds, ((fracPart = [] ∧ ds = []) ∨ FracText fracPart ds) ∧
        f.getD 0 = (digitsVal ds : Rat) / (10 : Rat) ^ ds.length :=
      hfrac.elim (fun h => ⟨[], .inl ⟨h.1, rfl⟩, by rw [h.2]; simp [Rat.div_def]⟩)
        fun ⟨_, ⟨ds, h, h'⟩, h''⟩ => ⟨ds, .inr h, by rw [h'', h']; rfl⟩
    have hexp' : (expPart = [] ∧ x.getD 0 = 0) ∨ ExpText expPart (x.getD 0) :=
      hexp.elim (fun h => .inl ⟨h.1, by rw [h.2]; rfl⟩) fun ⟨_, h, h'⟩ => .inr (by rw [h']; exact h)
    simp only [← List.append_assoc]
    refine .mk neg int fracPart frac expPart _ d hint hfrac hexp' (Limits.within_none _)
      (fun _ => Limits.within_none _) ?_
    rw [hd, hf, numeralValue]
    cases neg <;> simp
  · intro h
    cases h with
    | mk neg int fracPart frac expPart x _ hint hfrac hexp _ _ hvalue =>
      obtain ⟨f, hf, hf'⟩ : ∃ f : Option Rat, ((fracPart = [] ∧ f = none) ∨
          ∃ q, (∃ ds, FracText fracPart ds ∧ q = (digitsVal ds : Rat) / (10 : Rat) ^ ds.length) ∧ f = some q) ∧
          f.getD 0 = (digitsVal frac : Rat) / (10 : Rat) ^ frac.length := by
        rcases hfrac with ⟨h, rfl⟩ | h
        · exact ⟨none, .inl ⟨h, rfl⟩, by simp [Rat.div_def]⟩
        · exact ⟨some _, .inr ⟨_, ⟨frac, h, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨y, hy, rfl⟩ : ∃ y : Option Int, ((expPart = [] ∧ y = none) ∨
          ∃ x, ExpText expPart x ∧ y = some x) ∧ y.getD 0 = x := by
        rcases hexp with ⟨h, rfl⟩ | h
        · exact ⟨none, .inl ⟨h, rfl⟩, rfl⟩
        · exact ⟨some x, .inr ⟨x, h, rfl⟩, rfl⟩
      refine ⟨(if neg then some (-1) else none, digitsVal int, f, y),
        ⟨if neg then ['-'] else [], int ++ (fracPart ++ expPart), by simp only [List.append_assoc],
          by cases neg <;> simp, int, _, rfl,
          ⟨hint, rfl⟩, fracPart, expPart, rfl, hf, hy⟩, ?_⟩
      rw [hvalue, numeralValue, hf']
      cases neg <;> simp

/-! ### §7: strings -/

theorem toLower_iff (u l : Char) (hu : 65 ≤ u.toNat ∧ u.toNat ≤ 90) (hl : l.toNat = u.toNat + 32) {c : Char} :
    c.toLower = u.toLower ↔ c = u ∨ c = l := by
  simp only [← Char.toNat_inj, Abnf.toNat_toLower, hl]
  split <;> omega

theorem isHexDig_iff {c : Char} : IsHexDig c ↔ IsDigit c ∨ (c = 'A' ∨ c = 'a') ∨ (c = 'B' ∨ c = 'b') ∨
    (c = 'C' ∨ c = 'c') ∨ (c = 'D' ∨ c = 'd') ∨ (c = 'E' ∨ c = 'e') ∨ (c = 'F' ∨ c = 'f') := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  simp only [IsHexDig, le, ← Char.toNat_inj, Char.reduceToNat]
  refine or_congr Iff.rfl ?_
  omega

theorem reading_quoted (u l : Char) (hu : 65 ≤ u.toNat ∧ u.toNat ≤ 90) (hl : l.toNat = u.toNat + 32)
    (n : Nat) (hun : hexVal u = n) (hln : hexVal l = n) {cs : List Char} {m : Nat} :
    Reading (.quoted u ⟹ always n) cs m ↔ ∃ c, cs = [c] ∧ (c = u ∨ c = l) ∧ m = hexVal c := by
  simp only [Reading, toLower_iff u l hu hl]
  constructor
  · rintro ⟨_, ⟨c, rfl, h⟩, rfl⟩
    exact ⟨c, rfl, h, by rcases h with rfl | rfl <;> simp only [hun, hln]⟩
  · rintro ⟨c, rfl, h, rfl⟩
    exact ⟨(), ⟨c, rfl, h⟩, by rcases h with rfl | rfl <;> simp only [always, hun, hln]⟩

theorem reading_alt {α : Type} {a b : Element α} {cs : List Char} {x : α} :
    Reading (a // b) cs x ↔ Reading a cs x ∨ Reading b cs x := Iff.rfl

theorem reading_HEXDIG {cs : List Char} {n : Nat} :
    Reading (definition _ .HEXDIG) cs n ↔ Reading .HEXDIG cs n := by
  have digit : Reading .DIGIT cs n ↔ ∃ c, cs = [c] ∧ IsDigit c ∧ n = hexVal c :=
    exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => by
      rw [hexVal, ite_eq_left (show '0' ≤ c ∧ c ≤ '9' from h), digitVal]
  rw [definition]
  simp only [reading_alt, digit,
    reading_quoted 'A' 'a' (by decide) rfl 10 rfl rfl, reading_quoted 'B' 'b' (by decide) rfl 11 rfl rfl,
    reading_quoted 'C' 'c' (by decide) rfl 12 rfl rfl, reading_quoted 'D' 'd' (by decide) rfl 13 rfl rfl,
    reading_quoted 'E' 'e' (by decide) rfl 14 rfl rfl, reading_quoted 'F' 'f' (by decide) rfl 15 rfl rfl]
  simp only [Reading, isHexDig_iff, ← exists_or, ← and_or_left, ← or_and_right]

theorem reading_unescaped {cs : List Char} {c : Char} :
    Reading (definition _ .unescaped) cs c ↔ Reading .unescaped cs c := by
  simp only [definition, Reading, ← and_or_left]
  refine and_congr_right fun _ => ?_
  have h₁ : c ≠ '"' ↔ c.toNat ≠ 0x22 := not_congr (Char.toNat_inj (d := '"')).symm
  have h₂ : c ≠ '\\' ↔ c.toNat ≠ 0x5C := not_congr (Char.toNat_inj (d := '\\')).symm
  have h₃ : c.toNat ≤ 0x10FFFF := (toNat_range c).2
  rw [IsUnescaped, h₁, h₂]
  omega

/-- `%x75 4HEXDIG`. -/
theorem reading_unicode {cs : List Char} {us : List UInt16} :
    Reading (.chars [0x75] ⬝ four Element.HEXDIG ⟹ fun (_, ds) => codeUnit (ofDigits 16 ds)) cs us ↔
      ∃ n, UEscape ('\\' :: cs) n ∧ us = [.ofNat n] := by
  have value (a b c d : Nat) : ofDigits 16 [a, b, c, d] = ((a * 16 + b) * 16 + c) * 16 + d := by
    simp only [ofDigits, List.foldl_cons, List.foldl_nil]
    omega
  simp only [Reading, four, map_toNat_iff [0x75] ['u'] rfl]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨_, _, rfl, rfl, ⟨_, _, _, _⟩, ⟨_, _, rfl, ⟨a, rfl, ha, rfl⟩, _, _, rfl, ⟨b, rfl, hb, rfl⟩,
      _, _, rfl, ⟨c, rfl, hc, rfl⟩, d, rfl, hd, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, b, c, d, rfl, ha, hb, hc, hd, rfl⟩, by simp only [codeUnit, value, hex4]⟩
  · rintro ⟨_, ⟨a, b, c, d, e, ha, hb, hc, hd, rfl⟩, rfl⟩
    obtain rfl := (List.cons.inj e).2
    exact ⟨((), [hexVal a, hexVal b, hexVal c, hexVal d]), ⟨['u'], _, rfl, rfl,
      (hexVal a, hexVal b, hexVal c, hexVal d), ⟨[a], _, rfl, ⟨a, rfl, ha, rfl⟩,
      [b], _, rfl, ⟨b, rfl, hb, rfl⟩, [c], [d], rfl, ⟨c, rfl, hc, rfl⟩, d, rfl, hd, rfl⟩, rfl⟩,
      by simp only [codeUnit, value, hex4]⟩

theorem reading_char {cs : List Char} {us : List UInt16} :
    Reading (definition _ .char) cs us ↔ CharText cs us := by
  have escaped (a : Element (List UInt16)) : Reading (Element.escape ⬝ a ⟹ fun (_, units) => units) cs us ↔
      ∃ y, cs = '\\' :: y ∧ Reading a y us := by
    constructor
    · rintro ⟨⟨_, _⟩, ⟨_, y, rfl, rfl, h⟩, rfl⟩
      exact ⟨y, rfl, h⟩
    · rintro ⟨y, rfl, h⟩
      exact ⟨((), us), ⟨['\\'], y, rfl, rfl, h⟩, rfl⟩
  rw [definition, reading_alt, escaped]
  simp only [reading_alt, reading_unicode, reading_literal [0x22] ['"'] rfl, reading_literal [0x5C] ['\\'] rfl,
    reading_literal [0x2F] ['/'] rfl, reading_literal [0x62] ['b'] rfl, reading_literal [0x66] ['f'] rfl,
    reading_literal [0x6E] ['n'] rfl, reading_literal [0x72] ['r'] rfl, reading_literal [0x74] ['t'] rfl]
  constructor
  · rintro (⟨c, ⟨rfl, h⟩, rfl⟩ | ⟨y, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨n, h, rfl⟩⟩)
    · exact .unescaped h
    · exact .escape (c := '"') (by simp [SimpleEscape])
    · exact .escape (c := '\\') (by simp [SimpleEscape])
    · exact .escape (c := '/') (by simp [SimpleEscape])
    · exact .escape (c := '\x08') (by simp [SimpleEscape])
    · exact .escape (c := '\x0c') (by simp [SimpleEscape])
    · exact .escape (c := '\n') (by simp [SimpleEscape])
    · exact .escape (c := '\x0d') (by simp [SimpleEscape])
    · exact .escape (c := '\t') (by simp [SimpleEscape])
    · exact .unicode h
  · intro h
    cases h with
    | unescaped h => exact .inl ⟨_, ⟨rfl, h⟩, rfl⟩
    | escape h =>
      refine .inr ⟨_, rfl, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
    | unicode h =>
      obtain ⟨a, b, c, d, rfl, h'⟩ := h
      exact .inr ⟨_, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, ⟨a, b, c, d, rfl, h'⟩, rfl⟩)))))))⟩

theorem repeated_char {cs : List Char} {uss : List (List UInt16)} (h : Repeated (Reading .char) cs uss) :
    CharsText cs uss.flatten := by
  induction uss generalizing cs with
  | nil => exact h ▸ .nil
  | cons us uss ih =>
    obtain ⟨y, z, rfl, hy, hz⟩ := h
    exact .cons hy (ih hz)

theorem exists_repeated_char {cs : List Char} {us : List UInt16} (h : CharsText cs us) :
    ∃ uss, Repeated (Reading .char) cs uss ∧ us = uss.flatten := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons h _ ih =>
    obtain ⟨uss, ih, rfl⟩ := ih
    exact ⟨_ :: uss, ⟨_, _, rfl, h, ih⟩, rfl⟩

theorem reading_string {cs : List Char} {us : List UInt16} :
    Reading (definition _ .string) cs us ↔ StringText cs us := by
  simp only [definition, Reading]
  constructor
  · rintro ⟨⟨_, uss, _⟩, ⟨_, _, rfl, rfl, body, _, rfl, h, rfl⟩, rfl⟩
    exact ⟨body, rfl, repeated_char h⟩
  · rintro ⟨body, rfl, h⟩
    obtain ⟨uss, huss, rfl⟩ := exists_repeated_char h
    exact ⟨((), uss, ()), ⟨['"'], _, rfl, rfl, body, ['"'], rfl, huss, rfl⟩, rfl⟩

/-! ### §2 to §5: texts, values, objects and arrays -/

theorem reading_text {cs : List Char} {c : Content} :
    Reading (definition _ .«JSON-text») cs c ↔ JsonTextWithin NumberLimits.none cs c := by
  simp only [definition, Reading]
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨w₁, _, rfl, h₁, body, w₂, rfl, h, h₂⟩, rfl⟩
    exact ⟨w₁, body, w₂, h₁, h₂, (List.append_assoc ..).symm, h⟩
  · rintro ⟨w₁, body, w₂, h₁, h₂, rfl, h⟩
    exact ⟨((), c, ()), ⟨w₁, _, List.append_assoc .., h₁, body, w₂, rfl, h, h₂⟩, rfl⟩

theorem reading_value {cs : List Char} {c : Content} :
    Reading (definition _ .value) cs c ↔ ValueText NumberLimits.none cs c := by
  simp only [definition, Reading]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩)
    · exact .false_
    · exact .null_
    · exact .true_
    · exact .object h
    · exact .array h
    · exact .number h
    · exact .string h
  · intro h
    cases h with
    | false_ => exact .inl ⟨rfl, rfl⟩
    | null_ => exact .inr (.inl ⟨rfl, rfl⟩)
    | true_ => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | object h => exact .inr (.inr (.inr (.inl ⟨_, h, rfl⟩)))
    | array h => exact .inr (.inr (.inr (.inr (.inl ⟨_, h, rfl⟩))))
    | number h => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, h, rfl⟩)))))
    | string h => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, h, rfl⟩)))))

theorem reading_member {cs : List Char} {m : List UInt16 × Content} :
    Reading (definition _ .member) cs m ↔ MemberText NumberLimits.none cs m := by
  simp only [definition, Reading]
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨ks, _, rfl, hk, s, body, rfl, hs, h⟩, rfl⟩
    rw [← List.append_assoc]
    exact .mk hk hs h
  · rintro ⟨hk, hs, h⟩
    exact ⟨(_, (), _), ⟨_, _, List.append_assoc .., hk, _, _, rfl, hs, h⟩, rfl⟩

/-- The sequence `first *( value-separator next )`, with what its elements mean. -/
def Sequence {α : Type} (a : Element α) (cs : List Char) (xs : List α) : Prop :=
  ∃ x ys, Reading (a ⬝ .many (Element.«value-separator» ⬝ a)) cs (x, ys) ∧ xs = x :: ys.map (·.2)

theorem sequence_single {α : Type} {a : Element α} {cs : List Char} {x : α} (h : Reading a cs x) :
    Sequence a cs [x] :=
  ⟨x, [], ⟨cs, [], (List.append_nil _).symm, h, rfl⟩, rfl⟩

theorem sequence_cons {α : Type} {a : Element α} {cs s cs' : List Char} {x : α} {xs : List α}
    (h : Reading a cs x) (hs : ValueSeparator s) (ih : Sequence a cs' xs) : Sequence a (cs ++ s ++ cs') (x :: xs) := by
  obtain ⟨y, ys, ⟨cy, cz, rfl, hy, hz⟩, rfl⟩ := ih
  exact ⟨x, ((), y) :: ys, ⟨cs, s ++ cy ++ cz, by simp only [List.append_assoc], h, s ++ cy, cz, rfl,
    ⟨s, cy, rfl, hs, hy⟩, hz⟩, rfl⟩

/-- Induction on such a sequence. -/
theorem Sequence.induction {α : Type} {a : Element α} {P : List Char → List α → Prop}
    (single : ∀ {cs x}, Reading a cs x → P cs [x])
    (cons : ∀ {cs s cs' x xs}, Reading a cs x → ValueSeparator s → P cs' xs → P (cs ++ s ++ cs') (x :: xs))
    {cs : List Char} {xs : List α} (h : Sequence a cs xs) : P cs xs := by
  obtain ⟨x, ys, ⟨cx, cy, rfl, hx, hy⟩, rfl⟩ := h
  induction ys generalizing x cx cy with
  | nil =>
    obtain rfl : cy = [] := hy
    simpa using single hx
  | cons y ys ih =>
    obtain ⟨_, cz, rfl, ⟨s, cx', rfl, hs, hx'⟩, hz⟩ := hy
    have := cons hx hs (ih y.2 cx' cz hx' hz)
    simpa only [List.append_assoc, List.map_cons] using this

theorem sequence_value {cs : List Char} {es : List Content} :
    Sequence .value cs es ↔ ElementsText NumberLimits.none cs es := by
  constructor
  · exact Sequence.induction .single .cons
  · revert cs
    induction es with
    | nil => intro cs h; nomatch h
    | cons c es ih =>
      intro cs h
      cases h with
      | single h => exact sequence_single h
      | cons h hs h' => exact sequence_cons h hs (ih h')

theorem sequence_member {cs : List Char} {ms : List (List UInt16 × Content)} :
    Sequence .member cs ms ↔ MembersText NumberLimits.none cs ms := by
  constructor
  · exact Sequence.induction .single .cons
  · revert cs
    induction ms with
    | nil => intro cs h; nomatch h
    | cons m ms ih =>
      intro cs h
      cases h with
      | single h => exact sequence_single h
      | cons h hs h' => exact sequence_cons h hs (ih h')

/-- An array or an object. -/
theorem reading_bracketed {α : Type} {left right : Element Unit} {a : Element α} {cs : List Char} {xs : List α} :
    Reading (left ⬝ .opt (a ⬝ .many (Element.«value-separator» ⬝ a)) ⬝ right ⟹ items) cs xs ↔
      ∃ b inner e, cs = b ++ inner ++ e ∧ Reading left b () ∧ Reading right e () ∧
        ((inner = [] ∧ xs = []) ∨ Sequence a inner xs) := by
  constructor
  · rintro ⟨⟨_, _, _⟩, ⟨b, _, rfl, hb, inner, e, rfl, h, he⟩, rfl⟩
    refine ⟨b, inner, e, (List.append_assoc ..).symm, hb, he, ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨⟨x, ys⟩, h, rfl⟩ := h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨x, ys, h, rfl⟩
  · rintro ⟨b, inner, e, rfl, hb, he, ⟨rfl, rfl⟩ | ⟨x, ys, h, rfl⟩⟩
    · exact ⟨((), none, ()), ⟨b, _, List.append_assoc .., hb, [], e, rfl, .inl ⟨rfl, rfl⟩, he⟩, rfl⟩
    · exact ⟨((), some (x, ys), ()), ⟨b, _, List.append_assoc .., hb, inner, e, rfl, .inr ⟨_, h, rfl⟩, he⟩, rfl⟩

theorem reading_array {cs : List Char} {es : List Content} :
    Reading (definition _ .array) cs es ↔ ArrayText NumberLimits.none cs es := by
  rw [definition, reading_bracketed]
  constructor
  · rintro ⟨b, inner, e, rfl, hb, he, ⟨rfl, rfl⟩ | h⟩
    · rw [List.append_nil]
      exact .empty hb he
    · exact .elements hb (sequence_value.mp h) he
  · intro h
    cases h with
    | empty hb he => exact ⟨_, [], _, by rw [List.append_nil], hb, he, .inl ⟨rfl, rfl⟩⟩
    | elements hb h he => exact ⟨_, _, _, rfl, hb, he, .inr (sequence_value.mpr h)⟩

theorem reading_object {cs : List Char} {ms : List (List UInt16 × Content)} :
    Reading (definition _ .object) cs ms ↔ ObjectText NumberLimits.none cs ms := by
  rw [definition, reading_bracketed]
  constructor
  · rintro ⟨b, inner, e, rfl, hb, he, ⟨rfl, rfl⟩ | h⟩
    · rw [List.append_nil]
      exact .empty hb he
    · exact .members hb (sequence_member.mp h) he
  · intro h
    cases h with
    | empty hb he => exact ⟨_, [], _, by rw [List.append_nil], hb, he, .inl ⟨rfl, rfl⟩⟩
    | members hb h he => exact ⟨_, _, _, rfl, hb, he, .inr (sequence_member.mpr h)⟩

/-- **The comparison rule by rule**: the right-hand side of each rule, with its meaning, reads as the relation for
that rule. -/
theorem reading_definition {α : Type} (r : Rule α) {cs : List Char} {m : α} :
    Reading (definition α r) cs m ↔ Reading (.rule r) cs m := by
  cases r with
  | «JSON-text» => exact reading_text
  | «begin-array» => exact reading_structural '[' rfl
  | «begin-object» => exact reading_structural '{' rfl
  | «end-array» => exact reading_structural ']' rfl
  | «end-object» => exact reading_structural '}' rfl
  | «name-separator» => exact reading_structural ':' rfl
  | «value-separator» => exact reading_structural ',' rfl
  | ws => exact reading_ws
  | value => exact reading_value
  | false => exact reading_literal [0x66, 0x61, 0x6C, 0x73, 0x65] _ rfl _
  | null => exact reading_literal [0x6E, 0x75, 0x6C, 0x6C] _ rfl _
  | true => exact reading_literal [0x74, 0x72, 0x75, 0x65] _ rfl _
  | object => exact reading_object
  | member => exact reading_member
  | array => exact reading_array
  | number => exact reading_number
  | «decimal-point» => exact map_toNat_iff [0x2E] ['.'] rfl
  | «digit1-9» => exact reading_digit19
  | e => exact reading_e
  | exp => exact reading_exp
  | frac => exact reading_frac
  | int => exact reading_int
  | minus => exact reading_literal [0x2D] _ rfl _
  | plus => exact reading_literal [0x2B] _ rfl _
  | zero => exact reading_literal [0x30] _ rfl _
  | string => exact reading_string
  | char => exact reading_char
  | escape => exact map_toNat_iff [0x5C] ['\\'] rfl
  | «quotation-mark» => exact map_toNat_iff [0x22] ['"'] rfl
  | unescaped => exact reading_unescaped
  | DIGIT => exact reading_DIGIT
  | HEXDIG => exact reading_HEXDIG

/-! ## From the annotated grammar to the relations -/

theorem Matches.reading {α : Type} {a : Element α} {cs : List Char} {m : α} (h : Matches a cs m) :
    Reading a cs m := by
  induction h with
  | rule _ ih => exact (reading_definition _).mp ih
  | chars h => exact h
  | range h₁ h₂ => exact ⟨rfl, h₁, h₂⟩
  | quoted h => exact ⟨_, rfl, h⟩
  | concat _ _ ih₁ ih₂ => exact ⟨_, _, rfl, ih₁, ih₂⟩
  | altLeft _ ih => exact .inl ih
  | altRight _ ih => exact .inr ih
  | manyNil => exact rfl
  | manyCons _ _ ih₁ ih₂ => exact ⟨_, _, rfl, ih₁, ih₂⟩
  | optNone => exact .inl ⟨rfl, rfl⟩
  | optSome _ ih => exact .inr ⟨_, ih, rfl⟩
  | means _ ih => exact ⟨_, ih, rfl⟩
  | meansDecimal _ hd ih => exact ⟨_, ih, hd⟩

/-! ## From the relations to the annotated grammar -/

/-- On texts of length less than `n` the reading of `a` implies that `a` matches. -/
def Below (n : Nat) {α : Type} (a : Element α) : Prop :=
  ∀ (cs : List Char) (m : α), cs.length < n → Reading a cs m → Matches a cs m

namespace Below

variable {n : Nat} {α β : Type}

theorem rule {r : Rule α} (h : Below n (definition α r)) : Below n (.rule r) :=
  fun _ _ hn hr => .rule (h _ _ hn ((reading_definition r).mpr hr))

theorem chars {codes : List Nat} : Below n (.chars codes) := fun _ _ _ h => .chars h

theorem range {first last : Nat} : Below n (.range first last) := fun _ _ _ ⟨he, h₁, h₂⟩ => he ▸ .range h₁ h₂

theorem quoted {c : Char} : Below n (.quoted c) := fun _ _ _ ⟨_, he, h⟩ => he ▸ .quoted h

theorem concat {a : Element α} {b : Element β} (ha : Below n a) (hb : Below n b) : Below n (a ⬝ b) := by
  rintro _ _ hn ⟨y, z, rfl, hy, hz⟩
  rw [List.length_append] at hn
  exact .concat (ha _ _ (by omega) hy) (hb _ _ (by omega) hz)

theorem alt {a b : Element α} (ha : Below n a) (hb : Below n b) : Below n (a // b) :=
  fun _ _ hn h => h.elim (fun h => .altLeft (ha _ _ hn h)) (fun h => .altRight (hb _ _ hn h))

theorem many {a : Element α} (ha : Below n a) : Below n (.many a) := by
  intro cs ms
  induction ms generalizing cs with
  | nil => rintro _ rfl; exact .manyNil
  | cons m ms ih =>
    rintro hn ⟨y, z, rfl, hy, hz⟩
    rw [List.length_append] at hn
    exact .manyCons (ha _ _ (by omega) hy) (ih _ (by omega) hz)

theorem opt {a : Element α} (ha : Below n a) : Below n (.opt a) := by
  rintro _ _ hn (⟨rfl, rfl⟩ | ⟨x, h, rfl⟩)
  · exact .optNone
  · exact .optSome (ha _ _ hn h)

theorem means {a : Element α} {f : α → β} (ha : Below n a) : Below n (a ⟹ f) := by
  rintro _ _ hn ⟨x, h, rfl⟩
  exact .means (ha _ _ hn h)

theorem meansDecimal {a : Element α} {f : α → Rat} (ha : Below n a) : Below n (a ⟹ᵈ f) :=
  fun _ _ hn ⟨_, h, hd⟩ => .meansDecimal (ha _ _ hn h) hd

theorem many1 {a : Element α} (ha : Below n a) : Below n (many1 a) := means (concat ha (many ha))

theorem four {a : Element α} (ha : Below n a) : Below n (four a) :=
  means (concat ha (concat ha (concat ha ha)))

/-! The rules that do not refer to `value`. -/

theorem ws : Below n .ws := rule (means (many (alt chars (alt chars (alt chars chars)))))

theorem structural {c : Nat} : Below n (Element.ws ⬝ .chars [c] ⬝ Element.ws ⟹ nothing) :=
  means (concat ws (concat chars ws))

theorem DIGIT : Below n .DIGIT := rule (means range)

theorem minus : Below n .minus := rule (means chars)

theorem plus : Below n .plus := rule (means chars)

theorem int : Below n .int := rule (alt (rule (means chars)) (means (concat (rule (means range)) (many DIGIT))))

theorem frac : Below n .frac := rule (means (concat (rule chars) (many1 DIGIT)))

theorem exp : Below n .exp :=
  rule (means (concat (rule (alt chars chars)) (concat (opt (alt minus plus)) (many1 DIGIT))))

theorem number : Below n .number :=
  rule (meansDecimal (concat (opt minus) (concat int (concat (opt frac) (opt exp)))))

theorem HEXDIG : Below n .HEXDIG :=
  have letter {c : Char} {k : Nat} : Below n (.quoted c ⟹ always k) := means quoted
  rule (alt DIGIT (alt letter (alt letter (alt letter (alt letter (alt letter letter))))))

theorem char : Below n .char :=
  have short {c k : Nat} : Below n (.chars [c] ⟹ always (codeUnit k)) := means chars
  rule (alt (means (rule (alt range (alt range range)))) (means (concat (rule chars)
    (alt short (alt short (alt short (alt short (alt short (alt short (alt short (alt short
      (means (concat chars (four HEXDIG))))))))))))))

theorem string : Below n .string :=
  rule (means (concat (rule chars) (concat (many char) (rule chars))))

/-! The rule `value`: what stands between two brackets is shorter than the whole. -/

theorem bracketed {left right : Element Unit} {a : Element α} (hl : ∀ {cs u}, Reading left cs u → cs ≠ [])
    (hleft : Below (n + 1) left) (hright : Below (n + 1) right) (ha : Below n a) :
    Below (n + 1) (left ⬝ .opt (a ⬝ .many (Element.«value-separator» ⬝ a)) ⬝ right ⟹ items) := by
  rintro _ _ hn ⟨⟨_, _, _⟩, ⟨b, _, rfl, hb, inner, e, rfl, h, he⟩, rfl⟩
  have := List.length_pos_iff.mpr (hl hb)
  simp only [List.length_append] at hn
  exact .means (.concat (hleft _ _ (by omega) hb) (.concat
    (opt (concat ha (many (concat (rule structural) ha))) _ _ (by omega) h) (hright _ _ (by omega) he)))

theorem structural_ne_nil {c : Char} {cs : List Char} : Structural c cs → cs ≠ [] := by
  rintro ⟨w, w', rfl, -⟩
  simp

theorem value (n : Nat) : Below n .value := by
  induction n with
  | zero => exact fun _ _ hn _ => absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    have object : Below (n + 1) .object := rule (bracketed structural_ne_nil (rule structural) (rule structural)
      (rule (means (concat string (concat (rule structural) ih)))))
    have array : Below (n + 1) .array :=
      rule (bracketed structural_ne_nil (rule structural) (rule structural) ih)
    have literal {codes : List Nat} {c : Content} : Below (n + 1) (.chars codes ⟹ always c) := means chars
    exact rule (alt (rule literal) (alt (rule literal) (alt (rule literal) (alt (means object)
      (alt (means array) (alt (means number) (means string)))))))

theorem text : Below n .«JSON-text» := rule (means (concat ws (concat (value n) ws)))

end Below

/-! ## The theorems -/

/-- The annotated grammar and the relation for numbers say the same. -/
theorem matches_number_iff {cs : List Char} {d : Decimal} :
    Matches .number cs d ↔ NumberText NumberLimits.none cs d :=
  ⟨Matches.reading, Below.number _ _ (Nat.lt_succ_self _)⟩

/-- The same for strings. -/
theorem matches_string_iff {cs : List Char} {us : List UInt16} : Matches .string cs us ↔ StringText cs us :=
  ⟨Matches.reading, Below.string _ _ (Nat.lt_succ_self _)⟩

theorem matches_int_iff {cs : List Char} {n : Nat} : Matches .int cs n ↔ IntText cs ∧ n = digitsVal cs :=
  ⟨Matches.reading, Below.int _ _ (Nat.lt_succ_self _)⟩

theorem matches_frac_iff {cs : List Char} {q : Rat} :
    Matches .frac cs q ↔ ∃ ds, FracText cs ds ∧ q = (digitsVal ds : Rat) / (10 : Rat) ^ ds.length :=
  ⟨Matches.reading, Below.frac _ _ (Nat.lt_succ_self _)⟩

theorem matches_exp_iff {cs : List Char} {x : Int} : Matches .exp cs x ↔ ExpText cs x :=
  ⟨Matches.reading, Below.exp _ _ (Nat.lt_succ_self _)⟩

/-! ## Without the meanings -/

/-- An element without its meanings. -/
def erase {α : Type} : Element α → Abnf.Element
  | .rule .«JSON-text» => .rule .«JSON-text»
  | .rule .«begin-array» => .rule .«begin-array»
  | .rule .«begin-object» => .rule .«begin-object»
  | .rule .«end-array» => .rule .«end-array»
  | .rule .«end-object» => .rule .«end-object»
  | .rule .«name-separator» => .rule .«name-separator»
  | .rule .«value-separator» => .rule .«value-separator»
  | .rule .ws => .rule .ws
  | .rule .value => .rule .value
  | .rule .false => .rule .false
  | .rule .null => .rule .null
  | .rule .true => .rule .true
  | .rule .object => .rule .object
  | .rule .member => .rule .member
  | .rule .array => .rule .array
  | .rule .number => .rule .number
  | .rule .«decimal-point» => .rule .«decimal-point»
  | .rule .«digit1-9» => .rule .«digit1-9»
  | .rule .e => .rule .e
  | .rule .exp => .rule .exp
  | .rule .frac => .rule .frac
  | .rule .int => .rule .int
  | .rule .minus => .rule .minus
  | .rule .plus => .rule .plus
  | .rule .zero => .rule .zero
  | .rule .string => .rule .string
  | .rule .char => .rule .char
  | .rule .escape => .rule .escape
  | .rule .«quotation-mark» => .rule .«quotation-mark»
  | .rule .unescaped => .rule .unescaped
  | .rule .DIGIT => .rule .DIGIT
  | .rule .HEXDIG => .rule .HEXDIG
  | .chars codes => .chars codes
  | .range first last => .range first last
  | .quoted c => .quoted c
  | .concat a b => .concat (erase a) (erase b)
  | .alt a b => .alt (erase a) (erase b)
  | .many a => .many (erase a)
  | .opt a => .opt (erase a)
  | .means a _ => erase a
  | .meansDecimal a _ => erase a

/-- **Without the meanings the annotated grammar is the grammar of RFC 8259**: for every rule `r` of the plain
transcription (`JsonSpec.Related.Abnf`) there is an element that is its name, and the definition of that element,
without the meanings, is the definition of `r`. -/
theorem erase_rule (r : Abnf.Rule) :
    ∃ (α : Type) (a : Rule α), erase (.rule a) = .rule r ∧ erase (definition α a) = Abnf.definition r := by
  cases r with
  | «JSON-text» => exact ⟨_, .«JSON-text», rfl, rfl⟩
  | «begin-array» => exact ⟨_, .«begin-array», rfl, rfl⟩
  | «begin-object» => exact ⟨_, .«begin-object», rfl, rfl⟩
  | «end-array» => exact ⟨_, .«end-array», rfl, rfl⟩
  | «end-object» => exact ⟨_, .«end-object», rfl, rfl⟩
  | «name-separator» => exact ⟨_, .«name-separator», rfl, rfl⟩
  | «value-separator» => exact ⟨_, .«value-separator», rfl, rfl⟩
  | ws => exact ⟨_, .ws, rfl, rfl⟩
  | value => exact ⟨_, .value, rfl, rfl⟩
  | false => exact ⟨_, .false, rfl, rfl⟩
  | null => exact ⟨_, .null, rfl, rfl⟩
  | true => exact ⟨_, .true, rfl, rfl⟩
  | object => exact ⟨_, .object, rfl, rfl⟩
  | member => exact ⟨_, .member, rfl, rfl⟩
  | array => exact ⟨_, .array, rfl, rfl⟩
  | number => exact ⟨_, .number, rfl, rfl⟩
  | «decimal-point» => exact ⟨_, .«decimal-point», rfl, rfl⟩
  | «digit1-9» => exact ⟨_, .«digit1-9», rfl, rfl⟩
  | e => exact ⟨_, .e, rfl, rfl⟩
  | exp => exact ⟨_, .exp, rfl, rfl⟩
  | frac => exact ⟨_, .frac, rfl, rfl⟩
  | int => exact ⟨_, .int, rfl, rfl⟩
  | minus => exact ⟨_, .minus, rfl, rfl⟩
  | plus => exact ⟨_, .plus, rfl, rfl⟩
  | zero => exact ⟨_, .zero, rfl, rfl⟩
  | string => exact ⟨_, .string, rfl, rfl⟩
  | char => exact ⟨_, .char, rfl, rfl⟩
  | escape => exact ⟨_, .escape, rfl, rfl⟩
  | «quotation-mark» => exact ⟨_, .«quotation-mark», rfl, rfl⟩
  | unescaped => exact ⟨_, .unescaped, rfl, rfl⟩
  | DIGIT => exact ⟨_, .DIGIT, rfl, rfl⟩
  | HEXDIG => exact ⟨_, .HEXDIG, rfl, rfl⟩

end JsonSpec.Rfc8259

namespace JsonSpec

/-- **The annotated grammar and the relations say the same**: a text says `c` by the grammar of the RFC with the
meanings beside its rules exactly when the relation `JsonTextWithin`, without limits, assigns `c` to it. -/
theorem jsonText_iff {cs : List Char} {c : Content} : JsonText cs c ↔ JsonTextWithin NumberLimits.none cs c :=
  ⟨Rfc8259.Matches.reading, Rfc8259.Below.text _ _ (Nat.lt_succ_self _)⟩

theorem isJsonText_iff {cs : List Char} : IsJsonText cs ↔ IsJsonTextWithin NumberLimits.none cs :=
  exists_congr fun _ => jsonText_iff

/-- **The JSON texts are those of the grammar of RFC 8259**, transcribed without meanings in
`JsonSpec.Related.Abnf`. -/
theorem isJsonText_iff_abnf {cs : List Char} : IsJsonText cs ↔ Abnf.Matches (.rule .«JSON-text») cs :=
  isJsonText_iff.trans isJsonTextWithin_iff_abnf

end JsonSpec
