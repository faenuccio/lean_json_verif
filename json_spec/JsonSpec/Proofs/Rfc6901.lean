/-
# JSON Pointer: what the grammar and the evaluation say

About the definitions of `JsonSpec.Spec.Rfc6901`:

* the texts of the grammar are exactly the tokens encoded as §3 says, each behind a `/` (`Rfc6901.jsonPointer_iff`), so
  that a text has one list of tokens (`JsonPointer.unique`) and every list of tokens has one text;
* the decoding of §4, first `~1` and then `~0`, gives the meaning of a token in the grammar (`Rfc6901.decode_of_matches`);
* an `array-index` is the decimal numeral of a number, as `toString` writes it (`Rfc6901.arrayIndex_iff`);
* `Rfc6901.evaluate` computes the evaluation (`Rfc6901.evaluate_iff`), so that it has exactly one result;
* where the names of every object are distinct, the declared choice for names that are not unique makes no difference
  (`Rfc6901.evaluate_content_of_namesDistinct`).
-/
module

public import JsonSpec.Checker.Rfc6901
public import JsonSpec.Proofs.Rfc5234
public import JsonSpec.Proofs.AbnfEquiv
public import JsonSpec.Proofs.Properties
public import JsonSpec.Proofs.Utf16
public import JsonSpec.Proofs.Conformance

@[expose] public section

namespace JsonSpec.Rfc6901

open Rfc5234

/-! ## Characters -/

theorem toNat_lt_of_char (c : Char) : c.toNat < 0x110000 := by
  have h : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  omega

/-- A quoted character that is no letter stands for itself only. -/
theorem toLower_eq_iff {x y : Char} (hy : ¬ (65 ≤ y.toNat ∧ y.toNat ≤ 90))
    (hy' : ¬ (97 ≤ y.toNat ∧ y.toNat ≤ 122)) :
    x.toLower = y.toLower ↔ x = y := by
  rw [← Char.toNat_inj, Abnf.toNat_toLower, Abnf.toNat_toLower, ← Char.toNat_inj]
  split <;> (try split) <;> constructor <;> intro <;> omega

/-! ## The rules -/

/-- The text of a character in a token: `~0` for `~`, `~1` for `/`, and the character itself otherwise. -/
def encodeChar (c : Char) : List Char := if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]

theorem encode_eq (t : List Char) : encode t = t.flatMap encodeChar := rfl

theorem matches_unescaped {cs : List Char} {c : Char} :
    Matches .unescaped cs c ↔ cs = [c] ∧ c ≠ '/' ∧ c ≠ '~' := by
  show Rfc5234.Matches definition (.rule .unescaped) cs c ↔ _
  rw [matches_rule]
  simp only [definition, matches_alt, matches_range]
  have := toNat_lt_of_char c
  have e1 : c = '/' ↔ c.toNat = 0x2F := by rw [← Char.toNat_inj]; rfl
  have e2 : c = '~' ↔ c.toNat = 0x7E := by rw [← Char.toNat_inj]; rfl
  simp only [ne_eq, e1, e2]
  constructor
  · rintro (⟨h, -, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', -⟩) <;> exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, h₁, h₂⟩
    by_cases a : c.toNat ≤ 0x2E
    · exact .inl ⟨h, Nat.zero_le _, a⟩
    · by_cases b : c.toNat ≤ 0x7D
      · exact .inr (.inl ⟨h, by omega, b⟩)
      · exact .inr (.inr ⟨h, by omega, by omega⟩)

theorem matches_escaped {cs : List Char} {c : Char} :
    Matches .escaped cs c ↔ (cs = ['~', '0'] ∧ c = '~') ∨ (cs = ['~', '1'] ∧ c = '/') := by
  show Rfc5234.Matches definition (.rule .escaped) cs c ↔ _
  rw [matches_rule]
  simp only [definition, matches_means, matches_concat, matches_alt, matches_quoted]
  have q (x y : Char) (hy : y = '~' ∨ y = '0' ∨ y = '1') : x.toLower = y.toLower ↔ x = y := by
    apply toLower_eq_iff <;> rcases hy with rfl | rfl | rfl <;> decide
  simp only [q _ '~' (.inl rfl), q _ '0' (.inr (.inl rfl)), q _ '1' (.inr (.inr rfl))]
  constructor
  · rintro ⟨⟨u, c'⟩, ⟨y, z, rfl, ⟨x, rfl, rfl⟩,
      ⟨v, ⟨w, rfl, rfl⟩, rfl⟩ | ⟨v, ⟨w, rfl, rfl⟩, rfl⟩⟩, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨((), '~'), ⟨['~'], ['0'], rfl, ⟨_, rfl, rfl⟩, .inl ⟨(), ⟨_, rfl, rfl⟩, rfl⟩⟩, rfl⟩
    · exact ⟨((), '/'), ⟨['~'], ['1'], rfl, ⟨_, rfl, rfl⟩, .inr ⟨(), ⟨_, rfl, rfl⟩, rfl⟩⟩, rfl⟩

theorem matches_tokenChar {cs : List Char} {c : Char} :
    Rfc5234.Matches definition (.alt Element.unescaped Element.escaped) cs c ↔ cs = encodeChar c := by
  rw [matches_alt]
  change Matches .unescaped cs c ∨ Matches .escaped cs c ↔ _
  rw [matches_unescaped, matches_escaped, encodeChar]
  by_cases h1 : c = '~'
  · subst h1; simp
  · by_cases h2 : c = '/'
    · subst h2; simp
    · simp [h1, h2]

/-- **The texts of a token are its characters, encoded as §3 says**: `~` as `~0`, `/` as `~1`. -/
theorem referenceToken_iff {cs t : List Char} : Matches .«reference-token» cs t ↔ cs = encode t := by
  show Rfc5234.Matches definition (.rule .«reference-token») cs t ↔ _
  rw [matches_rule]
  exact matches_many_iff matches_tokenChar

/-- **The texts of a pointer are its tokens, encoded, each behind a `/`.** -/
theorem jsonPointer_iff {cs : List Char} {ts : List (List Char)} : JsonPointer cs ts ↔ cs = text ts := by
  show Rfc5234.Matches definition (.rule .«json-pointer») cs ts ↔ _
  rw [matches_rule]
  refine matches_many_iff (g := fun t => '/' :: encode t) ?_
  intro cs t
  simp only [matches_means, matches_concat, matches_quoted]
  have q (x : Char) : x.toLower = '/'.toLower ↔ x = '/' := toLower_eq_iff (by decide) (by decide)
  simp only [q]
  constructor
  · rintro ⟨⟨u, t'⟩, ⟨y, z, rfl, ⟨x, rfl, rfl⟩, h⟩, rfl⟩
    rw [referenceToken_iff.mp h]; rfl
  · rintro rfl
    exact ⟨((), t), ⟨['/'], encode t, rfl, ⟨_, rfl, rfl⟩, referenceToken_iff.mpr rfl⟩, rfl⟩

/-! ## The decoding of §4 -/

theorem replace_nil (a b c : Char) : replace a b c [] = [] := by simp [replace]

theorem replace_single (a b c x : Char) : replace a b c [x] = [x] := by simp [replace]

theorem replace_cons_of_ne {a b c x : Char} (h : x ≠ a) (cs : List Char) :
    replace a b c (x :: cs) = x :: replace a b c cs := by
  cases cs with
  | nil => simp [replace]
  | cons y cs => simp [replace, h]

theorem replace_cons_cons {a b c : Char} (cs : List Char) : replace a b c (a :: b :: cs) = c :: replace a b c cs := by
  simp [replace]

/-- The first step, `~1` to `/`, applied to an encoded token: `~` stays `~0`, `/` becomes `/`. -/
theorem replace_tilde1_encode : ∀ t : List Char,
    replace '~' '1' '/' (encode t) = t.flatMap fun c => if c = '~' then ['~', '0'] else [c]
  | [] => by rw [show encode [] = [] from rfl, replace_nil]; rfl
  | c :: t => by
    have ih := replace_tilde1_encode t
    rw [encode_eq] at ih ⊢
    rw [List.flatMap_cons, List.flatMap_cons, encodeChar]
    by_cases h1 : c = '~'
    · subst h1
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      cases e : t.flatMap encodeChar with
      | nil => rw [e] at ih; simp [replace, ← ih]
      | cons y r =>
        rw [e] at ih
        have : y ≠ '~' ∨ True := .inr trivial
        simp [replace, ← ih]
    · by_cases h2 : c = '/'
      · subst h2
        simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, replace_cons_cons, ih]
      · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, replace_cons_of_ne h1, ih]

theorem replace_tilde0 : ∀ t : List Char,
    replace '~' '0' '~' (t.flatMap fun c => if c = '~' then ['~', '0'] else [c]) = t
  | [] => by rw [List.flatMap_nil, replace_nil]
  | c :: t => by
    have ih := replace_tilde0 t
    rw [List.flatMap_cons]
    by_cases h : c = '~'
    · subst h
      simp only [↓reduceIte, List.cons_append, List.nil_append, replace_cons_cons, ih]
    · simp only [h, ↓reduceIte, List.cons_append, List.nil_append, replace_cons_of_ne h, ih]

/-- Decoding undoes encoding. -/
theorem decode_encode (t : List Char) : decode (encode t) = t := by
  rw [decode, replace_tilde1_encode, replace_tilde0]

/-- **The decoding of §4 gives the meaning of a token**: first `~1` to `/`, then `~0` to `~`. -/
theorem decode_of_matches {cs t : List Char} (h : Matches .«reference-token» cs t) : decode cs = t := by
  rw [referenceToken_iff.mp h, decode_encode]

theorem encode_inj {t t' : List Char} (h : encode t = encode t') : t = t' := by
  rw [← decode_encode t, h, decode_encode]

/-! ## One text, one list of tokens -/

theorem slash_not_mem_encode : ∀ (t : List Char), '/' ∉ encode t
  | [] => by simp [encode]
  | c :: t => by
    rw [encode_eq, List.flatMap_cons, List.mem_append, not_or]
    refine ⟨?_, by rw [← encode_eq]; exact slash_not_mem_encode t⟩
    unfold encodeChar
    split
    · decide
    · split
      · decide
      · simp only [List.mem_singleton]; intro e; exact absurd e.symm ‹_›

theorem text_head (ts : List (List Char)) : text ts = [] ∨ ∃ r, text ts = '/' :: r := by
  cases ts with
  | nil => exact .inl rfl
  | cons t ts => exact .inr ⟨_, rfl⟩

theorem append_cancel_slash : ∀ {a a' b b' : List Char}, '/' ∉ a → '/' ∉ a' →
    (b = [] ∨ ∃ r, b = '/' :: r) → (b' = [] ∨ ∃ r, b' = '/' :: r) → a ++ b = a' ++ b' → a = a' ∧ b = b'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, h⟩
  | [], x :: a', b, b', _, ha', hb, _, h => by
    rcases hb with rfl | ⟨r, rfl⟩
    · cases h
    · cases h; simp at ha'
  | x :: a, [], b, b', ha, _, _, hb', h => by
    rcases hb' with rfl | ⟨r, rfl⟩
    · cases h
    · cases h; simp at ha
  | x :: a, x' :: a', b, b', ha, ha', hb, hb', h => by
    rw [List.cons_append, List.cons_append] at h
    injection h with hx h
    subst hx
    obtain ⟨rfl, rfl⟩ := append_cancel_slash (fun m => ha (List.mem_cons_of_mem _ m))
      (fun m => ha' (List.mem_cons_of_mem _ m)) hb hb' h
    exact ⟨rfl, rfl⟩

theorem text_inj : ∀ {ts ts' : List (List Char)}, text ts = text ts' → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, t' :: ts', h => by
    have h' : encode t ++ text ts = encode t' ++ text ts' := List.cons.inj h |>.2
    obtain ⟨e, e'⟩ := append_cancel_slash (slash_not_mem_encode t) (slash_not_mem_encode t') (text_head ts)
      (text_head ts') h'
    rw [encode_inj e, text_inj e']

end JsonSpec.Rfc6901

namespace JsonSpec

/-- **A text has one list of tokens**: the grammar of RFC 6901 is unambiguous. -/
theorem JsonPointer.unique {cs : List Char} {ts ts' : List (List Char)} (h : JsonPointer cs ts)
    (h' : JsonPointer cs ts') : ts = ts' :=
  Rfc6901.text_inj ((Rfc6901.jsonPointer_iff.mp h).symm.trans (Rfc6901.jsonPointer_iff.mp h'))

/-- Every list of tokens is that of a text. -/
theorem JsonPointer.text (ts : List (List Char)) : JsonPointer (Rfc6901.text ts) ts := Rfc6901.jsonPointer_iff.mpr rfl

end JsonSpec

namespace JsonSpec.Rfc6901

open Rfc5234

/-! ## Array indices -/

theorem digitVal_lt {c : Char} (h : IsDigit c) : digitVal c < 10 := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  have h' : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [IsDigit, le] using h
  rw [digitVal, show '0'.toNat = 48 from rfl]; omega

theorem digitChar_digitVal {c : Char} (h : IsDigit c) : Nat.digitChar (digitVal c) = c := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  have h' : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [IsDigit, le] using h
  rw [← Char.toNat_inj, Nat.toNat_digitChar_of_lt_ten (digitVal_lt h), digitVal, show '0'.toNat = 48 from rfl]
  omega

theorem toDigits_foldl : ∀ {l : List Char} {n : Nat}, 0 < n → (∀ c ∈ l, IsDigit c) →
    Nat.toDigits 10 (l.foldl (fun n c => 10 * n + digitVal c) n) = Nat.toDigits 10 n ++ l
  | [], _, _, _ => by simp
  | c :: l, n, hn, hl => by
    have hc := hl c (List.mem_cons_self ..)
    rw [List.foldl_cons, toDigits_foldl (by omega) fun x hx => hl x (List.mem_cons_of_mem _ hx),
      ← Nat.toDigits_append_toDigits (by decide) hn (digitVal_lt hc), Nat.toDigits_of_lt_base (digitVal_lt hc),
      digitChar_digitVal hc]
    simp

theorem toDigits_digitsVal {cs : List Char} (h : IntText cs) : Nat.toDigits 10 (digitsVal cs) = cs := by
  cases h with
  | zero => show Nat.toDigits 10 0 = _; exact Nat.toDigits_zero 10
  | nonzero hd hds =>
    rename_i d ds
    have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
    have hd' : 49 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [IsDigit19, le] using hd
    have hdig : IsDigit d := by
      simpa [IsDigit, le] using (⟨by omega, by omega⟩ : 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    have hpos : 0 < 10 * 0 + digitVal d := by rw [digitVal, show '0'.toNat = 48 from rfl]; omega
    show Nat.toDigits 10 (ds.foldl (fun n c => 10 * n + digitVal c) (10 * 0 + digitVal d)) = d :: ds
    rw [toDigits_foldl hpos hds, Nat.mul_zero, Nat.zero_add, Nat.toDigits_of_lt_base (digitVal_lt hdig),
      digitChar_digitVal hdig]
    rfl

theorem ofDigits_eq_digitsVal (cs : List Char) :
    Rfc8259.ofDigits 10 (cs.map fun c => c.toNat - 0x30) = digitsVal cs := by
  rw [Rfc8259.ofDigits, List.foldl_map, digitsVal]; rfl

theorem matches_arrayIndex_iff_intText {cs : List Char} {i : Nat} :
    Matches .«array-index» cs i ↔ IntText cs ∧ i = digitsVal cs := by
  show Rfc5234.Matches definition (.rule .«array-index») cs i ↔ _
  rw [matches_rule]
  simp only [definition, matches_alt, matches_means, matches_chars, matches_concat, matches_range]
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  have digits : ∀ {ds : List Char} {xs : List Char},
      Rfc5234.Matches definition (.many (.range 0x30 0x39)) ds xs ↔ (∀ c ∈ ds, IsDigit c) ∧ xs = ds := by
    intro ds xs
    induction xs generalizing ds with
    | nil => rw [matches_many_nil]; constructor
             · rintro rfl; exact ⟨nofun, rfl⟩
             · rintro ⟨-, rfl⟩; rfl
    | cons x xs ih =>
      rw [matches_many_cons]
      constructor
      · rintro ⟨y, z, rfl, h, hz⟩
        obtain ⟨rfl, h1, h2⟩ := matches_range.mp h
        obtain ⟨hz, rfl⟩ := ih.mp hz
        refine ⟨?_, rfl⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨by simpa [le] using h1, by simpa [le] using h2⟩
        · exact hz c hc
      · rintro ⟨h, e⟩
        cases ds with
        | nil => cases e
        | cons d ds =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj e
          have hd := h x (List.mem_cons_self ..)
          refine ⟨[x], xs, rfl, matches_range.mpr ⟨rfl, ?_, ?_⟩,
            ih.mpr ⟨fun c hc => h c (List.mem_cons_of_mem _ hc), rfl⟩⟩
          · have := hd.1; simpa [le] using this
          · have := hd.2; simpa [le] using this
  simp only [digits]
  constructor
  · rintro (⟨u, h, rfl⟩ | ⟨⟨d, ds⟩, ⟨y, z, rfl, ⟨rfl, h1, h2⟩, hz, rfl⟩, rfl⟩)
    · have : cs = ['0'] := Abnf.map_toNat_injective (h.trans rfl)
      subst this; exact ⟨.zero, rfl⟩
    · refine ⟨.nonzero ⟨by simpa [le] using h1, by simpa [le] using h2⟩ hz, ?_⟩
      exact ofDigits_eq_digitsVal (d :: ds)
  · rintro ⟨h, rfl⟩
    cases h with
    | zero => exact .inl ⟨(), rfl, rfl⟩
    | nonzero hd hds =>
      refine .inr ⟨(_, _), ⟨[_], _, rfl, ⟨rfl, ?_, ?_⟩, ⟨hds, rfl⟩⟩, (ofDigits_eq_digitsVal _).symm⟩
      · have := hd.1; simpa [le] using this
      · have := hd.2; simpa [le] using this

/-- **An array index is the decimal numeral of a number**, as `toString` writes it: "0", or digits without a "0" in
front. -/
theorem arrayIndex_iff {cs : List Char} {i : Nat} : Matches .«array-index» cs i ↔ cs = (toString i).toList := by
  rw [matches_arrayIndex_iff_intText, Nat.toString_eq_repr, Nat.toList_repr]
  constructor
  · rintro ⟨h, rfl⟩; exact (toDigits_digitsVal h).symm
  · rintro rfl; exact ⟨intText_toDigits i, (digitsVal_toDigits i).symm⟩

theorem intText_iff_cond (c : Char) (cs : List Char) :
    IntText (c :: cs) ↔ (isDigitChar c && (cs.isEmpty || c.toNat != 0x30) && cs.all isDigitChar) = true := by
  have le (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl
  have hd : ∀ x, IsDigit x ↔ isDigitChar x = true := by
    intro x; simp [IsDigit, isDigitChar, le]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.isEmpty_iff, bne_iff_ne, ne_eq, ← hd]
  constructor
  · intro h
    cases h with
    | zero => exact ⟨⟨by simp [IsDigit, le], .inl rfl⟩, by simp⟩
    | nonzero h19 hds =>
      have h19' := h19
      simp only [IsDigit19, le] at h19'
      have : 49 ≤ _ ∧ _ ≤ 57 := h19'
      exact ⟨⟨by simp only [IsDigit, le]; exact ⟨Nat.le_trans (by decide) this.1, this.2⟩, .inr (by omega)⟩, hds⟩
  · rintro ⟨⟨hc, hcs⟩, hall⟩
    by_cases h0 : c.toNat = 48
    · rcases hcs with rfl | h
      · have : c = '0' := by rw [← Char.toNat_inj]; exact h0
        subst this; exact .zero
      · exact absurd h0 h
    · refine .nonzero ?_ hall
      have hc' := hc
      simp only [IsDigit, le] at hc'
      have : 48 ≤ _ ∧ _ ≤ 57 := hc'
      simp only [IsDigit19, le]
      exact ⟨Nat.le_trans (by decide) (show 49 ≤ c.toNat by omega), this.2⟩

theorem arrayIndex?_eq_some {t : List Char} {i : Nat} : arrayIndex? t = some i ↔ Matches .«array-index» t i := by
  rw [matches_arrayIndex_iff_intText, ← ofDigits_eq_digitsVal]
  cases t with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; cases h
  | cons c cs =>
    rw [intText_iff_cond]
    simp only [arrayIndex?]
    split
    · next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => ⟨h, e.symm⟩, fun ⟨_, e⟩ => e.symm⟩
    · next h =>
      constructor
      · intro e; simp at e
      · rintro ⟨h', -⟩; exact absurd h' h

theorem arrayIndex?_eq_none {t : List Char} : arrayIndex? t = none ↔ ∀ i, ¬ Matches .«array-index» t i := by
  constructor
  · intro h i hm; rw [arrayIndex?_eq_some.mpr hm] at h; cases h
  · intro h
    cases e : arrayIndex? t with
    | none => rfl
    | some i => exact absurd (arrayIndex?_eq_some.mp e) (h i)

/-! ## Evaluation -/

theorem step_of_step {n : NonUniqueNames} {c : Content} {t : List Char} {r : Result} (h : Step n c t r) :
    step n c t = r := by
  cases h with
  | member h => simp only [step, h]
  | noMember h => simp only [step, h]
  | nonUnique h => simp only [step, h]
  | element h hc => simp only [step, arrayIndex?_eq_some.mpr h, hc]
  | pastEnd h hc => simp only [step, arrayIndex?_eq_some.mpr h, List.getElem?_eq_none hc]
  | afterLast =>
    have : arrayIndex? ['-'] = none := by decide
    simp only [step, this]
  | notIndex h _ => simp only [step, arrayIndex?_eq_none.mpr h]
  | scalar h h' =>
    cases c with
    | array es => exact absurd rfl (h es)
    | object ms => exact absurd rfl (h' ms)
    | _ => rfl

theorem Step.step (n : NonUniqueNames) (c : Content) (t : List Char) : Step n c t (step n c t) := by
  cases c with
  | object ms =>
    simp only [Rfc6901.step]
    split
    · next h => exact .noMember h
    · next h => exact .member h
    · next h => exact .nonUnique h
  | array es =>
    simp only [Rfc6901.step]
    split
    · next i hi =>
      have hm := arrayIndex?_eq_some.mp hi
      split
      · next c hc => exact .element hm hc
      · next hc => exact .pastEnd hm (List.getElem?_eq_none_iff.mp hc)
    · next hi =>
      by_cases ht : t = ['-']
      · subst ht; exact .afterLast
      · exact .notIndex (arrayIndex?_eq_none.mp hi) ht
  | null => exact .scalar nofun nofun
  | bool _ => exact .scalar nofun nofun
  | number _ => exact .scalar nofun nofun
  | string _ => exact .scalar nofun nofun

theorem step_iff {n : NonUniqueNames} {c : Content} {t : List Char} {r : Result} : step n c t = r ↔ Step n c t r :=
  ⟨fun h => h ▸ Step.step n c t, step_of_step⟩

/-- **`evaluate` computes the evaluation of §4**, which has thus exactly one result. -/
theorem evaluate_iff {n : NonUniqueNames} {c : Content} {ts : List (List Char)} {r : Result} :
    evaluate n c ts = r ↔ Evaluates n c ts r := by
  induction ts generalizing c with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons t ts ih =>
    simp only [evaluate]
    constructor
    · intro h
      split at h
      · next c' hs => exact .cons (step_iff.mp hs) (ih.mp h)
      · next r' hs => subst h; exact .stop (step_iff.mp rfl) (fun c' e => hs c' e)
    · intro h
      cases h with
      | cons hs he => rw [step_of_step hs]; exact ih.mpr he
      | stop hs hr =>
        rw [step_of_step hs]
        cases r with
        | value c' => exact absurd rfl (hr c')
        | _ => rfl

theorem Evaluates.unique {n : NonUniqueNames} {c : Content} {ts : List (List Char)} {r r' : Result}
    (h : Evaluates n c ts r) (h' : Evaluates n c ts r') : r = r' :=
  (evaluate_iff.mpr h).symm.trans (evaluate_iff.mpr h')

/-! ## Distinct names -/

theorem named_memberContents {t : List Char} : ∀ {ms : List (List Char × Value)},
    named t (Value.memberContents ms) = ((ms.filter fun m => m.1 = t).map (·.2.content))
  | [] => rfl
  | (k, v) :: ms => by
    rw [Value.memberContents, named, List.filter_cons, List.filter_cons]
    have hinj : ∀ a b : List Char, a.map some = b.map some ↔ a = b :=
      fun a b => List.map_inj_right fun _ _ h => Option.some.inj h
    simp only [characters_utf16String, hinj, decide_eq_true_eq]
    have ih := @named_memberContents t ms
    rw [named] at ih
    split <;> simp_all

theorem filter_length_le_one_of_nodup {t : List Char} : ∀ {ms : List (List Char × Value)}, (names ms).Nodup →
    (ms.filter fun m => m.1 = t).length ≤ 1
  | [], _ => by simp
  | (k, v) :: ms, h => by
    rw [names, List.map_cons, List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · next e =>
      simp only [decide_eq_true_eq] at e
      subst e
      rw [List.length_cons, Nat.add_le_add_iff_right, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro m hm e
      simp only [decide_eq_true_eq] at e
      exact h.1 (by simpa [names, e] using List.mem_map_of_mem (f := Prod.fst) hm)
    · exact filter_length_le_one_of_nodup h.2

theorem length_le_one {α : Type} : ∀ {l : List α}, l.length ≤ 1 → l = [] ∨ ∃ p, l = [p]
  | [], _ => .inl rfl
  | [p], _ => .inr ⟨p, rfl⟩
  | _ :: _ :: _, h => by simp at h

theorem step_content {v : Value} (hv : v.NamesDistinct) (t : List Char) :
    (∀ n, step n v.content t = .nonexistent) ∨
      ∃ v' : Value, v'.NamesDistinct ∧ ∀ n, step n v.content t = .value v'.content := by
  cases hv with
  | object hnd hms =>
    rcases length_le_one (filter_length_le_one_of_nodup (t := t) hnd) with e | ⟨p, e⟩
    · exact .inl fun n => by simp only [Value.content, step, named_memberContents, e, List.map_nil]
    · have hp : p ∈ _ := e ▸ List.mem_singleton_self p
      exact .inr ⟨p.2, hms p (List.mem_filter.mp hp).1,
        fun n => by simp only [Value.content, step, named_memberContents, e, List.map_cons, List.map_nil]⟩
  | array hvs =>
    rename_i vs
    simp only [Value.content, Value.contents_eq_map]
    cases hi : arrayIndex? t with
    | none => exact .inl fun n => by simp only [step, hi]
    | some i =>
      cases hv : vs[i]? with
      | none => exact .inl fun n => by simp only [step, hi, List.getElem?_map, hv, Option.map_none]
      | some v' =>
        exact .inr ⟨v', hvs v' (List.mem_of_getElem? hv),
          fun n => by simp only [step, hi, List.getElem?_map, hv, Option.map_some]⟩
  | null => exact .inl fun _ => rfl
  | bool => exact .inl fun _ => rfl
  | number => exact .inl fun _ => rfl
  | string => exact .inl fun _ => rfl

theorem evaluate_content {v : Value} (hv : v.NamesDistinct) (ts : List (List Char)) :
    (∀ n, evaluate n v.content ts = .nonexistent) ∨
      ∃ v' : Value, v'.NamesDistinct ∧ ∀ n, evaluate n v.content ts = .value v'.content := by
  induction ts generalizing v with
  | nil => exact .inr ⟨v, hv, fun _ => rfl⟩
  | cons t ts ih =>
    rcases step_content hv t with h | ⟨v', hv', h⟩
    · exact .inl fun n => by simp only [evaluate, h n]
    · simp only [evaluate, h]
      exact ih hv'

/-- **Where the names of every object are distinct, the declared choice makes no difference**: every choice gives the
same result, and evaluation does not fail for a name that is not unique. -/
theorem evaluate_content_of_namesDistinct (n n' : NonUniqueNames) {v : Value} (hv : v.NamesDistinct)
    (ts : List (List Char)) : evaluate n v.content ts = evaluate n' v.content ts ∧ evaluate n v.content ts ≠ .nonUnique := by
  rcases evaluate_content hv ts with h | ⟨v', -, h⟩
  · rw [h n, h n']; exact ⟨rfl, nofun⟩
  · rw [h n, h n']; exact ⟨rfl, nofun⟩

end JsonSpec.Rfc6901
