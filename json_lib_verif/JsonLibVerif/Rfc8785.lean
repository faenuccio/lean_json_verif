/-
# The canonical text, against the specification of RFC 8785

`Json.writeCanonical_rfc8785`: the text that `Json.writeCanonical` writes is the canonical text of
RFC 8785 (`Rfc8785.Canonical`, in `JsonSpec.Spec.Rfc8785`) of the tree's value, once its numbers are
rounded to binary64 (`Rfc8785.RoundsNumbers`), up to the order of the members (`Value.Equiv`).

`Json.canonicalizes`: from bytes to the canonical text. Read the bytes with the strict options,
`repeatedNames := .reject` and `loneSurrogates := .reject`, and write the tree with
`Json.writeCanonical`. If both succeed, the text is the canonical form of the bytes,
`Rfc8785.Canonicalizes`, which RFC 8785 asks of a program that reads a JSON text and writes its
canonical form. So the bytes are a JSON text in UTF-8 with no lone surrogate and no repeated name
after the escapes are decoded (`StrictBytes`), and the text is the canonical text of their value.

The rules that `CanonicalText` (`JsonLibVerif.Canonical`) states for the library are those of the
specification. `canonicalString` is `Rfc8785.quote` (`canonicalString_eq_quote`). `ecmaScriptNumber`
is `Rfc8785.layout` (`ecmaScriptNumber_eq`). The digits of `ofFloat?` are those of step 5 of
ECMA-262 §7.1.12.1 with Note 2, `Rfc8785.Shortest` (`shortest_of_ofFloat?`), by `ofFloat?_shortest`
and `ofFloat?_nearest`.

**The text is not a certificate of the input.** With lenient options a tree can be canonicalized
after choices that the canonical text does not show. `{"a":true,"\u0061":false}` has two members
named `a`; `keepLast` keeps the second, and the canonical text is `{"a":false}` (the default refuses the text). With
`loneSurrogates := .replace` a name with a lone surrogate and a name with U+FFFD become the same
name. Only the strict options give `Json.canonicalizes`: they refuse such texts while they are read,
before any tree is built.

**A byte order mark** is refused on this path. `skipBom` is `false` by default, and the
specification's `StrictBytes` has none (RFC 8259 §8.1: implementations "MUST NOT add a byte order
mark"). An application that wants to accept one can drop it first.

**Where the library differs: the numbers that are written.** `Json.writeCanonical` writes a number
only if it is the shortest form of a float, `ofFloat? x = some n` for some float `x`
(`Json.writeCanonical_exists`). It does not round. RFC 8785 reads numbers as ECMAScript does,
rounding each to binary64 first, so `Rfc8785.Canonicalizes` relates `333333333.33333329` to
`333333333.3333333`, where the library returns the error `notCanonical`, whose path leads to the
number (`Json.writeCanonical_error`). The parse errors of the strict options are of other kinds, so
the four cases are told apart: a repeated name, a lone surrogate and a byte order mark, refused while
the text is read, and a number outside the domain, refused while it is written.
The domain is exact: `9007199254740993` is written unchanged by `Json.write`, and is refused by
`Json.writeCanonical`, since the nearest float, 2^53, is written `9007199254740992`. A program that
turns every number into a float first would write `9007199254740992` for both texts. For every
number that the library writes, the text is the one of the RFC.
-/
module

public import JsonLibVerif.Canonical
public import JsonSpec.Proofs.Rfc8785
public import JsonLibVerif.FuzzProperties
import all Init.Data.Repr

public section

namespace JsonLib

open JsonSpec Internal JsonNumber

namespace Internal

/-! ## Strings -/

theorem canonicalChar_small : ∀ n, n < 0x20 → canonicalChar (Char.ofNat n) = Rfc8785.escape (Char.ofNat n) := by
  decide +kernel

theorem canonicalChar_eq_escape (c : Char) : canonicalChar c = Rfc8785.escape c := by
  by_cases hc : c.toNat < 0x20
  · have := canonicalChar_small c.toNat hc
    rwa [Char.ofNat_toNat] at this
  have ne : ∀ d : Char, d.toNat < 0x20 → ¬ c = d := fun d hd he => hc (he ▸ hd)
  have eq_of : ∀ d : Char, c.toNat = d.toNat → c = d := fun d h => Char.toNat_inj.1 h
  by_cases hq : c = '"'
  · subst hq; rfl
  by_cases hb : c = '\\'
  · subst hb; rfl
  unfold canonicalChar Rfc8785.escape
  rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
    ite_eq_right hc, ite_eq_right (show ¬ c.toNat = 0x08 by omega), ite_eq_right (show ¬ c.toNat = 0x09 by omega),
    ite_eq_right (show ¬ c.toNat = 0x0A by omega), ite_eq_right (show ¬ c.toNat = 0x0C by omega),
    ite_eq_right (show ¬ c.toNat = 0x0D by omega), ite_eq_right (show ¬ c.toNat ≤ 0x1F by omega),
    ite_eq_right (show ¬ c.toNat = 92 from fun h => hb (eq_of '\\' h)),
    ite_eq_right (show ¬ c.toNat = 34 from fun h => hq (eq_of '"' h))]

/-- The library writes a string as the specification does. -/
theorem canonicalString_eq_quote (s : List Char) : canonicalString s = Rfc8785.quote s := by
  unfold canonicalString Rfc8785.quote
  rw [show canonicalChar = Rfc8785.escape from funext canonicalChar_eq_escape]

/-! ## Numbers -/

/-- The library lays out the digits as steps 6 to 10 of ECMA-262 §7.1.12.1 do. -/
theorem ecmaScriptNumber_eq (c : Nat) (e : Int) :
    ecmaScriptNumber (Nat.toDigits 10 c) ((Nat.toDigits 10 c).length + e) =
      Rfc8785.layout ((Nat.toDigits 10 c).length + e) (Nat.toDigits 10 c).length c := by
  unfold ecmaScriptNumber Rfc8785.layout Rfc8785.digits Rfc8785.exponentSign
  have hpos : 0 < (Nat.toDigits 10 c).length := Nat.length_toDigits_pos
  generalize Nat.toDigits 10 c = ds at hpos ⊢
  generalize hn : (ds.length : Int) + e = n
  by_cases h1 : (ds.length : Int) ≤ n ∧ n ≤ 21
  · rw [ite_eq_left h1, ite_eq_left h1, show n.toNat - ds.length = (n - ds.length).toNat by omega]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : 0 < n ∧ n ≤ 21
  · rw [ite_eq_left h2, ite_eq_left h2]
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : -6 < n ∧ n ≤ 0
  · rw [ite_eq_left h3, ite_eq_left h3]
  rw [ite_eq_right h3, ite_eq_right h3]
  have hs : (if 0 < n then '+' else '-') = (if 0 < n - 1 then '+' else '-') := by
    by_cases h : 0 < n
    · rw [ite_eq_left h, ite_eq_left (show 0 < n - 1 by omega)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ 0 < n - 1 by omega)]
  rw [hs]
  by_cases hk : ds.length = 1
  · rw [ite_eq_left hk, ite_eq_left hk, List.append_nil, List.take_of_length_le (by omega)]
  · rw [ite_eq_right hk, ite_eq_right hk, List.append_assoc]

theorem abs_sign_sub (b : Bool) (p q : Rat) :
    (JsonNumber.sign b * p - JsonNumber.sign b * q).abs = (p - q).abs := by
  cases b <;> simp only [JsonNumber.sign, Rat.abs, Bool.false_eq_true, ite_false, ite_true] <;> grind

/-- **The digits of `ofFloat?` are those of step 5 of ECMA-262 §7.1.12.1, with Note 2.** -/
theorem shortest_of_ofFloat? {x : Float} {n : JsonNumber} (h : ofFloat? x = some n) {neg : Bool} {a : Rat}
    (hv : floatValue x = some (JsonNumber.sign neg * a)) (ha : 0 < a) (hread : n.toFloat = x) :
    n.neg = neg ∧ Rfc8785.Shortest a ((Nat.toDigits 10 n.coeff).length + n.exp) (Nat.toDigits 10 n.coeff).length
      n.coeff := by
  obtain ⟨hneg, hr⟩ := (toFloat_eq_iff hv ha).1 hread
  refine ⟨hneg, ?_⟩
  have hc : 0 < n.coeff := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := hr.pos ha
    unfold mag at this; rw [h0] at this
    have e0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [e0, Rat.zero_mul] at this; exact absurd this (by decide)
  have hb := Rfc8785.numDigits_bounds hc
  rw [Rfc8785.numDigits_eq] at hb
  generalize hk : (Nat.toDigits 10 n.coeff).length = k at hb
  have hk1 : 1 ≤ k := hk ▸ Nat.length_toDigits_pos
  have hval : ∀ (m : Int) (j s : Nat), Rfc8785.value m j s = s * (10 : Rat) ^ (m - j) := fun _ _ _ => rfl
  have hmag : Rfc8785.value (k + n.exp) k n.coeff = mag n := by
    rw [hval, show (k : Int) + n.exp - k = n.exp by omega]; rfl
  -- A candidate is a number that gives the float `x`.
  have cand : ∀ {m : Int} {j s : Nat}, Rfc8785.IsDigits a m j s →
      (JsonNumber.make neg s (m - j)).toFloat = x ∧ (JsonNumber.make neg s (m - j)).coeff < 10 ^ j ∧
        mag (JsonNumber.make neg s (m - j)) = Rfc8785.value m j s := by
    intro m j s ⟨hj, h1, h2, hr'⟩
    have hs : 0 < s := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h1
    obtain ⟨n1, n2⟩ := make_spec (neg := neg) (j := m - j) hs
    refine ⟨(toFloat_eq_iff hv ha).2 ⟨n1, ?_⟩, make_digits hs (Nat.le_of_lt h2) hj, n2⟩
    rw [n2]; exact hr'
  -- A candidate with `k` digits has at least as many digits as `n`.
  have more : ∀ {m : Int} {s : Nat}, Rfc8785.IsDigits a m k s →
      ∀ p, n.coeff < 10 ^ p → (JsonNumber.make neg s (m - k)).coeff < 10 ^ p := by
    intro m s hd p hp
    have : k ≤ p := by
      rw [← hk]
      exact (Nat.length_toDigits_le_iff (by decide) (Nat.pos_of_ne_zero fun h0 => by subst h0; omega)).2 hp
    exact Nat.lt_of_lt_of_le (cand hd).2.1 (Nat.pow_le_pow_right (by decide) this)
  -- The distances to `a`, as `ofFloat?_nearest` states them.
  have dist : ∀ {m : Int} {s : Nat}, Rfc8785.IsDigits a m k s →
      (n.decimal.toRat - JsonNumber.sign neg * a).abs = (mag n - a).abs ∧
        ((JsonNumber.make neg s (m - k)).decimal.toRat - JsonNumber.sign neg * a).abs =
          (Rfc8785.value m k s - a).abs := by
    intro m s hd
    have hs : 0 < s := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hd.2.1
    refine ⟨?_, ?_⟩
    · rw [toRat_sign n, hneg, abs_sign_sub]; rfl
    · rw [toRat_sign, (make_spec (neg := neg) (j := m - k) hs).1, abs_sign_sub, ← (cand hd).2.2]; rfl
  refine ⟨⟨hk1, hb.1, hb.2, hmag ▸ hr⟩, fun m j s hd => ?_, fun m s hd => ?_, fun m s hd he => ?_⟩
  · obtain ⟨c1, c2, -⟩ := cand hd
    have := ofFloat?_shortest h c1 c2
    rw [← hk]
    exact (Nat.length_toDigits_le_iff (by decide) hd.1).2 this
  · have := (ofFloat?_nearest h hv (cand hd).1 (more hd)).1
    rw [(dist hd).1, (dist hd).2] at this
    rw [hmag]; exact this
  · have := (ofFloat?_nearest h hv (cand hd).1 (more hd)).2
    rw [(dist hd).1, (dist hd).2, ← hmag] at this
    rcases this he with he' | he'
    · left; rw [← (cand hd).2.2, he', hmag]
    · exact Or.inr he'

/-- The text of `CanonicalText` for a number. -/
@[expose] def numberText' (n : JsonNumber) : List Char :=
  (if n.neg then ['-'] else []) ++
    ecmaScriptNumber (Nat.toDigits 10 n.coeff) ((Nat.toDigits 10 n.coeff).length + n.exp)

theorem zero_text : numberText' zero = ['0'] := by decide +kernel

/-- **A number of `ofFloat?` is written as ECMAScript writes its float.** The float is the number
rounded to binary64. -/
theorem numberText_of_ofFloat? {x : Float} {n : JsonNumber} (h : ofFloat? x = some n) :
    ∃ d, RoundsToBinary64 n.decimal d ∧ Rfc8785.NumberText d.toRat (numberText' n) := by
  cases hu : unpackFloat x with
  | finite sg m e hm =>
    have hv := value_finite hu
    generalize decide (sg = .negative) = neg at hv
    have ha : (0 : Rat) < m * 2 ^ e := by
      refine Rat.mul_pos (natCast_lt.2 hm) ?_
      exact Rat.zpow_pos (by decide)
    generalize (m : Rat) * 2 ^ e = a at hv ha
    have hx : x ≠ -0.0 := by
      rintro rfl
      have : floatValue (-0.0) = some 0 := by decide +kernel
      rw [this] at hv
      have := Option.some.inj hv
      cases neg <;> simp only [JsonNumber.sign, Bool.false_eq_true, ite_false, ite_true] at this <;> grind
    have hread := ofFloat?_toFloat h hx
    obtain ⟨hneg, hs⟩ := shortest_of_ofFloat? h hv ha hread
    obtain ⟨-, hr⟩ := (toFloat_eq_iff hv ha).1 hread
    have hb : IsBinary64 (JsonNumber.sign neg * a) := by
      cases neg
      · rw [show JsonNumber.sign false = 1 from rfl, Rat.one_mul]; exact hr.2.1.1
      · rw [show JsonNumber.sign true = -1 from rfl, Rat.neg_mul, Rat.one_mul]; exact hr.2.1.1.neg
    obtain ⟨d, hd⟩ := hb.exists_decimal
    refine ⟨d, ?_, ?_⟩
    · show RoundsTo _ _
      rw [toRat_sign n, hd, hneg]
      cases neg
      · rw [show JsonNumber.sign false = 1 from rfl, Rat.one_mul, Rat.one_mul]; exact hr
      · rw [show JsonNumber.sign true = -1 from rfl, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.one_mul]; exact hr.neg
    · unfold numberText'
      rw [ecmaScriptNumber_eq, hd, hneg]
      cases neg
      · rw [show JsonNumber.sign false = 1 from rfl, Rat.one_mul]
        exact .positive ha hs
      · rw [show JsonNumber.sign true = -1 from rfl, Rat.neg_mul, Rat.one_mul]
        refine .negative (by grind) ?_
        rw [Rat.neg_neg]
        exact .positive ha hs
  | zero sg =>
    have hn : n = zero := by
      rcases unpackFloat_zero hu with rfl | rfl
      · rw [ofFloat?_zeros.1] at h; exact (Option.some.inj h).symm
      · rw [ofFloat?_zeros.2] at h; exact (Option.some.inj h).symm
    subst hn
    refine ⟨zero.decimal, roundsToBinary64_self_iff.2 ?_, ?_⟩
    · rw [zero_toRat]; exact ⟨0, 0, by simp, by decide, by decide, by decide⟩
    · rw [zero_text, zero_toRat]; exact .zero
  | infinity sg =>
    rw [ofFloat?_other hu (by simp)] at h; cases h
  | notANumber =>
    rw [ofFloat?_other hu (by simp)] at h; cases h

/-! ## Values -/

/-- Lists of equal lengths have an element at the same places. -/
theorem getElem?_isSome_of_length {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length) {i : Nat}
    {x : α} (h : xs[i]? = some x) : ∃ y, ys[i]? = some y := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨ys[i], List.getElem?_eq_getElem (by omega)⟩

/-- A choice, for each place of two lists, of an element that is related to theirs. -/
theorem exists_list {α β γ : Type} {P : α → β → γ → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y → ∃ z, P x y z) →
      ∃ zs : List γ, zs.length = xs.length ∧
        ∀ (i : Nat) (x : α) (y : β) (z : γ), xs[i]? = some x → ys[i]? = some y → zs[i]? = some z → P x y z
  | [], [], _, _ => ⟨[], rfl, fun i _ _ _ h => by simp at h⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    obtain ⟨z, hz⟩ := h 0 x y rfl rfl
    obtain ⟨zs, hl', hzs⟩ := exists_list (P := P) (xs := xs) (ys := ys) (by simpa using hl)
      fun i x y h1 h2 => h (i + 1) x y h1 h2
    refine ⟨z :: zs, by simp [hl'], fun i x' y' z' h1 h2 h3 => ?_⟩
    cases i with
    | zero => cases h1; cases h2; cases h3; exact hz
    | succ i => exact hzs i x' y' z' h1 h2 h3

/-- **The text of `CanonicalText` is the canonical text of RFC 8785**, once the numbers are rounded to
binary64. -/
theorem canonical_of_canonicalText {v : Value} {cs : List Char} (h : CanonicalText v cs) :
    ∃ w, Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w cs := by
  induction h with
  | null => exact ⟨_, .null, .null⟩
  | true_ => exact ⟨_, .bool true, .true_⟩
  | false_ => exact ⟨_, .bool false, .false_⟩
  | number h =>
    obtain ⟨d, hd, ht⟩ := numberText_of_ofFloat? h
    exact ⟨.number d, .number hd, .number ht⟩
  | string s => exact ⟨_, .string s, canonicalString_eq_quote s ▸ .string s⟩
  | @array vs ts hl _ ih =>
    obtain ⟨ws, hw, hws⟩ := exists_list hl ih
    refine ⟨.array ws, .array hw.symm fun i v w h1 h2 => ?_, .array (hw.trans hl) fun i w t h1 h2 => ?_⟩
    · obtain ⟨t, ht⟩ := getElem?_isSome_of_length hl h1
      exact (hws i v t w h1 ht h2).1
    · obtain ⟨v, hv⟩ := getElem?_isSome_of_length hw h1
      exact (hws i v t w hv h2 h1).2
  | @object ms ts hl _ sorted ih =>
    obtain ⟨ws, hw, hws⟩ := exists_list (P := fun (m : List Char × Value) t (w : List Char × Value) =>
      w.1 = m.1 ∧ Rfc8785.RoundsNumbers m.2 w.2 ∧ Rfc8785.Canonical w.2 t) hl fun i m t h1 h2 => by
        obtain ⟨w, h3, h4⟩ := ih i m t h1 h2
        exact ⟨(m.1, w), rfl, h3, h4⟩
    have names : ws.map Prod.fst = ms.map Prod.fst := by
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_map, List.getElem?_map]
      cases h1 : ms[i]? with
      | none => rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 h1; omega)]
      | some m =>
        obtain ⟨w, h2⟩ := getElem?_isSome_of_length hw.symm h1
        obtain ⟨t, h3⟩ := getElem?_isSome_of_length hl h1
        rw [h2]
        exact congrArg some (hws i m t w h1 h3 h2).1
    have hs : ws.Pairwise fun a b => Rfc8785.Precedes (utf16String a.1) (utf16String b.1) := by
      have := (List.pairwise_map (f := Prod.fst) (R := fun a b => utf16String a < utf16String b)).2 sorted
      rw [← names, List.pairwise_map] at this
      exact this.imp Rfc8785.precedes_iff_lt.2
    have text : List.zipWith (fun m t => canonicalString m.1 ++ ':' :: t) ms ts =
        List.zipWith (fun m t => Rfc8785.quote m.1 ++ ':' :: t) ws ts := by
      have e : ∀ l : List (List Char × Value), List.zipWith (fun m t => Rfc8785.quote m.1 ++ ':' :: t) l ts =
          List.zipWith (fun a t => Rfc8785.quote a ++ ':' :: t) (l.map Prod.fst) ts := fun l => by
        rw [List.zipWith_map_left]
      rw [show canonicalString = Rfc8785.quote from funext canonicalString_eq_quote, e, e, names]
    refine ⟨.object ws, .object hw.symm (fun i m w h1 h2 => ?_) (fun i m w h1 h2 => ?_), ?_⟩
    · obtain ⟨t, ht⟩ := getElem?_isSome_of_length hl h1
      exact (hws i m t w h1 ht h2).1.symm
    · obtain ⟨t, ht⟩ := getElem?_isSome_of_length hl h1
      exact (hws i m t w h1 ht h2).2.1
    · rw [text]
      refine .object (List.Perm.refl _) hs (hw.trans hl) fun i w t h1 h2 => ?_
      obtain ⟨m, hm⟩ := getElem?_isSome_of_length hw h1
      exact (hws i m t w hm h2 h1).2.2

/-- **The canonical text of an equivalent value.** A value with distinct names that is equivalent to
that of `CanonicalText` has the same canonical text: the order of its members does not matter. -/
theorem canonical_of_equiv {v' : Value} {cs : List Char} (h : CanonicalText v' cs) :
    ∀ {v : Value}, Value.Equiv v v' → v.NamesDistinct → ∃ w, Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w cs := by
  induction h with
  | null => intro v he _; cases he; exact ⟨_, .null, .null⟩
  | true_ => intro v he _; cases he; exact ⟨_, .bool true, .true_⟩
  | false_ => intro v he _; cases he; exact ⟨_, .bool false, .false_⟩
  | number h =>
    intro v he _; cases he
    obtain ⟨d, hd, ht⟩ := numberText_of_ofFloat? h
    exact ⟨.number d, .number hd, .number ht⟩
  | string s => intro v he _; cases he; exact ⟨_, .string s, canonicalString_eq_quote s ▸ .string s⟩
  | @array vs' ts hl _ ih =>
    intro v he hd
    cases he with
    | @array vs _ hlen hall =>
    cases hd with
    | array hd =>
    have ih' : ∀ (i : Nat) (v : Value) (t : List Char), vs[i]? = some v → ts[i]? = some t →
        ∃ w, Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w t := by
      intro i v t h1 h2
      have hi := (List.getElem?_eq_some_iff.1 h1).1
      obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.1 h1
      exact ih i vs'[i] t (List.getElem?_eq_getElem (by omega)) h2 (hall i hi (by omega))
        (hd _ (List.getElem_mem hi))
    obtain ⟨ws, hw, hws⟩ := exists_list (hlen.trans hl) ih'
    refine ⟨.array ws, .array hw.symm fun i v w h1 h2 => ?_,
      .array (hw.trans (hlen.trans hl)) fun i w t h1 h2 => ?_⟩
    · obtain ⟨t, ht⟩ := getElem?_isSome_of_length (hlen.trans hl) h1
      exact (hws i v t w h1 ht h2).1
    · obtain ⟨v, hv⟩ := getElem?_isSome_of_length hw h1
      exact (hws i v t w hv h2 h1).2
  | @object ms' ts hl _ sorted ih =>
    intro v he hd
    cases he with
    | @object ms _ hdom hval =>
    cases hd with
    | object hnd hd =>
    have hnd' : (names ms').Nodup := by
      have := (List.pairwise_map (f := Prod.fst) (R := fun a b => utf16String a < utf16String b)).2 sorted
      refine this.imp fun {a b} h => ?_
      rintro rfl
      exact List.lt_irrefl _ h
    -- The member of `ms` with the name of each member of `ms'`, rounded.
    obtain ⟨ss, hs, hss⟩ := exists_list (P := fun (m : List Char × Value) t (p : List Char × Value) =>
      p.1 = m.1 ∧ ∃ x, Value.lookup ms m.1 = some x ∧ Rfc8785.RoundsNumbers x p.2 ∧ Rfc8785.Canonical p.2 t) hl
      fun i m t h1 h2 => by
        have hm : (m.1, m.2) ∈ ms' := List.mem_of_getElem? h1
        have l' : Value.lookup ms' m.1 = some m.2 := (Value.lookup_eq_some_iff hnd').2 hm
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hdom m.1).2 (by rw [l']; rfl))
        obtain ⟨w, h3, h4⟩ := ih i m t h1 h2 (hval _ _ _ hx l')
          (hd _ (Value.mem_of_lookup_eq_some hx))
        exact ⟨(m.1, w), rfl, x, hx, h3, h4⟩
    have names_ss : names ss = names ms' := by
      refine List.ext_getElem? fun i => ?_
      unfold names
      rw [List.getElem?_map, List.getElem?_map]
      cases h1 : ms'[i]? with
      | none => rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 h1; omega)]
      | some m =>
        obtain ⟨p, h2⟩ := getElem?_isSome_of_length hs.symm h1
        obtain ⟨t, h3⟩ := getElem?_isSome_of_length hl h1
        rw [h2]
        exact congrArg some (hss i m t p h1 h3 h2).1
    have hnds : (names ss).Nodup := names_ss ▸ hnd'
    -- What each name is rounded to.
    let f : List Char → Value := fun k => (Value.lookup ss k).getD .null
    have hf : ∀ p ∈ ss, f p.1 = p.2 := fun p hp => by
      show (Value.lookup ss p.1).getD .null = p.2
      rw [(Value.lookup_eq_some_iff hnds).2 hp]; rfl
    have ss_eq : ss = (names ss).map fun k => (k, f k) := by
      unfold names
      rw [List.map_map]
      conv => lhs; rw [← List.map_id ss]
      exact List.map_congr_left fun p hp => by
        show p = (p.1, f p.1)
        rw [hf p hp]
    have mem_ms : ∀ k, k ∈ names ms ↔ k ∈ names ms' := fun k => by
      have e : ∀ l : List (List Char × Value), k ∈ names l ↔ (Value.lookup l k).isSome := fun l => by
        rw [Value.lookup_isSome]
        unfold names
        simp only [List.mem_map]
        exact ⟨fun ⟨p, hp, e⟩ => ⟨p.2, e ▸ hp⟩, fun ⟨x, hx⟩ => ⟨_, hx, rfl⟩⟩
      rw [e, e, hdom]
    -- Each member of `ms` is rounded to the value of its name.
    have round : ∀ p ∈ ms, Rfc8785.RoundsNumbers p.2 (f p.1) := fun p hp => by
      have hk : p.1 ∈ names ss := names_ss ▸ (mem_ms p.1).1 (List.mem_map_of_mem hp)
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hk
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      obtain ⟨m, hm⟩ := getElem?_isSome_of_length hs (List.getElem?_eq_getElem hi)
      obtain ⟨t, ht⟩ := getElem?_isSome_of_length hl hm
      obtain ⟨e1, x, hx, hr, -⟩ := hss i m t ss[i] hm ht (List.getElem?_eq_getElem hi)
      rw [← e1, e] at hx
      rw [(Value.lookup_eq_some_iff hnd).2 hp] at hx
      cases hx
      rw [← e, hf _ hq]
      exact hr
    let ws := ms.map fun p => (p.1, f p.1)
    have hp : ws.Perm ss := by
      rw [ss_eq]
      have : ws = (names ms).map fun k => (k, f k) := by unfold ws names; rw [List.map_map]; rfl
      rw [this]
      refine List.Perm.map _ ((List.perm_ext_iff_of_nodup hnd hnds).2 fun k => ?_)
      rw [mem_ms, names_ss]
    have hsort : ss.Pairwise fun a b => Rfc8785.Precedes (utf16String a.1) (utf16String b.1) := by
      have := (List.pairwise_map (f := Prod.fst) (R := fun a b => utf16String a < utf16String b)).2 sorted
      rw [show ms'.map Prod.fst = names ms' from rfl, ← names_ss, names, List.pairwise_map] at this
      exact this.imp Rfc8785.precedes_iff_lt.2
    have text : List.zipWith (fun m t => canonicalString m.1 ++ ':' :: t) ms' ts =
        List.zipWith (fun m t => Rfc8785.quote m.1 ++ ':' :: t) ss ts := by
      have e : ∀ l : List (List Char × Value), List.zipWith (fun m t => Rfc8785.quote m.1 ++ ':' :: t) l ts =
          List.zipWith (fun a t => Rfc8785.quote a ++ ':' :: t) (names l) ts := fun l => by
        unfold names; rw [List.zipWith_map_left]
      rw [show canonicalString = Rfc8785.quote from funext canonicalString_eq_quote, e, e, names_ss]
    refine ⟨.object ws, .object (by simp [ws]) (fun i m w h1 h2 => ?_) (fun i m w h1 h2 => ?_), ?_⟩
    · simp only [ws, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
      rw [← h2]
    · simp only [ws, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at h2
      rw [← h2]
      exact round m (List.mem_of_getElem? h1)
    · rw [text]
      refine .object hp hsort (hs.trans hl) fun i p t h1 h2 => ?_
      obtain ⟨m, hm⟩ := getElem?_isSome_of_length hs h1
      obtain ⟨-, -, -, -, hc⟩ := hss i m t p hm h2 h1
      exact hc

end Internal

open Internal in
/-- **The canonical text of RFC 8785.** The text that `Json.writeCanonical` writes is the canonical text
(`Rfc8785.Canonical`) of the tree's value with its numbers rounded to binary64, up to the order of
the members. -/
theorem Json.writeCanonical_rfc8785 {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v w, Value.Equiv v j.value ∧ Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w s.toList := by
  obtain ⟨v, he, hc⟩ := writeCanonical_canonical h
  obtain ⟨w, hr, hw⟩ := canonical_of_canonicalText hc
  exact ⟨v, w, he, hr, hw⟩


/-! ## From bytes to the canonical text -/

open Internal in
/-- **From bytes to the canonical text of RFC 8785.** If the bytes are read as a tree with the strict
options and the tree has a canonical text, then the bytes are a JSON text in the strict reading (no
repeated name after the escapes are decoded, no lone surrogate, no byte order mark), and the text is
their canonical form, `Rfc8785.Canonicalizes`. -/
theorem Json.canonicalizes {a : ByteArray} {j : Json} {s : String}
    (hp : Json.parseBytes a { repeatedNames := .reject, loneSurrogates := .reject } = .ok j)
    (hw : j.writeCanonical = .ok s) : Rfc8785.Canonicalizes a.data.toList (utf8String s.toList) := by
  obtain ⟨v, hv, he⟩ := Fuzz.parse_value_checker rfl hp
  have hs : StrictBytes a.data.toList v := evaluateBytes_iff.1 hv
  obtain ⟨v', he', hc⟩ := writeCanonical_canonical hw
  have hd : v.NamesDistinct := by
    obtain ⟨c, -, hc⟩ := hs
    exact Content.value?_namesDistinct hc
  obtain ⟨w, hr, hw⟩ := canonical_of_equiv hc (he.trans he'.symm) hd
  exact ⟨v, w, hs, hr, _, hw, rfl⟩

/-- **What the strict options refuse**: the bytes to which the specification's strict reading gives no
value. -/
theorem Json.strict_refuses {bs : List UInt8} (h : evaluateBytes .strict bs = none) :
    ¬ ∃ j, Json.parseBytes ⟨bs.toArray⟩ { repeatedNames := .reject, loneSurrogates := .reject } = .ok j := by
  intro hj
  have := ((Fuzz.parse_iff_checker ⟨bs.toArray⟩ (o := { repeatedNames := .reject, loneSurrogates := .reject }) rfl
    rfl).1 hj).1
  change (evaluateBytes .strict bs).isSome = true at this
  rw [h] at this
  cases this

namespace Internal

/-- A name repeated by an escape, `{"a":true,"\u0061":false}`, is refused. -/
theorem strict_escaped_name : ¬ ∃ j, Json.parseBytes ⟨(utf8String "{\"a\":true,\"\\u0061\":false}".toList).toArray⟩
    { repeatedNames := .reject, loneSurrogates := .reject } = .ok j :=
  Json.strict_refuses (by decide +kernel)

/-- A lone surrogate in a name, `{"\ud800":1}`, is refused. -/
theorem strict_lone_surrogate : ¬ ∃ j, Json.parseBytes ⟨(utf8String "{\"\\ud800\":1}".toList).toArray⟩
    { repeatedNames := .reject, loneSurrogates := .reject } = .ok j :=
  Json.strict_refuses (by decide +kernel)

/-- A byte order mark is refused. -/
theorem strict_byte_order_mark : ¬ ∃ j, Json.parseBytes ⟨#[0xEF, 0xBB, 0xBF, 0x31]⟩
    { repeatedNames := .reject, loneSurrogates := .reject } = .ok j :=
  Json.strict_refuses (by decide +kernel)

end Internal

end JsonLib
