/-
# Typed reading

`JsonMeans α` states for a type `α` which data may be read from which content (`Means`), and `FromJsonSpec α` that its reader
does this: what it returns is right, and it returns something wherever there is something right to return. There is an
instance for each type of the library; that of a compound type such as `Array (Nat × String)` is composed from those of its
parts. The statement is made for each bound on the size of a node (`FromJsonSpecBelow`), so that for
a recursive type it can be proved by induction. `fromBytes?_ok` and `fromBytes?_exists` bring this to texts in bytes,
`fromString?_ok` and `fromString?_exists` to strings, for all options.
-/
module

import all JsonLib.Doc
public import JsonLibVerif.Conforms
public import JsonLibVerif.Float
public import JsonLibVerif.Strings
public import JsonLibVerif.Numbers
public import JsonLibVerif.Walk
public import JsonLibVerif.WriteNumber
public import JsonLib.Fields
public import Std.Data.String.ToNat

public section

namespace JsonLib

open JsonSpec Internal

/-- Which data of the type `α` are right for which content. -/
class JsonMeans (α : Type) where
  /-- With the options `o`, `x` is right for a node that says `c`. -/
  Means (o : ReadOptions) (c : Content) (x : α) : Prop
  /-- What is right for a field of this type that is absent; `none`: nothing, the field is required. -/
  absent : Option α := none

export JsonMeans (Means absent)

/-- What the reader of `α` does, for nodes with fewer than `b` entries from them on (`Internal.Doc.Node.rest`). -/
class FromJsonSpecBelow (b : Nat) (α : Type) [FromJson α] [JsonMeans α] : Prop where
  reads_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hb : (Internal.Doc.Node.rest n) < b) {x : α} :
    FromJson.read n = .ok x → Means d.options c x
  /-- Something is returned wherever something is right, if every integer of the document is written as the option `integers`
  asks (`Doc.PlainIntegers`: in plain digits, unless the option is `.whole`). -/
  reads_exists {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hb : (Internal.Doc.Node.rest n) < b)
    (hp : d.PlainIntegers) : (∃ x : α, Means d.options c x) → ∃ x : α, FromJson.read n = .ok x
  /-- The reader and `JsonMeans` agree on absent fields. -/
  onMissing_eq : (FromJson.onMissing : Option α) = absent := by rfl

/-- What the reader of `α` does, in terms of the content: for every node (`FromJsonSpec.reads_ok`, `FromJsonSpec.reads_exists`). -/
abbrev FromJsonSpec (α : Type) [FromJson α] [JsonMeans α] : Prop := ∀ b, FromJsonSpecBelow b α

theorem FromJsonSpecBelow.mono {α : Type} [FromJson α] [JsonMeans α] {b b' : Nat} (h : FromJsonSpecBelow b α) (hb : b' ≤ b) :
    FromJsonSpecBelow b' α :=
  ⟨fun h' hb' => h.reads_ok h' (by omega), fun h' hb' => h.reads_exists h' (by omega), h.onMissing_eq⟩

namespace FromJsonSpec

variable {d : Doc} {n : d.Node} {c : Content}

/-- What is returned is right. -/
theorem reads_ok {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) {x : α} :
    FromJson.read n = .ok x → Means d.options c x := FromJsonSpecBelow.reads_ok h (Nat.lt_succ_self _)

/-- Something is returned wherever something is right. -/
theorem reads_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) (hp : d.PlainIntegers) :
    (∃ x : α, Means d.options c x) → ∃ x : α, FromJson.read n = .ok x :=
  FromJsonSpecBelow.reads_exists h (Nat.lt_succ_self _) hp

/-- Where at most one datum is right, this is an equivalence. -/
theorem reads_iff {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) (hp : d.PlainIntegers)
    (hu : ∀ {x y : α}, Means d.options c x → Means d.options c y → x = y) {x : α} :
    FromJson.read n = .ok x ↔ Means d.options c x := by
  refine ⟨reads_ok h, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := reads_exists h hp ⟨x, hx⟩
  rw [hy, hu hx (reads_ok h hy)]

/-- An error is reported only where nothing is right. -/
theorem reads_error {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] (h : n.Says c) (hp : d.PlainIntegers) {e : d.Error}
    (he : FromJson.read (α := α) n = .error e) : ¬ ∃ x : α, Means d.options c x := fun hx => by
  obtain ⟨y, hy⟩ := reads_exists h hp hx
  rw [he] at hy; cases hy

end FromJsonSpec

/-! ## Scalars -/

instance : JsonMeans Bool where
  Means _ c x := c = .bool x

instance {b : Nat} : FromJsonSpecBelow b Bool where
  reads_ok h _ := h.bool?.1
  reads_exists h _ _ := fun ⟨x, hx⟩ => ⟨x, h.bool?.2 hx⟩

/-- The string for the code units `us`; lone surrogates are replaced if the option says so, otherwise there is none. -/
@[expose] def ReadOptions.text (o : ReadOptions) (us : List UInt16) : Option String :=
  if o.loneSurrogates = .replace then some (String.ofList ((characters us).map (·.getD '�')))
  else ((characters us).mapM id).map String.ofList

instance : JsonMeans String where
  Means o c x := ∃ us, c = .string us ∧ o.text us = some x

instance {b : Nat} : FromJsonSpecBelow b String where
  reads_ok h _ := h.str?_ok.1
  reads_exists h _ _ := fun ⟨x, hx⟩ => ⟨x, h.str?_ok.2 hx⟩

instance : JsonMeans JsonNumber where
  Means _ c x := c = .number x.decimal

instance {b : Nat} : FromJsonSpecBelow b JsonNumber where
  reads_ok h _ := h.num?_ok.1
  reads_exists h _ _ := fun ⟨x, hx⟩ => ⟨x, h.num?_ok.2 hx⟩

/-- Every number that is an integer, of any size; with `integers := .whole` and a limit, only if it needs no more zeros. How the
number is written is not content: that it is written in plain digits where the option asks for them is the hypothesis
`Doc.PlainIntegers` of `reads_exists`, and `Doc.Node.Says.int?_ok` says exactly what the reader does. -/
instance : JsonMeans Int where
  Means o c i := ∃ x, c = .number x ∧ x.toRat = i ∧ (o.integers = .whole → JsonNumber.Allows o.maxZeros x.exponent.toNat)

theorem Doc.Node.IntegerOk.allows {d : Doc} {n : d.Node} {x : Decimal} (h : n.IntegerOk x) :
    d.options.integers = .whole → JsonNumber.Allows d.options.maxZeros x.exponent.toNat := by
  intro hw; unfold Doc.Node.IntegerOk at h; rw [ite_eq_left hw] at h; exact h

instance {b : Nat} : FromJsonSpecBelow b Int where
  reads_ok h _ _ hx := by
    obtain ⟨x, hc, hv, hk⟩ := h.int?_ok.1 hx
    exact ⟨x, hc, hv, hk.allows⟩
  reads_exists h _ hp := fun ⟨i, x, hc, hv, hz⟩ => by
    subst hc
    exact ⟨i, h.int?_ok.2 ⟨x, rfl, hv, h.integerOk hp ⟨i, hv⟩ hz⟩⟩

instance : JsonMeans Nat where
  Means o c i := ∃ x, c = .number x ∧ x.toRat = i ∧ (o.integers = .whole → JsonNumber.Allows o.maxZeros x.exponent.toNat)

instance {b : Nat} : FromJsonSpecBelow b Nat where
  reads_ok h _ _ hx := by
    obtain ⟨x, hc, hv, hk⟩ := h.nat?_ok.1 hx
    exact ⟨x, hc, hv, hk.allows⟩
  reads_exists h _ hp := fun ⟨i, x, hc, hv, hz⟩ => by
    subst hc
    exact ⟨i, h.nat?_ok.2 ⟨x, rfl, hv, h.integerOk hp ⟨i, by rw [hv]; rfl⟩ hz⟩⟩

theorem read_int64 {d : Doc} {n : d.Node} : FromJson.read (α := Int64) n =
    match n.intNum? "Int64" with
    | .ok y => match y.toInt64? with | some x => .ok x | none => n.fail (.outOfRange "Int64")
    | .error e => .error e := rfl

theorem read_int64_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {u : Int64} :
    FromJson.read n = .ok u ↔ ∃ x, c = .number x ∧ x.toRat = u.toInt ∧ (d.options.integers = .whole ∨ n.WrittenPlain) := by
  rw [read_int64]
  constructor
  · intro h'
    split at h'
    · next y hy =>
      split at h'
      · next x hx => cases h'; obtain ⟨e, hw⟩ := h.intNum?_ok.1 hy; exact ⟨_, e, JsonNumber.toInt64?_eq.1 hx, hw⟩
      · cases h'
    · cases h'
  · rintro ⟨x, rfl, hx, hw⟩
    obtain ⟨y, -, rfl⟩ := h.number
    rw [h.intNum?_ok.2 ⟨rfl, hw⟩]; simp only; rw [JsonNumber.toInt64?_eq.2 hx]

instance : JsonMeans Int64 where
  Means _ c u := ∃ x, c = .number x ∧ x.toRat = u.toInt

instance {b : Nat} : FromJsonSpecBelow b Int64 where
  reads_ok h _ _ hx := by obtain ⟨x, hc, hv, -⟩ := (read_int64_ok h).1 hx; exact ⟨x, hc, hv⟩
  reads_exists h _ hp := fun ⟨u, x, hc, hv⟩ => by
    subst hc
    refine ⟨u, (read_int64_ok h).2 ⟨x, rfl, hv, ?_⟩⟩
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr (hp _ x h ⟨_, hv⟩)

/-! ## Natural numbers in strings -/

private theorem digit_digitChar {c : Char} (hc : c.isDigit) : c.toNat - 48 < 10 ∧ Nat.toDigits 10 (c.toNat - 48) = [c] := by
  have h : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [Char.isDigit, UInt32.le_iff_toNat_le] using hc
  have hc : IsDigit c := h
  have hl := (Nat.length_toDigits_le_iff (b := 10) (k := 1) (by decide) (by decide)).2 (show c.toNat - 48 < 10 ^ 1 by omega)
  have := Nat.length_toDigits_pos (b := 10) (n := c.toNat - 48)
  refine ⟨by omega, digits_ext toDigits_digits (by simpa using hc) (by rw [List.length_singleton]; omega) ?_⟩
  rw [Internal.digitsVal_toDigits, digitsVal_cons, digit_val]; simp

private theorem toDigits_ofDigitChars : ∀ {l : List Char} {n : Nat}, 0 < n → (∀ c ∈ l, c.isDigit) →
    Nat.toDigits 10 (Nat.ofDigitChars 10 l n) = Nat.toDigits 10 n ++ l
  | [], n, _, _ => by simp
  | c :: l, n, hn, hl => by
    obtain ⟨h1, h2⟩ := digit_digitChar (hl c (by simp))
    rw [Nat.ofDigitChars_cons, show '0'.toNat = 48 from rfl,
      toDigits_ofDigitChars (by omega) fun c hc => hl c (by simp [hc]), ← Nat.toDigits_append_toDigits (by decide) hn h1, h2]
    simp

private theorem toDigits_numeral {c : Char} {l : List Char} (hl : ∀ x ∈ c :: l, x.isDigit) (h0 : c ≠ '0' ∨ l = []) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 (c :: l) 0) = c :: l := by
  obtain ⟨h1, h2⟩ := digit_digitChar (hl c (by simp))
  rw [Nat.ofDigitChars_cons, Nat.mul_zero, Nat.zero_add, show '0'.toNat = 48 from rfl]
  rcases h0 with h0 | rfl
  · have : c.toNat - 48 ≠ 0 := fun h => by rw [h] at h2; exact h0 (by simpa using h2.symm)
    rw [toDigits_ofDigitChars (by omega) fun x hx => hl x (by simp [hx]), h2]; rfl
  · simpa using h2

private theorem toDigits_head {n : Nat} : (Nat.toDigits 10 n).head? = some '0' → n = 0 := by
  induction n using Nat.base_induction 10 (by decide) with
  | single m hm =>
    rw [Nat.toDigits_of_lt_base hm]
    intro h
    have := Nat.toNat_digitChar_sub_48_of_lt_ten hm
    rw [show m.digitChar = '0' by simpa using h] at this
    exact this.symm
  | digit m k hk hm ih =>
    rw [← Nat.toDigits_append_toDigits (by decide) hm hk, List.head?_append]
    intro h
    cases h' : (Nat.toDigits 10 m).head? with
    | none => simp at h'
    | some c => rw [h'] at h ih; have := ih (by simpa using h); omega

/-- `isNumeral` recognizes the strings that `toString` gives for natural numbers. -/
theorem isNumeral_iff {s : String} : isNumeral s = true ↔ ∃ k : Nat, s = toString k := by
  have h0 : s.utf8ByteSize = 0 ↔ s.toList = [] := by rw [String.utf8ByteSize_eq_zero_iff, String.toList_eq_nil_iff]
  simp only [isNumeral, String.front?_eq, String.all_bool_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true, h0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hs := utf8ByteSize_ascii (s := s) fun c hc => by
      have := h3 c hc; simp [Char.isDigit, UInt32.le_iff_toNat_le] at this; omega
    obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil h1
    rw [hs] at h2
    rw [e] at h2 h3
    refine ⟨_, String.toList_inj.1 (e.trans ((toDigits_numeral h3 ?_).symm.trans Nat.toList_repr.symm))⟩
    simpa using h2
  · rintro ⟨k, rfl⟩
    have hl : (toString k).toList = Nat.toDigits 10 k := Nat.toList_repr
    rw [show (toString k).utf8ByteSize = (Nat.toDigits 10 k).length from repr_size k, hl]
    refine ⟨⟨Nat.toDigits_ne_nil, ?_⟩, fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩
    by_cases h : (Nat.toDigits 10 k).head? = some '0'
    · rw [toDigits_head h]; exact .inr (by rw [Nat.toDigits_zero]; rfl)
    · exact .inl h

theorem Doc.Node.Says.numeral? {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {s : String} :
    n.numeral? = some s ↔ ∃ us, ∃ k : Nat, c = .string us ∧ d.options.text us = some (toString k) ∧ s = toString k := by
  unfold Doc.Node.numeral?
  constructor
  · intro h'
    split at h'
    · next hr =>
      split at h'
      · next hn =>
        cases h'
        obtain ⟨k, rfl⟩ := isNumeral_iff.1 hn
        obtain ⟨us, h1, h2⟩ := h.str?_ok.1 hr
        exact ⟨us, k, h1, h2, rfl⟩
      · cases h'
    · cases h'
  · rintro ⟨us, k, rfl, hs, rfl⟩
    rw [h.str?_ok.2 ⟨us, rfl, hs⟩]
    exact ite_eq_left (isNumeral_iff.2 ⟨k, rfl⟩)

theorem Doc.Node.Says.natInString? {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {bits : Nat} (hb : 0 < bits) {α : Type}
    {f : Nat → α} {x : α} : n.natInString? bits f = some x ↔
      ∃ us, ∃ k : Nat, c = .string us ∧ d.options.text us = some (toString k) ∧ k < 2 ^ bits ∧ f k = x := by
  have key : ∀ {k : Nat}, n.numeral? = some (toString k) →
      n.natInString? bits f = if k < 2 ^ bits then some (f k) else none := by
    intro k hs
    unfold Doc.Node.natInString?
    rw [hs]
    simp only
    rw [show (toString k).utf8ByteSize = (Nat.toDigits 10 k).length from repr_size k,
      show (toString k).toNat? = some k from Nat.toNat?_repr k]
    simp only [belowPow2_iff]
    split
    · next hl =>
      rw [ite_eq_right]
      intro hk
      have := (Nat.length_toDigits_le_iff (b := 10) (n := k) (by decide) hb).2
        (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_left (by decide) bits))
      omega
    · rfl
  constructor
  · intro h'
    cases hr : n.numeral? with
    | none => unfold Doc.Node.natInString? at h'; rw [hr] at h'; cases h'
    | some s =>
      obtain ⟨us, k, h1, h2, rfl⟩ := h.numeral?.1 hr
      rw [key hr] at h'
      split at h'
      · next hk => exact ⟨us, k, h1, h2, hk, Option.some.inj h'⟩
      · cases h'
  · rintro ⟨us, k, h1, h2, hk, rfl⟩
    rw [key (h.numeral?.2 ⟨us, k, h1, h2, rfl⟩), ite_eq_left hk]

/-- The content is a number with the value `k`, or, with `digitStrings := true`, the string of the digits of `k`, as `toString`
writes them. This is what is right for the types `UInt64` and `USize`. -/
@[expose] def IsNatOrDigits (o : ReadOptions) (c : Content) (k : Nat) : Prop :=
  (∃ x, c = .number x ∧ x.toRat = k) ∨ o.digitStrings = true ∧ ∃ us, c = .string us ∧ o.text us = some (toString k)

/-- The readers of `UInt64` and `USize`, with `f` and `g` inverse to each other in the range and `conv` the conversion of a number. -/
theorem Doc.Node.Says.natOrDigits? {α : Type} {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {bits : Nat} (hb : 0 < bits)
    {type : String} {conv : JsonNumber → Option α} {f : Nat → α} {g : α → Nat} (hc : ∀ {y x}, conv y = some x ↔ y.decimal.toRat = g x)
    (hr : ∀ x, g x < 2 ^ bits) (hg : ∀ x, f (g x) = x) (hf : ∀ k, k < 2 ^ bits → g (f k) = k) {x : α} :
    n.natOrDigits? bits type conv f = .ok x ↔
      IsNatOrDigits d.options c (g x) ∧ (∀ x, c = .number x → d.options.integers = .whole ∨ n.WrittenPlain) := by
  unfold Doc.Node.natOrDigits?
  constructor
  · intro h'
    split at h'
    · next hx =>
      cases h'
      split at hx
      · next y hy =>
        obtain ⟨e, hw⟩ := h.intNum?_ok.1 hy
        exact ⟨.inl ⟨_, e, hc.1 hx⟩, fun _ _ => hw⟩
      · split at hx
        · next hw =>
          obtain ⟨us, k, h1, h2, hk, rfl⟩ := (h.natInString? hb).1 hx
          exact ⟨.inr ⟨hw, us, h1, by rw [hf k hk]; exact h2⟩, fun _ e => nomatch h1.symm.trans e⟩
        · cases hx
    · cases h'
  · rintro ⟨⟨x, rfl, hx⟩ | ⟨hw, us, rfl, hs⟩, hp⟩
    · obtain ⟨y, -, rfl⟩ := h.number
      rw [h.intNum?_ok.2 ⟨rfl, hp _ rfl⟩]; simp only; rw [hc.2 hx]
    · cases hy : n.intNum? type with
      | ok y => cases (h.intNum?_ok.1 hy).1
      | error e => simp only; rw [ite_eq_left hw, (h.natInString? hb).2 ⟨us, _, rfl, hs, hr x, hg x⟩]

/-- In a document where integers are written as the options ask, the second condition of `natOrDigits?` follows from the first. -/
theorem IsNatOrDigits.plain {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hp : d.PlainIntegers) {k : Nat}
    (hk : IsNatOrDigits d.options c k) : ∀ x, c = .number x → d.options.integers = .whole ∨ n.WrittenPlain := by
  intro x hx
  rcases hp with hp | hp
  · exact .inl hp
  · subst hx
    rcases hk with ⟨y, e, hy⟩ | ⟨-, us, e, -⟩
    · cases e; exact .inr (hp _ _ h ⟨k, by rw [hy]; rfl⟩)
    · cases e

theorem read_uint64_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {u : UInt64} :
    FromJson.read n = .ok u ↔ IsNatOrDigits d.options c u.toNat ∧ (∀ x, c = .number x → d.options.integers = .whole ∨ n.WrittenPlain) :=
  h.natOrDigits? (by decide) JsonNumber.toUInt64?_eq UInt64.toNat_lt (fun _ => UInt64.ofNat_toNat)
    fun _ h => UInt64.toNat_ofNat_of_lt' h

instance : JsonMeans UInt64 where
  Means o c u := IsNatOrDigits o c u.toNat

instance {b : Nat} : FromJsonSpecBelow b UInt64 where
  reads_ok h _ _ hx := ((read_uint64_ok h).1 hx).1
  reads_exists h _ hp := fun ⟨x, hx⟩ => ⟨x, (read_uint64_ok h).2 ⟨hx, hx.plain h hp⟩⟩

/-- `f` is the float for the number `x`: `x` rounded as the specification says, or an infinity beyond the range.

This does not say which of the two zeros `f` is, since `floatValue` is 0 for both. A number that is 0 gives `0.0`, also
if it is written `-0.0` (`JsonNumber.toFloat_zero`); a negative number that is rounded to zero gives `-0.0`. -/
@[expose] def IsFloatOf (x : Decimal) (f : Float) : Prop :=
  (x.InBinary64Range → ∃ x', RoundsToBinary64 x x' ∧ floatValue f = some x'.toRat) ∧
    (¬ x.InBinary64Range → f = if x.coefficient < 0 then -Float.inf else Float.inf)

theorem JsonNumber.isFloatOf (y : JsonNumber) : IsFloatOf y.decimal y.toFloat := by
  refine ⟨JsonNumber.toFloat_rounds, fun h => ?_⟩
  rw [JsonNumber.toFloat_overflow h]
  have e : y.decimal.coefficient < 0 ↔ y.neg = true := by
    show (Internal.JsonNumber.signed y) < 0 ↔ _
    have := y.reduced
    unfold Internal.JsonNumber.signed
    cases hn : y.neg with
    | false => simp only [Bool.false_eq_true, ite_false, iff_false]; omega
    | true => simp only [hn, Bool.true_eq_false, false_and, or_false] at this; simp only [ite_true, iff_true]; omega
  simp only [e]

/-- `JsonNumber` has one zero, and its float is the positive one. -/
theorem JsonNumber.toFloat_zero : JsonNumber.zero.toFloat = Float.ofBits 0 := by
  have h : ∀ a b : Float, a.toBits = b.toBits → a = b := fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by cases h; rfl
  exact h _ _ (by decide +kernel)

/-- `f` is the infinity, or NaN ("not a number"), for which the string `s` stands. -/
@[expose] def IsFloatNamed (s : String) (f : Float) : Prop :=
  s = "Infinity" ∧ f = Float.inf ∨ s = "-Infinity" ∧ f = -Float.inf ∨ s = "NaN" ∧ f = Float.nan

theorem Doc.Node.Says.floatNamed? {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {f : Float} :
    n.floatNamed? = some f ↔ ∃ us s, c = .string us ∧ d.options.text us = some s ∧ IsFloatNamed s f := by
  unfold Doc.Node.floatNamed?
  cases c with
  | string us =>
    have hs := h.saysString
    rw [ite_eq_left hs.code]
    have e : ∀ s, n.isString s = true ↔ d.options.text us = some s := fun s => hs.isString
    simp only [e, IsFloatNamed, Content.string.injEq]
    constructor
    · intro h'
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inl ⟨rfl, rfl⟩⟩
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inr (.inl ⟨rfl, rfl⟩)⟩
      split at h'
      · next h1 => cases h'; exact ⟨us, _, rfl, h1, .inr (.inr ⟨rfl, rfl⟩)⟩
      · cases h'
    · rintro ⟨_, s, rfl, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rw [h1] <;> simp
  | bool b => cases b <;> simp [h.code, codeOf, kTrue, kFalse, kString]
  | _ => simp [h.code, codeOf, kNumber, kString, kArray, kObject, kNull]

theorem Doc.Node.Says.float?_ok {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {f : Float} :
    n.float? = .ok f ↔ ∃ y : JsonNumber, c = .number y.decimal ∧ f = y.toFloat := by
  unfold Doc.Node.float?
  constructor
  · intro hf
    split at hf
    · next y hy => cases hf; exact ⟨y, h.num?_ok.1 hy, rfl⟩
    · cases hf
  · rintro ⟨y, hy, rfl⟩
    rw [h.num?_ok.2 hy]

/-- A number gives its float; three strings give the infinities and NaN. -/
instance : JsonMeans Float where
  Means o c f := (∃ x, c = .number x ∧ IsFloatOf x f) ∨
    ∃ us s, c = .string us ∧ o.text us = some s ∧ IsFloatNamed s f

instance {b : Nat} : FromJsonSpecBelow b Float where
  reads_ok {d n c} h _ {f} hf := by
    simp only [FromJson.read] at hf
    split at hf
    · next y hy =>
      cases hf
      obtain ⟨y, hc, rfl⟩ := h.float?_ok.1 hy
      exact .inl ⟨_, hc, y.isFloatOf⟩
    · split at hf
      · next y hy => cases hf; exact .inr (h.floatNamed?.1 hy)
      · cases hf
  reads_exists {d n c} h _ _ := by
    simp only [FromJson.read]
    rintro ⟨f, ⟨x, rfl, _⟩ | hf⟩
    · obtain ⟨y, hy, rfl⟩ := h.number
      exact ⟨y.toFloat, by rw [h.float?_ok.2 ⟨y, rfl, rfl⟩]⟩
    · have hf := h.floatNamed?.2 hf
      cases n.float? with
      | ok x => exact ⟨x, rfl⟩
      | error e => exact ⟨f, by rw [hf]⟩

/-- The tree is the value that the options give to the content, up to the order of members. -/
instance : JsonMeans Json where
  Means o c j := ∃ v, c.value? o.policy = some v ∧ Value.Equiv v j.value

instance {b : Nat} : FromJsonSpecBelow b Json where
  reads_ok h _ := h.toJson_ok
  reads_exists {d n c} h _ _ := by
    rintro ⟨_, v, hv, _⟩
    rcases h.toJson with ⟨_, j, _, hj, _⟩ | ⟨hn, _⟩
    · exact ⟨j, hj⟩
    · rw [hn] at hv; cases hv

/-! ## Arrays -/

section
variable {ε α β : Type} (g : β → Except ε α)

/-- The loop of `readArray`. -/
@[expose] def pushRead (xs : Array α) (m : β) : Except ε (Array α) :=
  match g m with
  | .ok x => .ok (xs.push x)
  | .error e => .error e

theorem pushRead_ok : ∀ {l : List β} {a xs : Array α}, l.foldlM (pushRead g) a = .ok xs →
    ∃ ys : List α, xs = a ++ ys.toArray ∧ ys.length = l.length ∧
      ∀ i (h : i < l.length) (h' : i < ys.length), g l[i] = .ok ys[i]
  | [], a, xs, h => by cases h; exact ⟨[], by simp, rfl, fun i h => by simp at h⟩
  | m :: l, a, xs, h => by
    rw [List.foldlM_cons] at h
    cases hm : g m with
    | error e => rw [pushRead, hm] at h; cases h
    | ok x =>
      have h : l.foldlM (pushRead g) (a.push x) = .ok xs := by rw [pushRead, hm] at h; exact h
      obtain ⟨ys, h1, h2, h3⟩ := pushRead_ok h
      refine ⟨x :: ys, by rw [h1]; simp, by simp [h2], fun i hi hi' => ?_⟩
      cases i with
      | zero => exact hm
      | succ i => exact h3 i (by simpa using hi) (by simpa using hi')

theorem pushRead_exists : ∀ {l : List β} {a : Array α}, (∀ m ∈ l, ∃ x, g m = .ok x) →
    ∃ xs, l.foldlM (pushRead g) a = .ok xs
  | [], a, _ => ⟨a, rfl⟩
  | m :: l, a, h => by
    obtain ⟨x, hx⟩ := h m (by simp)
    obtain ⟨xs, hxs⟩ := pushRead_exists (l := l) (a := a.push x) fun m hm => h m (by simp [hm])
    exact ⟨xs, by rw [List.foldlM_cons, pushRead, hx]; exact hxs⟩

/-- The error is that of the first element that cannot be read. -/
theorem pushRead_error : ∀ {l : List β} {a : Array α} {e : ε}, l.foldlM (pushRead g) a = .error e →
    ∃ i, ∃ h : i < l.length, g l[i] = .error e ∧ ∀ j (hj : j < i), ∃ x, g l[j] = .ok x
  | [], a, e, h => by cases h
  | m :: l, a, e, h => by
    rw [List.foldlM_cons] at h
    cases hm : g m with
    | error e' =>
      rw [pushRead, hm] at h; cases h
      exact ⟨0, by simp, hm, fun j hj => by omega⟩
    | ok x =>
      have h : l.foldlM (pushRead g) (a.push x) = .error e := by rw [pushRead, hm] at h; exact h
      obtain ⟨i, h1, h2, h3⟩ := pushRead_error h
      refine ⟨i + 1, by simpa using h1, h2, fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨x, hm⟩
      | succ j => exact h3 j (by omega)
end

namespace Doc.Node

variable {d : Doc} {n : d.Node} {c : Content} {α : Type} [FromJson α]

theorem readArray_eq :
    n.readArray α = n.foldElems (pushRead fun m => FromJson.read (α := α) m) #[] := by
  unfold readArray
  congr 1
  · funext xs m
    unfold pushRead
    simp only
    cases FromJson.read (α := α) m <;> rfl
  · split <;> rfl

theorem readArray_wrongType (h : n.Says c) (hc : ∀ cs, c ≠ .array cs) :
    n.readArray α = n.wrongType "array" := by
  unfold readArray foldElems
  rw [ite_eq_right]
  rw [h.code]
  cases c with
  | array cs => exact absurd rfl (hc cs)
  | bool b => cases b <;> decide
  | _ => simp [codeOf, kNumber, kString, kArray, kObject, kNull]

end Doc.Node

/-- As many data as elements, each right for its element. -/
instance {α : Type} [JsonMeans α] : JsonMeans (Array α) where
  Means o c xs := ∃ cs, c = .array cs ∧ xs.size = cs.length ∧
    ∀ i (h : i < cs.length) (h' : i < xs.size), Means o cs[i] xs[i]

theorem Doc.Node.Says.elems_inside {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {ns : List d.Node}
    (hf : ∀ {β : Type} (f : β → d.Node → Except d.Error β) (x : β), n.foldElems f x = ns.foldlM f x) {m : d.Node}
    (hm : m ∈ ns) : (Internal.Doc.Node.rest m) < (Internal.Doc.Node.rest n) := by
  have hns : n.elems? = .ok ns.toArray := by
    rw [Node.elems?, hf, foldlM_push]; simp
  exact h.rest_lt (elems?_inside hns (by simpa using hm))

instance {b : Nat} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpecBelow b α] : FromJsonSpecBelow b (Array α) where
  reads_ok {d n c} h hb {xs} hx := by
    have hx : n.readArray α = .ok xs := hx
    by_cases hc : ∃ cs, c = .array cs
    · obtain ⟨cs, rfl⟩ := hc
      obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
      rw [Doc.Node.readArray_eq, h3] at hx
      obtain ⟨ys, rfl, h4, h5⟩ := pushRead_ok _ hx
      refine ⟨cs, rfl, by simp [h4, h1], fun i hi hi' => ?_⟩
      have hb' := h.elems_inside h3 (List.getElem_mem (show i < ns.length by omega))
      have := FromJsonSpecBelow.reads_ok (h2 i (by omega) hi) (by omega : _ < b) (h5 i (by omega) (by omega))
      simpa using this
    · rw [Doc.Node.readArray_wrongType h (fun cs e => hc ⟨cs, e⟩)] at hx; cases hx
  reads_exists {d n c} h hb hp := by
    rintro ⟨xs, cs, rfl, hl, hm⟩
    obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
    show ∃ xs, n.readArray α = .ok xs
    rw [Doc.Node.readArray_eq, h3]
    refine pushRead_exists _ fun m hm' => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm'
    have hb' := h.elems_inside h3 hm'
    exact FromJsonSpecBelow.reads_exists (h2 i hi (by omega)) (by omega : _ < b) hp ⟨_, hm i (by omega) (by omega)⟩

/-- **The error of an array** is that of its first element that cannot be read: those before it have something right, and, if the
integers of the document are written as the options ask, nothing is right for it. -/
theorem Doc.Node.Says.readArray_error {d : Doc} {n : d.Node} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {cs : List Content}
    (h : n.Says (.array cs)) (hp : d.PlainIntegers) {e : d.Error} (he : n.readArray α = .error e) :
    ∃ i, ∃ hi : i < cs.length, (∃ m : d.Node, m.Says cs[i] ∧ FromJson.read (α := α) m = .error e) ∧
      (¬ ∃ x : α, Means d.options cs[i] x) ∧ ∀ j (hj : j < i), ∃ x : α, Means d.options cs[j] x := by
  obtain ⟨ns, h1, h2, h3⟩ := h.foldElems
  rw [Doc.Node.readArray_eq, h3] at he
  obtain ⟨i, hi, h4, h5⟩ := pushRead_error _ he
  have hs := h2 i hi (by omega)
  refine ⟨i, by omega, ⟨_, hs, h4⟩, FromJsonSpec.reads_error hs hp h4, fun j hj => ?_⟩
  obtain ⟨x, hx⟩ := h5 j hj
  exact ⟨x, FromJsonSpec.reads_ok (h2 j (by omega) (by omega)) hx⟩

instance {α : Type} [JsonMeans α] : JsonMeans (List α) where
  Means o c xs := Means o c xs.toArray

instance {b : Nat} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpecBelow b α] : FromJsonSpecBelow b (List α) where
  reads_ok {d n c} h hb {xs} hx := by
    simp only [FromJson.read] at hx
    split at hx
    · next ys hy => cases hx; exact FromJsonSpecBelow.reads_ok (α := Array α) h hb hy
    · cases hx
  reads_exists {d n c} h hb hp := by
    rintro ⟨xs, hx⟩
    obtain ⟨ys, hy⟩ := FromJsonSpecBelow.reads_exists (α := Array α) h hb hp ⟨_, hx⟩
    refine ⟨ys.toList, ?_⟩
    have hy : n.readArray α = .ok ys := hy
    simp only [FromJson.read, hy]

/-- `null` is `none`, and everything else has to be right for the type inside. -/
instance {α : Type} [JsonMeans α] : JsonMeans (Option α) where
  Means o c x := (c = .null ∧ x = none) ∨ (c ≠ .null ∧ ∃ y, x = some y ∧ Means o c y)
  absent := some none

/-- An absent field of an `Option` type is `none`. -/
@[simp] theorem absent_option {α : Type} [JsonMeans α] : (absent : Option (Option α)) = some none := rfl

instance {b : Nat} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpecBelow b α] : FromJsonSpecBelow b (Option α) where
  reads_ok {d n c} h hb {x} hx := by
    have hx : (if n.isNull then .ok none else match FromJson.read (α := α) n with
      | .ok x => .ok (some x) | .error e => .error e) = Except.ok x := hx
    split at hx
    · next hn => cases hx; exact .inl ⟨h.isNull.1 hn, rfl⟩
    · next hn =>
      split at hx
      · next y hy => cases hx; exact .inr ⟨mt h.isNull.2 hn, y, rfl, FromJsonSpecBelow.reads_ok h hb hy⟩
      · cases hx
  reads_exists {d n c} h hb hp := by
    intro hx
    show ∃ x, (if n.isNull then .ok none else match FromJson.read (α := α) n with
      | .ok x => .ok (some x) | .error e => .error e) = Except.ok x
    rcases hx with ⟨_, ⟨hc, _⟩ | ⟨hc, y, _, hy⟩⟩
    · exact ⟨none, by rw [ite_eq_left (h.isNull.2 hc)]⟩
    · obtain ⟨y', hy'⟩ := FromJsonSpecBelow.reads_exists h hb hp ⟨y, hy⟩
      exact ⟨some y', by rw [ite_eq_right (mt h.isNull.1 hc), hy']⟩

/-- A field of a type `Option α` of a derived type (`Internal.OptionField α`): a member that is present has to be right for the type
inside, and an absent one is `none`. -/
instance {α : Type} [JsonMeans α] : JsonMeans (Internal.OptionField α) where
  Means o c x := ∃ y, x = some y ∧ Means o c y
  absent := some none

instance {b : Nat} {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpecBelow b α] : FromJsonSpecBelow b (Internal.OptionField α) where
  reads_ok {d n c} h hb {x} hx := by
    have hx : (match FromJson.read (α := α) n with | .ok x => .ok (some x) | .error e => .error e) = Except.ok x := hx
    split at hx
    · next y hy => cases hx; exact ⟨y, rfl, FromJsonSpecBelow.reads_ok h hb hy⟩
    · cases hx
  reads_exists {d n c} h hb hp := by
    rintro ⟨_, y, _, hy⟩
    obtain ⟨y', hy'⟩ := FromJsonSpecBelow.reads_exists h hb hp ⟨y, hy⟩
    refine ⟨some y', ?_⟩
    show (match FromJson.read (α := α) n with | .ok x => .ok (some x) | .error e => .error e) = Except.ok (some y')
    rw [hy']

/-- The entry after that of `n` and all that is in it. -/
theorem Doc.Node.Says.next {d : Doc} {p : Nat} {c : Content} (h : Node.Says (d := d) (Internal.node d p) c) :
    after d.packed p = p + (nodesOf 0 c).length := by
  obtain ⟨_, _, es, hl, h⟩ := h
  have h1 := after_eq (t := d.packed) (p := p) h hl
  have h2 := (walk_lists (t := d.packed) (p := p) h hl 0).1
  omega

/-- The condition by which the reader of pairs recognizes an array of two, and the nodes of the two elements. -/
theorem Doc.Node.Says.pair {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) :
    (n.slot + 1 < n.stopSlot ∧ after d.packed (n.slot + 1) < n.stopSlot ∧
      after d.packed (after d.packed (n.slot + 1)) = n.stopSlot ↔ cs.length = 2) ∧
    ∀ c₁ c₂, cs = [c₁, c₂] → Node.Says (d := d) (Internal.node d (n.slot + 1)) c₁ ∧
      Node.Says (d := d) (Internal.node d (after d.packed (n.slot + 1))) c₂ := by
  obtain ⟨T, hT, es, hl, h⟩ := h
  obtain ⟨k, r, rfl, hr⟩ := h.array_inv
  have h1 : 2 * n.stopSlot = 2 * n.slot + 2 + r.length := (container_eq (t := d.packed) ⟨_, hl, h⟩ (.inl rfl) hl).1
  have hl : r <+: d.index.toList.drop (2 * (n.slot + 1)) := prefix_tail (l := [k, _]) hl
  rcases hr.uncons with ⟨rfl, rfl⟩ | ⟨e₁, r₁, c₁, cs₁, rfl, rfl, he₁, hr₁⟩
  · exact ⟨by simp at h1 ⊢; omega, by simp⟩
  have hl₁ := (List.prefix_append e₁ r₁).trans hl
  have hl' := prefix_tail hl
  have := he₁.two_le
  have a₁ := after_eq (t := d.packed) (p := n.slot + 1) he₁ hl₁
  rw [← a₁] at hl'
  have hr₁ : Elements T (2 * after d.packed (n.slot + 1)) r₁ cs₁ := by rw [a₁]; exact hr₁
  rw [List.length_append] at h1
  rcases hr₁.uncons with ⟨rfl, rfl⟩ | ⟨e₂, r₂, c₂, cs₂, rfl, rfl, he₂, hr₂⟩
  · exact ⟨by simp at h1 ⊢; omega, by simp⟩
  have hl₂ := (List.prefix_append e₂ r₂).trans hl'
  have := he₂.two_le
  have a₂ := after_eq (t := d.packed) he₂ hl₂
  rw [List.length_append] at h1
  refine ⟨?_, ?_⟩
  · rcases hr₂.uncons with ⟨rfl, rfl⟩ | ⟨e₃, r₃, c₃, cs₃, rfl, rfl, he₃, _⟩
    · simp at h1 ⊢; omega
    · have := he₃.two_le
      simp only [List.length_append] at h1
      simp only [List.length_cons]; omega
  · rintro _ _ ⟨⟩
    exact ⟨⟨T, hT, e₁, hl₁, he₁⟩, ⟨T, hT, e₂, hl₂, he₂⟩⟩

/-- An array of two. -/
instance {α β : Type} [JsonMeans α] [JsonMeans β] : JsonMeans (α × β) where
  Means o c x := ∃ c₁ c₂, c = .array [c₁, c₂] ∧ Means o c₁ x.1 ∧ Means o c₂ x.2

instance {b : Nat} {α β : Type} [FromJson α] [FromJson β] [JsonMeans α] [JsonMeans β] [FromJsonSpecBelow b α]
    [FromJsonSpecBelow b β] : FromJsonSpecBelow b (α × β) where
  reads_ok {d n c} h hb {x} hx := by
    simp only [FromJson.read] at hx
    split at hx
    · next hc =>
      have hc : ∃ cs, c = .array cs := by
        rw [h.code] at hc
        cases c with
        | array cs => exact ⟨cs, rfl⟩
        | bool b => cases b <;> cases hc
        | _ => cases hc
      obtain ⟨cs, rfl⟩ := hc
      obtain ⟨h1, h2⟩ := h.pair
      split at hx
      · next h3 =>
        match cs, h1.1 h3 with
        | [c₁, c₂], _ =>
          obtain ⟨h4, h5⟩ := h2 _ _ rfl
          have h6 := h.rest_lt (m := Internal.node d (n.slot + 1)) (show n.slot < n.slot + 1 by omega)
          have h7 := h.rest_lt (m := Internal.node d (after d.packed (n.slot + 1))) (show n.slot < after d.packed (n.slot + 1) by
            rw [h4.next]; omega)
          split at hx
          · next x₁ e₁ =>
            split at hx
            · next x₂ e₂ =>
              cases hx
              exact ⟨c₁, c₂, rfl, FromJsonSpecBelow.reads_ok h4 (by omega : _ < b) e₁,
                FromJsonSpecBelow.reads_ok h5 (by omega : _ < b) e₂⟩
            · cases hx
          · cases hx
      · split at hx <;> cases hx
    · cases hx
  reads_exists {d n c} h hb hp := by
    rintro ⟨x, c₁, c₂, rfl, hx, hy⟩
    obtain ⟨h1, h2⟩ := h.pair
    obtain ⟨h4, h5⟩ := h2 _ _ rfl
    have h6 := h.rest_lt (m := Internal.node d (n.slot + 1)) (show n.slot < n.slot + 1 by omega)
    have h7 := h.rest_lt (m := Internal.node d (after d.packed (n.slot + 1))) (show n.slot < after d.packed (n.slot + 1) by
      rw [h4.next]; omega)
    obtain ⟨x', hx⟩ := FromJsonSpecBelow.reads_exists h4 (by omega : _ < b) hp ⟨_, hx⟩
    obtain ⟨y', hy⟩ := FromJsonSpecBelow.reads_exists h5 (by omega : _ < b) hp ⟨_, hy⟩
    refine ⟨(x', y'), ?_⟩
    simp only [FromJson.read]
    rw [ite_eq_left (show n.code = kArray from h.code), ite_eq_left (h1.2 rfl), hx]
    simp only
    rw [hy]

/-! ## Fields -/

namespace Doc.Answers

variable {d : Doc} {x : Except d.Error (Option d.Node)} {y : Option (Option Content)}

theorem none (h : Answers (d := d) (.ok none) y) : y = some none := by
  unfold Answers at h; split at h <;> simp_all

theorem some {m : d.Node} (h : Answers (.ok (some m)) y) : ∃ c, y = some (some c) ∧ m.Says c := by
  unfold Answers at h; split at h <;> simp_all

theorem of_none (h : Answers x (.some .none)) : x = .ok .none := by
  unfold Answers at h; split at h <;> simp_all

theorem of_some {c : Content} (h : Answers x (.some (.some c))) : ∃ m, x = .ok (.some m) ∧ m.Says c := by
  unfold Answers at h; split at h <;> simp_all

end Doc.Answers

theorem Doc.Node.get?_slot {d : Doc} {n m : d.Node} {name : String} (h : n.get? name = .ok (some m)) : m.slot ≠ 0 := by
  unfold Doc.Node.get? at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · next h0 => cases h; exact h0

/-! ## From a text -/

section
variable {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions}

theorem fromBytes?_parse {e : ParseError} : fromBytes? α a o = .error (.parse e) ↔ Doc.parseBytes a o = .error e := by
  unfold fromBytes?
  split
  · next h => simp [h]
  · next h => split <;> simp [h]

variable [JsonMeans α] [FromJsonSpec α]

/-- **What `fromBytes?` returns** is right for the content of the text, which is JSON and within the limits. -/
theorem fromBytes?_ok {x : α} (h : fromBytes? α a o = .ok x) : ∃ T c, (Doc.declaration o).Says a T c ∧
    o.limit.Admits T c ∧ (c.treat? o.treatment).isSome ∧ Means o c x := by
  unfold fromBytes? at h
  split at h
  · cases h
  · next d hd =>
    split at h
    · next y hy =>
      cases h
      obtain ⟨ho, _, _, hs⟩ := Doc.parse_says hd
      obtain ⟨T, c, hT⟩ := Doc.parse_isJson hd
      obtain ⟨h1, h2⟩ := (Doc.accepted_iff hT).1 ⟨d, hd⟩
      exact ⟨T, c, hT, h1, h2, ho ▸ FromJsonSpec.reads_ok (hs hT) hy⟩
    · cases h

/-- **It returns something** for every JSON text that the options do not refuse, whose integers are written as the option
`integers` asks, and for whose content there is something right to return. -/
theorem fromBytes?_exists {T : List Char} {c : Content} (hT : (Doc.declaration o).Says a T c)
    (hl : o.limit.Admits T c) (ht : (c.treat? o.treatment).isSome)
    (hp : ∀ d, Doc.parseBytes a o = .ok d → d.PlainIntegers) (hx : ∃ x : α, Means o c x) :
    ∃ x, fromBytes? α a o = .ok x := by
  obtain ⟨d, hd⟩ := (Doc.accepted_iff hT).2 ⟨hl, ht⟩
  obtain ⟨ho, _, _, hs⟩ := Doc.parse_says hd
  obtain ⟨x, hx⟩ := FromJsonSpec.reads_exists (hs hT) (hp d hd) (ho ▸ hx)
  exact ⟨x, by unfold fromBytes?; rw [hd]; simp only [hx]⟩

/-- What `fromString?` returns is what the reader returns for the document of the text. What is true of the latter, such as
that it is within the limits, is said by `Doc.parse_ok`. -/
theorem fromString?_parse {α : Type} [FromJson α] {s : String} {o : ReadOptions} {x : α} :
    fromString? α s o = .ok x ↔ ∃ d, Doc.parse s o = .ok d ∧ FromJson.read d.root = .ok x := by
  unfold fromString? fromBytes? Doc.parse
  cases Doc.parseBytes s.toUTF8 o with
  | error e => simp
  | ok d =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases FromJson.read (α := α) d.root <;> simp

/-- **What `fromString?` returns** is right for the content of the text, which is JSON. -/
theorem fromString?_ok {s : String} {x : α} (h : fromString? α s o = .ok x) :
    ∃ c, JsonText (o.textIn s) c ∧ Means o c x := by
  obtain ⟨d, hd, hx⟩ := fromString?_parse.1 h
  obtain ⟨c, hj, _, _, hs⟩ := Doc.parse_ok hd
  exact ⟨c, hj, (Doc.parse_says hd).1 ▸ FromJsonSpec.reads_ok hs hx⟩

/-- **It returns something** for every JSON text within the limits that the options do not refuse, whose integers are written
as the option `integers` asks, and for whose content there is something right to return. -/
theorem fromString?_exists {s : String} {c : Content} (h : JsonText (o.textIn s) c)
    (hl : o.limit.Admits (o.textIn s) c) (ht : (c.treat? o.treatment).isSome)
    (hp : ∀ d, Doc.parse s o = .ok d → d.PlainIntegers) (hx : ∃ x : α, Means o c x) :
    ∃ x, fromString? α s o = .ok x :=
  fromBytes?_exists (Doc.declaration_says_string.2 ⟨rfl, h⟩) hl ht hp hx

/-- The same with the default options, which have no limits and refuse only repeated names: for a content without them. -/
theorem fromString?_exists_default {s : String} {c : Content} (hs : s.utf8ByteSize < USize.size)
    (h : JsonText s.toList c) (hr : (c.treat? ({} : ReadOptions).treatment).isSome)
    (hp : ∀ d, Doc.parse s = .ok d → d.PlainIntegers) (hx : ∃ x : α, Means {} c x) :
    ∃ x, fromString? α s = .ok x :=
  fromString?_exists h (ReadOptions.admits_of_no_limits rfl (Nat.lt_of_le_of_lt (ReadOptions.textIn_length {} s) hs)) hr hp hx
end

end JsonLib
