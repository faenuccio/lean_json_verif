/-
# What the machine accepts is JSON, and the index describes it

`Inv w s`: the machine is in the state `s` after the bytes `w` because `w` is the beginning of a JSON text
of the corresponding form, and the index written so far describes it. Every step preserves this
(`Inv.step`), with one case for each transition.
-/
module

public import JsonLibVerif.Describes
public import JsonSpec.Proofs.Number
public import JsonSpec.Proofs.Rfc8259

public section

namespace JsonLib.Internal

open JsonSpec

abbrev Member := List UInt16 × Content

/-! ## Characters and bytes -/

theorem pos_append (T U : List Char) : pos (T ++ U) = pos T + pos U := by
  simp [pos, utf8String_append]
@[simp] theorem utf8String_nil : utf8String [] = [] := rfl
theorem utf8String_singleton (c : Char) : utf8String [c] = utf8 c := by simp [utf8String]
theorem utf8String_snoc (T : List Char) (c : Char) : utf8String (T ++ [c]) = utf8String T ++ utf8 c := by
  rw [utf8String_append, utf8String_singleton]

theorem char_eq {b : UInt8} {c d : Char} (h : c.toNat = b.toNat) (e : b = UInt8.ofNat d.toNat)
    (hd : d.toNat < 128) : c = d := by
  apply Char.toNat_inj.1
  rw [h, e, toNat_ofNat_char hd]

/-- The byte of an ASCII character is the encoding of that character. -/
theorem byte (d : Char) (hd : d.toNat < 128 := by decide) : utf8 d = [UInt8.ofNat d.toNat] := utf8_of_lt hd

/-! ## Beginnings of texts -/

/-- `value value-separator` any number of times: what stands before an element of an array. -/
@[expose] def ElementsBefore (U : List Char) (cs : List Content) : Prop :=
  U = [] ∧ cs = [] ∨ ∃ V S, U = V ++ S ∧ ElementsText .none V cs ∧ ValueSeparator S
/-- The same for the members of an object. -/
@[expose] def MembersBefore (U : List Char) (ms : List Member) : Prop :=
  U = [] ∧ ms = [] ∨ ∃ V S, U = V ++ S ∧ MembersText .none V ms ∧ ValueSeparator S

mutual
/-- After the text `T` a value is expected; the index `t` and the open arrays and objects `st` describe
what has been read. -/
inductive ValueAt : List Char → List Nat → Stack → Prop
  | top {T : List Char} (h : Ws T) : ValueAt T [] .nil
  | element {T U : List Char} {t : List Nat} {st : Stack} {cs : List Content} {es : List Nat}
      (h : ValueAt T t st) {w : List Char} (hw : Ws w) (hU : ElementsBefore U cs)
      (he : Elements (T ++ '[' :: (w ++ U)) (t.length + 2) es cs) :
      ValueAt (T ++ '[' :: (w ++ U)) (t ++ (8 * pos T + kArray) :: 0 :: es) (.array t.length st)
  | member {T K S : List Char} {t : List Nat} {st : Stack} {ms : List Member} {k : List UInt16} {k₁ k₂ : Nat}
      (h : NameAt T t st ms) (hk : StringText K k) (hS : NameSeparator S)
      (he : StringEntry (T ++ K ++ S) k₁ k₂ k) : ValueAt (T ++ K ++ S) (t ++ [k₁, k₂]) st
/-- After the text `T` a name is expected, in an object with the members `ms` so far. -/
inductive NameAt : List Char → List Nat → Stack → List Member → Prop
  | mk {T U : List Char} {t : List Nat} {st : Stack} {ms : List Member} {es : List Nat}
      (h : ValueAt T t st) {w : List Char} (hw : Ws w) (hU : MembersBefore U ms)
      (he : Members (T ++ '{' :: (w ++ U)) (t.length + 2) es ms) :
      NameAt (T ++ '{' :: (w ++ U)) (t ++ (8 * pos T + kObject) :: 0 :: es) (.object t.length st) ms
end

/-- After the text `T` a value has just been read, or whitespace after it. -/
inductive AfterValue : List Char → List Nat → Stack → Prop
  | mk {T V w : List Char} {t es : List Nat} {st : Stack} {c : Content} (h : ValueAt T t st)
      (hV : ValueText .none V c) (hw : Ws w) (he : Entry (T ++ V) t.length es c) :
      AfterValue (T ++ V ++ w) (t ++ es) st

/-! ## Inside tokens -/

@[expose] def FractionOption (cs ds : List Char) : Prop := (cs = [] ∧ ds = []) ∨ FracText cs ds

@[expose] def sign (neg : Bool) : List Char := if neg then ['-'] else []

/-- The text `x` is the beginning of a number, in the given state. -/
inductive NumberAt : NumberState → List Char → Prop
  | minus : NumberAt .minus (sign true)
  | zero (neg : Bool) : NumberAt .zero (sign neg ++ ['0'])
  | int (neg : Bool) {d : Char} {ds : List Char} (hd : IsDigit19 d) (hds : ∀ c ∈ ds, IsDigit c) :
      NumberAt .int (sign neg ++ d :: ds)
  | point (neg : Bool) {i : List Char} (hi : IntText i) : NumberAt .point (sign neg ++ i ++ ['.'])
  | frac (neg : Bool) {i ds : List Char} (hi : IntText i) (hne : ds ≠ []) (hds : ∀ c ∈ ds, IsDigit c) :
      NumberAt .frac (sign neg ++ i ++ '.' :: ds)
  | e (neg : Bool) {i f ds : List Char} {e : Char} (hi : IntText i) (hf : FractionOption f ds)
      (he : e = 'e' ∨ e = 'E') : NumberAt .e (sign neg ++ i ++ f ++ [e])
  | sign (neg : Bool) {i f ds : List Char} {e s : Char} (hi : IntText i) (hf : FractionOption f ds)
      (he : e = 'e' ∨ e = 'E') (hs : s = '+' ∨ s = '-') : NumberAt .sign (sign neg ++ i ++ f ++ [e, s])
  | exp (neg : Bool) {i f ds x : List Char} {e : Char} (hi : IntText i) (hf : FractionOption f ds)
      (he : e = 'e' ∨ e = 'E') (hne : x ≠ []) (hx : ∀ c ∈ x, IsDigit c) {s : List Char}
      (hs : s = [] ∨ s = ['+'] ∨ s = ['-']) : NumberAt .exp (sign neg ++ i ++ f ++ e :: (s ++ x))

/-- The bytes `q` complete a UTF-8 sequence of which `n + 1` bytes are missing, the next between `lo` and
`hi`. -/
@[expose] def Completes : Nat → UInt8 → UInt8 → List UInt8 → Prop
  | 0, lo, hi, q => ∃ b, q = [b] ∧ lo ≤ b ∧ b ≤ hi
  | n + 1, lo, hi, q => ∃ b q', q = b :: q' ∧ lo ≤ b ∧ b ≤ hi ∧ Completes n 0x80 0xBF q'

/-- Inside a string: the characters `E` of an escape and the bytes `p` of a character have been read and
are not complete. -/
inductive StringAt : StringState → List Char → List UInt8 → Prop
  | plain : StringAt .plain [] []
  | escape : StringAt .escape ['\\'] []
  | hex {n : Nat} {ds : List Char} (hd : ∀ c ∈ ds, IsHexDig c) (hn : ds.length + n = 3) :
      StringAt (.hex n) ('\\' :: 'u' :: ds) []
  | utf8 {n : Nat} {lo hi : UInt8} {p : List UInt8} (hp : p ≠ []) (hq : ∃ q, Completes n lo hi q)
      (h : ∀ q, Completes n lo hi q → Rfc3629.Utf8Char (p ++ q)) : StringAt (.utf8 n lo hi) [] p

/-- The literals, with the kinds of their entries. -/
inductive LiteralText : List Char → Nat → Content → Prop
  | null : LiteralText ['n', 'u', 'l', 'l'] kNull .null
  | true_ : LiteralText ['t', 'r', 'u', 'e'] kTrue (.bool true)
  | false_ : LiteralText ['f', 'a', 'l', 's', 'e'] kFalse (.bool false)

/-- What the state `s` after the bytes `w` says about them. -/
inductive Inv : List UInt8 → State → Prop
  | value {T : List Char} {t : Array Nat} {st : Stack} (h : ValueAt T t.toList st) :
      Inv (utf8String T) ⟨.value, t, st⟩
  | valueOrClose {T w : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} (h : ValueAt T t₀ st)
      (hw : Ws w) (e : t.toList = t₀ ++ [8 * pos T + kArray, 0]) :
      Inv (utf8String (T ++ '[' :: w)) ⟨.valueOrClose, t, .array t₀.length st⟩
  | nameOrClose {T w : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} (h : ValueAt T t₀ st)
      (hw : Ws w) (e : t.toList = t₀ ++ [8 * pos T + kObject, 0]) :
      Inv (utf8String (T ++ '{' :: w)) ⟨.nameOrClose, t, .object t₀.length st⟩
  | name {T : List Char} {t : Array Nat} {st : Stack} {ms : List Member} (h : NameAt T t.toList st ms) :
      Inv (utf8String T) ⟨.name, t, st⟩
  | colon {T K w : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} {ms : List Member} {k : List UInt16}
      {k₁ k₂ : Nat} (h : NameAt T t₀ st ms) (hk : StringText K k) (hw : Ws w)
      (he : StringEntry (T ++ K) k₁ k₂ k) (e : t.toList = t₀ ++ [k₁, k₂]) :
      Inv (utf8String (T ++ K ++ w)) ⟨.colon, t, st⟩
  | after {T : List Char} {t : Array Nat} {st : Stack} (h : AfterValue T t.toList st) :
      Inv (utf8String T) ⟨.after, t, st⟩
  | number {T x : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} {s : NumberState}
      (h : ValueAt T t₀ st) (hx : NumberAt s x) (e : t.toList = t₀ ++ [8 * pos T + kNumber]) :
      Inv (utf8String (T ++ x)) ⟨.number s, t, st⟩
  | literal {T x r : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} {k : Nat} {c : Content}
      (h : ValueAt T t₀ st) (hl : LiteralText (x ++ r) k c) (hr : r ≠ [])
      (e : t.toList = t₀ ++ [8 * pos T + k]) : Inv (utf8String (T ++ x)) ⟨.literal (utf8String r), t, st⟩
  | string {T B E : List Char} {p : List UInt8} {t₀ : List Nat} {t : Array Nat} {st : Stack} {nm : Bool}
      {us : List UInt16} {s : StringState} (h : if nm then ∃ ms, NameAt T t₀ st ms else ValueAt T t₀ st)
      (hB : CharsText B us) (hs : StringAt s E p) (e : t.toList = t₀ ++ [8 * pos T + kString]) :
      Inv (utf8String (T ++ '"' :: (B ++ E)) ++ p) ⟨.string nm (decide ('\\' ∈ B ++ E)) s, t, st⟩

/-! ## Whitespace -/

theorem ws_nil : Ws [] := fun _ h => nomatch h
theorem ws_snoc {w : List Char} {c : Char} (hw : Ws w) (hc : IsWs c) : Ws (w ++ [c]) := by
  intro d hd
  rcases List.mem_append.1 hd with h | h
  · exact hw d h
  · rw [List.mem_singleton.1 h]; exact hc
theorem structural_snoc {d : Char} {S : List Char} {c : Char} (h : Structural d S) (hc : IsWs c) :
    Structural d (S ++ [c]) := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := h
  exact ⟨w, w' ++ [c], by simp, hw, ws_snoc hw' hc⟩

/-! ## Where numbers begin and end -/

theorem afterNumber_ws {w : List Char} (hw : Ws w) : AfterNumber w := by
  cases w with
  | nil => intro c hc; cases hc
  | cons c w =>
    intro d hd
    cases hd
    exact (hw c List.mem_cons_self).not_special

theorem afterNumber_ws_char {w : List Char} (hw : Ws w) {d : Char} (hd : ¬ IsNumberChar d ∧ d ≠ '"') : AfterNumber (w ++ [d]) := by
  cases w with
  | nil => intro c hc; cases hc; exact hd
  | cons c w => exact afterNumber_ws (w := c :: w) hw

theorem ws_one {c : Char} (hc : IsWs c) : Ws [c] := fun d hd => by rw [List.mem_singleton.1 hd]; exact hc

theorem closed_ws {w : List Char} (hw : Ws w) : Closed w := .of_forall fun c hc => (hw c hc).not_special.2

theorem BeforeValue.closed {A : List Char} (h : BeforeValue A) : Closed A := by
  rcases h with rfl | ⟨A', s, rfl, hA, hs⟩
  · exact .of_forall fun _ h => nomatch h
  · refine hA.append (.of_forall fun c hc => ?_)
    rw [List.mem_singleton.1 hc]
    rcases hs with hs | rfl | rfl | rfl | rfl
    · exact hs.not_special.2
    all_goals decide

theorem BeforeValue.noNumberAtEnd {A : List Char} (h : BeforeValue A) : NoNumberAtEnd A := by
  rcases h with rfl | ⟨A', s, rfl, -, hs⟩
  · intro c hc; cases hc
  · intro c hc
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hc
    subst hc
    rcases hs with hs | rfl | rfl | rfl | rfl
    · exact hs.not_special.1
    all_goals decide

/-- A text that opens, then characters of which the last is whitespace or one of `[`, `{`, `,`, `:`, and no quotation mark. -/
theorem BeforeValue.extend {A : List Char} (hA : Closed A) {u : List Char} (hu : ∀ c ∈ u, c ≠ '"') (hne : u ≠ [])
    (hl : ∀ c ∈ u.getLast?, IsWs c ∨ c = '[' ∨ c = '{' ∨ c = ',' ∨ c = ':') : BeforeValue (A ++ u) := by
  refine .inr ⟨A ++ u.dropLast, u.getLast hne, ?_, hA.append (.of_forall fun c hc => hu c (List.dropLast_subset _ hc)), ?_⟩
  · rw [List.append_assoc, List.dropLast_concat_getLast]
  · exact hl _ (by simp [List.getLast?_eq_some_getLast hne])

theorem ws_last {w : List Char} (hw : Ws w) : ∀ c ∈ w.getLast?, IsWs c ∨ c = '[' ∨ c = '{' ∨ c = ',' ∨ c = ':' := by
  intro c hc
  exact .inl (hw c (List.mem_of_getLast? hc))

theorem last_char_ws {d : Char} {w : List Char} (hw : Ws w) (hd : IsWs d ∨ d = '[' ∨ d = '{' ∨ d = ',' ∨ d = ':') :
    ∀ c ∈ (d :: w).getLast?, IsWs c ∨ c = '[' ∨ c = '{' ∨ c = ',' ∨ c = ':' := by
  intro c hc
  cases w with
  | nil => simp at hc; subst hc; exact hd
  | cons e w =>
    rw [List.getLast?_cons_cons] at hc
    exact ws_last (w := e :: w) hw c hc

theorem structural_closed {d : Char} {S : List Char} (h : Structural d S) (hd : d ≠ '"') : ∀ c ∈ S, c ≠ '"' := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := h
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact (hw c hc).not_special.2
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact hd
    · exact (hw' c hc).not_special.2

theorem structural_last {d : Char} {S : List Char} (h : Structural d S)
    (hd : IsWs d ∨ d = '[' ∨ d = '{' ∨ d = ',' ∨ d = ':') :
    S ≠ [] ∧ ∀ c ∈ S.getLast?, IsWs c ∨ c = '[' ∨ c = '{' ∨ c = ',' ∨ c = ':' := by
  obtain ⟨w, w', rfl, hw, hw'⟩ := h
  refine ⟨by simp, fun c hc => ?_⟩
  rw [List.getLast?_append] at hc
  have h' : (d :: w').getLast? = some ((d :: w').getLast (by simp)) := List.getLast?_eq_some_getLast _
  rw [h'] at hc
  simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hc
  subst hc
  exact last_char_ws hw' hd _ (by rw [h']; rfl)

theorem BeforeValue.append {A U : List Char} (hA : BeforeValue A) (hU : BeforeValue U) : BeforeValue (A ++ U) := by
  rcases hU with rfl | ⟨U', s, rfl, hU', hs⟩
  · rwa [List.append_nil]
  · exact .inr ⟨A ++ U', s, by simp, hA.closed.append hU', hs⟩

theorem BeforeValue.of_ws {w : List Char} (hw : Ws w) : BeforeValue w := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w, c, rfl⟩
  · exact .inl rfl
  · simp only [List.concat_eq_append] at hw ⊢
    exact .inr ⟨w, c, rfl, closed_ws fun d hd => hw d (by simp [hd]), .inl (hw c (by simp))⟩

theorem BeforeValue.structural {A S : List Char} (hA : Closed A) {d : Char} (h : Structural d S)
    (hd : d = '[' ∨ d = '{' ∨ d = ',' ∨ d = ':') : BeforeValue (A ++ S) := by
  have hd' : d ≠ '"' := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hne, hl⟩ := structural_last h (.inr hd)
  exact BeforeValue.extend hA (structural_closed h hd') hne hl

theorem ElementsBefore.opens {U : List Char} {cs : List Content} (h : ElementsBefore U cs) : BeforeValue U := by
  rcases h with ⟨rfl, -⟩ | ⟨V, S, rfl, hV, hS⟩
  · exact .inl rfl
  · exact BeforeValue.structural hV.numbered.closed hS (by simp)

theorem MembersBefore.opens {U : List Char} {ms : List Member} (h : MembersBefore U ms) : BeforeValue U := by
  rcases h with ⟨rfl, -⟩ | ⟨V, S, rfl, hV, hS⟩
  · exact .inl rfl
  · exact BeforeValue.structural hV.numbered.closed hS (by simp)

theorem opens_bracket {T w U : List Char} (hT : BeforeValue T) {o : Char} (ho : o = '[' ∨ o = '{') (hw : Ws w)
    (hU : BeforeValue U) : BeforeValue (T ++ o :: (w ++ U)) := by
  have : T ++ o :: (w ++ U) = (T ++ ([o] ++ w)) ++ U := by simp
  rw [this]
  refine BeforeValue.append ?_ hU
  have := BeforeValue.structural (A := T) (S := [] ++ o :: w) hT.closed ⟨[], w, rfl, ws_nil, hw⟩ (by rcases ho with rfl | rfl <;> simp)
  simpa using this

mutual
/-- Where a value is expected, what has been read opens (`BeforeValue`). -/
theorem ValueAt.opens : ∀ {T : List Char} {t : List Nat} {st : Stack}, ValueAt T t st → BeforeValue T
  | _, _, _, .top h => BeforeValue.of_ws h
  | _, _, _, .element h hw hU _ => opens_bracket h.opens (.inl rfl) hw hU.opens
  | _, _, _, .member h hk hS _ => BeforeValue.structural (h.opens.closed.append hk.closed) hS (by simp)
/-- Where a name is expected, what has been read opens. -/
theorem NameAt.opens : ∀ {T : List Char} {t : List Nat} {st : Stack} {ms : List Member}, NameAt T t st ms → BeforeValue T
  | _, _, _, _, .mk h hw hU _ => opens_bracket h.opens (.inr rfl) hw hU.opens
end

theorem ValueAt.ws {T : List Char} {t : List Nat} {st : Stack} (h : ValueAt T t st) {c : Char} (hc : IsWs c) :
    ValueAt (T ++ [c]) t st := by
  cases h with
  | top h => exact .top (ws_snoc h hc)
  | @element T U t st cs es h w hw hU he =>
    have he' := he.append [c] (.inl (afterNumber_ws (ws_one hc)))
    rcases hU with ⟨rfl, rfl⟩ | ⟨V, S, rfl, hV, hS⟩
    · have := ValueAt.element h (ws_snoc hw hc) (.inl ⟨rfl, rfl⟩) (by simpa using he')
      simpa using this
    · have := ValueAt.element h hw (.inr ⟨V, S ++ [c], rfl, hV, structural_snoc hS hc⟩) (by simpa using he')
      simpa using this
  | member h hk hS he =>
    have := ValueAt.member h hk (structural_snoc hS hc) (by simpa using he.append [c])
    simpa using this
theorem NameAt.ws {T : List Char} {t : List Nat} {st : Stack} {ms : List Member} (h : NameAt T t st ms)
    {c : Char} (hc : IsWs c) : NameAt (T ++ [c]) t st ms := by
  cases h with
  | @mk T U t st ms es h w hw hU he =>
    have he' := he.append [c] (.inl (afterNumber_ws (ws_one hc)))
    rcases hU with ⟨rfl, rfl⟩ | ⟨V, S, rfl, hV, hS⟩
    · have := NameAt.mk h (ws_snoc hw hc) (.inl ⟨rfl, rfl⟩) (by simpa using he')
      simpa using this
    · have := NameAt.mk h hw (.inr ⟨V, S ++ [c], rfl, hV, structural_snoc hS hc⟩) (by simpa using he')
      simpa using this
theorem AfterValue.ws {T : List Char} {t : List Nat} {st : Stack} (h : AfterValue T t st) {c : Char}
    (hc : IsWs c) : AfterValue (T ++ [c]) t st := by
  cases h with
  | mk h hV hw he => have := AfterValue.mk h hV (ws_snoc hw hc) he; simpa using this

/-! ## Arrays and objects -/

theorem elementsText_snoc {V : List Char} {cs : List Content} (h : ElementsText .none V cs) :
    ∀ {S U : List Char} {c : Content}, ValueSeparator S → ValueText .none U c →
      ElementsText .none (V ++ S ++ U) (cs ++ [c]) := by
  intro S U c hS hU
  induction cs generalizing V with
  | nil => cases h
  | cons d cs ih =>
    cases h with
    | single h => exact .cons h hS (.single hU)
    | cons h hs h' => have := ElementsText.cons h hs (ih h'); simpa using this
theorem membersText_snoc {V : List Char} {ms : List Member} (h : MembersText .none V ms) :
    ∀ {S U : List Char} {m : Member}, ValueSeparator S → MemberText .none U m →
      MembersText .none (V ++ S ++ U) (ms ++ [m]) := by
  intro S U m hS hU
  induction ms generalizing V with
  | nil => cases h
  | cons d ms ih =>
    cases h with
    | single h => exact .cons h hS (.single hU)
    | cons h hs h' => have := MembersText.cons h hs (ih h'); simpa using this

theorem ElementsBefore.add {U V : List Char} {cs : List Content} {c : Content} (h : ElementsBefore U cs)
    (hV : ValueText .none V c) : ElementsText .none (U ++ V) (cs ++ [c]) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨V', S, rfl, h, hS⟩
  · exact .single hV
  · exact elementsText_snoc h hS hV
theorem MembersBefore.add {U V : List Char} {ms : List Member} {m : Member} (h : MembersBefore U ms)
    (hV : MemberText .none V m) : MembersText .none (U ++ V) (ms ++ [m]) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨V', S, rfl, h, hS⟩
  · exact .single hV
  · exact membersText_snoc h hS hV

/-- What has been read of an array when one of its elements has just ended. -/
theorem AfterValue.inArray {T : List Char} {t : List Nat} {o : Nat} {st : Stack}
    (h : AfterValue T t (.array o st)) : ∃ T₀ t₀ w V w' cs es, ValueAt T₀ t₀ st ∧ Ws w ∧ Ws w' ∧
      T = T₀ ++ '[' :: (w ++ V ++ w') ∧ ElementsText .none V cs ∧ o = t₀.length ∧
      t = t₀ ++ (8 * pos T₀ + kArray) :: 0 :: es ∧
      Elements (T₀ ++ '[' :: (w ++ V)) (t₀.length + 2) es cs := by
  obtain ⟨h, hV, hw, he⟩ := h
  rename_i T V w' t e c
  cases h with
  | member h => cases h
  | @element T₀ U t₀ _ cs es h w hw₀ hU hes =>
    refine ⟨T₀, t₀, w, U ++ V, w', cs ++ [c], es ++ e, h, hw₀, hw, by simp, hU.add hV, rfl, by simp, ?_⟩
    have := (hes.append V (.inr (opens_bracket h.opens (.inl rfl) hw₀ hU.opens).noNumberAtEnd)).snoc (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he)
    simpa using this

theorem AfterValue.inObject {T : List Char} {t : List Nat} {o : Nat} {st : Stack}
    (h : AfterValue T t (.object o st)) : ∃ T₀ t₀ w V w' ms es, ValueAt T₀ t₀ st ∧ Ws w ∧ Ws w' ∧
      T = T₀ ++ '{' :: (w ++ V ++ w') ∧ MembersText .none V ms ∧ o = t₀.length ∧
      t = t₀ ++ (8 * pos T₀ + kObject) :: 0 :: es ∧
      Members (T₀ ++ '{' :: (w ++ V)) (t₀.length + 2) es ms := by
  obtain ⟨h, hV, hw, he⟩ := h
  rename_i T V w' t e c
  cases h with
  | @member T K S t _ ms k k₁ k₂ h hk hS hke =>
    cases h with
    | @mk T₀ U t₀ _ _ es h w hw₀ hU hes =>
      refine ⟨T₀, t₀, w, U ++ (K ++ S ++ V), w', ms ++ [(k, c)], es ++ k₁ :: k₂ :: e, h, hw₀, hw, by simp,
        hU.add (.mk hk hS hV), rfl, by simp, ?_⟩
      have := (hes.append (K ++ S ++ V) (.inr (opens_bracket h.opens (.inr rfl) hw₀ hU.opens).noNumberAtEnd)).snoc (k₁ := k₁) (k₂ := k₂) (k := k) (e := e) (c := c)
        (by simpa using hke.append V)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he)
      simpa using this

theorem set_second (t₀ : List Nat) (a b n : Nat) (es : List Nat) :
    (t₀ ++ a :: b :: es).set (t₀.length + 1) n = t₀ ++ a :: n :: es := by
  rw [List.set_append_right _ _ (by omega)]
  simp [show t₀.length + 1 - t₀.length = 1 by omega]

theorem close_array {T : List Char} {t₀ es : List Nat} {st : Stack} {w V w' : List Char} {cs : List Content}
    (hw' : Ws w') (h : ValueAt T t₀ st) (hV : ValueText .none ('[' :: (w ++ V ++ w' ++ [']'])) (.array cs))
    (he : Elements (T ++ '[' :: (w ++ V)) (t₀.length + 2) es cs) {t : Array Nat}
    (e : t.toList = t₀ ++ (8 * pos T + kArray) :: 0 :: es) :
    Inv (utf8String (T ++ '[' :: (w ++ V ++ w') ++ [']'])) (close t₀.length t st) := by
  refine .after ?_
  have hs : t.size = t₀.length + 2 + es.length := by rw [← Array.length_toList, e]; simp; omega
  have hE : Entry (T ++ '[' :: (w ++ V ++ w' ++ [']'])) t₀.length
      ((8 * pos T + kArray) :: (t₀.length + 2 + es.length) :: es) (.array cs) := by
    have := Entry.array (T₂ := []) hV (by simpa using he.append (w' ++ [']']) (.inl (afterNumber_ws_char hw' (by decide))))
    simpa using this
  have := AfterValue.mk h hV ws_nil hE
  have e' : (t.setIfInBounds (t₀.length + 1) t.size).toList =
      t₀ ++ (8 * pos T + kArray) :: (t₀.length + 2 + es.length) :: es := by
    rw [Array.toList_setIfInBounds, e, set_second, hs]
  rw [e']
  simpa using this
theorem close_object {T : List Char} {t₀ es : List Nat} {st : Stack} {w V w' : List Char} {ms : List Member}
    (hw' : Ws w') (h : ValueAt T t₀ st) (hV : ValueText .none ('{' :: (w ++ V ++ w' ++ ['}'])) (.object ms))
    (he : Members (T ++ '{' :: (w ++ V)) (t₀.length + 2) es ms) {t : Array Nat}
    (e : t.toList = t₀ ++ (8 * pos T + kObject) :: 0 :: es) :
    Inv (utf8String (T ++ '{' :: (w ++ V ++ w') ++ ['}'])) (close t₀.length t st) := by
  refine .after ?_
  have hs : t.size = t₀.length + 2 + es.length := by rw [← Array.length_toList, e]; simp; omega
  have hE : Entry (T ++ '{' :: (w ++ V ++ w' ++ ['}'])) t₀.length
      ((8 * pos T + kObject) :: (t₀.length + 2 + es.length) :: es) (.object ms) := by
    have := Entry.object (T₂ := []) hV (by simpa using he.append (w' ++ ['}']) (.inl (afterNumber_ws_char hw' (by decide))))
    simpa using this
  have := AfterValue.mk h hV ws_nil hE
  have e' : (t.setIfInBounds (t₀.length + 1) t.size).toList =
      t₀ ++ (8 * pos T + kObject) :: (t₀.length + 2 + es.length) :: es := by
    rw [Array.toList_setIfInBounds, e, set_second, hs]
  rw [e']
  simpa using this

theorem ws_byte {b : UInt8} (h : isWs b = true) : ∃ c, utf8 c = [b] ∧ IsWs c := by
  have h := isWs_toNat.1 h
  obtain ⟨c, hc, e⟩ := ascii b (by omega)
  exact ⟨c, hc, isWs_iff.2 (by omega)⟩

/-- A step after a complete value. -/
theorem stepAfter_inv {T : List Char} {t : Array Nat} {st : Stack} (h : AfterValue T t.toList st) {b : UInt8}
    {s' : State} (hs : stepAfter b t st = .ok s') : Inv (utf8String T ++ [b]) s' := by
  unfold stepAfter at hs
  split at hs
  · next hb =>
    cases hs
    obtain ⟨c, hc, hw⟩ := ws_byte hb
    rw [← hc, ← utf8String_snoc]; exact .after (h.ws hw)
  cases st with
  | nil => cases hs
  | array o st =>
    obtain ⟨T₀, t₀, w, V, w', cs, es, hT, hw, hw', rfl, hV, rfl, e, he⟩ := h.inArray
    dsimp only at hs
    split at hs
    · next hb =>
      cases hs; subst hb
      rw [← show utf8 ',' = [0x2C] from byte ',', ← utf8String_snoc]
      refine .value ?_
      rw [e]
      have := ValueAt.element (U := V ++ (w' ++ [','])) hT hw
        (.inr ⟨V, w' ++ [','], rfl, hV, w', [], rfl, hw', ws_nil⟩) (by simpa using he.append (w' ++ [',']) (.inl (afterNumber_ws_char hw' (by decide))))
      simpa using this
    · split at hs
      · next hb =>
        cases hs; subst hb
        rw [← show utf8 ']' = [0x5D] from byte ']', ← utf8String_snoc]
        refine close_array hw' hT ?_ he e
        have := ValueText.array (.elements (b := '[' :: w) ⟨[], w, rfl, ws_nil, hw⟩ hV
          (e := w' ++ [']']) ⟨w', [], rfl, hw', ws_nil⟩)
        simpa using this
      · cases hs
  | object o st =>
    obtain ⟨T₀, t₀, w, V, w', cs, es, hT, hw, hw', rfl, hV, rfl, e, he⟩ := h.inObject
    dsimp only at hs
    split at hs
    · next hb =>
      cases hs; subst hb
      rw [← show utf8 ',' = [0x2C] from byte ',', ← utf8String_snoc]
      refine .name (ms := cs) ?_
      rw [e]
      have := NameAt.mk (U := V ++ (w' ++ [','])) hT hw
        (.inr ⟨V, w' ++ [','], rfl, hV, w', [], rfl, hw', ws_nil⟩) (by simpa using he.append (w' ++ [',']) (.inl (afterNumber_ws_char hw' (by decide))))
      simpa using this
    · split at hs
      · next hb =>
        cases hs; subst hb
        rw [← show utf8 '}' = [0x7D] from byte '}', ← utf8String_snoc]
        refine close_object hw' hT ?_ he e
        have := ValueText.object (.members (b := '{' :: w) ⟨[], w, rfl, ws_nil, hw⟩ hV
          (e := w' ++ ['}']) ⟨w', [], rfl, hw', ws_nil⟩)
        simpa using this
      · cases hs

/-! ## Numbers -/

theorem digit_byte {b : UInt8} (h : isDigit b = true) : ∃ c, utf8 c = [b] ∧ IsDigit c ∧ c.toNat = b.toNat := by
  have h := isDigit_toNat.1 h
  obtain ⟨c, hc, e⟩ := ascii b (by omega)
  exact ⟨c, hc, isDigit_iff.2 (by omega), e⟩

theorem digits_snoc {ds : List Char} {c : Char} (h : ∀ c ∈ ds, IsDigit c) (hc : IsDigit c) :
    ∀ d ∈ ds ++ [c], IsDigit d := by
  intro d hd
  rcases List.mem_append.1 hd with h' | h'
  · exact h d h'
  · rw [List.mem_singleton.1 h']; exact hc

theorem e_byte {b : UInt8} (h : b = 0x65 ∨ b = 0x45) : ∃ c, utf8 c = [b] ∧ (c = 'e' ∨ c = 'E') := by
  rcases h with rfl | rfl
  · exact ⟨'e', byte 'e', .inl rfl⟩
  · exact ⟨'E', byte 'E', .inr rfl⟩

theorem NumberAt.step {s s' : NumberState} {x : List Char} (h : NumberAt s x) {b : UInt8}
    (hs : s.step b = some s') : ∃ c, utf8 c = [b] ∧ NumberAt s' (x ++ [c]) := by
  cases h with
  | minus =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb => cases hs; subst hb; exact ⟨'0', byte '0', .zero true⟩
    · next hb =>
      split at hs
      · next hd =>
        cases hs
        obtain ⟨c, hc, hd, e⟩ := digit_byte hd
        have : b.toNat ≠ 48 := fun h => hb (UInt8.toNat_inj.1 h)
        have hd := isDigit_iff.1 hd
        exact ⟨c, hc, .int true (isDigit19_iff.2 (by omega)) (by simp)⟩
      · cases hs
  | zero neg =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb => cases hs; subst hb; exact ⟨'.', byte '.', .point neg .zero⟩
    · split at hs
      · next hb =>
        cases hs
        obtain ⟨c, hc, he⟩ := e_byte hb
        exact ⟨c, hc, by simpa using NumberAt.e neg .zero (.inl ⟨rfl, rfl⟩) he⟩
      · cases hs
  | int neg hd hds =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by simpa using NumberAt.int neg hd (digits_snoc hds hd')⟩
    · split at hs
      · next hb => cases hs; subst hb; exact ⟨'.', byte '.', .point neg (.nonzero hd hds)⟩
      · split at hs
        · next hb =>
          cases hs
          obtain ⟨c, hc, he⟩ := e_byte hb
          exact ⟨c, hc, by simpa using NumberAt.e neg (.nonzero hd hds) (.inl ⟨rfl, rfl⟩) he⟩
        · cases hs
  | point neg hi =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by simpa using NumberAt.frac neg hi (ds := [c]) (by simp) (by simpa using hd')⟩
    · cases hs
  | frac neg hi hne hds =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by simpa using NumberAt.frac neg hi (by simp) (digits_snoc hds hd')⟩
    · split at hs
      · next hb =>
        cases hs
        obtain ⟨c, hc, he⟩ := e_byte hb
        exact ⟨c, hc, .e neg hi (.inr ⟨rfl, hne, hds⟩) he⟩
      · cases hs
  | e neg hi hf he =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by simpa using NumberAt.exp neg hi hf he (x := [c]) (by simp) (by simpa using hd') (.inl rfl)⟩
    · split at hs
      · next hb =>
        cases hs
        rcases hb with rfl | rfl
        · exact ⟨'+', byte '+', by simpa using NumberAt.sign neg hi hf he (.inl rfl)⟩
        · exact ⟨'-', byte '-', by simpa using NumberAt.sign neg hi hf he (.inr rfl)⟩
      · cases hs
  | @sign neg i f ds e s hi hf he hs' =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by
        simpa using NumberAt.exp neg hi hf he (x := [c]) (by simp) (by simpa using hd') (s := [s])
          (.inr (by simpa using hs'))⟩
    · cases hs
  | exp neg hi hf he hne hx hs' =>
    simp only [NumberState.step] at hs
    split at hs
    · next hb =>
      cases hs
      obtain ⟨c, hc, hd', -⟩ := digit_byte hb
      exact ⟨c, hc, by simpa using NumberAt.exp neg hi hf he (by simp) (digits_snoc hx hd') hs'⟩
    · cases hs

theorem NumberAt.number {s : NumberState} {x : List Char} (h : NumberAt s x) (hc : s.complete = true) :
    ∃ d, NumberText .none x d := by
  have no : ∀ n, Limits.within none n := fun _ _ h => nomatch h
  have key : ∀ (neg : Bool) {i f ds e : List Char} {x : Int}, IntText i → FractionOption f ds →
      ((e = [] ∧ x = 0) ∨ ExpText e x) → ∃ d, NumberText .none (Internal.sign neg ++ i ++ f ++ e) d :=
    fun neg _ _ _ _ _ hi hf he => ⟨_, .ofParts neg _ _ _ _ _ hi hf he (no _) (fun _ => no _)⟩
  cases h with
  | zero neg => simpa using key neg .zero (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
  | int neg hd hds => simpa using key neg (.nonzero hd hds) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
  | frac neg hi hne hds => simpa using key neg hi (.inr ⟨rfl, hne, hds⟩) (.inl ⟨rfl, rfl⟩)
  | exp neg hi hf he hne hx hs =>
    rcases hs with rfl | rfl | rfl
    · exact key neg hi hf (.inr (.plain he hne hx))
    · exact key neg hi hf (.inr (.plus he hne hx))
    · exact key neg hi hf (.inr (.minus he hne hx))
  | _ => cases hc

/-! ## Strings -/

theorem charsText_append {B : List Char} {us : List UInt16} (h : CharsText B us) {x : List Char}
    {u : List UInt16} (hx : CharText x u) : CharsText (B ++ x) (us ++ u) := by
  induction h with
  | nil => simpa using CharsText.cons hx .nil
  | cons h _ ih => have := CharsText.cons h ih; simpa using this

theorem isUnescaped_of {c : Char} (h1 : 32 ≤ c.toNat) (h2 : c.toNat ≠ 34) (h3 : c.toNat ≠ 92) :
    IsUnescaped c :=
  ⟨h1, fun h => h2 (by rw [h]; rfl), fun h => h3 (by rw [h]; rfl)⟩

theorem utf8Lead_completes {b : UInt8} {s : StringState} (h : utf8Lead b = some s) :
    ∃ n lo hi, s = .utf8 n lo hi ∧ ∀ q, Completes n lo hi q → Rfc3629.Utf8Char (b :: q) := by
  have r : ∀ {lo hi b : UInt8}, lo ≤ b → b ≤ hi → Rfc3629.InRange lo.toNat hi.toNat b :=
    fun h h' => ⟨UInt8.le_iff_toNat_le.1 h, UInt8.le_iff_toNat_le.1 h'⟩
  have c0 : ∀ {lo hi q}, Completes 0 lo hi q → ∃ b, q = [b] ∧ Rfc3629.InRange lo.toNat hi.toNat b := by
    rintro lo hi q ⟨b, rfl, h, h'⟩; exact ⟨b, rfl, r h h'⟩
  have c1 : ∀ {lo hi q}, Completes 1 lo hi q → ∃ b c, q = [b, c] ∧ Rfc3629.InRange lo.toNat hi.toNat b ∧
      Rfc3629.Tail c := by
    rintro lo hi q ⟨b, q, rfl, h, h', hq⟩; obtain ⟨c, rfl, hc⟩ := c0 hq; exact ⟨b, c, rfl, r h h', hc⟩
  have c2 : ∀ {lo hi q}, Completes 2 lo hi q → ∃ b c d, q = [b, c, d] ∧
      Rfc3629.InRange lo.toNat hi.toNat b ∧ Rfc3629.Tail c ∧ Rfc3629.Tail d := by
    rintro lo hi q ⟨b, q, rfl, h, h', hq⟩; obtain ⟨c, d, rfl, hc, hd⟩ := c1 hq
    exact ⟨b, c, d, rfl, r h h', hc, hd⟩
  unfold utf8Lead at h
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, rfl, h⟩ := c0 hq; exact .two (r hb.1 hb.2) h
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, rfl, h, h'⟩ := c1 hq; subst hb; exact .threeE0 h h'
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, rfl, h, h'⟩ := c1 hq; subst hb; exact .threeED h h'
  split at h
  · next hne hb =>
    cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, rfl, h, h'⟩ := c1 hq
    have h1 := UInt8.le_iff_toNat_le.1 hb.1
    have h2 := UInt8.le_iff_toNat_le.1 hb.2
    have h3 : b.toNat ≠ 0xED := fun h => hne (UInt8.toNat_inj.1 h)
    have h1 : 0xE1 ≤ b.toNat := h1
    have h2 : b.toNat ≤ 0xEF := h2
    by_cases hc : b.toNat ≤ 0xEC
    · exact .threeE1 ⟨h1, hc⟩ h h'
    · exact .threeEE ⟨by omega, h2⟩ h h'
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, _, rfl, h, h', h''⟩ := c2 hq; subst hb; exact .fourF0 h h' h''
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, _, rfl, h, h', h''⟩ := c2 hq; exact .fourF1 (r hb.1 hb.2) h h' h''
  split at h
  · next hb => cases h; refine ⟨_, _, _, rfl, fun q hq => ?_⟩; obtain ⟨_, _, _, rfl, h, h', h''⟩ := c2 hq; subst hb; exact .fourF4 h h' h''
  cases h

theorem completes_tail : ∀ n, ∃ q, Completes n 0x80 0xBF q
  | 0 => ⟨_, 0x80, rfl, by decide, by decide⟩
  | n + 1 => let ⟨_, h⟩ := completes_tail n; ⟨_, 0x80, _, rfl, by decide, by decide, h⟩

theorem utf8Lead_exists {b : UInt8} {n : Nat} {lo hi : UInt8} (h : utf8Lead b = some (.utf8 n lo hi)) :
    ∃ q, Completes n lo hi q := by
  have key : lo ≤ hi := by
    unfold utf8Lead at h
    repeat' split at h
    all_goals cases h
    all_goals decide
  cases n with
  | zero => exact ⟨_, lo, rfl, UInt8.le_refl _, key⟩
  | succ n => obtain ⟨q, hq⟩ := completes_tail n; exact ⟨_, lo, q, rfl, UInt8.le_refl _, key, hq⟩

/-- A character whose encoding has more than one byte stands for itself in a string. -/
theorem unescaped_of_length {c : Char} (h : 2 ≤ (utf8 c).length) : IsUnescaped c := by
  have : ¬ c.toNat < 128 := by intro h'; rw [utf8_of_lt h'] at h; simp at h
  exact isUnescaped_of (by omega) (by omega) (by omega)

theorem simpleEscape_byte {b : UInt8} (h : isSimpleEscape b = true) :
    ∃ e c, utf8 e = [b] ∧ SimpleEscape e c := by
  simp only [isSimpleEscape, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨'"', _, byte '"', .inl ⟨rfl, rfl⟩⟩
  · exact ⟨'\\', _, byte '\\', .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨'/', _, byte '/', .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨'b', _, byte 'b', .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  · exact ⟨'f', _, byte 'f', .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  · exact ⟨'n', _, byte 'n', .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  · exact ⟨'r', _, byte 'r', .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))⟩
  · exact ⟨'t', _, byte 't', .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))))⟩

theorem hex_byte {b : UInt8} (h : isHex b = true) : ∃ c, utf8 c = [b] ∧ IsHexDig c := by
  have h := isHex_toNat.1 h
  obtain ⟨c, hc, e⟩ := ascii b (by omega)
  exact ⟨c, hc, isHexDig_iff.2 (by omega)⟩

/-- Inside a string, the characters `B` being complete. -/
theorem stepString_inv {T B E : List Char} {p : List UInt8} {t₀ : List Nat} {t : Array Nat} {st : Stack}
    {nm : Bool} {us : List UInt16} {s : StringState}
    (h : if nm then ∃ ms, NameAt T t₀ st ms else ValueAt T t₀ st) (hB : CharsText B us)
    (hs : StringAt s E p) (e : t.toList = t₀ ++ [8 * pos T + kString]) {b : UInt8} {s' : State}
    (h' : stepString (utf8String (T ++ '"' :: (B ++ E)) ++ p).length b nm (decide ('\\' ∈ B ++ E)) s t st =
      .ok s') : Inv (utf8String (T ++ '"' :: (B ++ E)) ++ p ++ [b]) s' := by
  -- the string goes on after one more `char`
  have next : ∀ {x : List Char} {u : List UInt16} {c : Char} {esc : Bool}, CharText x u → E ++ [c] = x →
      p ++ [b] = utf8 c → esc = decide ('\\' ∈ B ++ x) →
      Inv (utf8String (T ++ '"' :: (B ++ E)) ++ p ++ [b]) ⟨.string nm esc .plain, t, st⟩ := by
    rintro x u c esc hx rfl hc rfl
    have := Inv.string h (charsText_append hB hx) .plain e
    rw [List.append_assoc (utf8String _), hc, ← utf8String_snoc]
    simpa using this
  cases hs with
  | plain =>
    simp only [List.append_nil] at *
    simp only [stepString] at h'
    split at h'
    · next hb =>
      cases h'; subst hb
      have hq : utf8String (T ++ '"' :: B) ++ [0x22] = utf8String (T ++ ('"' :: B ++ ['"'])) := by
        rw [← show utf8 '"' = [0x22] from byte '"', ← utf8String_snoc]; simp
      have hK : StringText ('"' :: B ++ ['"']) us := ⟨B, rfl, hB⟩
      have hm : decide ('\\' ∈ ('"' :: B ++ ['"'])) = decide ('\\' ∈ B) := by simp
      have hp : (utf8String (T ++ '"' :: B)).length + 1 = pos (T ++ ('"' :: B ++ ['"'])) := by
        rw [pos, ← hq]; simp
      have hE : StringEntry (T ++ ('"' :: B ++ ['"'])) (8 * pos T + kString)
          (2 * ((utf8String (T ++ '"' :: B)).length + 1) + (decide ('\\' ∈ B)).toNat) us :=
        ⟨T, _, [], by simp, Rfc8259.matches_string_iff.2 hK, rfl, by rw [hm, hp]⟩
      rw [hq]
      cases nm with
      | true =>
        obtain ⟨ms, h⟩ := h
        have := Inv.colon (w := []) (t := t.push (2 * ((utf8String (T ++ '"' :: B)).length + 1) + (decide ('\\' ∈ B)).toNat)) h hK ws_nil hE (by simp [e])
        simpa using this
      | false =>
        have := AfterValue.mk (w := []) h (.string hK) ws_nil (.string _ hE)
        refine .after ?_
        simpa [e] using this
    · split at h'
      · next hb =>
        cases h'; subst hb
        have := Inv.string h hB .escape e
        rw [← show utf8 '\\' = [0x5C] from byte '\\', ← utf8String_snoc]
        simpa using this
      · split at h'
        · next h1 h2 hb =>
          cases h'
          have hb : 32 ≤ b.toNat ∧ b.toNat < 128 := by
            simp only [isPlain, Bool.and_eq_true, decide_eq_true_eq] at hb
            exact ⟨UInt8.le_iff_toNat_le.1 hb.1.1.1, UInt8.lt_iff_toNat_lt.1 hb.1.1.2⟩
          obtain ⟨c, hc, e'⟩ := ascii b hb.2
          have h1 : b.toNat ≠ 34 := fun h => h1 (UInt8.toNat_inj.1 h)
          have h2 : b.toNat ≠ 92 := fun h => h2 (UInt8.toNat_inj.1 h)
          have hu := isUnescaped_of (c := c) (by omega) (by omega) (by omega)
          have := next (.unescaped hu) rfl (by simp [hc]) (esc := decide ('\\' ∈ B)) (by
            simp [Ne.symm hu.2.2])
          simpa using this
        · split at h'
          · cases h'
          · split at h'
            · next s'' hl =>
              cases h'
              obtain ⟨n, lo, hi, rfl, hq⟩ := utf8Lead_completes hl
              have := Inv.string h hB (.utf8 (p := [b]) (by simp) (utf8Lead_exists hl) hq) e
              simpa using this
            · cases h'
  | escape =>
    simp only [stepString] at h'
    split at h'
    · next hb =>
      cases h'
      obtain ⟨c, d, hc, hd⟩ := simpleEscape_byte hb
      exact next (.escape hd) rfl (by simp [hc]) (by simp)
    · split at h'
      · next hb =>
        cases h'; subst hb
        have := Inv.string h hB (.hex (ds := []) (n := 3) (by simp) rfl) e
        rw [List.append_nil, ← show utf8 'u' = [0x75] from byte 'u', ← utf8String_snoc]
        simpa using this
      · cases h'
  | @hex n ds hd hn =>
    simp only [stepString] at h'
    split at h'
    · next hb =>
      cases h'
      obtain ⟨c, hc, hx⟩ := hex_byte hb
      cases n with
      | zero =>
        obtain ⟨x, y, z, rfl⟩ : ∃ x y z, ds = [x, y, z] := by
          match ds, hn with
          | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
        exact next (.unicode ⟨x, y, z, c, rfl, hd.1, hd.2.1, hd.2.2, hx, rfl⟩) rfl (by simp [hc]) (by simp)
      | succ n =>
        have hd' : ∀ d ∈ ds ++ [c], IsHexDig d := by
          intro d h'
          rcases List.mem_append.1 h' with h' | h'
          · exact hd d h'
          · rw [List.mem_singleton.1 h']; exact hx
        have := Inv.string h hB (.hex (n := n) hd' (by simp; omega)) e
        rw [List.append_nil, ← hc, ← utf8String_snoc]
        simpa using this
    · cases h'
  | @utf8 n lo hi _ hp _ hc =>
    simp only [stepString] at h'
    split at h'
    · next hb =>
      cases h'
      cases n with
      | zero =>
        obtain ⟨c, hc⟩ := Rfc3629.utf8Char_iff.1 (hc [b] ⟨b, rfl, hb⟩)
        have hu : IsUnescaped c := unescaped_of_length (by
          have := List.length_pos_iff.2 hp
          rw [hc]; simp; omega)
        exact next (.unescaped hu) rfl hc.symm (by simp [Ne.symm hu.2.2])
      | succ n =>
        have := Inv.string h hB (.utf8 (n := n) (p := p ++ [b]) (by simp) (completes_tail n) (fun q hq => by
          simpa using hc (b :: q) ⟨b, q, rfl, hb.1, hb.2, hq⟩)) e
        simpa using this
    · cases h'

/-! ## Every step -/

theorem stepValue_inv {T : List Char} {t : Array Nat} {st : Stack} (h : ValueAt T t.toList st) {b : UInt8}
    {x : Expected} {s' : State} (hs : stepValue (utf8String T).length b x t st = .ok s') :
    Inv (utf8String T ++ [b]) s' := by
  have number : ∀ {s : NumberState} {c : Char}, utf8 c = [b] → NumberAt s [c] →
      Inv (utf8String T ++ [b]) ⟨.number s, t.push (8 * pos T + kNumber), st⟩ := by
    intro s c hc hx
    rw [← hc, ← utf8String_snoc]; exact .number h hx (by simp)
  have literal : ∀ {c d : Char} {r : List Char} {k : Nat} {v : Content}, utf8 c = [b] →
      LiteralText ([c] ++ d :: r) k v →
      Inv (utf8String T ++ [b]) ⟨.literal (utf8String (d :: r)), t.push (8 * pos T + k), st⟩ := by
    intro c d r k v hc hl
    rw [← hc, ← utf8String_snoc]; exact .literal h hl (by simp) (by simp)
  unfold stepValue at hs
  split at hs
  · next hb =>
    cases hs; subst hb
    have := Inv.string (nm := false) (t := t.push (8 * pos T + kString)) h .nil .plain (by simp)
    rw [← show utf8 '"' = [0x22] from byte '"', ← utf8String_snoc]
    simpa [pos] using this
  split at hs
  · next hb =>
    cases hs; subst hb
    rw [← show utf8 '[' = [0x5B] from byte '[', ← utf8String_snoc, ← Array.length_toList]
    exact .valueOrClose h ws_nil (by simp [pos])
  split at hs
  · next hb =>
    cases hs; subst hb
    rw [← show utf8 '{' = [0x7B] from byte '{', ← utf8String_snoc, ← Array.length_toList]
    exact .nameOrClose h ws_nil (by simp [pos])
  split at hs
  · next hb => cases hs; subst hb; exact number (byte '-') .minus
  split at hs
  · next hb => cases hs; subst hb; exact number (byte '0') (.zero false)
  split at hs
  · next hb hd =>
    cases hs
    obtain ⟨c, hc, hd, e⟩ := digit_byte hd
    have : b.toNat ≠ 48 := fun h => hb (UInt8.toNat_inj.1 h)
    have hd := isDigit_iff.1 hd
    exact number hc (.int false (isDigit19_iff.2 (by omega)) (by simp))
  split at hs
  · next hb => cases hs; subst hb; exact literal (byte 'n') .null
  split at hs
  · next hb => cases hs; subst hb; exact literal (byte 't') .true_
  split at hs
  · next hb => cases hs; subst hb; exact literal (byte 'f') .false_
  cases hs

/-- A value has ended with the byte before the present position. -/
theorem literal_after {T x : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} {k : Nat} {c : Content}
    (h : ValueAt T t₀ st) (hl : LiteralText x k c) (e : t.toList = t₀ ++ [8 * pos T + k]) :
    Inv (utf8String (T ++ x)) ⟨.after, t.push (pos (T ++ x)), st⟩ := by
  refine .after ?_
  have key : ValueText .none x c ∧ Entry (T ++ x) t₀.length [8 * pos T + k, pos (T ++ x)] c := by
    cases hl with
    | null => exact ⟨.null_, by simpa using Entry.null T [] t₀.length⟩
    | true_ => exact ⟨.true_, by simpa using Entry.true_ T [] t₀.length⟩
    | false_ => exact ⟨.false_, by simpa using Entry.false_ T [] t₀.length⟩
  have := AfterValue.mk h key.1 ws_nil key.2
  simpa [e] using this

theorem number_after {T x : List Char} {t₀ : List Nat} {t : Array Nat} {st : Stack} {s : NumberState}
    (h : ValueAt T t₀ st) (hx : NumberAt s x) (hc : s.complete = true)
    (e : t.toList = t₀ ++ [8 * pos T + kNumber]) : AfterValue (T ++ x) (t.push (pos (T ++ x))).toList st := by
  obtain ⟨d, hd⟩ := hx.number hc
  have := AfterValue.mk h (.number hd) ws_nil (by
    simpa using Entry.number (T₁ := T) (T₂ := []) t₀.length (Rfc8259.matches_number_iff.2 hd) h.opens
      (fun _ h => nomatch h))
  simpa [e] using this

theorem Inv.step {w : List UInt8} {s s' : State} (h : Inv w s) {b : UInt8}
    (hs : step w.length b s = .ok s') : Inv (w ++ [b]) s' := by
  cases h with
  | value h =>
    simp only [Internal.step] at hs
    split at hs
    · next hb =>
      cases hs; obtain ⟨c, hc, hw⟩ := ws_byte hb
      rw [← hc, ← utf8String_snoc]; exact .value (h.ws hw)
    · exact stepValue_inv h hs
  | @valueOrClose T w t₀ t st h hw e =>
    have hT : ValueAt (T ++ '[' :: w) t.toList (.array t₀.length st) := by
      have := ValueAt.element h hw (.inl ⟨rfl, rfl⟩) (.nil _ _)
      simpa [e] using this
    simp only [Internal.step] at hs
    split at hs
    · next hb =>
      cases hs; obtain ⟨c, hc, hc'⟩ := ws_byte hb
      rw [← hc, ← utf8String_snoc]
      simpa using Inv.valueOrClose h (ws_snoc hw hc') e
    · split at hs
      · next hb =>
        subst hb
        simp only [stepAfter, show isWs 0x5D = false from rfl, show ((0x5D : UInt8) = 0x2C) = False from by decide,
          ite_true, ite_false, Bool.false_eq_true] at hs
        cases hs
        rw [← show utf8 ']' = [0x5D] from byte ']', ← utf8String_snoc]
        have := close_array (V := []) (w' := []) (w := w) (cs := []) (es := []) ws_nil h
          (by
            have := ValueText.array (L := .none) (.empty (b := '[' :: w) ⟨[], w, rfl, ws_nil, hw⟩
              (e := [']']) ⟨[], [], rfl, ws_nil, ws_nil⟩)
            simpa using this) (.nil _ _) e
        simpa using this
      · exact stepValue_inv hT hs
  | @nameOrClose T w t₀ t st h hw e =>
    have hT : NameAt (T ++ '{' :: w) t.toList (.object t₀.length st) [] := by
      have := NameAt.mk h hw (.inl ⟨rfl, rfl⟩) (.nil _ _)
      simpa [e] using this
    simp only [Internal.step] at hs
    split at hs
    · next hb =>
      cases hs; obtain ⟨c, hc, hc'⟩ := ws_byte hb
      rw [← hc, ← utf8String_snoc]
      simpa using Inv.nameOrClose h (ws_snoc hw hc') e
    · split at hs
      · next hb =>
        subst hb
        simp only [stepAfter, show isWs 0x7D = false from rfl, show ((0x7D : UInt8) = 0x2C) = False from by decide,
          ite_true, ite_false, Bool.false_eq_true] at hs
        cases hs
        rw [← show utf8 '}' = [0x7D] from byte '}', ← utf8String_snoc]
        have := close_object (V := []) (w' := []) (w := w) (ms := []) (es := []) ws_nil h
          (by
            have := ValueText.object (L := .none) (.empty (b := '{' :: w) ⟨[], w, rfl, ws_nil, hw⟩
              (e := ['}']) ⟨[], [], rfl, ws_nil, ws_nil⟩)
            simpa using this) (.nil _ _) e
        simpa using this
      · split at hs
        · next hb =>
          cases hs; subst hb
          have := Inv.string (nm := true) (t := t.push (8 * pos (T ++ '{' :: w) + kString)) ⟨_, hT⟩ .nil .plain (by simp)
          rw [← show utf8 '"' = [0x22] from byte '"', ← utf8String_snoc]
          simpa [pos] using this
        · cases hs
  | @name T t st ms h =>
    simp only [Internal.step] at hs
    split at hs
    · next hb =>
      cases hs; obtain ⟨c, hc, hc'⟩ := ws_byte hb
      rw [← hc, ← utf8String_snoc]; exact .name (h.ws hc')
    · split at hs
      · next hb =>
        cases hs; subst hb
        have := Inv.string (nm := true) (t := t.push (8 * pos T + kString)) ⟨_, h⟩ .nil .plain (by simp)
        rw [← show utf8 '"' = [0x22] from byte '"', ← utf8String_snoc]
        simpa [pos] using this
      · cases hs
  | @colon T K w t₀ t st ms k k₁ k₂ h hk hw he e =>
    simp only [Internal.step] at hs
    split at hs
    · next hb =>
      cases hs; obtain ⟨c, hc, hc'⟩ := ws_byte hb
      rw [← hc, ← utf8String_snoc]
      simpa using Inv.colon h hk (ws_snoc hw hc') he e
    · split at hs
      · next hb =>
        cases hs; subst hb
        rw [← show utf8 ':' = [0x3A] from byte ':', ← utf8String_snoc]
        refine .value ?_
        have := ValueAt.member (S := w ++ [':']) h hk ⟨w, [], rfl, hw, ws_nil⟩ (he.append _)
        rw [e]; simpa using this
      · cases hs
  | after h => exact stepAfter_inv h hs
  | @number T x t₀ t st s h hx e =>
    simp only [Internal.step] at hs
    split at hs
    · next s'' hb =>
      cases hs
      obtain ⟨c, hc, hx'⟩ := hx.step hb
      rw [← hc, ← utf8String_snoc]
      simpa using Inv.number h hx' e
    · split at hs
      · next hc => exact stepAfter_inv (number_after h hx hc e) hs
      · cases hs
  | @literal T x r t₀ t st k c h hl hr e =>
    cases r with
    | nil => exact absurd rfl hr
    | cons d r =>
      have hd : d.toNat < 128 ∧ ∀ d ∈ r, d.toNat < 128 := by
        have : ∀ d' ∈ x ++ d :: r, d'.toNat < 128 := by
          generalize x ++ d :: r = y at hl ⊢
          cases hl <;> decide
        exact ⟨this d (by simp), fun d hd => this d (by simp [hd])⟩
      rw [show utf8String (d :: r) = UInt8.ofNat d.toNat :: utf8String r by
        simp [utf8String, utf8_of_lt hd.1]] at hs
      simp only [Internal.step] at hs
      split at hs
      · next hb =>
        have hb' : utf8 d = [b] := by rw [hb, utf8_of_lt hd.1]
        split at hs
        · next hn =>
          have hr : r = [] := by
            cases r with
            | nil => rfl
            | cons d' r => rw [utf8String, List.flatMap_cons, utf8_of_lt (hd.2 d' (by simp))] at hn; cases hn
          cases hs; subst hr
          have := literal_after h hl e
          rw [← hb', ← utf8String_snoc]
          have hp : (utf8String (T ++ x)).length + 1 = pos (T ++ (x ++ [d])) := by
            rw [← List.append_assoc, pos, utf8String_snoc, hb']; simp
          rw [hp]
          simpa using this
        · next hn =>
          cases hs
          rw [← hb', ← utf8String_snoc]
          have := Inv.literal (x := x ++ [d]) (r := r) h (by simpa using hl) (by rintro rfl; exact hn rfl) e
          simpa using this
      · cases hs
  | string h hB hs' e => exact stepString_inv h hB hs' e hs

theorem Inv.feed {bs : List UInt8} : ∀ {w : List UInt8} {s s' : State}, Inv w s →
    feed w.length s bs = some s' → Inv (w ++ bs) s' := by
  induction bs with
  | nil => intro w s s' h e; cases e; simpa using h
  | cons b bs ih =>
    intro w s s' h e
    simp only [Internal.feed] at e
    split at e
    · next s'' hs =>
      have := ih (h.step hs) (by simpa using e)
      simpa using this
    · cases e

theorem Inv.init : Inv [] .init := Inv.value (T := []) (t := #[]) (.top ws_nil)

/-- **What the machine accepts is a JSON text, and the index describes it.** -/
theorem run_sound {a : ByteArray} {t : Array Nat} (h : run a 0 .init = .ok t) :
    ∃ T c, utf8String T = a.data.toList ∧ JsonText T c ∧ Entry T 0 t.toList c := by
  replace h : result a 0 .init = some t := by rw [result, h]; rfl
  rw [result_eq_feed a 0 _ (Nat.zero_le _), Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, hf⟩ := h
  have hI := Inv.init.feed (by simpa using hs)
  simp only [List.nil_append] at hI
  have key : ∀ {T : List Char} {t : List Nat}, AfterValue T t .nil → ∃ c, JsonText T c ∧ Entry T 0 t c := by
    intro T t h
    generalize hn : Stack.nil = st at h
    cases h with
    | @mk T V w t es _ c h hV hw he =>
      cases h with
      | top h => exact ⟨c, jsonText_iff.2 ⟨T, V, w, h, hw, rfl, hV⟩, by simpa using he.append w (.inl (afterNumber_ws hw))⟩
      | element => cases hn
      | member h => cases h; cases hn
  have hlen : a.size = a.data.toList.length := Array.length_toList.symm
  generalize a.data.toList = w at *
  cases hI with
  | @after T t' st h =>
    cases st with
    | nil => cases hf; obtain ⟨c, h⟩ := key h; exact ⟨T, c, rfl, h⟩
    | _ => cases hf
  | @number T x t₀ t' st s h hx e =>
    simp only [finish] at hf
    split at hf
    · next hc =>
      cases st with
      | nil =>
        cases hf
        obtain ⟨c, h⟩ := key (number_after h hx hc e)
        exact ⟨T ++ x, c, rfl, by rw [hlen]; exact h⟩
      | _ => cases hf
    · cases hf
  | _ => cases hf

end JsonLib.Internal
