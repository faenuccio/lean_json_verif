/-
# Parsers and generators that conform, and others that do not

The definitions of `JsonSpec.Spec.Conformance`, tried on programs that are wrong, or that are right only if
they declare what they do. Most of the wrong ones satisfied an earlier way of stating that a parser is right.
-/
module

public import JsonSpec.Proofs.Conformance
public import JsonSpec.Proofs.Bytes

@[expose] public section

namespace JsonSpec.Tests

/-! ## The parts of a text that limits speak of -/

example : numerals "[1.50e+3, \"2 \\\" 3\", true, {\"4\": -0}, false]".toList =
    ["1.50e+3".toList, "-0".toList] := by decide
example : numerals "\"\\\\\" ".toList = [] := by decide
example : numerals " 12 ".toList = ["12".toList] := by decide
example : (check Limits.none "[[1, \"[[[\"], {\"a\": []}, 2]".toList).map (·.depth) = some 3 := by decide
example : (check Limits.none "1".toList).map (·.depth) = some 0 := by decide
example : (check Limits.none "[]".toList).map (·.depth) = some 1 := by decide
example : (check Limits.none "{\"a\": [\"\\u0000\"]}".toList).map (·.strings) = some [[97], [0]] := by decide

/-! ## Treatments -/

/-- What a treatment returns for a text. -/
def returned (t : Treatment) (s : String) : Option Content :=
  (check Limits.none s.toList).bind (·.treat? t)

def str (s : String) : Content := .string (utf16String s.toList)
def int (n : Int) (h : n % 10 ≠ 0 ∨ n = 0 ∧ (0 : Int) = 0 := by decide) : Content := .number ⟨n, 0, h⟩
def obj (ms : List (String × Content)) : Content := .object (ms.map fun m => (utf16String m.1.toList, m.2))

/-- As `JSON.parse` of JavaScript and the module `json` of Python treat a text. -/
def likeJavaScript : Treatment := ⟨none, some .keepLast⟩

/-- The names differ, code unit by code unit, so nothing is lost; with replacement a member would be. -/
example : returned likeJavaScript "{\"\\uD800\": 1, \"\\uDC00\": 2, \"a\": 3, \"a\": 4}" =
    some (.object [([0xD800], int 1), ([0xDC00], int 2), ([97], int 4)]) := rfl
example : returned ⟨some .replace, some .keepLast⟩ "{\"\\uD800\": 1, \"\\uDC00\": 2}" =
    some (.object [([0xFFFD], int 2)]) := rfl
example : returned ⟨none, none⟩ "{\"a\": 3, \"a\": 4}" = some (obj [("a", int 3), ("a", int 4)]) := rfl
example : returned .strict "{\"a\": 3, \"a\": 4}" = none := rfl

/-- A document that keeps lone surrogates and refuses repeated names, or keeps the first or the last of them:
names are compared as code units, so that `\uD800` is repeated in the first text and nothing in the
second. -/
def twice : String := "{\"\\uD800\": 1, \"\\uD800\": 2}"
def once : String := "{\"\\uD800\": 1, \"\\uDC00\": 2}"
example : returned ⟨none, some .reject⟩ twice = none := rfl
example : returned ⟨none, some .keepFirst⟩ twice = some (.object [([0xD800], int 1)]) := rfl
example : returned ⟨none, some .keepLast⟩ twice = some (.object [([0xD800], int 2)]) := rfl
example (r : RepeatedNames) : returned ⟨none, some r⟩ once =
    some (.object [([0xD800], int 1), ([0xDC00], int 2)]) := by cases r <;> rfl
/-- A tree that refuses lone surrogates refuses both. -/
example (r : Option RepeatedNames) : returned ⟨some .reject, r⟩ twice = none ∧
    returned ⟨some .reject, r⟩ once = none := ⟨rfl, rfl⟩

/-! ## Parsers that are excluded -/

section Parsers

variable {D : Type} {view : D → Option Content} {parse : List Char → Outcome D}

/-- For characters, the text that an input says is the input. -/
theorem says {P : ParserDeclaration (List Char)} (he : P.encoding = asCharacters) {s : List Char}
    {c : Content} (h : check Limits.none s = some c) : P.Says s s c :=
  ⟨.inl (by rw [he]; rfl), check_iff.mp h⟩

/-- `{"role":"user","\uDC00ole":"admin"}`: the second name begins with a lone surrogate. An earlier statement
admitted a parser that drops the surrogate and the character after it, for this text only. -/
def evil : List Char := "{\"role\":\"user\",\"\\uDC00ole\":\"admin\"}".toList

/-- Whatever a parser declares, it does not return the role `admin` for this text. Neither limits, nor the
treatment, nor rounding, nor extensions can be declared so as to permit it. -/
theorem never_admin {P : ParserDeclaration (List Char)} (he : P.encoding = asCharacters)
    (h : Parser.Conforms P view parse) {d : D} (hd : parse evil = .accepted d)
    {ms : List (List UInt16 × Content)} (hv : view d = some (.object ms)) :
    Content.named (utf16String "role".toList) ms ≠ [str "admin"] := by
  intro hadmin
  obtain ⟨c', v, ht, hv', hm⟩ := h.returns (says he (s := evil) rfl) hd
  cases hv.symm.trans hv'
  have key : ∃ ms', c' = .object ms' ∧ Content.named (utf16String "role".toList) ms' = [str "user"] := by
    revert ht
    obtain ⟨s, n⟩ := P.treatment
    rcases s with _ | _ | _ <;> rcases n with _ | _ | _ | _ <;> intro ht <;> cases ht <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨ms', rfl, huser⟩ := key
  cases hm with
  | object hlen hi =>
    have := hi (utf16String "role".toList) 0 (by rw [huser]; decide) (by rw [hadmin]; decide)
    simp only [huser, hadmin, List.getElem_cons_zero] at this
    cases this

/-- Data whose only operation returns 42, whatever was read. If the view says so, the parser is excluded. -/
theorem not_conforms_of_constant_view {P : ParserDeclaration (List Char)} (he : P.encoding = asCharacters)
    (hr : P.rounding = fun d d' => d = d') (hl : P.limits = {}) :
    ¬ Parser.Conforms P (fun _ : D => some (int 42)) parse := by
  intro h
  have hs := says he (s := ['1']) (c := int 1) rfl
  have hL : P.limits.Admits ['1'] (int 1) := by
    rw [hl]; exact DeclaredLimits.admits_iff.mp rfl
  obtain ⟨d, hd⟩ := h.accepts hs hL rfl
  obtain ⟨c', v, ht, hv, hm⟩ := h.returns hs hd
  cases ht; cases hv
  rw [hr] at hm
  cases hm with
  | number h => exact absurd h (by decide)

/-- A limit does not excuse a wrong answer: a parser that returns `null` for every text does not conform,
whatever limits it declares. -/
theorem limits_hide_nothing {P : ParserDeclaration (List Char)} (he : P.encoding = asCharacters) :
    ¬ Parser.Conforms P some (fun _ => .accepted .null) := by
  intro h
  obtain ⟨_, _, ht, hv, hm⟩ := h.returns (says he (s := ['1']) (c := int 1) rfl) rfl
  cases ht; cases hv; cases hm

/-- The strict declaration, without limits: what holds if nothing is declared. -/
abbrev undeclared : ParserDeclaration (List Char) := { encoding := asCharacters }

/-- A parser that refuses everything. -/
example : ¬ Parser.Conforms undeclared view (fun _ => .refused) := by
  intro h
  obtain ⟨_, h⟩ := h.accepts (says rfl (s := ['1']) (c := int 1) rfl) (DeclaredLimits.admits_iff.mp rfl) rfl
  cases h

/-- A limit on depth that is not declared, and the same one declared. -/
example : ¬ Parser.Conforms undeclared some (referenceParse { depth := some 1 } .strict) := by
  intro h
  obtain ⟨_, h⟩ := h.accepts (says rfl (s := "[[]]".toList) rfl) (DeclaredLimits.admits_iff.mp rfl) rfl
  cases h
example : Parser.Conforms { undeclared with limits := { depth := some 1 } } some
    (referenceParse { depth := some 1 } .strict) := referenceParse_conforms _ _

/-- The last of repeated names kept, without and with a declaration. -/
example : ¬ Parser.Conforms undeclared some (referenceParse {} ⟨some .reject, some .keepLast⟩) := by
  intro h
  obtain ⟨_, _, ht, -⟩ := h.returns (says rfl (s := "{\"a\":1,\"a\":2}".toList) rfl) rfl
  cases ht
example : Parser.Conforms { undeclared with treatment := ⟨some .reject, some .keepLast⟩ } some
    (referenceParse {} ⟨some .reject, some .keepLast⟩) := referenceParse_conforms _ _

/-- A document that keeps everything, and a parser that treats texts as JavaScript does. -/
example : Parser.Conforms { undeclared with treatment := ⟨none, none⟩ } some
    (referenceParse {} ⟨none, none⟩) := referenceParse_conforms _ _
example : Parser.Conforms { undeclared with treatment := likeJavaScript } some
    (referenceParse {} likeJavaScript) := referenceParse_conforms _ _

/-- A document that keeps lone surrogates and refuses repeated names: its data are read as contents. -/
example : Parser.Conforms { undeclared with treatment := ⟨none, some .reject⟩ } some
    (referenceParse {} ⟨none, some .reject⟩) := referenceParse_conforms _ _

/-- A parser that refuses repeated names and says that such a text is not JSON. The RFC only recommends that
names be unique. -/
example (h : parse "{\"a\":1,\"a\":2}".toList = .notJson) : ¬ Parser.Conforms undeclared view parse :=
  fun hc => hc.truthful h ⟨_, _, says rfl rfl⟩

/-- A parser that rounds 9007199254740993 to the nearest binary64 number, and does not say so. -/
example {d : D} (h : parse "9007199254740993".toList = .accepted d)
    (hv : view d = some (int 9007199254740992)) : ¬ Parser.Conforms undeclared view parse := by
  intro hc
  obtain ⟨_, _, ht, hv', hm⟩ := hc.returns (says rfl (c := int 9007199254740993) rfl) h
  cases ht; cases hv.symm.trans hv'
  cases hm with
  | number h => exact absurd h (by decide)

/-- A parser that accepts anything that is not a JSON text needs an extension. -/
theorem isJson_of_accepted {P : ParserDeclaration (List Char)} (hP : P.extension = fun _ _ => False)
    (h : Parser.Conforms P view parse) {i : List Char} {d : D} (hd : parse i = .accepted d) : P.IsJson i :=
  Classical.byContradiction fun hn => by have := h.extends_ hn hd; rw [hP] at this; exact this

theorem isJson_undeclared {i : List Char} (h : undeclared.IsJson i) : (check Limits.none i).isSome := by
  obtain ⟨cs, c, (h | ⟨h, -⟩), hc⟩ := h
  · cases h; rw [check_iff.mpr hc]; rfl
  · cases h

/-- A trailing comma, and a byte order mark. -/
example {d : D} (h : parse "[1,]".toList = .accepted d) : ¬ Parser.Conforms undeclared view parse :=
  fun hc => absurd (isJson_undeclared (isJson_of_accepted rfl hc h)) (by decide)
example {d : D} (h : parse "\uFEFF1".toList = .accepted d) : ¬ Parser.Conforms undeclared view parse :=
  fun hc => absurd (isJson_undeclared (isJson_of_accepted rfl hc h)) (by decide)

end Parsers

/-! ## Parsers that conform by declaring what they do -/

/-- A byte order mark before `1`: accepted and refused, by parsers that declare the one and the other. -/
example : referenceParseBytes {} .strict true [0xEF, 0xBB, 0xBF, 0x31] = .accepted (int 1) := rfl
example : referenceParseBytes {} .strict false [0xEF, 0xBB, 0xBF, 0x31] = .notJson := rfl
/-- Bytes that are not UTF-8 are not a JSON text. -/
example : referenceParseBytes {} ⟨none, none⟩ true [0x22, 0xFF, 0x22] = .notJson := rfl
example : Parser.Conforms { encoding := asUtf8, ignoresMark := true } some
    (referenceParseBytes {} .strict true) := referenceParseBytes_conforms {} .strict true

/-! ### An extension -/

/-- The parser `parse`, which in addition reads what `ext` reads and what `parse` says is not JSON. -/
def withExtension {I D : Type} (ext : I → Option D) (parse : I → Outcome D) (i : I) : Outcome D :=
  match parse i with
  | .notJson => match ext i with
    | some d => .accepted d
    | none => .notJson
  | o => o

theorem withExtension_conforms {I D : Type} {P : ParserDeclaration I} {view : D → Option Content}
    {parse : I → Outcome D} (h : Parser.Conforms P view parse) (ext : I → Option D) :
    Parser.Conforms
      { P with extension := fun i v => P.extension i v ∨ ∃ d, ext i = some d ∧ view d = v } view
      (withExtension ext parse) where
  accepts := fun hi hL ht => by
    obtain ⟨d, hd⟩ := h.accepts hi hL ht
    exact ⟨d, by simp only [withExtension, hd]⟩
  returns := fun {i cs c d} hi hd => by
    unfold withExtension at hd
    split at hd
    · exact (h.truthful ‹_› ⟨_, _, hi⟩).elim
    · exact h.returns hi hd
  extends_ := fun {i d} hn hd => by
    unfold withExtension at hd
    split at hd
    · split at hd
      · cases hd; exact .inr ⟨_, ‹_›, rfl⟩
      · cases hd
    · exact .inl (h.extends_ hn hd)
  truthful := fun {i} hd => by
    unfold withExtension at hd
    split at hd
    · exact h.truthful ‹_›
    · exact h.truthful hd

/-- A comma before the last bracket is left out, and the rest is read. -/
def trailingComma (cs : List Char) : Option Content :=
  match cs.reverse with
  | ']' :: ',' :: rest => check Limits.none (rest.reverse ++ [']'])
  | _ => none

example : withExtension trailingComma (referenceParse {} .strict) "[1,]".toList =
    .accepted (.array [int 1]) := rfl
example : Parser.Conforms
    { undeclared with extension := fun i v => False ∨ ∃ d, trailingComma i = some d ∧ some d = v } some
    (withExtension trailingComma (referenceParse {} .strict)) :=
  withExtension_conforms (referenceParse_conforms {} .strict) trailingComma

/-! ### Rounding -/

mutual

/-- Every number `d` becomes `f d`. -/
def round (f : Decimal → Decimal) : Content → Content
  | .number d => .number (f d)
  | .array es => .array (roundElements f es)
  | .object ms => .object (roundMembers f ms)
  | .null => .null
  | .bool b => .bool b
  | .string us => .string us

def roundElements (f : Decimal → Decimal) : List Content → List Content
  | [] => []
  | c :: es => round f c :: roundElements f es

def roundMembers (f : Decimal → Decimal) : List (List UInt16 × Content) → List (List UInt16 × Content)
  | [] => []
  | (k, c) :: ms => (k, round f c) :: roundMembers f ms

end

theorem roundElements_eq (f : Decimal → Decimal) (es : List Content) :
    roundElements f es = es.map (round f) := by
  induction es with
  | nil => rfl
  | cons c es ih => rw [roundElements, ih]; rfl

theorem named_roundMembers (f : Decimal → Decimal) (k : List UInt16) (ms : List (List UInt16 × Content)) :
    Content.named k (roundMembers f ms) = (Content.named k ms).map (round f) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [roundMembers, Content.named_cons, Content.named_cons, ih]
    split <;> rfl

theorem matches_round (f : Decimal → Decimal) :
    ∀ c : Content, c.Matches (fun d d' => f d = d') (round f c) := by
  intro c
  induction c using Content.inductionOn with
  | null => exact .null
  | bool b => exact .bool b
  | number d => exact .number rfl
  | string us => exact .string us
  | array es ih =>
    rw [round, roundElements_eq]
    exact .array (by simp) fun i hi hi' => by
      simp only [List.getElem_map]; exact ih _ (List.getElem_mem hi)
  | object ms ih =>
    refine .object (fun k => by rw [named_roundMembers, List.length_map]) fun k i hi hi' => ?_
    simp only [named_roundMembers, List.getElem_map]
    exact ih _ (Content.mem_of_mem_named (List.getElem_mem hi))

/-- The data of a parser with every number rounded by `f`. -/
def rounded (f : Decimal → Decimal) {I : Type} (parse : I → Outcome Content) (i : I) : Outcome Content :=
  match parse i with
  | .accepted c => .accepted (round f c)
  | .notJson => .notJson
  | .refused => .refused

/-- A parser that rounds by any function conforms if it declares that function. -/
theorem rounded_conforms (f : Decimal → Decimal) (L : DeclaredLimits) [L.Decides] (t : Treatment) :
    Parser.Conforms { referenceDeclaration L t with rounding := fun d d' => f d = d' } some
      (rounded f (referenceParse L t)) := by
  have h := referenceParse_conforms L t
  refine ⟨fun hi hL ht => ?_, fun hi hd => ?_, fun hn hd => ?_, fun hd => ?_⟩
  · obtain ⟨d, hd⟩ := h.accepts hi hL ht
    exact ⟨round f d, by simp only [rounded, hd]⟩
  · unfold rounded at hd
    split at hd <;> cases hd
    obtain ⟨c', v, ht, hv, hm⟩ := h.returns hi ‹_›
    cases hv
    exact ⟨c', _, ht, rfl, (hm.trans (matches_round f _)).mono fun _ _ ⟨_, e, e'⟩ => e ▸ e'⟩
  · unfold rounded at hd
    split at hd <;> cases hd
    exact (h.extends_ hn ‹_›).elim
  · unfold rounded at hd
    split at hd <;> cases hd
    exact h.truthful ‹_›

/-! ### A tree, whose data are values -/

/-- A parser that returns the value that the policy `p` gives. -/
def treeParse (p : Policy) (cs : List Char) : Outcome Value :=
  match check Limits.none cs with
  | none => .notJson
  | some c =>
    match c.value? p with
    | some v => .accepted v
    | none => .refused

/-- It conforms to the treatment of that policy, its data being read as the values that they are. -/
theorem treeParse_conforms (p : Policy) :
    Parser.Conforms { undeclared with treatment := p.treatment } (fun v => some v.content) (treeParse p) := by
  have says : ∀ {i cs c}, ParserDeclaration.Says { undeclared with treatment := p.treatment } i cs c →
      check Limits.none i = some c := fun h => by
    obtain ⟨rfl, hc⟩ := (referenceDeclaration_says (L := {}) (t := p.treatment)).mp h
    exact check_iff.mpr hc
  refine ⟨fun hi _ ht => ?_, fun hi hd => ?_, fun {i d} hn hd => ?_, fun hd hj => ?_⟩
  · rw [Content.treat?_ofPolicy] at ht
    obtain ⟨v, hv, -⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨v, by simp only [treeParse, says hi, hv]⟩
  · simp only [treeParse, says hi] at hd
    split at hd <;> cases hd
    exact ⟨_, _, by rw [Content.treat?_ofPolicy]; exact congrArg (Option.map Value.content) ‹_›, rfl,
      .refl (fun _ => rfl) _⟩
  · unfold treeParse at hd
    split at hd
    · cases hd
    · rename_i c hc
      exact (hn ⟨i, c, (referenceDeclaration_says (L := {})).mpr ⟨rfl, check_iff.mp hc⟩⟩).elim
  · obtain ⟨_, _, hi⟩ := hj
    simp only [treeParse, says hi] at hd
    split at hd <;> cases hd

/-- The policy of the library `JsonLib` as it is: the last of repeated names, and U+FFFD for a lone surrogate.
The two names of the second text become equal by the replacement, and a member is lost. -/
def ofJsonLib : Policy := ⟨.replace, .keepLast⟩
example : Parser.Conforms { undeclared with treatment := ⟨some .replace, some .keepLast⟩ }
    (fun v => some v.content) (treeParse ofJsonLib) := treeParse_conforms ofJsonLib
example : treeParse ofJsonLib twice.toList = .accepted (.object [(['\uFFFD'], .number ⟨2, 0, by decide⟩)]) := rfl
example : treeParse ofJsonLib once.toList = .accepted (.object [(['\uFFFD'], .number ⟨2, 0, by decide⟩)]) := rfl

/-! ## Generators that are excluded -/

/-- What a generator writes for a datum is a text that says what the datum means. -/
theorem written {D : Type} {view : D → Option Content} {write : D → Option (List Char)}
    (h : Generator.Conforms asCharacters view write) {d : D} {o : List Char} (hd : write d = some o) :
    ∃ c v, check Limits.none o = some c ∧ view d = some v ∧ c.Matches (fun d d' => d = d') v := by
  obtain ⟨cs, c, v, rfl, hc, hv, hm⟩ := h.writes hd
  exact ⟨c, v, check_iff.mpr hc, hv, hm⟩

/-- One that writes nothing. -/
example : ¬ Generator.Conforms (O := List Char) asCharacters some (fun _ => none) := by
  intro h
  obtain ⟨_, h⟩ := h.total (d := .null) rfl (by simp [Content.treat?])
  cases h

/-- One that silently drops a member with a repeated name. -/
example {write : Content → Option (List Char)}
    (hw : write (obj [("a", int 1), ("a", int 2)]) = some "{\"a\":1}".toList) :
    ¬ Generator.Conforms asCharacters some write := by
  intro h
  obtain ⟨_, _, hc, hv, hm⟩ := written h hw
  cases hc; cases hv
  cases hm with
  | object hlen _ => exact absurd (hlen [97]) (by decide)

/-- One that writes `null` for a datum that is not a number (NaN), as `JSON.stringify` of JavaScript does. -/
example {D : Type} {view : D → Option Content} {nan : D} (hv : view nan = none)
    {write : D → Option (List Char)} (hw : write nan = some "null".toList) :
    ¬ Generator.Conforms asCharacters view write := by
  intro h
  obtain ⟨_, _, _, hv', _⟩ := written h hw
  cases hv.symm.trans hv'

/-- One that begins with a byte order mark. -/
example {D : Type} {view : D → Option Content} {write : D → Option (List UInt8)} {d : D} {bs : List UInt8}
    (hw : write d = some (byteOrderMark ++ bs)) : ¬ Generator.Conforms asUtf8 view write := by
  intro h
  obtain ⟨cs, c, _, hb, hc, _⟩ := h.writes hw
  exact not_isJsonBytes_byteOrderMark_append ⟨c, cs, hb, hc⟩

end JsonSpec.Tests
