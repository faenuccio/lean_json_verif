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
