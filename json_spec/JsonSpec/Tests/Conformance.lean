/-
# Parsers and generators that conform, and others that do not

The definitions of `JsonSpec.Spec.Conformance`, tried on programs that are wrong, or that are right only if
they declare what they do. Most of the wrong ones satisfied an earlier way of stating that a parser or a
generator is right.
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
example : returned .keepAll "{\"a\": 3, \"a\": 4}" = some (obj [("a", int 3), ("a", int 4)]) := rfl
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
theorem says {P : ParserDeclaration (List Char)} (he : P.encoding = .characters) {s : List Char}
    {c : Content} (h : check Limits.none s = some c) : P.Says s s c :=
  ⟨.inl (by rw [he]; rfl), check_iff.mp h⟩

/-- `{"role":"user","\uDC00ole":"admin"}`: the second name begins with a lone surrogate. An earlier statement
admitted a parser that drops the surrogate and the character after it, for this text only. -/
def evil : List Char := "{\"role\":\"user\",\"\\uDC00ole\":\"admin\"}".toList

/-- Whatever a parser declares, it does not return the role `admin` for this text. Neither limits, nor the
treatment, nor rounding, nor extensions can be declared so as to permit it. -/
theorem never_admin {P : ParserDeclaration (List Char)} (he : P.encoding = .characters)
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
theorem not_conforms_of_constant_view {P : ParserDeclaration (List Char)} (he : P.encoding = .characters)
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
theorem limits_hide_nothing {P : ParserDeclaration (List Char)} (he : P.encoding = .characters) :
    ¬ Parser.Conforms P some (fun _ => .accepted .null) := by
  intro h
  obtain ⟨_, _, ht, hv, hm⟩ := h.returns (says he (s := ['1']) (c := int 1) rfl) rfl
  cases ht; cases hv; cases hm

/-- What holds if nothing is declared: no limits, and all that the text says is returned. -/
abbrev undeclared : ParserDeclaration (List Char) := { encoding := .characters }
example : undeclared.treatment = .keepAll := rfl

/-- The declaration of a parser that refuses repeated names and lone surrogates. -/
abbrev strict : ParserDeclaration (List Char) := { encoding := .characters, treatment := .strict }

/-- A parser that refuses everything does not conform, whatever the form of its input, and whatever it declares
except limits. An earlier definition admitted it, if its encoding related no text to any input. -/
theorem refuses_all {I : Type} {P : ParserDeclaration I} {view : D → Option Content} (hl : P.limits = {}) :
    ¬ Parser.Conforms P view (fun _ => .refused) := by
  intro h
  obtain ⟨_, h⟩ := h.accepts (cs := ['1']) (c := int 1) ⟨.inl rfl, check_iff.mp rfl⟩
    (by rw [hl]; exact DeclaredLimits.admits_iff.mp rfl) rfl
  cases h

/-- A limit on depth that is not declared, and the same one declared. -/
example : ¬ Parser.Conforms undeclared some (referenceParse { depth := some 1 } .keepAll) := by
  intro h
  obtain ⟨_, h⟩ := h.accepts (says rfl (s := "[[]]".toList) rfl) (DeclaredLimits.admits_iff.mp rfl) rfl
  cases h
example : Parser.Conforms { strict with limits := { depth := some 1 } } some
    (referenceParse { depth := some 1 } .strict) := referenceParse_conforms _ _

/-- Repeated names refused, or the last of them kept, without and with a declaration. -/
example : ¬ Parser.Conforms undeclared some (referenceParse {} .strict) := by
  intro h
  obtain ⟨_, h⟩ := h.accepts (says rfl (s := "{\"a\":1,\"a\":2}".toList) rfl)
    (DeclaredLimits.admits_iff.mp rfl) rfl
  cases h
example : Parser.Conforms strict some (referenceParse {} .strict) := referenceParse_conforms _ _
example : ¬ Parser.Conforms undeclared some (referenceParse {} ⟨some .reject, some .keepLast⟩) := by
  intro h
  obtain ⟨_, _, ht, hv, hm⟩ := h.returns (says rfl (s := "{\"a\":1,\"a\":2}".toList) rfl) rfl
  cases ht; cases hv
  cases hm with
  | object hlen _ => exact absurd (hlen [97]) (by decide)
example : Parser.Conforms { undeclared with treatment := ⟨some .reject, some .keepLast⟩ } some
    (referenceParse {} ⟨some .reject, some .keepLast⟩) := referenceParse_conforms _ _

/-- A document that keeps everything has nothing to declare. A parser that treats texts as JavaScript does has. -/
example : Parser.Conforms undeclared some (referenceParse {} .keepAll) := referenceParse_conforms _ _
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
theorem isJson_of_accepted {P : ParserDeclaration (List Char)} (hr : P.readsAs = fun _ _ => False)
    (hx : P.extension = fun _ _ => False) (h : Parser.Conforms P view parse) {i : List Char} {d : D}
    (hd : parse i = .accepted d) : P.IsJson i :=
  Classical.byContradiction fun hn => by
    have := h.extends_ hn hd
    rw [hr, hx] at this
    exact this.elim (fun ⟨_, _, h, _⟩ => h) id

theorem isJson_undeclared {i : List Char} (h : undeclared.IsJson i) : (check Limits.none i).isSome := by
  obtain ⟨cs, c, (h | ⟨h, -⟩), hc⟩ := h
  · cases h; exact Option.isSome_iff_exists.mpr ⟨c, check_iff.mpr hc⟩
  · cases h

/-- A trailing comma, and a byte order mark. -/
example {d : D} (h : parse "[1,]".toList = .accepted d) : ¬ Parser.Conforms undeclared view parse :=
  fun hc => absurd (isJson_undeclared (isJson_of_accepted rfl rfl hc h)) (by decide)
example {d : D} (h : parse "\uFEFF1".toList = .accepted d) : ¬ Parser.Conforms undeclared view parse :=
  fun hc => absurd (isJson_undeclared (isJson_of_accepted rfl rfl hc h)) (by decide)

end Parsers

/-! ## A limit is a promise to accept -/

/-- A parser without limits conforms to a declaration with any depth. -/
theorem conforms_depth (n : Nat) : Parser.Conforms { strict with limits := { depth := some n } } some
    (referenceParse {} .strict) :=
  (referenceParse_conforms {} .strict).narrow fun _ _ _ =>
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ => trivial, fun _ _ => trivial⟩

/-- But it does not enforce the limit: with the depth 1 declared, it accepts `[[]]`. The reference parser that is
given the limit enforces it. -/
example : ¬ Parser.Enforces { strict with limits := { depth := some 1 } } (referenceParse {} .strict) := by
  intro h
  exact absurd ((h (.inl (says rfl (s := "[[]]".toList) rfl)) rfl).depth 1 rfl) (by decide)
example (n : Nat) : Parser.Enforces { strict with limits := { depth := some n } }
    (referenceParse { depth := some n } .strict) := referenceParse_enforces _ _

/-! ## Parsers that conform by declaring what they do -/

/-- For each form of the input there is a parser that has nothing to declare, with one exception: the form. -/
example {I : Type} (e : Encoding I) : ∃ parse, Parser.Conforms { encoding := e } some parse :=
  (exists_parser_conforms { encoding := e } fun _ d _ => ⟨d, rfl⟩).imp fun _ h => h.1

/-- A byte order mark before `1`: accepted and refused, by parsers that declare the one and the other. -/
example : referenceParseBytes {} .strict true [0xEF, 0xBB, 0xBF, 0x31] = .accepted (int 1) := rfl
example : referenceParseBytes {} .strict false [0xEF, 0xBB, 0xBF, 0x31] = .notJson := rfl
/-- Bytes that are not UTF-8 are not a JSON text. -/
example : referenceParseBytes {} .keepAll true [0x22, 0xFF, 0x22] = .notJson := rfl
example : Parser.Conforms { encoding := .utf8, ignoresMark := true, treatment := .strict } some
    (referenceParseBytes {} .strict true) := referenceParseBytes_conforms {} .strict true

/-! ### An extension -/

/-- A parser with an extension: what the reference parser says is not JSON is read as the text that `f` makes of it,
if there is one. -/
def parseReading (L : DeclaredLimits) [L.Decides] (t : Treatment) (f : List Char → Option (List Char))
    (i : List Char) : Outcome Content :=
  match referenceParse L t i with
  | .notJson => match f i with
    | some cs => referenceParse L t cs
    | none => .notJson
  | o => o

theorem parseReading_conforms (L : DeclaredLimits) [L.Decides] (t : Treatment)
    (f : List Char → Option (List Char)) :
    Parser.Conforms { referenceDeclaration L t with readsAs := fun i cs => f i = some cs } some
      (parseReading L t f) := by
  have h := referenceParse_conforms L t
  have not_notJson : ∀ {i : List Char}, (referenceDeclaration L t).IsJson i → referenceParse L t i ≠ .notJson :=
    fun hi e => h.truthful e hi
  refine ⟨fun hi hL ht => ?_, fun hi hd => ?_, fun {i d} hn hd => ?_, fun {i} hd hi => ?_⟩
  · obtain ⟨d, hd⟩ := h.accepts hi hL ht
    exact ⟨d, by simp only [parseReading, hd]⟩
  · unfold parseReading at hd
    split at hd
    · exact (not_notJson ⟨_, _, hi⟩ ‹_›).elim
    · exact h.returns hi hd
  · unfold parseReading at hd
    split at hd
    · split at hd
      · rename_i cs hf
        by_cases hj : (referenceDeclaration L t).IsJson cs
        · obtain ⟨_, c, hs⟩ := hj
          obtain ⟨rfl, hc⟩ := referenceDeclaration_says.mp hs
          obtain ⟨c', v, ht, hv, hm⟩ := h.returns hs hd
          exact .inl ⟨_, c, hf, hc, c', v, ht, hv, hm⟩
        · exact (hj (isJson_of_accepted rfl rfl h hd)).elim
      · cases hd
    · exact (hn (isJson_of_accepted rfl rfl h hd)).elim
  · unfold parseReading at hd
    split at hd
    · exact not_notJson hi ‹_›
    · exact not_notJson hi hd

/-- It enforces its limits for these inputs as well. -/
theorem parseReading_enforces (L : DeclaredLimits) [L.Decides] (t : Treatment)
    (f : List Char → Option (List Char)) :
    Parser.Enforces { referenceDeclaration L t with readsAs := fun i cs => f i = some cs }
      (parseReading L t f) := by
  have h := referenceParse_conforms L t
  intro i cs c d hi hd
  unfold parseReading at hd
  rcases hi with hi | ⟨hn, hf, hc⟩
  · split at hd
    · exact (h.truthful ‹_› ⟨_, _, hi⟩).elim
    · exact referenceParse_enforces L t (.inl hi) hd
  · split at hd
    · rw [hf] at hd
      exact referenceParse_enforces L t (.inl (referenceDeclaration_says.mpr ⟨rfl, hc⟩)) hd
    · exact (hn (isJson_of_accepted rfl rfl h hd)).elim

/-- A comma before the last bracket is left out. -/
def dropComma (cs : List Char) : Option (List Char) :=
  match cs.reverse with
  | ']' :: ',' :: rest => some (']' :: rest).reverse
  | '}' :: ',' :: rest => some ('}' :: rest).reverse
  | _ => none

/-- What a strict parser declares that allows a comma there. -/
abbrev trailingComma : ParserDeclaration (List Char) :=
  { strict with readsAs := fun i cs => dropComma i = some cs }

example : Parser.Conforms trailingComma some (parseReading {} .strict dropComma) := parseReading_conforms _ _ _
example : parseReading {} .strict dropComma "[1,]".toList = .accepted (.array [int 1]) := rfl

/-- The role twice, with a comma at the end. The extension does not bring back what the treatment refuses: no
parser with this declaration accepts the text. -/
def twoRoles : List Char := "{\"role\":\"user\",\"role\":\"admin\",}".toList
theorem twoRoles_refused {D : Type} {view : D → Option Content} {parse : List Char → Outcome D}
    (h : Parser.Conforms trailingComma view parse) (d : D) : parse twoRoles ≠ .accepted d := by
  intro hd
  have hn : ¬ trailingComma.IsJson twoRoles := by
    rintro ⟨cs, c, (e | ⟨e, -⟩), hc⟩
    · cases e; exact nomatch (check_iff.mpr hc).symm.trans (show check Limits.none twoRoles = none from rfl)
    · cases e
  obtain ⟨cs, c, hr, hc, c', w, ht, -⟩ := (h.extends_ hn hd).resolve_right id
  cases hr
  cases (check_iff.mpr hc).symm.trans (show _ = some (obj [("role", str "user"), ("role", str "admin")]) from rfl)
  cases ht

/-- The order in which the fields are given does not matter: a treatment that is declared after the extension applies
to it too. Here an earlier definition allowed both roles to be returned. -/
abbrev trailingComma' : ParserDeclaration (List Char) :=
  { { undeclared with readsAs := fun i cs => dropComma i = some cs } with treatment := .strict }
example {D : Type} {view : D → Option Content} {parse : List Char → Outcome D}
    (h : Parser.Conforms trailingComma' view parse) (d : D) : parse twoRoles ≠ .accepted d := twoRoles_refused h d

/-- A limit is a promise to accept, for these inputs too: a parser without limits conforms with any depth. But it
does not enforce the depth 1, since it accepts `[[],]`. -/
example (n : Nat) : Parser.Conforms { trailingComma with limits := { depth := some n } } some
    (parseReading {} .strict dropComma) :=
  (parseReading_conforms {} .strict dropComma).narrow fun _ _ _ =>
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ _ => trivial, fun _ _ => trivial⟩
example : ¬ Parser.Enforces { trailingComma with limits := { depth := some 1 } }
    (parseReading {} .strict dropComma) := by
  intro h
  have hn : ¬ undeclared.IsJson "[[],]".toList := fun h => absurd (isJson_undeclared h) (by decide)
  exact absurd ((h (c := .array [.array []]) (.inr ⟨hn, rfl, check_iff.mp rfl⟩) rfl).depth 1 rfl) (by decide)

/-! ### Lone surrogates refused by a limit -/

/-- Limits on "the length and character contents of strings" (§9) may exclude strings with lone surrogates. A parser
that refuses them therefore keeps to the letter of §9, without any treatment. -/
def noLone : DeclaredLimits := { string := fun us => (LoneSurrogates.reject.apply us).isSome = true }
instance : noLone.Decides := ⟨fun _ _ => isTrue trivial, fun _ => inferInstanceAs (Decidable (_ = true))⟩
example : Parser.Conforms { undeclared with limits := noLone } some (referenceParse noLone .keepAll) :=
  referenceParse_conforms _ _
example : referenceParse noLone .keepAll "\"\\uD800\"".toList = .refused := rfl

/-! ### Rounding -/

/-- A parser that rounds by any function can conform, if it declares that function. -/
example (f : Decimal → Decimal) (L : DeclaredLimits) (t : Treatment) : ∃ parse : List Char → Outcome Content,
    Parser.Conforms { encoding := .characters, limits := L, treatment := t, rounding := fun d d' => f d = d' }
      some parse :=
  (exists_parser_conforms _ fun _ d _ => ⟨f d, rfl⟩).imp fun _ h => h.1

/-- What a parser declares that rounds to binary64 and refuses numbers beyond the range. -/
abbrev binary64 (t : Treatment) : ParserDeclaration (List Char) :=
  { encoding := .characters, limits := { number := fun _ d => d.InBinary64Range }, treatment := t
    rounding := RoundsToBinary64 }

/-- There are such parsers, also with the treatment of JavaScript. -/
example (t : Treatment) : ∃ parse, Parser.Conforms (binary64 t) some parse :=
  (exists_parser_conforms (binary64 t) fun _ _ h => exists_roundsToBinary64 h).imp fun _ h => h.1

def e400 : Decimal := ⟨1, 400, by decide⟩
theorem e400_beyond : ¬ e400.InBinary64Range := by decide +kernel

/-- No such parser accepts `1e400`. With rounding to *a* nearest number, it could have returned the greatest. -/
theorem binary64_refuses {D : Type} {view : D → Option Content} {parse : List Char → Outcome D} {t : Treatment}
    (h : Parser.Conforms (binary64 t) view parse) (d : D) : parse "1e400".toList ≠ .accepted d := by
  intro hd
  obtain ⟨_, _, ht, -, hm⟩ := h.returns (says rfl (c := .number e400) rfl) hd
  cases ht
  cases hm with
  | number h => exact e400_beyond h.1

/-- Without the limit on the range, no parser conforms: it would have to accept `1e400` and has nothing to return. -/
theorem rounding_needs_limit {D : Type} {view : D → Option Content} {parse : List Char → Outcome D} :
    ¬ Parser.Conforms { undeclared with rounding := RoundsToBinary64 } view parse := by
  intro h
  have hs := says (P := undeclared) rfl (s := "1e400".toList) (c := .number e400) rfl
  obtain ⟨d, hd⟩ := h.accepts hs (DeclaredLimits.admits_iff.mp rfl) rfl
  obtain ⟨_, _, ht, _, hm⟩ := h.returns hs hd
  cases ht
  cases hm with
  | number h => exact e400_beyond h.1

/-- 2^53 + 1 is half-way between two binary64 numbers, and at least 1 away from every one. -/
theorem one_le_distance (y : Rat) (hy : IsBinary64 y) : 1 ≤ ((9007199254740993 : Int) - y : Rat).abs := by
  obtain ⟨m, e, rfl, hm, -, -⟩ := hy
  by_cases he : 0 < e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = 0 + ((k + 1 : Nat) : Int) := ⟨(e - 1).toNat, by omega⟩
    rw [mul_two_zpow_add, Rat.zpow_zero, Rat.mul_one, ← Rat.intCast_sub]
    have : (9007199254740993 : Int) - m * 2 ^ (k + 1) ≠ 0 := by
      rw [Int.pow_succ, ← Int.mul_assoc]; omega
    rcases Int.lt_or_gt_of_ne this with h | h
    · have := Rat.intCast_le_intCast.mpr (show (9007199254740993 : Int) - m * 2 ^ (k + 1) ≤ -1 by omega)
      simp only [Rat.abs]; grind
    · have := Rat.intCast_le_intCast.mpr (show 1 ≤ (9007199254740993 : Int) - m * 2 ^ (k + 1) by omega)
      simp only [Rat.abs]; grind
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    have hx : (m : Rat) * 2 ^ (-(k : Int)) * 2 ^ k = m := by
      rw [← Rat.zpow_natCast, Rat.mul_assoc, ← Rat.zpow_add (by decide), Int.add_left_neg, Rat.zpow_zero,
        Rat.mul_one]
    generalize (m : Rat) * 2 ^ (-(k : Int)) = x at hx
    have hm' : (m : Rat) ≤ ((9007199254740992 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    have : x ≤ ((9007199254740992 : Int) : Rat) := by
      refine Rat.not_lt.mp fun hlt => ?_
      have a := (Rat.mul_lt_mul_right (Rat.pow_pos (n := k) (show (0 : Rat) < 2 by decide))).mpr hlt
      have b := Rat.mul_le_mul_of_nonneg_left (one_le_two_pow k)
        (show (0 : Rat) ≤ ((9007199254740992 : Int) : Rat) by decide)
      grind
    simp only [Rat.abs]; grind

/-- It is rounded to the even one of the two, 2^53, and not to 2^53 + 2. -/
theorem rounds_tie : RoundsToBinary64 ⟨9007199254740993, 0, by decide⟩ ⟨9007199254740992, 0, by decide⟩ := by
  have h0 : ∀ n h, (Decimal.mk n 0 h).toRat = n := fun n h => by simp [Decimal.toRat]
  have even : IsEvenBinary64 ((9007199254740992 : Int) : Rat) :=
    ⟨2 ^ 51, 1, by decide +kernel, by decide, by decide, by decide⟩
  refine ⟨by decide +kernel, ⟨?_, fun y hy => ?_⟩, fun _ _ => .inr ?_⟩
  · rw [h0]; exact ⟨2 ^ 52, 1, by decide +kernel, by decide, by decide, by decide⟩
  · rw [h0, h0]; exact Rat.le_trans (by decide +kernel) (one_le_distance y hy)
  · rw [h0]; exact even

/-- So every parser with this declaration returns 2^53 for it. With rounding to *a* nearest number, one could
return the one number and another the other, and 2^53 could be written and then read as 2^53 + 2. -/
example {D : Type} {view : D → Option Content} {parse : List Char → Outcome D} {t : Treatment}
    (h : Parser.Conforms (binary64 t) view parse) {d : D}
    (hd : parse "9007199254740993".toList = .accepted d) : view d = some (int 9007199254740992) := by
  obtain ⟨_, _, ht, hv, hm⟩ := h.returns (says rfl (c := int 9007199254740993) rfl) hd
  cases ht
  cases hm with
  | number h => cases h.unique rounds_tie; exact hv

/-- Software that reads integers exactly and rounds other numbers, as Python does, can only declare this, since
rounding does not see how a number is written. The declaration is weaker: an integer may be rounded too. It
still does not allow another number for `1e400`. -/
abbrev exactOrRounded : ParserDeclaration (List Char) :=
  { encoding := .characters, rounding := fun d d' => d = d' ∨ RoundsToBinary64 d d' }
example : ∃ parse, Parser.Conforms exactOrRounded some parse ∧
    parse "9007199254740993".toList = .accepted (int 9007199254740992) := by
  classical
  -- The parser rounds where the result is 2^53, and nowhere else.
  let e : Decimal := ⟨9007199254740992, 0, by decide⟩
  obtain ⟨R, some_, only, tie⟩ : ∃ R : Decimal → Decimal → Prop, (∀ d, ∃ d', R d d') ∧
      (∀ a b, R a b → a = b ∨ RoundsToBinary64 a b) ∧ ∀ b, R ⟨9007199254740993, 0, by decide⟩ b → b = e :=
    ⟨fun a b => RoundsToBinary64 a e ∧ b = e ∨ ¬ RoundsToBinary64 a e ∧ a = b,
      fun d => (Classical.em (RoundsToBinary64 d e)).elim (fun h => ⟨e, .inl ⟨h, rfl⟩⟩) fun h => ⟨d, .inr ⟨h, rfl⟩⟩,
      fun _ _ h => h.elim (fun h => .inr (h.2 ▸ h.1)) fun h => .inl h.2,
      fun _ h => h.elim (·.2) fun h => (h.1 rounds_tie).elim⟩
  obtain ⟨parse, h, -⟩ := exists_parser_conforms { encoding := .characters, rounding := R } fun _ d _ => some_ d
  have hs := says (P := undeclared) rfl (s := "9007199254740993".toList) (c := int 9007199254740993) rfl
  obtain ⟨d, hd⟩ := h.accepts hs (DeclaredLimits.admits_iff.mp rfl) rfl
  refine ⟨parse, ⟨h.accepts, fun hi hd => ?_,
    fun hn hd => (hn (isJson_of_accepted rfl rfl h hd)).elim, h.truthful⟩, ?_⟩
  · obtain ⟨c', v, ht, hv, hm⟩ := h.returns hi hd
    exact ⟨c', v, ht, hv, hm.mono only⟩
  · obtain ⟨_, _, ht, hv, hm⟩ := h.returns hs hd
    cases ht; cases hv
    cases hm with
    | number h => cases tie _ h; exact hd
example {D : Type} {view : D → Option Content} {parse : List Char → Outcome D}
    (h : Parser.Conforms exactOrRounded view parse) {d : D} (hd : parse "1e400".toList = .accepted d) :
    view d = some (.number e400) := by
  obtain ⟨_, _, ht, hv, hm⟩ := h.returns (says rfl (c := .number e400) rfl) hd
  cases ht
  cases hm with
  | number h =>
    rcases h with rfl | h
    · exact hv
    · exact (e400_beyond h.1).elim

/-- Nothing can be declared that allows an infinity, or anything else that is not a number, for a text. JavaScript
and Python return one for `1e400`, and so do not conform as they are. -/
theorem no_infinity {D : Type} {view : D → Option Content} {parse : List Char → Outcome D}
    {P : ParserDeclaration (List Char)} (he : P.encoding = .characters) {inf : D} (hv : view inf = none)
    (hp : parse "1e400".toList = .accepted inf) : ¬ Parser.Conforms P view parse := by
  intro h
  obtain ⟨_, _, _, hv', _⟩ := h.returns (says he (c := .number e400) rfl) hp
  cases hv.symm.trans hv'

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
    (h : Generator.Conforms .characters view write) {d : D} {o : List Char} (hd : write d = some o) :
    ∃ c v, check Limits.none o = some c ∧ view d = some v ∧ c.Matches (fun d d' => d = d') v := by
  obtain ⟨cs, c, v, rfl, hc, hv, -, hm⟩ := h.writes hd
  exact ⟨c, v, check_iff.mpr hc, hv, hm⟩

/-- One that writes nothing. -/
example : ¬ Generator.Conforms (O := List Char) .characters some (fun _ => none) := by
  intro h
  obtain ⟨_, h⟩ := h.total (d := .null) rfl rfl
  cases h

/-- One that silently drops a member with a repeated name. -/
example {write : Content → Option (List Char)}
    (hw : write (obj [("a", int 1), ("a", int 2)]) = some "{\"a\":1}".toList) :
    ¬ Generator.Conforms .characters some write := by
  intro h
  obtain ⟨_, _, hc, hv, hm⟩ := written h hw
  cases hc; cases hv
  cases hm with
  | object hlen _ => exact absurd (hlen [97]) (by decide)

/-- One that writes `null` for a datum that is not a number (NaN), as `JSON.stringify` of JavaScript does. -/
example {D : Type} {view : D → Option Content} {nan : D} (hv : view nan = none)
    {write : D → Option (List Char)} (hw : write nan = some "null".toList) :
    ¬ Generator.Conforms .characters view write := by
  intro h
  obtain ⟨_, _, _, hv', _⟩ := written h hw
  cases hv.symm.trans hv'

/-- One that begins with a byte order mark. -/
example {D : Type} {view : D → Option Content} {write : D → Option (List UInt8)} {d : D} {bs : List UInt8}
    (hw : write d = some (byteOrderMark ++ bs)) : ¬ Generator.Conforms .utf8 view write := by
  intro h
  obtain ⟨cs, c, _, hb, hc, _⟩ := h.writes hw
  exact not_isJsonBytes_byteOrderMark_append ⟨c, cs, hb, hc⟩

/-- One that writes repeated names and does not declare it: every strict parser would refuse its text. -/
def repeated : Content := obj [("a", int 1), ("a", int 2)]
theorem repeated_not_written {O : Type} {e : Encoding O} {write : Content → Option O}
    (h : Generator.Conforms e some write) (o : O) : write repeated ≠ some o := by
  intro hw
  obtain ⟨_, _, _, _, _, hv, ht, _⟩ := h.writes hw
  cases hv; cases ht

/-- One that declares that it writes everything has to write them. There are such generators. -/
example {O : Type} {e : Encoding O} {write : Content → Option O}
    (h : Generator.Conforms e some write .keepAll) : ∃ o, write repeated = some o := h.total rfl rfl
example {O : Type} (e : Encoding O) (t : Treatment) : ∃ write, Generator.Conforms e some write t :=
  exists_generator_conforms e some t fun _ _ _ _ _ => rfl

/-- One for binary64 numbers that writes `1e400`, for whatever datum, for instance the greatest such number. -/
example {D : Type} {view : D → Option Content} {write : D → Option (List Char)} {d : D}
    (hw : write d = some "1e400".toList) : ¬ Generator.Conforms .characters view write .strict RoundsToBinary64 := by
  intro h
  obtain ⟨_, _, _, rfl, hc, _, _, hm⟩ := h.writes hw
  cases (check_iff.mpr hc).symm.trans (show _ = some (.number e400) from rfl)
  cases hm with
  | number h => exact e400_beyond h.1

/-- For data that are binary64 numbers there is a generator that conforms with this rounding. -/
example : ∃ write : { d : Decimal // IsBinary64 d.toRat } → Option (List UInt8),
    Generator.Conforms .utf8 (fun d => some (.number d.1)) write .strict RoundsToBinary64 :=
  exists_generator_conforms _ _ _ fun d _ hv x hx => by
    cases hv; cases List.mem_singleton.mp hx; exact roundsToBinary64_self_iff.mpr d.2

/-! ## When a content matches another -/

/-- Members with different names may be in another order. -/
example : (obj [("a", int 1), ("b", int 3), ("a", int 2)]).Matches (fun d d' => d = d')
    (obj [("b", int 3), ("a", int 1), ("a", int 2)]) := by
  have hn : ∀ k, Content.named k [(utf16String "a".toList, int 1), (utf16String "b".toList, int 3),
      (utf16String "a".toList, int 2)] = Content.named k [(utf16String "b".toList, int 3),
        (utf16String "a".toList, int 1), (utf16String "a".toList, int 2)] := fun k => by
    have hab : utf16String "a".toList ≠ utf16String "b".toList := by decide
    generalize utf16String "a".toList = a at *
    generalize utf16String "b".toList = b at *
    by_cases h : a = k <;> by_cases h' : b = k <;> simp_all [Content.named]
  refine .object (fun k => congrArg _ (hn k)) fun k i hi hi' => ?_
  have e : ∀ {l l' : List Content}, l = l' → ∀ i (h : i < l.length) (h' : i < l'.length),
      l[i].Matches (fun d d' => d = d') l'[i] := by
    rintro l _ rfl i _ _; exact .refl (fun _ => rfl) _
  exact e (hn k) i hi hi'

/-- Members with the same name may not. Neither a member nor an element may be missing. -/
example : ¬ repeated.Matches (fun d d' => d = d') (obj [("a", int 2), ("a", int 1)]) := by
  intro h
  cases h with
  | object _ h =>
    have := h (utf16String "a".toList) 0 (by decide) (by decide)
    cases this with | number h => exact absurd h (by decide)
example {R : Decimal → Decimal → Prop} : ¬ (obj [("a", .null)]).Matches R (obj []) := by
  intro h
  cases h with | object h _ => exact absurd (h (utf16String "a".toList)) (by decide)
example {R : Decimal → Decimal → Prop} : ¬ (Content.array [.null]).Matches R (.array []) := by
  intro h
  cases h with | array h _ => cases h

end JsonSpec.Tests
