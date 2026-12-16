/-
# What conformance does not exclude

Each example shows a program that satisfies the definitions of `JsonSpec.Spec.Conformance` although a reader might
think that it could not, or a sensible program that does not satisfy them, or two that do and differ. None of them is
a defect of the definitions: a declaration or a view says what is done, or the definitions do not speak of the matter.
They are the reasons for the warnings in `Spec/`, and the warnings name them. Where there is a way out, it is tried
here as well.

The programs that the definitions do exclude are in `JsonSpec.Tests.Conformance`.
-/
module

public import JsonSpec.Proofs.Binary64
public import JsonSpec.Tests.Conformance

@[expose] public section

namespace JsonSpec.Tests.Warnings

/-! ## Parsers -/

/-- **A declaration must not mention the parser.** If the extension is "what this parser returns", the clause `extends_`
holds for every function `parse`, whatever it makes of inputs that are not JSON. -/
theorem extension_of_itself {I D : Type} (P : ParserDeclaration I) (view : D → Option Content)
    (parse : I → Outcome D) (hP : P.extension = fun i v => ∃ d, parse i = .accepted d ∧ view d = v) {i : I} {d : D} :
    ¬ P.IsJson i → parse i = .accepted d →
      (∃ cs c, P.readsAs i cs ∧ JsonText cs c ∧ P.Right c (view d)) ∨ P.extension i (view d) :=
  fun _ h => .inr (hP ▸ ⟨d, h, rfl⟩)

/-- A parser for UTF-16 that returns `true` for every input that is not the encoding of characters. -/
noncomputable def garbage (us : List UInt16) : Outcome Content :=
  open Classical in
  if h : ∃ cs, utf16String cs = us then referenceParse {} .keepAll h.choose else .accepted (.bool true)

/-- **Composition says nothing about inputs that are no conversions.** Behind the conversion from characters this parser
conforms, with nothing to declare; by itself it returns `true` for a lone surrogate. -/
theorem garbage_composition : Parser.Conforms undeclared some (fun cs => garbage (utf16String cs)) ∧
    garbage [0xD800] = .accepted (.bool true) := by
  constructor
  · have e : (fun cs => garbage (utf16String cs)) = referenceParse {} .keepAll := by
      funext cs
      have h : ∃ cs', utf16String cs' = utf16String cs := ⟨cs, rfl⟩
      simp only [garbage, h, dite_true]
      rw [utf16String_inj.mp h.choose_spec]
    rw [e]; exact referenceParse_conforms _ _
  · have : ¬ ∃ cs, utf16String cs = [0xD800] := by
      rintro ⟨cs, h⟩
      have := characters_eq_map_some_iff.mpr h.symm
      cases cs <;> exact nomatch this
    simp [garbage, this]

/-- The string of a lone surrogate, written without an escape: the code units of `"`, the surrogate, and `"`. -/
def rawSurrogate : List UInt16 := [0x22, 0xD800, 0x22]

/-- A surrogate that stands alone in the input is not the encoding of any characters, and so the input is not a JSON
text, whether or not a byte order mark is ignored. (Its escape is one: `"\uD800"`.) -/
theorem rawSurrogate_not_isJson {P : ParserDeclaration (List UInt16)} (he : P.encoding = .utf16) :
    ¬ P.IsJson rawSurrogate := by
  have key : ∀ cs, utf16String cs ≠ rawSurrogate := fun cs h => by
    have h := characters_eq_map_some_iff.mpr h.symm
    have h : [some '"', none, some '"'] = cs.map some := h
    match cs with
    | [] | [_] => cases h
    | _ :: _ :: _ => injection h with _ h; injection h with h _; cases h
  rintro ⟨cs, c, h | ⟨-, h⟩, -⟩ <;> rw [he] at h <;> exact key _ h

/-- **The way out** is the encoding `.utf16`. To accept such an input then needs an extension, as JavaScript does with
its own strings. -/
theorem rawSurrogate_declared {D : Type} {view : D → Option Content} {parse : List UInt16 → Outcome D}
    {P : ParserDeclaration (List UInt16)} (he : P.encoding = .utf16) (hr : P.readsAs = fun _ _ => False)
    (hx : P.extension = fun _ _ => False) (h : Parser.Conforms P view parse) (d : D) :
    parse rawSurrogate ≠ .accepted d := fun hd => by
  have := h.extends_ (rawSurrogate_not_isJson he) hd
  rw [hr, hx] at this
  exact this.elim (fun ⟨_, _, h, _⟩ => h) id

/-- What a parser for bytes declares that ignores the mark and limits the size, and nothing else. -/
abbrev sized (n : Option Nat) : ParserDeclaration (List UInt8) :=
  { encoding := .utf8, ignoresMark := true, limits := { size := n } }

/-- **Not every limit can be enforced as declared.** A byte order mark is not counted. A parser that counts it, and
takes at most four bytes, accepts `1234` and refuses the mark before `12`. With no declared
size does it both conform and enforce its limit. (It conforms with the size 1, since a text of one byte is within its
limit also after a mark.) -/
theorem mark_counted {D : Type} {view : D → Option Content} {parse : List UInt8 → Outcome D} {n : Option Nat}
    (h : Parser.Conforms (sized n) view parse) (he : Parser.Enforces (sized n) parse) {d : D}
    (h4 : parse [0x31, 0x32, 0x33, 0x34] = .accepted d)
    (h5 : ∀ d, parse (byteOrderMark ++ [0x31, 0x32]) ≠ .accepted d) : False := by
  have s4 : (sized n).Says [0x31, 0x32, 0x33, 0x34] "1234".toList (int 1234) := ⟨.inl rfl, check_iff.mp rfl⟩
  have s5 : (sized n).Says (byteOrderMark ++ [0x31, 0x32]) "12".toList (int 12) :=
    ⟨.inr ⟨rfl, rfl⟩, check_iff.mp rfl⟩
  have a := (he (.inl s4) h4).size
  obtain ⟨d, hd⟩ := h.accepts s5
    ⟨fun m hm => Nat.le_trans (by decide) (a m hm), nofun, fun _ _ _ _ => trivial, fun _ _ => trivial⟩ rfl
  exact h5 d hd

/-- **Conforming parsers need not agree.** Of two members with the same name the one keeps the first and the other the
last. They agree if their declarations are the same (`Parser.Conforms.agree`), or if one of them is strict
(`Parser.Conforms.agree_of_strict`). -/
theorem parsers_differ : ∃ (P Q : ParserDeclaration (List Char)) (p q : List Char → Outcome Content)
    (a b : Content), Parser.Conforms P some p ∧ Parser.Conforms Q some q ∧
      p "{\"a\":1,\"a\":2}".toList = .accepted a ∧ q "{\"a\":1,\"a\":2}".toList = .accepted b ∧
        ¬ a.Matches (fun d d' => d = d') b := by
  refine ⟨_, _, _, _, obj [("a", int 1)], obj [("a", int 2)], referenceParse_conforms {} ⟨none, some .keepFirst⟩,
    referenceParse_conforms {} ⟨none, some .keepLast⟩, rfl, rfl, fun h => ?_⟩
  cases h with
  | object _ h =>
    have := h (utf16String "a".toList) 0 (by decide) (by decide)
    cases this with | number h => exact absurd h (by decide)

/-- **What a conforming generator writes, a conforming parser may refuse**: here a lone surrogate, which the generator
declares to write and the parser to refuse. The theorem `roundTrip` is about generators that declare nothing, and
about texts within the limits of the parser. -/
theorem written_and_refused : ∃ (write : Unit → Option (List Char)) (P : ParserDeclaration (List Char))
    (p : List Char → Outcome Content),
      Generator.Conforms .characters (fun _ => some (.string [0xD800])) write .keepAll ∧
        Parser.Conforms P some p ∧ ∃ o, write () = some o ∧ ∀ d, p o ≠ .accepted d := by
  refine ⟨fun _ => some "\"\\uD800\"".toList, _, _, ⟨fun h => ?_, fun _ _ => ⟨_, rfl⟩⟩,
    referenceParse_conforms {} .strict, _, rfl, fun _ h => ?_⟩
  · cases h; exact ⟨_, .string [0xD800], _, rfl, check_iff.mp rfl, rfl, rfl, .string _⟩
  · cases h

/-! ## Generators -/

/-- **A view may say that data mean nothing**, and then nothing has to be written. -/
theorem nothing_written {D O : Type} (e : Encoding O) : Generator.Conforms e (fun _ : D => none) (fun _ => none) :=
  ⟨nofun, nofun⟩

/-- **A rounding that allows everything** allows a generator to write `0` for the number 5. -/
theorem zero_written : Generator.Conforms .characters (fun _ : Unit => some (int 5)) (fun _ => some ['0']) .strict
    (fun _ _ => True) := by
  refine ⟨fun h => ?_, fun _ _ => ⟨_, rfl⟩⟩
  cases h
  exact ⟨_, int 0, _, rfl, check_iff.mp rfl, rfl, rfl, .number trivial⟩

/-- **Rounding does not see what kind of number a datum is.** Software that has exact integers and also binary64
numbers may wish to declare this. Then it may write `9007199254740993` for the integer 2^53, and who reads integers
exactly reads another one. -/
theorem wrong_integer : Generator.Conforms .characters (fun _ : Unit => some (int 9007199254740992))
    (fun _ => some "9007199254740993".toList) .strict exactOrRounded.rounding := by
  refine ⟨fun h => ?_, fun _ _ => ⟨_, rfl⟩⟩
  cases h
  exact ⟨_, int 9007199254740993, _, rfl, check_iff.mp rfl, rfl, rfl, .number (.inr rounds_tie)⟩

/-- **A way out**: the number is exact, or the datum is no integer, and then it may be rounded. (A `Decimal` is an
integer exactly if its exponent is not negative.) -/
def exactIntegers (d d' : Decimal) : Prop := d = d' ∨ d'.exponent < 0 ∧ RoundsToBinary64 d d'

/-- With this declaration an integer is written exactly, by every generator. -/
theorem integer_exact {D : Type} {view : D → Option Content} {write : D → Option (List Char)} {t : Treatment}
    (h : Generator.Conforms .characters view write t exactIntegers) {d : D} {n : Decimal} (hn : 0 ≤ n.exponent)
    (hv : view d = some (.number n)) {o : List Char} (hw : write d = some o) : JsonText o (.number n) := by
  obtain ⟨_, _, _, rfl, hc, hv', _, hm⟩ := h.writes hw
  cases hv.symm.trans hv'
  cases hm with
  | number h =>
    rcases h with rfl | ⟨hlt, -⟩
    · exact hc
    · omega

/-- A number that is an integer has an exponent that is not negative, so it is not 0.1 rounded: that lies nearer to 1/8
than to any integer. -/
theorem tenth_not_integer {d : Decimal} (h : RoundsToBinary64 ⟨1, -1, by decide⟩ d) : d.exponent < 0 := by
  refine Int.not_le.mp fun he => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le he
  have e : d.toRat = ((d.coefficient * 10 ^ k : Int) : Rat) := by
    rw [Decimal.toRat, hk, Rat.intCast_mul, Rat.intCast_pow]; exact congrArg _ (Rat.zpow_natCast ..)
  have near := h.2.1.2 (1 / 8) ⟨1, -3, by decide +kernel, by decide, by decide, by decide⟩
  rw [e] at near
  generalize d.coefficient * 10 ^ k = n at near
  have t : (Decimal.mk 1 (-1) (by decide)).toRat = 1 / 10 := by decide +kernel
  rw [t] at near
  rcases Int.lt_or_le n 1 with h | h
  · have := Rat.intCast_le_intCast.mpr (show n ≤ 0 by omega)
    simp only [Rat.abs] at near; grind
  · have := Rat.intCast_le_intCast.mpr h
    simp only [Rat.abs] at near; grind

/-- And `0.1` may still be written for the binary64 number nearest to it. -/
theorem tenth_written : ∃ x : Decimal, RoundsToBinary64 ⟨1, -1, by decide⟩ x ∧
    Generator.Conforms .characters (fun _ : Unit => some (.number x)) (fun _ => some "0.1".toList) .strict
      exactIntegers := by
  obtain ⟨x, hx⟩ := exists_roundsToBinary64 (d := ⟨1, -1, by decide⟩) (by decide +kernel)
  refine ⟨x, hx, fun h => ?_, fun _ _ => ⟨_, rfl⟩⟩
  cases h
  exact ⟨_, .number ⟨1, -1, by decide⟩, _, rfl, check_iff.mp rfl, rfl, rfl, .number (.inr ⟨tenth_not_integer hx, hx⟩)⟩

/-- **Its price**: large binary64 numbers are integers, and have to be written exactly too. The one nearest to 10^23 is
99999999999999991611392, for which most software writes `1e23`. A generator that does so cannot make this
declaration. -/
theorem large_not_shortened {D : Type} {view : D → Option Content} {write : D → Option (List Char)} {t : Treatment}
    {d : D} (hv : view d = some (int 99999999999999991611392)) (hw : write d = some "1e23".toList) :
    ¬ Generator.Conforms .characters view write t exactIntegers := fun h => by
  have e : JsonText "1e23".toList (.number ⟨1, 23, by decide⟩) := check_iff.mp rfl
  cases (integer_exact h (by decide) hv hw).unique e

/-- **A generator may not refuse data**, for their depth or for any other reason, if they mean something and its
treatment leaves them as they are. -/
theorem must_write {D O : Type} {e : Encoding O} {view : D → Option Content} {write : D → Option O} {t : Treatment}
    {R : Decimal → Decimal → Prop} (h : Generator.Conforms e view write t R) {d : D} {v : Content}
    (hv : view d = some v) (ht : v.treat? t = some v) : write d ≠ none := by
  obtain ⟨o, ho⟩ := h.total hv ht
  rw [ho]; nofun

/-- A generator with a limit on the depth: it refuses deeper data. -/
def limited {O : Type} (n : Nat) (write : Content → Option O) (c : Content) : Option O :=
  if c.depth ≤ n then write c else none

/-- As a generator for all contents it does not conform: it refuses `[[]]` if the limit is 1. -/
theorem limited_not_conforms {O : Type} {e : Encoding O} (write : Content → Option O) :
    ¬ Generator.Conforms e some (limited 1 write) :=
  fun h => must_write h (v := .array [.array []]) rfl rfl rfl

/-- **The way out** is to describe it on the data that it writes, those of at most this depth. The type of the data then
states the limit, and whoever relies on the generator sees it. -/
theorem limited_conforms {O : Type} {e : Encoding O} {write : Content → Option O} {t : Treatment}
    {R : Decimal → Decimal → Prop} (n : Nat) (h : Generator.Conforms e some write t R) :
    Generator.Conforms e (fun c : { c : Content // c.depth ≤ n } => some c.1) (fun c => limited n write c.1) t R where
  writes {c _} hw := h.writes (by rwa [limited, ite_eq_left c.2] at hw)
  total {c _} hv ht := by rw [limited, ite_eq_left c.2]; exact h.total hv ht

end JsonSpec.Tests.Warnings
