/-
# The main theorems

The statements below relate the parser `parse` and the printer `compress` of `JsonLib` to the grammar of RFC 8259 as formalised in `JsonGrammar`. They are
stated here first; their proofs are developed in the other files of this library and assembled
here.

Reading guide.

* **T1** `parse_sound`: whatever the parser accepts is a JSON text, within the implementation's
  limits, denoting the value of the returned datum (in the liberal reading of the RFC, since the
  parser admits unpaired surrogate escapes and repeated names). Its contrapositive **T1'**
  `parse_error_of_not_isJsonText` is the statement that the parser rejects every invalid text.
* **T2** `parse_ok_of_isJsonText`: the parser accepts every JSON text within the limits.
* **T3** `parse_equiv_of_strict`: on a text of the strict grammar, the parsed datum denotes the
  value that the text denotes, up to `Value.Equiv`.
* **T4** `compress_jsonText`: the printer produces a text of the strict grammar denoting the
  datum; the text uses no positive exponent and has no more fraction digits than characters,
  which is how the limits in the statement are to be read.
* **T5** `parse_compress`: printing and parsing back yields an equivalent datum, for every datum
  whose printed text fits the implementation's limits.

The printer theorems assume `JsonLib.Json.PrintableNumbers`, which excludes a number with zero
mantissa and a scale above ten. That is not a technical convenience: on such a number the
printer emits `0.e-N` (a defect inherited from Lean core), which is not JSON and which the parser
itself rejects. See `docs/findings/` and `JsonNumber.toString_zero_not_numberText`.
-/
module

public import JsonVerif.Basic
public import JsonVerif.Json.Value
public import JsonVerif.Printer.Text
public import JsonVerif.Parser.Value
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

namespace JsonVerif

open JsonGrammar JsonLib

/-- **T1**, soundness of the parser. -/
theorem parse_sound (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    JsonText .liberal implLimits s.toList j.toValue ∧ j.WF :=
  parse_sound' s j h

/-- **T1'**: the parser rejects every text that is not a JSON text within the limits. -/
theorem parse_error_of_not_isJsonText (s : String) (h : ¬ IsJsonText implLimits s.toList) :
    ∃ msg, parse s = .error msg := by
  match hp : parse s with
  | .ok j => exact absurd ⟨_, (parse_sound s j hp).1⟩ h
  | .error msg => exact ⟨msg, rfl⟩

/-- **T1''**: the parser rejects every text that is not a JSON text of RFC 8259 at all. -/
theorem parse_error_of_not_isJsonText_none (s : String) (h : ¬ IsJsonText Limits.none s.toList) :
    ∃ msg, parse s = .error msg :=
  parse_error_of_not_isJsonText s fun h' => h (IsJsonText.of_limits h')

/-- **T2**, completeness of the parser. -/
theorem parse_ok_of_isJsonText (cs : List Char) (h : IsJsonText implLimits cs) :
    ∃ j, parse (String.ofList cs) = .ok j :=
  parse_ok_of_isJsonText' cs h

/-- **T3**, determinacy on the strict grammar: the parsed datum denotes the value of the text. -/
theorem parse_equiv_of_strict {L : Limits} {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : JsonText .strict L cs v) (hp : parse (String.ofList cs) = .ok j) :
    Value.Equiv j.toValue v :=
  parse_equiv_of_strict' h hp

/-- **T4**, validity of the printer. The limits `⟨some 0, some (compress j).length⟩` record that
the printed text contains no exponent part without minus sign, and, trivially, no more fraction
digits than characters. -/
theorem compress_jsonText (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    ∃ v, JsonText .strict ⟨some 0, some (compress j).length⟩ (compress j).toList v ∧
      Value.Equiv v j.toValue :=
  compress_jsonText' j hj hp

/-- **T4'**: the printed text is a JSON text of RFC 8259 (strict grammar, no limits). -/
theorem compress_jsonText_none (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    ∃ v, JsonText .strict Limits.none (compress j).toList v ∧ Value.Equiv v j.toValue :=
  let ⟨v, hv, he⟩ := compress_jsonText j hj hp
  ⟨v, JsonText.of_limits hv, he⟩

/-- **T4''**: the printed text is a JSON text in the sense of `IsJsonText`. -/
theorem compress_isJsonText (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers) :
    IsJsonText Limits.none (compress j).toList :=
  let ⟨v, hv, _⟩ := compress_jsonText_none j hj hp
  ⟨v, JsonText.liberal_of_strict hv⟩

/-- **T5**, the round trip: parsing the printed text of a well-formed datum succeeds and yields
an equivalent datum, provided the printed text fits the limits of the parser (a text of at most
`USize.size` characters cannot have more fraction digits than that, and the printer never writes
a positive exponent). -/
theorem parse_compress (j : JsonLib.Json) (hj : j.WF) (hp : j.PrintableNumbers)
    (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue := by
  obtain ⟨v, hv, heq⟩ := compress_jsonText j hj hp
  have hweaker : Limits.Weaker ⟨some 0, some (compress j).length⟩ implLimits := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
    · exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
  have hv' : JsonText .liberal implLimits (compress j).toList v :=
    JsonText.weaken (Mode.Le.refl _) hweaker hv.liberal_of_strict
  obtain ⟨j', hj'⟩ := parse_ok_of_isJsonText (compress j).toList ⟨v, hv'⟩
  have heqv := (parse_equiv_of_strict hv hj').trans heq
  rw [String.ofList_toList] at hj'
  exact ⟨j', hj', heqv⟩

end JsonVerif
