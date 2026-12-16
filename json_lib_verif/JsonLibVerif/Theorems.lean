/-
# The main theorems

The statements below relate the parser `parse` and the printer `compress` of `JsonLib` to RFC 8259
(Request for Comments 8259) as formalised in `JsonSpec`. Their proofs are developed in
`JsonLibVerif.Proofs.*` and assembled here. To know what the statements say, read `JsonSpec.Spec`, the
definitions of the specification, and `JsonLibVerif.Definitions`, whose head names the three definitions
of `JsonLib` that are needed as well.

The specification speaks in two steps. A JSON text *says* one thing, a `Content`, in which lone
surrogates and repeated names are retained. A *policy* makes an ordinary value of it. The policy of this
library is `implPolicy`: each lone surrogate is replaced by U+FFFD, and the last of several members with
the same name is kept. For every text there is at most one `v` with
`HasValue implPolicy implLimits s.toList v` (`JsonSpec.HasValue.unique`), so the theorems leave the
parser no freedom but the order in which the members of an object are listed, which `Value.Equiv`
disregards, and the representation of numbers, which `Json.toValue` disregards (see below).

Reading guide.

* **T1** `parse_sound`: whatever the parser accepts is a JSON text within the implementation's limits,
  and the returned datum has the value that `implPolicy` gives to the text. Its contrapositive **T1'**
  `parse_error_of_not_isJsonText` is the statement that the parser rejects every invalid text.
* **T2** `parse_ok_of_isJsonText`: the parser accepts every JSON text within the limits.
* **T3** `parse_equiv_of_hasValue`: if the text has the value `v` under `implPolicy`, within any limits,
  then the parsed datum has the value `v`. In particular (**T3'**, `parse_equiv_of_strict`) on a text
  without lone surrogates and repeated names it has the value that every policy gives to the text.
* **T4** `compress_strictText`: the text that the printer writes has, in the strict reading, exactly the
  value of the datum; it uses no positive exponent and has no more fraction digits than characters,
  which is how the limits in the statement are to be read.
* **T5** `parse_compress`: printing and parsing back yields an equivalent datum, for every datum
  whose printed text fits the implementation's limits.
* **The exact number**, `parse_number`: which mantissa and exponent the parser returns for a number.

The value `j.toValue` of a datum contains its numbers as `JsonSpec.Decimal`, which has one element
for each number, whereas `JsonLib.JsonNumber` has several: `1.0` is read as `⟨10, 1⟩` and `1` as
`⟨1, 0⟩`. T1 to T5 speak of the number, and `parse_number` of the pair. The pair matters to users
of the library, because `==` on `JsonLib.JsonNumber`, and so on `JsonLib.Json`, compares pairs: the
results of parsing `1.0` and `1` are unequal there, although they denote one number.
-/
module

public import JsonLibVerif.Definitions
public import JsonLibVerif.Proofs.Printer.Text
public import JsonLibVerif.Proofs.Parser.Value
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib

/-- **T1**, soundness of the parser: the returned datum has the value that the policy `implPolicy` gives
to the text, up to the order of the members of objects. -/
theorem parse_sound (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    (∃ v, HasValue implPolicy implLimits s.toList v ∧ Value.Equiv j.toValue v) ∧ j.WF :=
  parse_sound' s j h

/-- **T1'**: the parser rejects every text that is not a JSON text within the limits. -/
theorem parse_error_of_not_isJsonText (s : String) (h : ¬ IsJsonText implLimits s.toList) :
    ∃ msg, parse s = .error msg := by
  match hp : parse s with
  | .ok j =>
    obtain ⟨⟨_, hv, _⟩, _⟩ := parse_sound s j hp
    exact absurd hv.isJsonText h
  | .error msg => exact ⟨msg, rfl⟩

/-- **T1''**: the parser rejects every text that is not a JSON text of RFC 8259 at all. -/
theorem parse_error_of_not_isJsonText_none (s : String) (h : ¬ IsJsonText Limits.none s.toList) :
    ∃ msg, parse s = .error msg :=
  parse_error_of_not_isJsonText s fun h' => h (IsJsonText.of_limits h')

/-- **T2**, completeness of the parser. -/
theorem parse_ok_of_isJsonText (cs : List Char) (h : IsJsonText implLimits cs) :
    ∃ j, parse (String.ofList cs) = .ok j :=
  parse_ok_of_isJsonText' cs h

/-- **T3**, determinacy: the parsed datum has *the* value that `implPolicy` gives to the text. The
limits `L` need not be those of the implementation. -/
theorem parse_equiv_of_hasValue {L : Limits} {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : HasValue implPolicy L cs v) (hp : parse (String.ofList cs) = .ok j) :
    Value.Equiv j.toValue v := by
  obtain ⟨⟨v', hv', he⟩, -⟩ := parse_sound _ j hp
  rw [String.toList_ofList] at hv'
  exact hv'.unique h ▸ he

/-- **T3'**: on a text that has a value in the strict reading, the parsed datum has that value. -/
theorem parse_equiv_of_strict {L : Limits} {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : StrictText L cs v) (hp : parse (String.ofList cs) = .ok j) : Value.Equiv j.toValue v :=
  parse_equiv_of_hasValue (h.hasValue implPolicy) hp

/-- **T4**, validity of the printer. The limits `⟨some 0, some (compress j).length⟩` record that
the printed text contains no exponent part without minus sign, and, trivially, no more fraction
digits than characters. -/
theorem compress_strictText (j : JsonLib.Json) (hj : j.WF) :
    StrictText ⟨some 0, some (compress j).length⟩ (compress j).toList j.toValue :=
  compress_strictText' j hj

/-- **T4'**: the same without limits. -/
theorem compress_strictText_none (j : JsonLib.Json) (hj : j.WF) :
    StrictText Limits.none (compress j).toList j.toValue :=
  (compress_strictText j hj).of_limits

/-- **T4''**: the printed text is a JSON text of RFC 8259, also when the datum is not well-formed. -/
theorem compress_isJsonText (j : JsonLib.Json) : IsJsonText Limits.none (compress j).toList :=
  ⟨_, (compress_jsonText' j).of_limits⟩

/-- **T5**, the round trip: parsing the printed text of a well-formed datum succeeds and yields
an equivalent datum, provided the printed text fits the limits of the parser (a text of at most
`USize.size` characters cannot have more fraction digits than that, and the printer never writes
a positive exponent). -/
theorem parse_compress (j : JsonLib.Json) (hj : j.WF)
    (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue := by
  have hv := compress_strictText j hj
  have hweaker : Limits.Weaker ⟨some 0, some (compress j).length⟩ implLimits := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
    · exact Limits.within_some.mpr (by have := Limits.within_some.mp hn; omega)
  obtain ⟨j', hj'⟩ := parse_ok_of_isJsonText (compress j).toList (hv.weaken hweaker).isJsonText
  have he := parse_equiv_of_strict hv hj'
  rw [String.ofList_toList] at hj'
  exact ⟨j', hj', he⟩

/-- **The exact number** that the parser returns. If `ns` is a number text within the limits, with
the minus sign `neg`, the integer digits `int`, the fraction digits `frac` and the signed exponent
`exp` (`NumberParts`), then parsing it, with whitespace around it or not, returns the pair of
mantissa and exponent `numberOfParts neg int frac exp`; by `toDecimal_numberOfParts` this pair denotes
the number that the text denotes. The numbers inside arrays and objects are read by the same
function, `JsonLib.Json.Parser.num`, of which `num_exact` and `num_exact_complete` say the same. -/
theorem parse_number {w₁ ns w₂ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (hw₁ : Ws w₁) (hw₂ : Ws w₂) (h : NumberParts implLimits ns neg int frac exp) :
    parse (String.ofList (w₁ ++ ns ++ w₂)) = .ok (.num (numberOfParts neg int frac exp)) :=
  parse_number' hw₁ hw₂ h

end Verif
