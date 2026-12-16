/-
# The main theorems

The statements below relate the parser `parse` and the printer `compress` of `JsonLib` to RFC 8259
(Request for Comments 8259) as formalised in `JsonSpec`. **`JsonLib` conforms to the RFC**: `parse` is a JSON
parser in the sense of §9 and `compress` a JSON generator in the sense of §10, with the choices that
`implDeclaration` states. These theorems come first; a reader who wants to know whether to rely on the library
needs `implDeclaration`, `view` and them. What was proved before follows. Their proofs are developed in
`JsonLibVerif.Proofs.*` and assembled here. To know what the statements say, read `JsonSpec.Spec`, the
definitions of the specification, and `JsonLibVerif.Definitions`, whose head names the three definitions
of `JsonLib` that are needed as well.

**The library conforms.**

* `parse_conforms`: the parser accepts every JSON text within its declared limits and nothing that is not a JSON
  text, and returns what the text says, with each lone surrogate replaced by U+FFFD and the last of repeated
  names kept. `parse_enforces`: it refuses what is beyond the limits.
* `parseBytes_conforms`, `parseBytes_enforces`: the same for bytes in UTF-8 (the 8-bit Unicode Transformation
  Format) that are decoded by `String.fromUTF8?` first.
* `compress_conforms`, `compressBytes_conforms`: the printer writes every well-formed datum, as a JSON text that
  says what the datum means, without repeated names or lone surrogates. For data that are not well-formed
  there is `compress_conforms_all`: also then no lone surrogate is written, but a name may be repeated.

The general theorems about conforming programs apply (`JsonSpec.Theorems`): any other parser that conforms with the
same declaration returns the same for every text that both accept. What `compress` writes is read in the same way
not only by `parse`, but by *every* conforming parser that takes a `String`, if the text is within its limits, and
up to the rounding of numbers that it declares (`JsonSpec.roundTrip`). By `compressBytes_conforms` the same holds of
the bytes and of every conforming parser that takes a `ByteArray`.

**The other theorems**, about the values of the specification. Which of them are still needed:

* T1 and T2 are what the conformance of the parser is derived from. T1 also says that the returned datum is
  well-formed, which conformance does not.
* T4 is what the conformance of the printer is derived from. It is more precise in one point: the members are
  written in the order of the datum, which conformance disregards.
* T1', T1'', T3 and T3' are consequences of T1. T5 is a consequence of conformance, and is proved by `roundTrip`.
* `parse_number` says more than conformance, which speaks of the number and not of its representation.

The specification speaks in two steps. A JSON text *says* one thing, a `Content`, in which lone
surrogates and repeated names are retained. A *policy* makes an ordinary value of it. The policy of this
library is `implPolicy`: each lone surrogate is replaced by U+FFFD, and the last of several members with
the same name is kept. For every text there is at most one `v` with
`HasValue implPolicy s.toList v` (`JsonSpec.HasValue.unique`), so the theorems leave the
parser no freedom but the order in which the members of an object are listed, which `Value.Equiv`
disregards, and the representation of numbers, which `Json.toValue` disregards (see below).

Reading guide.

* **T1** `parse_sound`: whatever the parser accepts is a JSON text within the implementation's limits,
  and the returned datum has the value that `implPolicy` gives to the text. To say both of the same content `c`,
  the statement writes out `HasValue`, which is `∃ c, JsonText cs c ∧ c.value? p = some v`. Its contrapositive **T1'**
  `parse_error_of_not_isJsonText` is the statement that the parser rejects every invalid text.
* **T2** `parse_ok_of_isJsonText`: the parser accepts every JSON text within the limits.
* **T3** `parse_equiv_of_hasValue`: if the text has the value `v` under `implPolicy`, then
  the parsed datum has the value `v`. In particular (**T3'**, `parse_equiv_of_strict`) on a text
  without lone surrogates and repeated names it has the value that every policy gives to the text.
* **T4** `compress_strictText`: the text that the printer writes has, in the strict reading, exactly the
  value of the datum. `compress_numerals` adds how it writes numbers: with no positive exponent and, trivially,
  no more fraction digits than the text has characters.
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
public import JsonLibVerif.Proofs.Conformance
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String
import all Init.Data.Repr

@[expose] public section

namespace Verif

open JsonSpec JsonLib

/-! ## The library conforms -/

/-- **The parser conforms** to RFC 8259 §9, with the choices `implDeclaration`. -/
theorem parse_conforms : Parser.Conforms (implDeclaration .string) view (fun s => outcome (parse s)) :=
  parse_conforms'

/-- It refuses every text that is beyond its limits. -/
theorem parse_enforces : Parser.Enforces (implDeclaration .string) (fun s => outcome (parse s)) :=
  parse_enforces'

/-- **The parser conforms for bytes**, if they are decoded first. -/
theorem parseBytes_conforms : Parser.Conforms (implDeclaration .utf8Array) view parseBytes :=
  parseBytes_conforms'

/-- There it enforces its limits too. -/
theorem parseBytes_enforces : Parser.Enforces (implDeclaration .utf8Array) parseBytes :=
  parseBytes_enforces'

/-- **The printer conforms** to RFC 8259 §10, on well-formed data. It has nothing to declare: it writes neither lone
surrogates nor repeated names, writes numbers exactly, and refuses no datum.

The type of data is the subtype of those that are well-formed, since the definition speaks of all data of a type. The
other way, a view that gives no meaning to a datum that is not well-formed, would not do: a conforming
generator must refuse a datum without meaning, and `compress` writes a text for every datum. -/
theorem compress_conforms : Generator.Conforms .string (fun j : { j : JsonLib.Json // j.WF } => view j.1)
    (fun j => some (compress j.1)) :=
  compress_conforms'

/-- The same for the bytes of the text. -/
theorem compressBytes_conforms :
    Generator.Conforms .utf8Array (fun j : { j : JsonLib.Json // j.WF } => view j.1)
      (fun j => some (compress j.1).toByteArray) :=
  compress_conforms'.onBytes

/-- **On all data**, also those that are not well-formed, the printer conforms if it declares that it may repeat a
name: a datum that is not well-formed may list a name twice, and then so does the text. Lone surrogates it never
writes, since a `String` contains none. -/
theorem compress_conforms_all :
    Generator.Conforms .string view (fun j => some (compress j)) ⟨some .reject, none⟩ :=
  compress_conforms_all'

/-! ## The theorems about values -/

/-- **T1**, soundness of the parser: the text is a JSON text within the limits, and the returned datum has the value
that the policy `implPolicy` gives to it, up to the order of the members of objects. -/
theorem parse_sound (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    (∃ c v, JsonText s.toList c ∧ implLimits.Admits s.toList c ∧ c.value? implPolicy = some v ∧
      Value.Equiv j.toValue v) ∧ j.WF := by
  obtain ⟨⟨v, ⟨c, hc, hv⟩, he⟩, hj⟩ := parse_sound' s j h
  obtain ⟨hc, hL⟩ := jsonTextWithin_implNumberLimits_iff.mp hc
  exact ⟨⟨c, v, hc, hL, hv, he⟩, hj⟩

/-- **T1'**: the parser rejects every text that is not a JSON text within the limits. -/
theorem parse_error_of_not_isJsonText (s : String)
    (h : ¬ ∃ c, JsonText s.toList c ∧ implLimits.Admits s.toList c) :
    ∃ msg, parse s = .error msg := by
  match hp : parse s with
  | .ok j =>
    obtain ⟨⟨c, _, hc, hL, _⟩, _⟩ := parse_sound s j hp
    exact absurd ⟨c, hc, hL⟩ h
  | .error msg => exact ⟨msg, rfl⟩

/-- **T1''**: the parser rejects every text that is not a JSON text of RFC 8259 at all. -/
theorem parse_error_of_not_isJsonText_none (s : String) (h : ¬ IsJsonText s.toList) :
    ∃ msg, parse s = .error msg :=
  parse_error_of_not_isJsonText s fun ⟨c, hc, _⟩ => h ⟨c, hc⟩

/-- **T2**, completeness of the parser: it accepts every JSON text within the limits. -/
theorem parse_ok_of_isJsonText (cs : List Char) (h : ∃ c, JsonText cs c ∧ implLimits.Admits cs c) :
    ∃ j, parse (String.ofList cs) = .ok j :=
  parse_ok_of_isJsonText' cs (h.imp fun _ => jsonTextWithin_implNumberLimits_iff.mpr)

/-- **T3**, determinacy: the parsed datum has *the* value that `implPolicy` gives to the text. -/
theorem parse_equiv_of_hasValue {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : HasValue implPolicy cs v) (hp : parse (String.ofList cs) = .ok j) :
    Value.Equiv j.toValue v := by
  obtain ⟨⟨c, v', hc, -, hv', he⟩, -⟩ := parse_sound _ j hp
  rw [String.toList_ofList] at hc
  exact HasValue.unique ⟨c, hc, hv'⟩ h ▸ he

/-- **T3'**: on a text that has a value in the strict reading, the parsed datum has that value. -/
theorem parse_equiv_of_strict {cs : List Char} {v : Value} {j : JsonLib.Json}
    (h : StrictText cs v) (hp : parse (String.ofList cs) = .ok j) : Value.Equiv j.toValue v :=
  parse_equiv_of_hasValue (h.hasValue implPolicy) hp

/-- **T4**, validity of the printer. -/
theorem compress_strictText (j : JsonLib.Json) (hj : j.WF) : StrictText (compress j).toList j.toValue :=
  compress_strictText' j hj

/-- **T4'**, how the printer writes numbers, also when the datum is not well-formed: no exponent is positive, and,
trivially, no fraction has more digits than the text has characters. -/
theorem compress_numerals (j : JsonLib.Json) : ∀ n ∈ numerals (compress j).toList, ∃ neg int frac exp,
    NumberParts n neg int frac exp ∧ exp ≤ 0 ∧ frac.length ≤ (compress j).length :=
  compress_numerals' j

/-- **T4''**: the printed text is a JSON text of RFC 8259, also when the datum is not well-formed. -/
theorem compress_isJsonText (j : JsonLib.Json) : IsJsonText (compress j).toList :=
  ⟨_, (compress_jsonText' j).jsonText⟩

/-- **T5**, the round trip: parsing the printed text of a well-formed datum succeeds and yields
an equivalent datum, provided the printed text fits the limits of the parser (a text of at most
`USize.size` characters cannot have more fraction digits than that, and the printer never writes
a positive exponent). It is `JsonSpec.roundTrip` for this library. -/
theorem parse_compress (j : JsonLib.Json) (hj : j.WF)
    (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue :=
  parse_compress' j hj hlen

/-- **The exact number** that the parser returns. If `ns` is a number text within the limits (`implLimits`), with
the minus sign `neg`, the integer digits `int`, the fraction digits `frac` and the signed exponent
`exp` (`NumberParts`), then parsing it, with whitespace around it or not, returns the pair of
mantissa and exponent `numberOfParts neg int frac exp`; by `toDecimal_numberOfParts` this pair denotes
the number that the text denotes. The numbers inside arrays and objects are read by the same
function, `JsonLib.Json.Parser.num`, of which `num_exact` and `num_exact_complete` say the same. -/
theorem parse_number {w₁ ns w₂ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (hw₁ : Rfc8259.Matches .ws w₁ ()) (hw₂ : Rfc8259.Matches .ws w₂ ()) (h : NumberParts ns neg int frac exp)
    (hfrac : frac.length ≤ USize.size) (hexp : exp ≤ JsonLib.JsonNumber.maxExponent) :
    parse (String.ofList (w₁ ++ ns ++ w₂)) = .ok (.num (numberOfParts neg int frac exp)) :=
  parse_number' hw₁.reading hw₂.reading (numberPartsWithin_iff.mpr ⟨h, Limits.within_some.mpr hfrac,
    fun _ => Limits.within_some.mpr (by omega)⟩)

end Verif
