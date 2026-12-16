/-
# The main theorems, for bytes

The parser `parse` and the printer `compress` of `JsonLib` work on a `String`, whereas a JSON text that
is read from a file or sent over a network is a sequence of bytes, which "MUST be encoded using UTF-8"
(RFC 8259 §8.1; RFC stands for Request for Comments, UTF-8 for the 8-bit Unicode Transformation
Format). The specification says what bytes mean in `JsonSpec.Spec.Bytes`. This file restates theorems of
`JsonLibVerif.Theorems` for a program that decodes the bytes with Lean's `String.fromUTF8?` before
it calls `parse`, and that writes the bytes of the string returned by `compress`. The bytes of a byte
array `b` are `b.data.toList`, those of a string `s` are `s.toByteArray.data.toList`.

That the library conforms to the RFC for bytes is stated in `JsonLibVerif.Theorems` (`parseBytes_conforms`,
`compressBytes_conforms`). The theorems here speak of the values of the specification, and of strings on the way.

* T1 `parse_sound_bytes`, T2 `parse_ok_of_isJsonBytes`, T3 `parse_equiv_of_hasValueBytes`: decoding and
  then parsing succeeds exactly on the JSON texts within the limits of the library, and returns the value
  that its policy gives to the bytes. In particular such a program does not ignore a byte order mark,
  but treats it as an error (`not_parse_byteOrderMark`), as the RFC permits.
* T4 `compress_strictBytes`: the bytes written are a JSON text with the value of the datum. They do
  not begin with a byte order mark (`compress_not_byteOrderMark`), as the RFC demands of a
  "networked-transmitted JSON text".
* T5 `parse_compress_bytes`: reading what was written yields an equivalent datum, provided that the
  printed text has at most `USize.size` characters (2^64 on a 64-bit machine), a limit of the parser.

The library itself has no pure function from bytes to data. `IO.FS.Stream.readJson`, in its module `JsonLib.Stream`,
decodes and parses in the same two steps what it reads from a stream; it is not treated here.
-/
module

public import JsonLibVerif.Theorems

@[expose] public section

namespace Verif

open JsonSpec JsonLib

/-- **T1** for bytes: if the bytes decode to a string that the parser accepts, then they are a JSON text
within the limits, and the datum has the value that `implPolicy` gives to them. -/
theorem parse_sound_bytes {b : ByteArray} {s : String} {j : JsonLib.Json}
    (hs : String.fromUTF8? b = some s) (h : parse s = .ok j) :
    (∃ c v, JsonBytes b.data.toList c ∧ implLimits.Admits s.toList c ∧ c.value? implPolicy = some v ∧
      Value.Equiv j.toValue v) ∧ j.WF := by
  obtain ⟨⟨c, v, hc, hL, hv, he⟩, hj⟩ := parse_sound s j h
  rw [← fromUTF8?_eq_some_iff.mp hs]
  exact ⟨⟨c, v, jsonBytes_toByteArray.mpr hc, hL, hv, he⟩, hj⟩

/-- **T2** for bytes: the bytes of every JSON text `cs` within the limits decode to a string that the parser
accepts. -/
theorem parse_ok_of_isJsonBytes {b : ByteArray}
    (h : ∃ cs c, utf8String cs = b.data.toList ∧ JsonText cs c ∧ implLimits.Admits cs c) :
    ∃ s j, String.fromUTF8? b = some s ∧ parse s = .ok j := by
  obtain ⟨cs, c, e, hc, hL⟩ := h
  obtain ⟨s, hs, -⟩ := jsonBytes_iff_fromUTF8?.mp ⟨cs, e, hc⟩
  obtain rfl : cs = s.toList := utf8String_inj.mp (by
    rw [e, ← fromUTF8?_eq_some_iff.mp hs, utf8String_toList])
  obtain ⟨j, hj⟩ := parse_ok_of_isJsonText s.toList ⟨c, hc, hL⟩
  rw [String.ofList_toList] at hj
  exact ⟨s, j, hs, hj⟩

/-- **T3** for bytes: the parsed datum has *the* value that `implPolicy` gives to the bytes. -/
theorem parse_equiv_of_hasValueBytes {b : ByteArray} {v : Value} {s : String}
    {j : JsonLib.Json} (h : HasValueBytes implPolicy b.data.toList v)
    (hs : String.fromUTF8? b = some s) (hp : parse s = .ok j) : Value.Equiv j.toValue v := by
  obtain ⟨⟨_, _, hc, -, hv, he⟩, -⟩ := parse_sound_bytes hs hp
  exact HasValueBytes.unique ⟨_, hc, hv⟩ h ▸ he

/-- A byte order mark at the beginning is treated as an error. -/
theorem not_parse_byteOrderMark {b : ByteArray} {bs : List UInt8} {s : String} {j : JsonLib.Json}
    (hb : b.data.toList = byteOrderMark ++ bs) (hs : String.fromUTF8? b = some s) :
    parse s ≠ .ok j := fun h =>
  let ⟨⟨c, _, hc, _⟩, _⟩ := parse_sound_bytes hs h
  not_isJsonBytes_byteOrderMark_append ⟨c, hb ▸ hc⟩

/-- **T4** for bytes: the bytes of the printed text are a JSON text, which has in the strict reading
exactly the value of the datum. How numbers are written in it is said by `compress_numerals`. -/
theorem compress_strictBytes (j : JsonLib.Json) (hj : j.WF) :
    StrictBytes (compress j).toByteArray.data.toList j.toValue :=
  hasValueBytes_toByteArray.mpr (compress_strictText j hj)

/-- The bytes of the printed text are a JSON text of RFC 8259, also when the datum is not
well-formed. -/
theorem compress_isJsonBytes (j : JsonLib.Json) :
    IsJsonBytes (compress j).toByteArray.data.toList :=
  isJsonBytes_toByteArray.mpr (compress_isJsonText j)

/-- The printer does not "add a byte order mark (U+FEFF) to the beginning" of what it writes, whether or
not that is then "networked-transmitted" (§8.1). -/
theorem compress_not_byteOrderMark (j : JsonLib.Json) (bs : List UInt8) :
    (compress j).toByteArray.data.toList ≠ byteOrderMark ++ bs := fun h =>
  not_isJsonBytes_byteOrderMark_append (h ▸ compress_isJsonBytes j)

/-- **T5** for bytes, the round trip: the bytes of the printed text decode to a string that the parser
accepts, and the result is equivalent to the datum. The condition is that of `parse_compress`: the printed
text has at most `USize.size` characters, so that its fractions are within the limits of the parser. -/
theorem parse_compress_bytes (j : JsonLib.Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    ∃ s j', String.fromUTF8? (compress j).toByteArray = some s ∧ parse s = .ok j' ∧
      Value.Equiv j'.toValue j.toValue := by
  obtain ⟨j', h, he⟩ := parse_compress j hj hlen
  exact ⟨compress j, j', fromUTF8?_eq_some_iff.mpr rfl, h, he⟩

end Verif
