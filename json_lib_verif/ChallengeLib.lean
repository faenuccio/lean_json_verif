/-
# What is proved about the library

**The proofs are left out of this file on purpose, and `sorry` stands in their place.** The file says *what* is proved
about the library `JsonLib`, so that it can be read without looking at a proof. The theorems are proved in this
package, under the same names. To check that, run `bash scripts/check_library.sh` in this directory, `json_lib_verif`
(on Linux, with `bubblewrap` installed). It calls `lake comparator`, which checks that the package proves exactly
these statements, with no axioms but the three standard ones of Lean, and has the kernel check the proofs again. The
file is not part of the package: `lake build` does not build it, and nothing imports it.

**What has to be read.** The statements below; the file `JsonLibVerif/Definitions.lean`, above all the declaration
`implDeclaration` and the function `view`; and the definitions of the specification, `json_spec/JsonSpec/Spec/`.
Of the library itself three short definitions are needed as well, all in `JsonLib/Basic.lean`: the types `Json` and
`JsonNumber`, and the bound `JsonNumber.maxExponent`. The functions `parse` and `compress` need not be read.

The file imports the parser and the printers of the library, since `Definitions.lean` does. What is not named here does
not enter the meaning of the statements, unless the library changed how they are read, by a notation, an instance or a
coercion. As it is, it does not: its only notation, `json% …`, is not imported, and its instances and coercions are for
types of its own.

**What the theorems are not about.** They are about functions as Lean defines them, and not about compiled code, time,
memory or the stack, which a deeply nested text may exhaust. And they are about `compress`: `toString` and `s!"{j}"` use
the other printer, `pretty`, about which nothing is proved.

This is a choice of the main theorems. `JsonLibVerif/Theorems.lean` states these and others, and explains them.
-/
module

public import JsonLibVerif.Definitions

public section

open JsonSpec

/-! ## The parser -/

/-- The parser conforms to RFC 8259 (Request for Comments 8259) §9, with the choices that `implDeclaration` states. -/
theorem Verif.parse_conforms :
    Parser.Conforms (implDeclaration .string) view (fun s => outcome (parse s)) := sorry

/-- It refuses every text that is beyond its limits. -/
theorem Verif.parse_enforces : Parser.Enforces (implDeclaration .string) (fun s => outcome (parse s)) := sorry

/-- The same two for bytes that are decoded first (`parseBytes`, which is defined in `Definitions.lean`, not in the
library). -/
theorem Verif.parseBytes_conforms : Parser.Conforms (implDeclaration .utf8Array) view parseBytes := sorry

theorem Verif.parseBytes_enforces : Parser.Enforces (implDeclaration .utf8Array) parseBytes := sorry

/-- Whatever is accepted is a JSON text within the limits. The datum returned has the value that the policy of the
library gives to it, up to the order of members, and is well-formed, so that the theorems about the printer apply to
it. -/
theorem Verif.parse_sound (s : String) (j : JsonLib.Json) (h : parse s = .ok j) :
    (∃ c v, JsonText s.toList c ∧ implLimits.Admits s.toList c ∧ c.value? implPolicy = some v ∧
      Value.Equiv j.toValue v) ∧ j.WF := sorry

/-- For a text that is a single number within the limits, with or without whitespace around it: which mantissa and
exponent are returned. -/
theorem Verif.parse_number {w₁ ns w₂ : List Char} {neg : Bool} {int frac : List Char} {exp : Int}
    (hw₁ : Rfc8259.Matches .ws w₁ ()) (hw₂ : Rfc8259.Matches .ws w₂ ()) (h : NumberParts ns neg int frac exp)
    (hfrac : frac.length ≤ USize.size) (hexp : exp ≤ JsonLib.JsonNumber.maxExponent) :
    parse (String.ofList (w₁ ++ ns ++ w₂)) = .ok (.num (numberOfParts neg int frac exp)) := sorry

/-- What the decimal `n.toDecimal`, by which `view` gives the meaning of a number, is. -/
theorem JsonLib.JsonNumber.toRat_toDecimal (n : JsonNumber) :
    n.toDecimal.toRat = n.mantissa * (10 : Rat) ^ (-(n.exponent : Int)) := sorry

/-! ## The printer -/

/-- The printer conforms to RFC 8259 §10 on well-formed data, and has nothing to declare. Well-formed (`Json.WF`) means
that the search trees which hold the members of objects are in order, so that no name occurs twice. The parser returns
only such data (`parse_sound`). -/
theorem Verif.compress_conforms : Generator.Conforms .string (fun j : { j : JsonLib.Json // j.WF } => view j.1)
    (fun j => some (compress j.1)) := sorry

/-- The same for the bytes of the text. -/
theorem Verif.compressBytes_conforms :
    Generator.Conforms .utf8Array (fun j : { j : JsonLib.Json // j.WF } => view j.1)
      (fun j => some (compress j.1).toByteArray) := sorry

/-- On all data, also those that are not well-formed, the printer conforms if it declares that it may repeat a name. -/
theorem Verif.compress_conforms_all :
    Generator.Conforms .string view (fun j => some (compress j)) ⟨some .reject, none⟩ := sorry

/-! ## Both -/

/-- What is printed is read again as an equivalent datum, unless the text has more than `USize.size` characters.
Equivalent means that the value is the same, up to the order of members. The representation of a number may change:
`1.0` comes back as `1`, which `==` distinguishes. -/
theorem Verif.parse_compress (j : JsonLib.Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    ∃ j', parse (compress j) = .ok j' ∧ Value.Equiv j'.toValue j.toValue := sorry
