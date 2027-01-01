/-
# What `write_layout` and `float_sign` exclude, and the models checked by hand

`write_conforms` and `write_ascii` do not speak of whitespace, so a writer that ignores the layout and writes every tree
without whitespace has both properties (`compactWriter`). And `float_rounds` and `float_overflow` speak of the value of
a float, in which -0.0 and 0.0 are the same, so a conversion that turns -0.0 into 0.0 has them too (`unsignedZero`).
The guarantees `write_layout` and `float_sign` exclude both: the `#guard`s show for one input each where they differ.

Then the model `Json.layoutText` and `toFloat` are checked against texts and bits written by hand: indentation by 2 and 4,
nested and empty arrays and objects, and escapes with `asciiOnly`. Python's `json.dumps` gives the same texts (with
`indent` and `ensure_ascii`, and with the separators `,` and `:` for the compact layout); its floats give the same bits,
except for the text `-0`, which Python reads as -0.0 and the library as 0.0, since as a number it is 0 (as its README
says).
-/
module

public import JsonLib
public meta import JsonLib
public import JsonLibVerif.Guarantees
public import JsonLibVerif.WriteLayout
public meta import JsonLibVerif.WriteLayout
public meta import JsonLibVerif.Float

public meta section

namespace JsonLib.ContractWitnesses

open JsonSpec

/-! ## A writer without layout -/

/-- Writes every tree compactly, whatever the layout of the options. -/
def compactWriter (j : Json) (o : WriteOptions) : String := j.write { asciiOnly := o.asciiOnly }

theorem compactWriter_conforms (o : WriteOptions) :
    Generator.Conforms .string (fun j : Json => some j.value.content) (fun j => some (compactWriter j o)) :=
  Guarantee.write_conforms _

theorem compactWriter_ascii (j : Json) {o : WriteOptions} (ho : o.asciiOnly = true) :
    ∀ c ∈ (compactWriter j o).toList, c.toNat < 0x80 :=
  Guarantee.write_ascii j (o := { asciiOnly := o.asciiOnly }) ho

def small : Json := json% [1]

-- `write_layout` demands a line break; `compactWriter` writes none.
#guard (small.write { layout := .indent }).toList = small.layoutText (.indent 2) false (some 5000) 0
#guard (compactWriter small { layout := .indent }).toList ≠ small.layoutText (.indent 2) false (some 5000) 0

/-! ## A conversion that loses the sign of zero -/

/-- `toFloat`, but 0.0 where it gives -0.0. -/
def unsignedZero (n : JsonNumber) : Float := if floatValue n.toFloat = some 0 then 0.0 else n.toFloat

theorem unsignedZero_value (n : JsonNumber) : floatValue (unsignedZero n) = floatValue n.toFloat := by
  unfold unsignedZero
  split
  · next h => rw [h]; decide +kernel
  · rfl

theorem unsignedZero_rounds {n : JsonNumber} (h : n.decimal.InBinary64Range) :
    ∃ x, RoundsToBinary64 n.decimal x ∧ floatValue (unsignedZero n) = some x.toRat := by
  rw [unsignedZero_value]; exact Guarantee.float_rounds h

theorem unsignedZero_overflow {n : JsonNumber} (h : ¬ n.decimal.InBinary64Range) :
    unsignedZero n = if n.neg then -Float.inf else Float.inf := by
  have e := Guarantee.float_overflow h
  have hv : floatValue n.toFloat ≠ some 0 := by rw [e]; split <;> decide +kernel
  unfold unsignedZero
  split
  · contradiction
  · exact e

/-- The number of a text. -/
def number (s : String) : JsonNumber := ((Json.parse s).toOption.bind Json.num?).getD .zero

-- `-1e-400` is negative and rounds to zero: `float_sign` demands the sign bit, `unsignedZero` clears it.
#guard (number "-1e-400").toFloat.toBits = 0x8000000000000000
#guard (unsignedZero (number "-1e-400")).toBits = 0

/-! ## The layout, checked by hand -/

def nested : Json := json% {"a": [1, [], {}], "b": {"c": "é😀\n\"\\"}, "d": []}

def deep : Json := json% [[[]], [1, [2.5, -3]], {"x": {"y": null}}]

/-- The model, and the writer, give the text `s`. -/
def gives (j : Json) (o : WriteOptions) (s : String) : Bool :=
  j.layoutText o.layout o.asciiOnly o.plainZeros 0 == s.toList && j.write o == s

#guard gives nested {} "{\"a\":[1,[],{}],\"b\":{\"c\":\"é😀\\n\\\"\\\\\"},\"d\":[]}"
#guard gives nested { asciiOnly := true } "{\"a\":[1,[],{}],\"b\":{\"c\":\"\\u00e9\\ud83d\\ude00\\n\\\"\\\\\"},\"d\":[]}"
#guard gives nested { layout := .indent 2 }
  ("{\n  \"a\": [\n    1,\n    [],\n    {}\n  ],\n  \"b\": {\n    \"c\": \"é😀\\n\\\"\\\\\"\n  },\n" ++
    "  \"d\": []\n}")
#guard gives nested { layout := .indent 2, asciiOnly := true }
  ("{\n  \"a\": [\n    1,\n    [],\n    {}\n  ],\n  \"b\": {\n" ++
    "    \"c\": \"\\u00e9\\ud83d\\ude00\\n\\\"\\\\\"\n  },\n  \"d\": []\n}")
#guard gives nested { layout := .indent 4 }
  ("{\n    \"a\": [\n        1,\n        [],\n        {}\n    ],\n    \"b\": {\n" ++
    "        \"c\": \"é😀\\n\\\"\\\\\"\n    },\n    \"d\": []\n}")
#guard gives deep {} "[[[]],[1,[2.5,-3]],{\"x\":{\"y\":null}}]"
#guard gives deep { layout := .indent 2 }
  ("[\n  [\n    []\n  ],\n  [\n    1,\n    [\n      2.5,\n      -3\n    ]\n  ],\n  {\n    \"x\": {\n" ++
    "      \"y\": null\n    }\n  }\n]")
#guard gives deep { layout := .indent 4 }
  ("[\n    [\n        []\n    ],\n    [\n        1,\n        [\n            2.5,\n            -3\n" ++
    "        ]\n    ],\n    {\n        \"x\": {\n            \"y\": null\n        }\n    }\n]")
-- empty arrays and objects, alone, and an indentation of 0
#guard gives (json% []) { layout := .indent 2 } "[]" && gives (json% {}) { layout := .indent 4 } "{}"
#guard gives (json% {"a": [true]}) { layout := .indent 0 } "{\n\"a\": [\ntrue\n]\n}"
-- integers in plain digits up to `plainZeros` zeros at their end, else with an exponent; fractions as before
#guard gives (json% [1e3, 25e20, 7e5000, 7e5001, 1.5e-7]) {} ("[1000,2500000000000000000000," ++ "7".pushn '0' 5000 ++ ",7e+5001,1.5e-7]")
#guard gives (json% [1e3, 25e20, 1.5e-7, 0]) { plainZeros := some 0 } "[1e+3,2.5e+21,1.5e-7,0]"
#guard gives (json% [1e20, 1e21]) { plainZeros := some 20, layout := .indent 1 } "[\n 100000000000000000000,\n 1e+21\n]"
#guard gives (json% [7e5001]) { plainZeros := none } ("[" ++ "7".pushn '0' 5001 ++ "]")

/-! ## The sign of `toFloat`, checked by hand

The bits of binary64: the sign is bit 63, so -0.0 is `0x8000000000000000`; the smallest float above 0 is 1, and the
infinities are `0x7FF0000000000000` and `0xFFF0000000000000`. -/

#guard (number "1e-400").toFloat.toBits = 0
#guard (number "-0").toFloat.toBits = 0 && (number "-0.0e5").toFloat.toBits = 0
#guard (number "-5e-324").toFloat.toBits = 0x8000000000000001
-- just above half of the smallest float it rounds away from 0, to the smallest; just below half to -0.0
#guard (number "-2.4703282292062328e-324").toFloat.toBits = 0x8000000000000001
#guard (number "-2.4703282292062327e-324").toFloat.toBits = 0x8000000000000000
/-- 2^-1075, half of the smallest float above 0, exactly: its 752 digits, from Python's `decimal`. -/
def half : String :=
  "2470328229206232720882843964341106861825299013071623822127928412503377536351043759326499181808179961" ++
  "8989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435" ++
  "9318028499365361525003193704576782492193656236698636584807570015857692699037063119282795585513329278" ++
  "3433840935197801553124659726357957462276646527282722005637400648549997709659947045402082816622623785" ++
  "7393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914" ++
  "4672918403005300575308490487653917113865916462395249126236538818796362393732804238910186723484976682" ++
  "3508986338858792562830275599565752445550725518931369083625477918694866799496832404970582102851318545" ++
  "1396213837722826145437693412532098591327667236328125" ++
  "e-1075"

-- a tie between 0 and the smallest float: rounded to the even one, 0, with the sign of the number
#guard (number half).toFloat.toBits = 0 && (number ("-" ++ half)).toFloat.toBits = 0x8000000000000000
#guard (number "-1e400").toFloat.toBits = 0xFFF0000000000000 && (number "1e400").toFloat.toBits = 0x7FF0000000000000

end JsonLib.ContractWitnesses
