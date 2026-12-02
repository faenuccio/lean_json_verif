/-
# Basics: parsing, printing, building and reading JSON values

`JsonLib.Json` is an ordinary inductive type with six constructors (`null`, `bool`, `num`, `str`,
`arr`, `obj`). Text becomes a value with `Json.parse`, and a value becomes text with
`Json.compress` (compact, single line) or `Json.pretty` (indented, for humans).
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace Examples.Basics

/-! ## Parsing -/

/-- A small document, as text. -/
def text : String := "{\"name\": \"Ada\", \"languages\": [\"en\", \"fr\"], \"born\": 1815}"

/-- `Json.parse` returns `Except String Json`: the value, or an error message. -/
def doc : Json :=
  match Json.parse text with
  | .ok j => j
  | .error _ => .null

#guard (Json.parse text).toBool
#guard !(Json.parse "{\"name\": }").toBool

/-! ## Printing -/

-- `compress` writes the most compact text. Object members come out sorted by name, because
-- objects are stored as maps ordered by key.
#guard doc.compress == "{\"born\":1815,\"languages\":[\"en\",\"fr\"],\"name\":\"Ada\"}"

-- Strings are written as UTF-8: characters from U+0080 on are never escaped; only `"`, `\` and
-- the control characters are.
#guard (Json.str "Zürich, 日本, 😀").compress == "\"Zürich, 日本, 😀\""
#guard (Json.str "é\"\n").compress == "\"é\\\"\\n\""

-- `pretty` indents and breaks lines; `toString` on a `Json` is `pretty`.
#eval IO.println doc.pretty

/-! ## Round trip

Printing and parsing back gives the same value. For the compact printer this is a theorem of
the package `JsonLibVerif` (`Verif.parse_compress`), not just a test. -/

#guard (Json.parse doc.compress).toOption == some doc

/-! ## Building values -/

/-- Values can be built from the constructors directly; `Json.mkObj` builds an object from a list
of members, and numbers, strings and Booleans coerce to `Json`. -/
def built : Json :=
  Json.mkObj [("name", "Ada"), ("born", (1815 : Nat)), ("active", false),
    ("languages", Json.arr #["en", "fr"])]

#guard built.compress == "{\"active\":false,\"born\":1815,\"languages\":[\"en\",\"fr\"],\"name\":\"Ada\"}"

/-! ## Reading fields

The accessors return `Except String _`, so they chain in `do` notation and report the first
missing or ill-typed field. -/

def nameAndFirstLanguage (j : Json) : Except String (String × String) := do
  let name ← j.getObjValAs? String "name"
  let langs ← j.getObjValAs? (Array String) "languages"
  let some first := langs[0]? | throw "no languages"
  return (name, first)

#guard (nameAndFirstLanguage doc).toOption == some ("Ada", "en")
#guard nameAndFirstLanguage (Json.mkObj [("name", "Ada")]) matches .error _

-- `getObjValD` gives `null` for a missing field instead of an error.
#guard doc.getObjValD "missing" == .null

/-! ## Updating -/

#guard ((doc.setObjVal! "born" (1816 : Nat)).getObjValAs? Nat "born").toOption == some 1816
#guard (doc.mergeObj (Json.mkObj [("born", .null)])).getObjValD "born" == .null

end Examples.Basics
