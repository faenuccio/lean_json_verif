/-
# What the parser rejects

`Json.parse` accepts exactly the JSON texts of RFC 8259, within its limits on numbers (theorems
`Verif.parse_sound` and `Verif.parse_ok_of_isJsonText` of the package `JsonLibVerif`). Everything
else is an error, with a message that gives the position. The cases below are common mistakes,
all rejected.
-/
module

import JsonLib
-- `#guard` and `#eval` run code at compile time, which in a module needs a `meta import`.
meta import JsonLib

open JsonLib

namespace Examples.Errors

def rejected (s : String) : Bool := !(Json.parse s).toBool

#guard rejected ""                        -- no value at all
#guard rejected "[1, 2,]"                 -- trailing comma
#guard rejected "{\"a\": 1,}"             -- trailing comma in an object
#guard rejected "{a: 1}"                  -- unquoted key
#guard rejected "{'a': 1}"                -- single quotes
#guard rejected "[01]"                    -- leading zero
#guard rejected "[.5]"                    -- no integer part
#guard rejected "[1.]"                    -- no fraction digits
#guard rejected "[+1]"                    -- plus sign
#guard rejected "[NaN]"                   -- not a JSON number
#guard rejected "\"tab\there\""           -- unescaped control character
#guard rejected "\"\\x41\""               -- unknown escape
#guard rejected "[1] [2]"                 -- two values
#guard rejected "[1 2]"                   -- missing comma
#guard rejected "// comment\n1"           -- comments are not JSON
#guard rejected "True"                    -- literals are lower case

-- And some texts that are valid, perhaps surprisingly.
#guard (Json.parse " \n\t 1 \r\n").toBool  -- whitespace around a value
#guard (Json.parse "\"\\u00e9\\ud83d\\ude00\"").toOption == some (.str "é😀")  -- escapes, surrogate pair
#guard (Json.parse "-0").toBool
#guard (Json.parse "1E+2").toOption == some (.num 100)

/-! ## Error messages

The message names the offset at which the parser stopped. -/

#eval Json.parse "[1, 2,]"
#eval Json.parse "{\"a\" 1}"

end Examples.Errors
