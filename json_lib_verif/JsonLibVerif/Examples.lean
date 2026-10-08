/-
# Usage examples of `JsonLib`

One file per topic, each self-contained; every claim is checked with `#guard` when the library is
built, so the examples cannot go out of date. Read them in this order:

* `JsonLibVerif.Examples.Basics`: parse, print, build and read values;
* `JsonLibVerif.Examples.Numbers`: the exact decimal representation of numbers;
* `JsonLibVerif.Examples.Instances`: hand-written `ToJson`/`FromJson` instances;
* `JsonLibVerif.Examples.Deriving`: `deriving ToJson, FromJson`;
* `JsonLibVerif.Examples.Syntax`: the `json%` notation;
* `JsonLibVerif.Examples.Files`: files and streams;
* `JsonLibVerif.Examples.Errors`: what the parser rejects;
* `JsonLibVerif.Examples.Interop`: working alongside core's `Lean.Json`.
-/
module

import JsonLibVerif.Examples.Basics
import JsonLibVerif.Examples.Numbers
import JsonLibVerif.Examples.Instances
import JsonLibVerif.Examples.Deriving
import JsonLibVerif.Examples.Syntax
import JsonLibVerif.Examples.Files
import JsonLibVerif.Examples.Errors
import JsonLibVerif.Examples.Interop
