/-
# Usage examples of `JsonLib`

One file per topic, each self-contained; every claim is checked with `#guard` when the library is
built, so the examples cannot go out of date. Read them in this order:

* `Examples.Basics`: parse, print, build and read values;
* `Examples.Numbers`: the exact decimal representation of numbers;
* `Examples.Instances`: hand-written `ToJson`/`FromJson` instances;
* `Examples.Deriving`: `deriving ToJson, FromJson`;
* `Examples.Syntax`: the `json%` notation;
* `Examples.Files`: files and streams;
* `Examples.Errors`: what the parser rejects;
* `Examples.Interop`: working alongside core's `Lean.Json`.
-/
module

import Examples.Basics
import Examples.Numbers
import Examples.Instances
import Examples.Deriving
import Examples.Syntax
import Examples.Files
import Examples.Errors
import Examples.Interop
