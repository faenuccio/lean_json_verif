/-
# Usage examples of `JsonLib`

One file per topic, each self-contained; every claim is checked with `#guard` when the library is
built, so the examples cannot go out of date. Read them in this order:

* `JsonExamples.Basics`: parse, print, build and read values;
* `JsonExamples.Numbers`: the exact decimal representation of numbers;
* `JsonExamples.Instances`: hand-written `ToJson`/`FromJson` instances;
* `JsonExamples.Deriving`: `deriving ToJson, FromJson`;
* `JsonExamples.Syntax`: the `json%` notation;
* `JsonExamples.Files`: files and streams;
* `JsonExamples.Errors`: what the parser rejects;
* `JsonExamples.Interop`: working alongside core's `Lean.Json`.
-/
module

import JsonExamples.Basics
import JsonExamples.Numbers
import JsonExamples.Instances
import JsonExamples.Deriving
import JsonExamples.Syntax
import JsonExamples.Files
import JsonExamples.Errors
import JsonExamples.Interop
