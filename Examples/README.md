# JsonExamples

Usage examples of `JsonLib`, one topic per file. Every claim in them is checked with `#guard`
when the library is built (`lake build JsonExamples`, part of the default build and of CI), so
the examples cannot drift from the library.

| File | Topic |
|---|---|
| `Basics.lean` | parse, print (`compress`, `pretty`), build values, read and update fields |
| `Numbers.lean` | `JsonNumber` as an exact decimal; printing; literals; conversions |
| `Instances.lean` | hand-written `ToJson`/`FromJson`: custom encodings, renamed fields, validation |
| `Deriving.lean` | `deriving ToJson, FromJson` for structures, enumerations, nested and recursive types |
| `Syntax.lean` | the `json%` notation and antiquotations `$(e)` |
| `Files.lean` | files (`IO.FS.readFile`/`writeFile`) and streams (`JsonLib.IO.FS.Stream`) |
| `Errors.lean` | what the parser rejects, and its error messages |
| `Interop.lean` | converting to and from core's `Lean.Json`; using both libraries in one file |

## Using `JsonLib` from your own code

```lean
import JsonLib
open JsonLib

structure Config where
  host : String
  port : Nat
  deriving ToJson, FromJson

def load (path : System.FilePath) : IO Config := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
```

If your file is a `module`, `import JsonLib` suffices for definitions, instances and
`deriving`. Code evaluated at compile time (`#eval`, `#guard`) additionally needs
`meta import JsonLib`, as in these examples.

If `Lean` is also open, the names `Json`, `ToJson`, `toJson`, `FromJson` and `fromJson?` are
ambiguous; hide core's:

```lean
open Lean hiding Json ToJson toJson FromJson fromJson?
open JsonLib
```
