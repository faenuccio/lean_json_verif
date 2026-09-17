/-
`JsonSpec`: the inherent notion of JSON according to RFC 8259, independent of any
implementation. See `JsonSpec/README.md` for the correspondence between the definitions and the
productions of the RFC.
-/
import JsonSpec.Basic
import JsonSpec.Value
import JsonSpec.Chars
import JsonSpec.Number
import JsonSpec.Grammar
import JsonSpec.Weakening
import JsonSpec.Examples
import JsonSpec.Decide
import JsonSpec.Decide.Sound
import JsonSpec.Decide.Complete
