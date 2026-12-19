/-
# The mark of internal names outside `JsonLib.Internal`

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Some names are public only because public definitions, derived code or the proofs use them, and they cannot move into
`JsonLib.Internal`: fields and constructors, and what derived readers consist of. `@[json_internal]` marks them, next to
their definition, or with `attribute [json_internal]` after the structure for fields and constructors. A marked name, and
every name below it (`Doc.pathTo.child` below `Doc.pathTo`), is not part of the interface: `json_lib/scripts/api_dump.lean`
leaves it out of `json_lib/api/JsonLib.api`, and `docs/site/build.sh` out of the API reference.
-/
module

public import Lean.Attributes

public section

namespace JsonLib.Internal

/-- The attribute `json_internal`: the name is public only because public definitions, derived code or the proofs need
it, and it is not part of the interface. -/
initialize jsonInternalAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `json_internal
    "public only because public definitions, derived code or the proofs need it; not part of the interface"

end JsonLib.Internal
