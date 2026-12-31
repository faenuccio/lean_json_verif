module

public import JsonSpec.Spec
public import JsonSpec.Related
public import JsonSpec.Theorems
public import JsonSpec.Checker.Decide
public import JsonSpec.Checker.Bytes
public import JsonSpec.Proofs.Rfc8259
public import JsonSpec.Proofs.Texts
public import JsonSpec.Proofs.Lemmas
public import JsonSpec.Checker.Conformance
public import JsonSpec.Proofs.Conformance
public import JsonSpec.Proofs.Numerals
public import JsonSpec.Proofs.Binary64
public import JsonSpec.Proofs.Rfc5234
public import JsonSpec.Checker.Rfc6901
public import JsonSpec.Proofs.Rfc6901
public import JsonSpec.Checker.Rfc8785
public import JsonSpec.Proofs.Rfc8785
public import JsonSpec.Proofs.Rfc7396

/-!
# JsonSpec

An implementation-independent specification of JSON (RFC 8259), JSON Pointer (RFC 6901), JSON Merge Patch
(RFC 7396), and JSON Canonicalization (RFC 8785).

Start with [the specification](JsonSpec/Spec.html) for the grammar, values, and conformance definitions.
[Theorems](JsonSpec/Theorems.html) summarizes the properties proved about them. Use
[the reference checker](JsonSpec/Checker/Bytes.html) to evaluate an input against the specification.

Use `JsonSpec.Spec` for the specification alone. `JsonSpec` also imports the checker and proofs.
-/

@[expose] public section
