# TODO: `JsonLib`, a standalone verified JSON library

This file tracks the restructuring of the repository into a JSON library meant to be used as a
component of other software, with its behaviour verified against RFC 8259 (Request for Comments
8259, "The JavaScript Object Notation (JSON) Data Interchange Format"). It records what has been
decided, what is done, and what remains, in enough detail for someone else to continue the work.

## Issues found so far

* **`0.e-N`:** `JsonNumber.toString` prints a zero mantissa with scale above ten as `0.e-N`,
  which is invalid JSON (inherited from core; `docs/findings/`). The printer theorems assume
  `PrintableNumbers` because of this.
* **`pretty` lists object members in reverse key order** (`render` folds with `::`), while
  `compress` lists them in ascending order. Inherited from core.
* **Missing fields:** decoding an object with a missing field reports the type error of `null`
  (for example "Config.port: Natural number expected") rather than that the field is missing.
* **`Except` has no `BEq` instance** in core, so `#guard r == .ok x` does not work; the examples
  use `.toOption == some x` and `matches .error _`. Consider providing a `BEq`/`DecidableEq`
  helper or documenting the idiom.
* **Streams:** `readJson`/`writeJson` live in `JsonLib.IO.FS.Stream`, so `h.writeJson` dot
  notation does not reach them (core owns `IO.FS.Stream.writeJson`). Find a better API.
* **`json%` and core:** see "Changes not in the original plan" above; type-directed selection
  would be nicer.

## Next steps

**Check / improve Grammar** 
* This must accurately and cleanly encode all the notions in the RFC so we have an absolute reference of what JSON is.

**Increase coverage of verification**
* Add more theorems so that the library is as completely specified as possible

**Performance**
* Find a way to specify to some extent the performance requirements of a useful library

**Correctness fixes, with the proofs updated.**
* Fix `0.e-N` (zero mantissa) in `JsonNumber.toString`.
* Print numbers in canonical scientific form (`1.5e-288` rather than `0.00000000015e-289`).
* Decide on positive exponents and on a signed exponent in `JsonNumber`. This changes the type,
  so `toValue` and the number theorems change.
* Then remove `PrintableNumbers` from T4/T5 and re-prove them.
* Replace `partial beq'`/`hash'` with structural definitions and prove `BEq` lawful.
* Restate the bound on printed length over `JsonLib`.
* Prove the round-trip lemmas of `Interop` (`ofLean (toLean j) = j` up to object well-formedness).
* Fix the member order of `pretty`.

**User experience.**
* High quality API for users of the library
* `FromJson` errors with the path to the failing field, and "missing field" messages.
* `Repr Json` and `DecidableEq Json`.
* Verify `pretty` (needs a theory of `Std.Format`, or a simpler pretty-printer of our own).
* JSON Pointer (RFC 6901) and convenient chains of `getObjVal?`.
* Streaming or incremental parsing, if wanted.
* Packaging for Reservoir (the Lean package registry): versioning and a documentation site.
* A better stream API, and type-directed `json%`.
