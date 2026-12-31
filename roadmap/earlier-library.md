# Features of the earlier library

**Parked until somebody needs them.** What the earlier library (and Lean core's `Lean.Data.Json`) can do and this one cannot is
listed in the README under [If you used the earlier library](../README.md#if-you-used-the-earlier-library). Beside that:

* **`readJson h n`:** reading a given number of bytes of a stream that stays open. The bytes can be read first and given to
  `Doc.parseBytes`.
* **`UInt64` and `USize` are written as numbers.** They are read from numbers and from strings, but Lean core and the earlier
  library read only strings, so they do not read such data written here.
* **`json%`.** Both libraries have this notation, and core's comes with `import JsonLib`. Ours has `priority := high`.
  - It takes everything that core's accepts, with a `JsonLib.Json` as the result, or refuses it with an error (names such as
    `«a-b»`, and `$x:json`). `open JsonLib` is not needed.
  - Only core's parses antiquotations with `jsonIdent` and `jsonField` in a macro, which give a `Lean.Json`, and whatever a later
    version of core adds.
  - To obtain a `Lean.Json`, write `(json% …).toLean` (`JsonLib.Interop`).
* **Walking every value of a document** with `foldMembers` takes 1.15 to 1.35 times as long as walking a tree, because each name
  is made again (V1 in `docs/proposals/performance.md`). A cache of names in `Doc` was tried and left out (V2): see
  [`docs/trials/document-name-cache.md`](../docs/trials/document-name-cache.md).

## Reopen when

Somebody asks for one of them in an issue.
