# Index of the summaries

The files of this folder, with a link and a one-line description of their content.

| File | Content |
|---|---|
| [`2026-09-17-verification-complete.md`](2026-09-17-verification-complete.md) | Summary of 17 September 2026 announcing the completion of the verification plan on the branch `scratch`: the five main theorems, the specification results S1 and S5, the library `JsonSpecTests`, and the defect found in the Lean core library. |
| [`2026-09-17_findings.md`](2026-09-17_findings.md) | Two defects of `Lean.Data.Json` found during the verification: `compress` prints certain zero numbers as `0.e-N`, which is not JSON and which Lean's own parser rejects, and `parse` diverges or panics on a large exponent. |
| [`2026-09-17_folders.md`](2026-09-17_folders.md) | The rationale for the four libraries `JsonSpec`, `JsonImpl`, `JsonSpecTests` and `LeanJsonVerif`, and the import relation between them. |
| [`2026-09-17_numerals.md`](2026-09-17_numerals.md) | Why JSON parsers evaluate numerals to numbers rather than keeping them as expressions, with a survey of the treatment of numbers in other languages' parsers and the position of Lean's `JsonNumber`. |
| [`file_index.md`](file_index.md) | This index. |
