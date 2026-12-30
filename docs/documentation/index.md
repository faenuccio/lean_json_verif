# Index of `docs/documentation/`

Explanations of the notions, structure and design of this project, one file per subject.

| File | Subject |
|---|---|
| [`grammar.md`](grammar.md) | Context-free grammars; the grammar of RFC 8259 in ABNF; its rendering in `json_spec/JsonSpec/Relations/Grammar.lean` as inductive relations, a tool for proofs, a proof being a derivation tree; the two respects in which those relations go beyond a grammar, namely the meanings they assign and the limits on numbers; the policies and the encoding in bytes, which are kept apart from the grammar; the theorems that they say the same as the grammar of the specification, `json_spec/JsonSpec/Spec/Rfc8259.lean`. |
| [`libraries.md`](libraries.md) | The reasons for the separate packages `JsonLib`, `JsonSpec` and `JsonLibVerif`, for keeping the specification apart from the library and the corpus theorems apart from the specification's root module; the import relation between them. |
| [`numbers.md`](numbers.md) | Why JSON parsers evaluate numerals to numbers rather than keep them as expressions, with a survey of the treatment of numbers in the parsers of other languages and the position of Lean's `JsonNumber`. |
| [`routines.md`](routines.md) | The routines in C of the fast mode of `JsonLib`: for each, the definition in Lean it replaces, what is proved about that definition, what the C assumes of its inputs and of Lean's runtime (layouts, references, bounds, UTF-8), and how it is checked (comparisons, direct tests at the bounds, coverage of lines and branches). |
