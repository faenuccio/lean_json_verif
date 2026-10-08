# Index of `docs/documentation/`

Explanations of the notions, structure and design of this project, one file per subject.

| File | Subject |
|---|---|
| [`grammar.md`](grammar.md) | Context-free grammars; the grammar of RFC 8259 in ABNF; its rendering in `json_lib/JsonLib/Grammar/Grammar.lean` as inductive relations, a proof being a derivation tree; the two respects in which those relations go beyond a grammar, namely the values they assign and the side conditions of the limits and of strict mode. |
| [`libraries.md`](libraries.md) | The reasons for the two packages `JsonLib` and `JsonLibVerif`, for the division of `JsonLib` into the library and the specification `JsonLib.Grammar`, and for keeping the corpus theorems apart; the import relation between them. |
| [`numbers.md`](numbers.md) | Why JSON parsers evaluate numerals to numbers rather than keep them as expressions, with a survey of the treatment of numbers in the parsers of other languages and the position of Lean's `JsonNumber`. |
