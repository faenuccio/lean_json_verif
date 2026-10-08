# The grammar of JSON texts and its formalisation

This document explains in what sense the file
[`JsonLib/Grammar/Grammar.lean`](../../json_lib/JsonLib/Grammar/Grammar.lean) is a grammar, and in which two respects
the relations defined there go beyond a grammar. It presupposes no acquaintance with the rest of
the project.

## Context-free grammars

An *alphabet* is a set of symbols; a *string* over it is a finite sequence of its symbols. A
*context-free grammar* over an alphabet A consists of

1. a finite set N of *nonterminal symbols*, disjoint from A (the symbols of A are then called
   *terminal*);
2. a finite set of *productions*, each of the form X → w, where X belongs to N and w is a finite
   sequence of symbols of A and of N;
3. a *start symbol* S belonging to N.

A *derivation* from a nonterminal X begins with the sequence consisting of X alone and repeatedly
replaces an occurrence of a nonterminal Y by the right-hand side w of a production Y → w, until
only terminal symbols remain. The *language* of X is the set of strings over A obtainable in this
way; the language of the grammar is the language of S.

A derivation may be recorded as a finite tree, its *derivation tree*: each node is labelled by a
production, and the children of a node labelled Y → w are the derivation trees of the
nonterminals occurring in w, in their order in w.

## The grammar of RFC 8259

Sections 2 to 7 of [RFC 8259](https://datatracker.ietf.org/doc/html/rfc8259) give a
context-free grammar, written in Augmented Backus–Naur Form (ABNF), a textual notation for such
grammars defined in [RFC 5234](https://datatracker.ietf.org/doc/html/rfc5234). In it the
terminal symbols are the Unicode characters; the nonterminal symbols are the names of the rules,
such as `JSON-text`, `value`, `object`, `member`, `array`, `number`, `string` and `ws`; the start
symbol is `JSON-text`; and each rule abbreviates one or more productions, an alternative written
with `/` or a repetition written with `*` standing for several productions. A *JSON text* is a
string belonging to the language of `JSON-text`.

The rules of §2 to §5 (texts, values, objects, arrays, whitespace) are quoted at the head of
`JsonLib/Grammar/Grammar.lean`; those of §6 (numbers) and §7 (strings) at the heads of
[`JsonLib/Grammar/Number.lean`](../../json_lib/JsonLib/Grammar/Number.lean) and
[`JsonLib/Grammar/Chars.lean`](../../json_lib/JsonLib/Grammar/Chars.lean). The nonterminal `value` occurs on the
right-hand side of the rules for `array` and `member`, and `array` and `object` are alternatives
of `value`; this mutual recursion is what permits arrays and objects to be nested to any depth.

## The rendering in Lean

In `JsonLib/Grammar/Grammar.lean` each nonterminal becomes an inductive relation whose first argument is
a text, modelled as a `List Char`, and each production becomes a constructor of that relation:

* [`ValueText m L cs v`](../../json_lib/JsonLib/Grammar/Grammar.lean#L82) for the nonterminal `value`, together
  with the rules `array` and `object`, one constructor for each of the alternatives `false`,
  `null`, `true`, a number, a string, the empty array, the non-empty array, the empty object and
  the non-empty object;
* [`ElementsText m L cs vs`](../../json_lib/JsonLib/Grammar/Grammar.lean#L110) for the sequence
  `value *( value-separator value )` of the elements of a non-empty array;
* [`MembersText m L cs ms`](../../json_lib/JsonLib/Grammar/Grammar.lean#L118) for the sequence
  `member *( value-separator member )` of the members of a non-empty object, the members being
  recorded in their textual order;
* [`JsonText m L cs v`](../../json_lib/JsonLib/Grammar/Grammar.lean#L130) for `JSON-text = ws value ws`.

The three relations for `value`, `elements` and `members` refer to one another and are therefore
declared together in a single `mutual` block. The rules for numbers and strings are rendered in
the same way by [`NumberText`](../../json_lib/JsonLib/Grammar/Number.lean#L91) and
[`StringText`](../../json_lib/JsonLib/Grammar/Chars.lean#L129), to which the constructors of `ValueText` refer.
Whitespace is placed exactly where the ABNF places it.

Under this rendering a proof of `ValueText m L cs v` is precisely a derivation tree of `cs` from
the nonterminal `value`: its outermost constructor is the first production applied, and its
subproofs are the derivation trees of the constituent texts. The statement that `cs` belongs to
the language of `value` thus becomes the proposition that there exists `v` with
`ValueText m L cs v`.

## The two respects in which the relations go beyond a grammar

The relations carry two parameters, defined in [`JsonLib/Grammar/Basic.lean`](../../json_lib/JsonLib/Grammar/Basic.lean):
a *mode* `m`, which is `strict` or `liberal`, and *limits* `L` on numbers.

**Denotations.** A grammar determines a set of strings and nothing more. The relations above
carry in addition a last argument, the value `v` (an element of the type `Value` of
[`JsonLib/Grammar/Value.lean`](../../json_lib/JsonLib/Grammar/Value.lean)) denoted by the text, and each constructor
states how the value of a text is formed from the values of its constituents; for instance the
constructor `ValueText.array` assigns to a text whose elements denote v_1, …, v_n the value
`Value.array [v_1, …, v_n]`. A definition that assigns meanings to texts production by
production in this manner is called a *syntax-directed definition*. It formalises the meaning of
JSON texts, which RFC 8259 describes in prose and not in its grammar.

**Side conditions.** Certain constructors carry hypotheses that are not productions of the RFC's
grammar. The limits `L` bound the exponent and the number of fraction digits of the numbers
admitted, as §6 of the RFC permits. In strict mode the proposition
[`Select`](../../json_lib/JsonLib/Grammar/Grammar.lean#L59), a hypothesis of the constructor `ValueText.object`,
requires the names of the members of every object to be pairwise distinct, and `StringText`
excludes escapes of unpaired UTF-16 surrogates. In strict mode, therefore, the set of texts
admitted is the language of a context-free grammar restricted by these conditions. It has not
been determined whether that set is itself the language of some context-free grammar; no result
of the project depends upon the question.

In liberal mode and without limits, that is with `m = .liberal` and `L = Limits.none`, no side
condition excludes any text: each constructor corresponds to exactly one production of the RFC,
and conversely. The set of lists `cs` for which
[`IsJsonText Limits.none cs`](../../json_lib/JsonLib/Grammar/Grammar.lean#L135) holds is thereby, by
construction, the language of `JSON-text`. This correspondence is not a theorem, since the ABNF of
the RFC is not an object of Lean; it rests upon the comparison of the constructors with the quoted
rules, and it is tested against the corpus of [`SpecTests`](../../json_lib_verif/JsonLibVerif/SpecTests/README.md).
