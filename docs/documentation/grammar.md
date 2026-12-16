# The grammar of JSON texts and its formalisation

The grammar of RFC 8259 is formalised twice. The specification is
[`JsonSpec/Spec/Rfc8259.lean`](../../json_spec/JsonSpec/Spec/Rfc8259.lean), where the rules stand as in the RFC, each
with its meaning beside it; that file explains itself. For proofs the same grammar is written as inductive
relations, in [`JsonSpec/Relations/Grammar.lean`](../../json_spec/JsonSpec/Relations/Grammar.lean). This document
explains in what sense these relations are a grammar, and in which two respects they go beyond one. It presupposes no acquaintance with the rest of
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
`JsonSpec/Relations/Grammar.lean`; those of §6 (numbers) and §7 (strings) at the heads of
[`JsonSpec/Relations/Number.lean`](../../json_spec/JsonSpec/Relations/Number.lean) and
[`JsonSpec/Relations/Chars.lean`](../../json_spec/JsonSpec/Relations/Chars.lean). The nonterminal `value` occurs on the
right-hand side of the rules for `array` and `member`, and `array` and `object` are alternatives
of `value`; this mutual recursion is what permits arrays and objects to be nested to any depth.

## The rendering in Lean

In `JsonSpec/Relations/Grammar.lean` the nonterminals become inductive relations between a text, modelled as a
`List Char`, and what it says, and their productions become constructors, one for each alternative
in the rules of §2 to §5. The optional part of `array` and of `object` gives two alternatives; and
the repetitions written with `*` become relations of their own, without a name in the RFC.

* [`ValueText L cs c`](../../json_spec/JsonSpec/Relations/Grammar.lean) for the nonterminal `value`, with one constructor for each of the
  alternatives `false`, `null`, `true`, `object`, `array`, `number` and `string`;
* [`ObjectText L cs ms`](../../json_spec/JsonSpec/Relations/Grammar.lean) for `object`, with one constructor for the empty object and one for
  the others; [`MemberText L cs m`](../../json_spec/JsonSpec/Relations/Grammar.lean) for `member`; and
  [`MembersText L cs ms`](../../json_spec/JsonSpec/Relations/Grammar.lean) for the sequence `member *( value-separator member )`;
* [`ArrayText L cs es`](../../json_spec/JsonSpec/Relations/Grammar.lean) for `array`, and
  [`ElementsText L cs es`](../../json_spec/JsonSpec/Relations/Grammar.lean) for the sequence `value *( value-separator value )`;
* [`Structural c cs`](../../json_spec/JsonSpec/Relations/Grammar.lean) for the six structural characters, `ws %xNN ws`, with the abbreviations
  `BeginArray`, `NameSeparator` and so on for each;
* [`JsonTextWithin L cs c`](../../json_spec/JsonSpec/Relations/Grammar.lean) for `JSON-text = ws value ws`.

The relations for `value`, `object`, `member`, `array` and the two sequences refer to one another and are
therefore declared together in a single `mutual` block. The rules for numbers and strings are rendered in
the same way by [`NumberText`](../../json_spec/JsonSpec/Relations/Number.lean) and
[`StringText`](../../json_spec/JsonSpec/Relations/Chars.lean), to which the constructors of `ValueText` refer.

Under this rendering a proof of `ValueText L cs c` is in essence a derivation tree of `cs` from
the nonterminal `value`: its outermost constructor is the first production applied, and its
subproofs are the derivation trees of the constituent texts. The statement that `cs` belongs to
the language of `value` thus becomes the proposition that there exists `c` with
`ValueText L cs c`.

## The two respects in which the relations go beyond a grammar

**Meanings.** A grammar determines a set of strings and nothing more. The relations above
carry in addition a last argument, what the text says: for `value` an element of the type `Content` of
[`JsonSpec/Spec/Content.lean`](../../json_spec/JsonSpec/Spec/Content.lean). Each constructor
states how the meaning of a text is formed from the meanings of its constituents; for instance the
constructor `ArrayText.elements` assigns to a text whose elements say c_1, …, c_n the list
`[c_1, …, c_n]`. The number text
`[-] I [. F] [e X]` denotes the rational number ±(I + F / 10^|F|) · 10^X, where |F| is the number of
digits of `F`. A string denotes its UTF-16 code units (the 16-bit Unicode Transformation Format), and an
object all its members in order. A definition that assigns meanings to texts production by
production in this manner is called a *syntax-directed definition*. It formalises the meaning of
JSON texts, which RFC 8259 describes in prose and not in its grammar.

Every text has one meaning (`JsonTextWithin.unique`), although it may have several derivation trees. No
constructor offers a choice of meaning, and none has a hypothesis that negates one of the relations or
looks at the text before or after the production.

**Limits.** The relations carry a parameter `L`, the *limits* on numbers, defined in
[`JsonSpec/Relations/Limits.lean`](../../json_spec/JsonSpec/Relations/Limits.lean). The limits bound the exponent and the
number of fraction digits of the numbers admitted, as §6 of the RFC permits; `NumberLimits.none` imposes none. The
grammar of the specification has no such parameter: there limits are a separate condition on a text
([`JsonSpec/Spec/Limits.lean`](../../json_spec/JsonSpec/Spec/Limits.lean)), and `jsonTextWithin_iff` says that the
two ways agree.

## What is not in the relations: policies

The RFC observes that software differs in what it does with a lone surrogate in a string (§8.2) and with
a repeated name in an object (§4). This is a property of the software and not of the text, and it is
treated after the text has been given its meaning: a *policy*
([`JsonSpec/Spec/Policy.lean`](../../json_spec/JsonSpec/Spec/Policy.lean)) is a function that turns a `Content` into
an ordinary `Value`, with strings of characters and distinct names, or refuses it. The *strict reading*
is the policy that refuses both lone surrogates and repeated names. The texts that have a value in it form
the language of a context-free grammar restricted by these two conditions. It has not been determined
whether that set is itself the language of some context-free grammar; no result of the project depends
upon the question.

## What is not in the relations either: bytes

The terminal symbols of the grammar are characters, whereas a file or a message consists of bytes. §8.1 of
the RFC prescribes the encoding UTF-8 (the 8-bit Unicode Transformation Format) for texts that are exchanged.
This is a second step as well, on the other side of the grammar:
[`JsonSpec/Spec/Bytes.lean`](../../json_spec/JsonSpec/Spec/Bytes.lean) defines the encoding, and `JsonBytes bs c`
states that the bytes `bs` encode some `cs` with `JsonText cs c`. Encoding is injective, so bytes too have
at most one meaning (`JsonBytes.unique`).

## The theorems that the two are the same

Without limits, that is with `L = NumberLimits.none`, the relations say the same as the specification. The theorem
`jsonText_iff` of [`JsonSpec/Proofs/Rfc8259.lean`](../../json_spec/JsonSpec/Proofs/Rfc8259.lean) states

```lean
JsonText cs c ↔ JsonTextWithin NumberLimits.none cs c
```

where `JsonText cs c` is defined by the grammar of the specification: `cs` matches the rule `JSON-text`, and means
`c`. What remains to be believed is that `Spec/Rfc8259.lean` renders the RFC and RFC 5234 faithfully, which can be
checked line by line, as regards both the texts and their meanings.

As a further check the grammar of the RFC is transcribed once more without meanings, in
[`JsonSpec/Related/Abnf.lean`](../../json_spec/JsonSpec/Related/Abnf.lean): a type `Rule` of the names of the rules, a
function `definition` giving the right-hand side of each, and an inductive relation `Matches` giving the meaning of
the notation, whose proofs are derivation trees in the sense above. The theorem `isJsonText_iff_abnf` states

```lean
IsJsonText cs ↔ Abnf.Matches (.rule .«JSON-text») cs
```

The grammar is tested, in addition, against the corpus of
[`JsonSpec.Tests`](../../json_spec/JsonSpec/Tests/README.md).
