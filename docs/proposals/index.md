# Proposals

Designs for work not yet done, each with its alternatives, a recommendation, an estimate of the
effort and the decisions left open. None of them has been adopted as a whole
(PR #11 gave the `Decimal` of the specification a signed exponent, and roadmap item 3 replaced the two
modes of the specification by one content for each text and named policies). The plan they belong to is
[`TODO.md`](../../TODO.md). Each proposal states the commit it was written against; its line
numbers refer to that commit.

| File | Subject |
|---|---|
| [`next-stage.md`](next-stage.md) | The stages after the specification: benchmark suite, implementation without built-in limits, performance, verified assembly, streaming |
| [`library-design.md`](library-design.md) | The design of the new library: an indexed document as the one foundation, the parser as a machine, numbers, strings, writing, typed data, the public interface, the proof plan, and the prototypes that should confirm it. Replaces the three below where they differ |
| [`public-api.md`](public-api.md) | Which declarations of `JsonLib` are public and which internal, structured parse and decode errors, documentation of the public declarations and its enforcement |
| [`arbitrary-exponents.md`](arbitrary-exponents.md) | A signed, normalised exponent for `JsonNumber`, so that no power of ten is computed from the exponent of the input |
| [`spec-coverage.md`](spec-coverage.md) | What is proved, tested or neither for each public function, and the theorems that would determine the behaviour of the library completely |
