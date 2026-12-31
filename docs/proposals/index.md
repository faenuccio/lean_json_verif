# Proposals

Designs, each with its alternatives, a recommendation, an estimate of the effort and the decisions left open.
`library-design.md` has been carried out: it describes the library in `json_lib/`, and its §15 says where the library differs.
The last three are about the earlier library, last at commit 2bf5f23, and are superseded by it. The plan they belong to was
`TODO.md` (now [`ROADMAP.md`](../../ROADMAP.md)). Each of the three states the commit it was written against; its line
numbers refer to that commit.

| File | Subject |
|---|---|
| [`next-stage.md`](next-stage.md) | The stages after the specification: benchmark suite, implementation without built-in limits, performance, verified assembly, streaming |
| [`performance.md`](performance.md) | Stage C: where the library is slow or large and why, the ideas with their expected gain and the proof they need, their order, and what is not worth doing |
| [`performance-followup.md`](performance-followup.md) | Audit after the fourth benchmark pass: what explains differences between libraries, where JsonLib could improve, and which earlier trials to leave closed |
| [`../trials/`](../trials/README.md) | The record of trials: each idea that was measured and not adopted, with its evidence and what would reopen it |
| [`streaming.md`](streaming.md) | Decided: a fold over the top-level array or one named root member, element by element, with element limits, typed decoding, and completion after the end of the input |
| [`api-stage.md`](api-stage.md) | Stage D2: three example programs and what was awkward in them, a review of every public name, the tools for documentation, and the plan for the interface |
| [`library-design.md`](library-design.md) | The design of the library: an indexed document as the one foundation, the parser as a machine, numbers, strings, writing, typed data, the public interface, the proof plan, and the prototypes that confirmed it |
| [`public-api.md`](public-api.md) | Which declarations of `JsonLib` are public and which internal, structured parse and decode errors, documentation of the public declarations and its enforcement |
| [`arbitrary-exponents.md`](arbitrary-exponents.md) | A signed, normalised exponent for `JsonNumber`, so that no power of ten is computed from the exponent of the input |
| [`spec-coverage.md`](spec-coverage.md) | What is proved, tested or neither for each public function, and the theorems that would determine the behaviour of the library completely |
