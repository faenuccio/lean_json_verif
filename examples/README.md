# Examples

Three small programs written against `JsonLib` as a user would write them, each with a few input files in `data/` and what it
prints in `expected/`. The package requires the library by path; a project of your own requires it by git, as
[the guide](../json_lib/README.md#guide) shows.

| Program | Source | What it shows |
|---|---|---|
| `config` | [`Config.lean`](Config.lean) | typed data with defaults, `@[json_strict]` on a nested type too, repeated names refused, errors with line and column; files merged as trees |
| `logs` | [`Logs.lean`](Logs.lean) | JSON Lines from a file or the standard input, a few values looked up in a document, one member read as typed data |
| `orders` | [`Orders.lean`](Orders.lean) | request bodies read up to a bound, then as typed data; a check in a reader, errors answered in JSON with a JSON Pointer (RFC 6901) |

`sh run.sh` builds the programs, runs them on the files in `data/`, and compares what they print with `expected/`; CI runs it
on every change. What was
awkward to write is in [`docs/proposals/api-stage.md`](../docs/proposals/api-stage.md).
