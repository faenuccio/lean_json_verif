"""A report of what JsonLib does with the fixed cases and with random input: every property of
`jsonfuzz.properties`, then the verdicts in detail.

    uv run fuzz.py                                # seeds, corpus and 500 random inputs per property
    uv run fuzz.py corpus                         # only the JSONTestSuite corpus
    uv run fuzz.py random --count 5000 --seed 1   # more random inputs (--count), reproducibly (--seed)
    uv run fuzz.py corpus --markdown              # the tables in Markdown, e.g. for a findings file
    uv run fuzz.py --width 80                     # cut long inputs in the tables

The properties are the ones pytest runs (`tests/test_properties.py`), on `--count` random inputs
each. Unlike pytest, this report does not shrink: it groups failures by signature (property and
failure mode) and shows the shortest input of each group, with its tags. The verdict a random
input should get comes from the reference checker `JsonSpec.evaluate`.

Each case ends in one of three outcomes:

  pass    the parser did what RFC 8259 requires
  fail    it did not, or it crashed, or it did not answer in time
  choice  the RFC leaves the behaviour to the implementation; the report records what it chose
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass

from hypothesis import HealthCheck, Phase, given, seed, settings
from hypothesis.strategies import SearchStrategy

from jsonfuzz.cases import SEEDS, Case, corpus, features
from jsonfuzz.generate import any_input
from jsonfuzz.properties import PROPERTIES
from jsonfuzz.property import Failure, NotApplicable, Outcome, Passed, Property
from jsonfuzz.client import ServerDied, lean
from jsonfuzz.limits import TESTS, limit_memory

KINDS = ["ok", "parse", "utf8", "crash", "timeout"]
# How the summary table names each kind of reply, read as "the server ...".
KIND_HEADERS = {"ok": "accepted", "parse": "rejected (parser)", "utf8": "rejected (not UTF-8)",
                "crash": "crashed", "timeout": "timed out"}
EXPECTS = ["accept", "reject", "implementation-defined"]


@dataclass(frozen=True)
class Reply:
    kind: str                     # one of KINDS
    printed: bytes | None = None  # `compress` of the value, when kind == "ok"
    detail: str = ""

    @property
    def accepted(self) -> bool:
        return self.kind == "ok"


def ask(data: bytes) -> Reply:
    try:
        parsed = lean.parse(data)
    except ServerDied as died:
        return Reply(died.kind, detail=died.detail)
    return Reply(parsed.kind, parsed.compact, parsed.detail)


@dataclass(frozen=True)
class Result:
    case: Case
    reply: Reply

    @property
    def outcome(self) -> str:
        if self.reply.kind in ("crash", "timeout"):
            return "fail"
        if self.case.expect == "implementation-defined":
            return "choice"
        return "pass" if self.reply.accepted == (self.case.expect == "accept") else "fail"


def run(cases: Iterable[Case]) -> Iterator[Result]:
    for case in cases:
        yield Result(case, ask(case.data))


# ---------------------------------------------------------------------------------------------
# Tables: built once, rendered as text for the terminal or as Markdown.

@dataclass(frozen=True)
class Table:
    title: str
    header: list[str]
    rows: list[list[str]]


def summary(results: list[Result]) -> Table:
    counts = Counter((r.case.expect, r.reply.kind) for r in results)
    outcomes = Counter((r.case.expect, r.outcome) for r in results)
    rows = [[expect, *(str(counts[expect, kind]) for kind in KINDS),
             str(outcomes[expect, "fail"])]
            for expect in EXPECTS if any(r.case.expect == expect for r in results)]
    return Table(f"Verdicts of {len(results)} cases: what RFC 8259 requires (rows) against what the "
                 "Lean server did (columns)",
                 ["RFC 8259 requires", *(KIND_HEADERS[kind] for kind in KINDS), "failures"], rows)


def failures(results: list[Result]) -> Table:
    rows = [[r.case.source, r.case.expect, got(r.reply), preview(r.case.data),
             ", ".join(sorted(r.case.tags)), r.case.spec_rule]
            for r in results if r.outcome == "fail"]
    return Table(f"Verdict failures ({len(rows)})", ["source", "expected", "got", "input", "tags", "spec rule"], rows)


def choices(results: list[Result]) -> Table:
    """What the parser chose where the RFC leaves it free, one row per source and reply."""
    groups: dict[tuple[str, str], list[Result]] = defaultdict(list)
    for r in results:
        if r.outcome == "choice":
            groups[r.case.source, r.reply.kind].append(r)
    rows = [[source, kind, str(len(rs)), preview(rs[0].case.data)]
            for (source, kind), rs in sorted(groups.items())]
    return Table(f"Implementation-defined behaviour ({sum(map(len, groups.values()))} cases)",
                 ["source", "lean server response", "count", "input"], rows)


def output(reply: Reply) -> str:
    """What the server said, without the kind of reply."""
    return preview(reply.printed or b"") if reply.kind == "ok" else reply.detail


def got(reply: Reply) -> str:
    return f"{reply.kind}: {output(reply)}"


PREVIEW_WIDTH = 0  # the longest input shown in a table before it is cut; 0 shows every input whole


def preview(data: bytes) -> str:
    text = repr(data)[2:-1]
    return text if not PREVIEW_WIDTH or len(text) <= PREVIEW_WIDTH else text[:PREVIEW_WIDTH - 1] + "…"


def render_text(table: Table) -> str:
    widths = [max(len(row[k]) for row in [table.header, *table.rows]) for k in range(len(table.header))]
    line = lambda row: "  ".join(cell.ljust(w) for cell, w in zip(row, widths)).rstrip()
    body = [line(row) for row in table.rows] or ["(none)"]
    return "\n".join([table.title, line(table.header), "  ".join("─" * w for w in widths), *body])


def render_markdown(table: Table) -> str:
    def cell(text: str, code: bool) -> str:
        text = text.replace("|", "\\|")
        if not code or not text:
            return text
        fence = "``" if "`" in text else "`"
        return f"{fence} {text} {fence}" if fence == "``" else f"`{text}`"
    code_columns = {k for k, h in enumerate(table.header) if h in ("input", "got")}
    row = lambda cells: "| " + " | ".join(cell(c, k in code_columns) for k, c in enumerate(cells)) + " |"
    lines = [f"### {table.title}", "", "| " + " | ".join(table.header) + " |",
             "|" + "|".join("---" for _ in table.header) + "|"]
    return "\n".join(lines + [row(r) for r in table.rows]) if table.rows else f"### {table.title}\n\n(none)"


# ---------------------------------------------------------------------------------------------
# Cases: the seeds, the corpus, and random inputs judged by `JsonSpec.evaluate`

def sample[T](strategy: SearchStrategy[T], count: int, seed_: int) -> list[T]:
    """`count` values drawn from `strategy`, reproducibly."""
    drawn: list[T] = []

    @seed(seed_)
    @settings(max_examples=count, database=None, deadline=None, phases=[Phase.generate],
              suppress_health_check=list(HealthCheck))
    @given(strategy)
    def collect(value: T) -> None:
        drawn.append(value)

    collect()
    return drawn


def judged(data: bytes) -> Case:
    """A random input, with the verdict of `JsonSpec.evaluate` as what RFC 8259 requires."""
    try:
        expect = "accept" if lean.check(data).accepted else "reject"
    except ServerDied:
        expect = "implementation-defined"  # the checker itself gave up
    return Case(data, features(data), expect, "JsonSpec.evaluate implPolicy implNumberLimits", "random")


SOURCES = ["seeds", "corpus", "random"]


def gather(sources: list[str], count: int, seed_: int) -> Iterator[Case]:
    if "seeds" in sources:
        yield from SEEDS
    if "corpus" in sources:
        yield from corpus()
    if "random" in sources:
        yield from map(judged, sample(any_input(), count, seed_))


# ---------------------------------------------------------------------------------------------
# Every property

@dataclass(frozen=True)
class Check:
    property: Property
    outcome: Outcome


def check_properties(sources: list[str], count: int, seed_: int) -> list[Check]:
    fixed = [(case.data,) for case in gather([s for s in sources if s != "random"], 0, seed_)]
    checks = []
    for p in PROPERTIES:
        inputs = fixed if p.on_bytes else []
        if "random" in sources:
            inputs = inputs + sample(p.strategy, count, seed_)
        checks += [Check(p, p.run(*args)) for args in inputs]
    return checks


def properties_table(checks: list[Check]) -> Table:
    rows = []
    for p in PROPERTIES:
        outcomes = [c.outcome for c in checks if c.property is p]
        failed = [o for o in outcomes if isinstance(o, Failure)]
        rows.append([p.name, str(len(outcomes)), str(sum(isinstance(o, Passed) for o in outcomes)),
                     str(sum(isinstance(o, NotApplicable) for o in outcomes)), str(len(failed)),
                     str(len({o.signature for o in failed}))])
    return Table("Properties (not applicable: the parser rejected the input of a property about accepted inputs)",
                 ["property", "inputs", "passed", "not applicable", "failed", "distinct failures"], rows)


def property_failures(checks: list[Check]) -> Table:
    groups: dict[str, list[Failure]] = defaultdict(list)
    for c in checks:
        if isinstance(c.outcome, Failure):
            groups[c.outcome.signature].append(c.outcome)
    rows = []
    for sig, fs in groups.items():
        name, mode = sig.split(" | ", 1)
        shortest = min((f.subject for f in fs), key=len)
        rows.append([name, mode, str(len(fs)), preview(shortest), ", ".join(sorted(features(shortest)))])
    return Table(f"Property failures, by signature ({len(rows)})",
                 ["property", "failure", "count", "shortest input", "its tags"], rows)


def main() -> None:
    limit_memory(TESTS)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    # No list default: argparse before Python 3.14 checks a list default against `choices`.
    parser.add_argument("sources", nargs="*", choices=SOURCES, help="default: all of them")
    parser.add_argument("--count", type=int, default=500, help="random inputs per property")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--timeout", type=float, default=10.0, help="seconds per case")
    parser.add_argument("--markdown", action="store_true", help="render the tables in Markdown")
    parser.add_argument("--width", type=int, default=0,
                        help="cut inputs longer than this many characters (default: show them whole)")
    args = parser.parse_args()
    args.sources = args.sources or SOURCES

    lean.timeout = args.timeout
    checks = check_properties(args.sources, args.count, args.seed)
    results = list(run(gather(args.sources, args.count, args.seed)))
    global PREVIEW_WIDTH
    PREVIEW_WIDTH = args.width
    render = render_markdown if args.markdown else render_text
    tables = (properties_table(checks), property_failures(checks), summary(results), failures(results),
              choices(results))
    print("\n\n".join(render(t) for t in tables))


if __name__ == "__main__":
    main()
