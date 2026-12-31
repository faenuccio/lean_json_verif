"""`bench.py check --self-test`: cases planted in fake drivers, each of which `check` must refuse, and one it must pass.

Nothing is built or run: the drivers, the steps and the points are replaced by fakes, and `preflight.check` runs on them as it is. Each case
says what a driver answers for each point and task; whatever it does not name is answered `ok` with the same digest by every driver.
"""

import argparse
import contextlib
import io
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from unittest import mock

from . import preflight
from .common import Step

DIGEST = "1:2:3:4"


@dataclass(frozen=True)
class FakePoint:
    name: str
    tasks: tuple
    schema: str | None = None
    lines: bool = False
    file: Path = Path("/nonexistent")

    def prepare(self):
        return self.file

    def resolve_pointer(self):
        return None


@dataclass
class Case:
    name: str
    libraries: list
    points: list
    unsupported: set = field(default_factory=set)  # (library, point, task) answered `unsupported`
    answers: dict = field(default_factory=dict)  # (library, point, task): what the driver answers there, in place of `ok` with DIGEST
    tasks: list | None = None  # --tasks
    caught_by: str | None = None  # a part of the message that refuses it; None: the case must pass


ONE = FakePoint("plain_1", ("read", "read-use", "lookup"))
ONE_TYPED = FakePoint("typed_1", ("read", "read-use", "read-typed"), schema="records")
TWO = FakePoint("plain_2", ("read", "read-use", "lookup"))
A, B = "ours:fake-a-tree", "ours:fake-b-tree"  # two steps from the same adapter and mode
SOLO = "ours:fake-solo-tree"

CASES = [
    Case("control: two steps and python agree on everything", [A, B, "python"], [ONE, ONE_TYPED, TWO]),
    Case("a step alone, nothing to compare its digests with", [SOLO], [ONE], caught_by="alone"),
    Case(
        "a task that only one driver answers (python has no read-typed here)",
        [A, "python"],
        [ONE_TYPED],
        unsupported={("python", "typed_1", "read-typed")},
        caught_by="compared with nothing",
    ),
    Case(
        "lost: a step answers `unsupported` where its twin from the same adapter and mode answers",
        [A, B, "python"],
        [ONE_TYPED],
        unsupported={(B, "typed_1", "read-typed")},
        caught_by="lost: unsupported, but ours:fake-a-tree has it",
    ),
    Case(
        "lost: every step answers `unsupported` for `lookup`, which the harness always has",
        [A, B, "python"],
        [ONE],
        unsupported={(A, "plain_1", "lookup"), (B, "plain_1", "lookup")},
        caught_by="lost: unsupported, but every step of ours has it",
    ),
    Case(
        "lost: a library answers a task on one point and not on another of the same kind",
        [A, B, "python"],
        [ONE, TWO],
        unsupported={("python", "plain_2", "read-use")},
        caught_by="lost: unsupported, but it has it on plain_1",
    ),
    Case(
        "never run: a pattern of --tasks that selects nothing (a typo)",
        [A, B],
        [ONE],
        tasks=["read", "reed"],
        caught_by="no task of these points matches reed",
    ),
]


def fake_steps():
    make = lambda name: Step(commit="0", name=name, adapter="new", directory_in_repository="json_lib", package="JsonLib", mode="tree")  # noqa: E731
    return [make("fake-a"), make("fake-b"), make("fake-solo")]


def outcome(case, place):
    """Whether `check` passed the case, and what it printed."""

    def run_once(library, task, point, output):
        if (library, point.name, task) in case.unsupported:
            return {"task": task, "status": "unsupported"}
        if (library, point.name, task) in case.answers:
            return {"task": task, "note": "", "digest": "", "out_bytes": 0} | case.answers[(library, point.name, task)]
        return {"task": task, "status": "ok", "note": "", "digest": DIGEST, "out_bytes": 0}

    arguments = argparse.Namespace(names=case.libraries, no_build=True, points=[p.name for p in case.points], tasks=case.tasks)
    printed = io.StringIO()
    with contextlib.ExitStack() as stack:
        for name, value in {
            "steps": fake_steps,
            "built": lambda library: None,
            "make": lambda libraries: None,
            "python_executable": lambda: Path("python3"),
            "run_once": run_once,
            "POINTS": case.points,
            "CACHE": place,
            "DATA": place / "data",
        }.items():
            stack.enter_context(mock.patch.object(preflight, name, value))
        stack.enter_context(contextlib.redirect_stdout(printed))
        try:
            preflight.check(arguments)
        except SystemExit as stop:
            return stop.code in (None, 0), printed.getvalue() + ("" if isinstance(stop.code, int) else str(stop.code))
    return True, printed.getvalue()


def self_test():
    wrong = 0
    with tempfile.TemporaryDirectory() as place:
        for case in CASES:
            passed, text = outcome(case, Path(place))
            if case.caught_by is None:
                right, verdict = passed, "passes" if passed else "REFUSED, though it must pass"
            else:
                right = not passed and case.caught_by in text
                verdict = "caught" if right else "NOT CAUGHT" if passed else f"refused, but without {case.caught_by!r}"
            wrong += not right
            print(f"{'ok ' if right else 'BAD'} {case.name}: {verdict}")
            if not right:
                print("    " + text.strip().replace("\n", "\n    "))
    if wrong:
        raise SystemExit(f"{wrong} of {len(CASES)} planted cases were not handled as they must be")
    print(f"all {len(CASES)} planted cases handled: {len(CASES) - 1} caught, the control passed")
