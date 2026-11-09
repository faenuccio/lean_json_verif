"""What a property is, and how it is run so that every distinct failure is reported.

    @prop(json_texts())
    def compact_printer_writes_valid_json(s):
        expect(lean.check(parsed(s).compact).accepted, "compress wrote a text that is not JSON", s)

A `Property` is defined once and run two ways: `.test()` is a Hypothesis test for pytest, and
`.run(*args)` returns an `Outcome`, for the report of `fuzz.py` and for the fixed cases.

Hypothesis treats two failures as the same bug when they raise the same exception type from the
same line, and then reports only one of them. `expect` therefore raises an exception class named
by the failure's *signature*,

    Failed[compact_printer_writes_valid_json | compress wrote a text that is not JSON | number, number.zero]

that is, the property, the failure mode and the tags of the input (less the tags that only say
where a feature sits). Hypothesis reports and shrinks each signature separately, and keeps a
shrunk input only if it fails with the same signature.
"""

from __future__ import annotations

from collections.abc import Callable
from contextvars import ContextVar
from dataclasses import dataclass
from functools import cache
from typing import Any

from hypothesis import assume, event, given, note
from hypothesis import strategies as st
from hypothesis.control import currently_in_test_context
from hypothesis.strategies import SearchStrategy

from .cases import features, signature_tags
from .server import Parsed, ServerDied, lean

_property: ContextVar[str] = ContextVar("property", default="?")


class Failed(AssertionError):
    signature: str = ""

    def __init__(self, subject: bytes, message: str = ""):
        super().__init__(message or f"input: {subject!r}")
        self.subject = subject  # the input the failure is about


@cache
def failure(signature: str) -> type[Failed]:
    return type(f"Failed[{signature}]", (Failed,), {"signature": signature})


def signature(mode: str, subject: bytes) -> str:
    return f"{_property.get()} | {mode} | {', '.join(sorted(signature_tags(subject)))}"


def expect(ok: bool, mode: str, subject: bytes) -> None:
    """Fail, with a signature made of `mode` and the tags of `subject`, unless `ok`."""
    if not ok:
        raise failure(signature(mode, subject))(subject)


class NotAccepted(Exception):
    """The parser rejected the input of a property about accepted inputs."""


def parsed(s: bytes) -> Parsed:
    """What JsonLib made of `s`, for a property about accepted inputs; rejections are the business
    of `parser_accepts_exactly_what_the_grammar_accepts`."""
    result = lean.parse(s)
    if not result.accepted:
        raise NotAccepted
    return result


@dataclass(frozen=True)
class Passed:
    pass


@dataclass(frozen=True)
class NotApplicable:
    pass


@dataclass(frozen=True)
class Failure:
    signature: str
    subject: bytes
    message: str


Outcome = Passed | NotApplicable | Failure


@dataclass(frozen=True)
class Property:
    name: str
    body: Callable[..., None]
    strategy: SearchStrategy[tuple[Any, ...]]
    on_bytes: bool  # takes a single text, so it also runs on the seeds and the corpus

    @property
    def description(self) -> str:
        return (self.body.__doc__ or "").strip()

    def __call__(self, *args: Any) -> None:
        """Check the property on `args`: raises `Failed`, with a signature, if it does not hold.
        A crash or timeout of the server fails with a signature of its own."""
        token = _property.set(self.name)
        try:
            if currently_in_test_context():
                for arg in args:
                    if isinstance(arg, bytes):
                        tags = sorted(features(arg))
                        note(f"tags: {', '.join(tags)}")
                        for tag in tags:
                            event(tag)
            self.body(*args)
        except ServerDied as died:
            raise failure(signature(f"{died.command} {died.kind}", died.data))(died.data, str(died)) from None
        finally:
            _property.reset(token)

    def run(self, *args: Any) -> Outcome:
        try:
            self(*args)
        except NotAccepted:
            return NotApplicable()
        except Failed as failed:
            return Failure(failed.signature, failed.subject, str(failed))
        return Passed()

    def test(self) -> Callable[[], None]:
        """The Hypothesis test of the property, for pytest."""
        @given(self.strategy)
        def test(args: tuple[Any, ...]) -> None:
            try:
                self(*args)
            except NotAccepted:
                assume(False)
        test.__name__ = test.__qualname__ = f"test_{self.name}"
        test.__doc__ = self.description
        return test


def prop(*strategies: SearchStrategy[Any]) -> Callable[[Callable[..., None]], Property]:
    """A property over one strategy is taken to be a property of a single text."""
    def decorate(body: Callable[..., None]) -> Property:
        return Property(body.__name__, body, st.tuples(*strategies), len(strategies) == 1)
    return decorate
