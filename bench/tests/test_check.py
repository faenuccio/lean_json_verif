"""How results are compared (`check.py`), the agreement rules of `bench.py check` on fake drivers (`selfcheck.py`), and what the
drivers are built from (`build.py`)."""

import contextlib
import io
import tempfile
import unittest
from decimal import Decimal
from pathlib import Path

from suite import build, check, selfcheck
from suite.common import LATER, REFERENCES, holds, steps
from suite.points import Series
from suite.selfcheck import A, B, ONE, TWO, Case

OURS_C = "ours:fake-solo-tree"  # a third step of the same adapter and mode


class Values(unittest.TestCase):
    def test_same(self):
        self.assertEqual(check.same(1, Decimal(1)), 3)
        self.assertEqual(check.same(Decimal("0.1"), Decimal("0.1000000000000000055511151231257827")), 2)  # the same double
        self.assertEqual(check.same(Decimal("0.1"), Decimal("0.10000000000000002")), 1)  # the next double: rounded otherwise
        self.assertEqual(check.same(Decimal("0.1"), Decimal("0.2")), 0)
        self.assertEqual(check.same("a", 1), 0)
        self.assertEqual(check.same([1, 2], [1]), 0)
        self.assertEqual(check.same({"a": 1}, {"b": 1}), 0)
        self.assertEqual(check.same({"a": [1, Decimal("0.1")]}, {"a": [1, Decimal("0.1000000000000000055511151231257827")]}), 2)
        self.assertEqual(check.same([], []), 3)

    def test_number_kinds(self):
        with tempfile.TemporaryDirectory() as place:
            file = Path(place) / "numbers.json"
            file.write_bytes(b'[1, 2.5, 0.1, 1e400, 123456789012345678901234, -9223372036854775808, "3.3", {"x": 7}]')
            kinds = check.number_kinds(file)
        # Short: 1, 2.5 (exact as a double), -2^63 and 7; decimals: 0.1 and 1e400; the number in the string does not count.
        self.assertEqual(dict(kinds), {"short": 4, "decimals": 2, "long integers": 1})

    def test_holds(self):
        self.assertEqual(holds("ours:new-document", ["short"], "read"), "text")
        self.assertEqual(holds("ours:new-document", ["decimals"], "write"), "exact")
        self.assertEqual(holds("serde", ["short"], "read"), "exact")
        self.assertEqual(holds("serde", ["short", "decimals"], "read"), "rounded")
        self.assertEqual(holds("serde-exact", ["decimals"], "read"), "text")
        self.assertEqual(holds("serde-exact", ["short"], "read-use"), "exact")
        self.assertEqual(holds("serde-exact", ["decimals"], "read-use"), "rounded")
        self.assertEqual(holds("python", ["long integers"], "read"), "exact")
        self.assertEqual(holds("lean-core", ["decimals"], "read"), "exact")


class Digests(unittest.TestCase):
    def group(self, *found, task="read"):
        return [{"point": "p", "task": task, "library": library, "digest": digest} for library, digest in found]

    def test_against_python(self):
        records = self.group(("python", "1:2:3:4"), ("a", "1:2:3:4"), ("b", "1:2:3:5"), ("c", "1:2:9:4"), ("d", "1:2:3:5"))
        check.check_digests(records)
        self.assertEqual([r["check"] for r in records], [check.NEAREST, check.NEAREST, check.ROUNDED, check.WRONG, check.ROUNDED])

    def test_without_python_the_most_frequent(self):
        records = self.group(("a", "1:2:3:4"), ("b", "1:2:3:4"), ("c", "9:2:3:4"))
        check.check_digests(records)
        self.assertEqual([r["check"] for r in records], [check.NEAREST, check.NEAREST, check.WRONG])

    def test_read_use_does_not_compare_numbers(self):
        records = self.group(("python", "1:2:3:4"), ("a", "1:2:3:4"), task="read-use")
        check.check_digests(records)
        self.assertEqual({r["check"] for r in records}, {check.UNSEEN})


class AdversarialInputs(unittest.TestCase):
    def series(self, **options):
        return Series("s", "attack", make=lambda size: b"", sizes=(1,), **options)

    def files(self, place, text, written):
        file, output = Path(place) / "in.json", Path(place) / "out.json"
        file.write_bytes(text)
        if written is not None:
            output.write_bytes(written)
        return file, output

    def test_invalid_must_be_rejected(self):
        with tempfile.TemporaryDirectory() as place:
            file, output = self.files(place, b"[", None)
            self.assertEqual(check.check_series(self.series(valid=False), "read", file, {"status": "rejected"}, output), check.EQUAL)
            self.assertTrue(check.check_series(self.series(valid=False), "read", file, {"status": "ok"}, output).startswith(check.WRONG))

    def test_written_must_be_the_input(self):
        with tempfile.TemporaryDirectory() as place:
            file, output = self.files(place, b"[1, 2]", b"[1,2]")
            self.assertEqual(check.check_series(self.series(), "write", file, {"status": "ok"}, output), check.EQUAL)
            file, output = self.files(place, b"[1, 2]", b"[1,3]")
            self.assertEqual(check.check_series(self.series(), "write", file, {"status": "ok"}, output), check.WRONG)
            # A library may have limits: a valid input that it rejects is not judged.
            self.assertIsNone(check.check_series(self.series(), "write", file, {"status": "rejected"}, output))

    def test_options_must_reject_for_their_reason(self):
        series = self.series(reason="too deep")
        with tempfile.TemporaryDirectory() as place:
            file, output = self.files(place, b"[]", None)
            refused = check.check_series(series, "read-with", file, {"status": "rejected", "note": "too deep at 3"}, output)
            self.assertEqual(refused, check.EQUAL)
            other = check.check_series(series, "read-with", file, {"status": "rejected", "note": "other"}, output)
            self.assertTrue(other.startswith(check.WRONG))


class Agreement(unittest.TestCase):
    """The rules of `bench.py check`, beyond the planted cases of `check --self-test`: each case is run through `preflight.check`
    as it is."""

    def outcome(self, case):
        with tempfile.TemporaryDirectory() as place:
            return selfcheck.outcome(case, Path(place))

    def assert_refused(self, case, message):
        passed, text = self.outcome(case)
        self.assertFalse(passed, text)
        self.assertIn(message, text)

    def assert_passes(self, case, *shown):
        passed, text = self.outcome(case)
        self.assertTrue(passed, text)
        for cell in shown:
            self.assertIn(cell, text)

    def test_self_test(self):
        with contextlib.redirect_stdout(io.StringIO()):
            selfcheck.self_test()

    def test_the_odd_step_out_is_named(self):
        answers = {(B, "plain_1", "read"): {"status": "ok", "digest": "1:2:3:9"}}
        message = f"{B} plain_1 read: its digest differs from that of {A}, {OURS_C}"
        self.assert_refused(Case("", [A, B, OURS_C, "python"], [ONE], answers=answers), message)

    def test_steps_split_evenly(self):
        answers = {(B, "plain_1", "read"): {"status": "ok", "digest": "1:2:3:9"}}
        self.assert_refused(Case("", [A, B, "python"], [ONE], answers=answers), "our steps are split evenly, none taken as right")

    def test_a_step_must_accept_a_valid_input(self):
        answers = {(A, "plain_1", "read"): {"status": "rejected", "note": "no"}}
        self.assert_refused(Case("", [A, B, OURS_C, "python"], [ONE], answers=answers), f"{A} plain_1 read: rejected a valid input")

    def test_a_failed_driver(self):
        answers = {("python", "plain_2", "lookup"): {"status": "failed", "note": "exit code 1"}}
        self.assert_refused(Case("", [A, B, "python"], [ONE, TWO], answers=answers), "python plain_2 lookup: failed: exit code 1")

    def test_another_library_may_round_numbers(self):
        answers = {("python", "plain_1", "read"): {"status": "ok", "digest": "1:2:3:5"}}
        self.assert_passes(Case("", [A, B, "python"], [ONE], answers=answers), "ok n", "all agree")

    def test_another_library_must_not_differ_otherwise(self):
        answers = {("python", "plain_1", "read"): {"status": "ok", "digest": "1:9:3:4"}}
        self.assert_refused(Case("", [A, B, "python"], [ONE], answers=answers), "python plain_1 read: its digest differs from that of")

    def test_another_library_may_reject(self):
        answers = {("python", "plain_1", "read"): {"status": "rejected", "note": "too large"}}
        self.assert_passes(Case("", [A, B, "python"], [ONE], answers=answers), "rejected", "all agree")

    def test_a_library_that_never_answers_ok(self):
        answers = {("python", "plain_1", task): {"status": "rejected"} for task in ONE.tasks}
        self.assert_refused(Case("", [A, B, "python"], [ONE], answers=answers), "python: never answered ok")


class Drivers(unittest.TestCase):
    def test_the_sources_of_every_driver_exist(self):
        libraries = [*REFERENCES, *LATER, "lean-core", *(step.library for step in steps())]
        for library in libraries:
            if REFERENCES.get(library) == "python":
                continue
            with self.subTest(library=library):
                driver = REFERENCES.get(library, library)
                for file in build.driver_sources(driver):
                    self.assertTrue(file.is_file(), file)

    def test_the_option_given_to_our_library(self):
        with tempfile.TemporaryDirectory() as place:
            config = Path(place) / "lakefile.lean"
            self.assertEqual(build.library_option(config, pure=False), "fast")  # no lakefile.lean: an old revision
            config.write_text('def cRoutines := (get_config? cRoutines).isSome\n')
            self.assertEqual(build.library_option(config, pure=False), "cRoutines")
            self.assertEqual(build.library_option(config, pure=True), "pure")
            config.write_text('def fast := (get_config? fast).isSome\n')
            self.assertEqual(build.library_option(config, pure=False), "fast")

    def test_the_harness_without_proc(self):
        """On macOS the Lean drivers are built from the harness without its reads of /proc; this stops if the harness no longer fits."""
        text = build.harness_without_proc()
        self.assertNotIn('"/proc/', text)  # no path of /proc is left, only the comments that name it


if __name__ == "__main__":
    unittest.main()
