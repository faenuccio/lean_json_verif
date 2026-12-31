"""A tiny real run: one process for each library of `BENCH_TEST_RUN` (default `python`), on one small point, with one round of one sample,
through the same harness as every run (`measure.py`, `process.py`). Then the fields of its results and its report. It shows that the
harness starts, times and records a driver; the times themselves mean nothing.

The run is rough, as on any machine without `--final`: on Linux on an idle core, elsewhere not pinned. The results go to a temporary
directory. With the default and no pinned Python (`bench.py fetch`) the test is skipped; a library named in `BENCH_TEST_RUN` must be built,
or the test fails. The workflow names a step of our library that `check` has just built.
"""

import contextlib
import io
import os
import re
import shutil
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest import mock

from suite import common, measure, report
from suite.build import built
from suite.check import NEAREST
from suite.common import LINUX, REFERENCES, python_executable, read_lines
from suite.points import POINTS

NAMED = os.environ.get("BENCH_TEST_RUN", "").split()
LIBRARIES = NAMED or ["python"]
POINT = "small_containers"
TASK = "read"
DIGEST = re.compile(r"^[0-9a-f]+:[0-9a-f]+:[0-9a-f]+:[0-9a-f]+$")


class TinyRun(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not NAMED and not python_executable():
            raise unittest.SkipTest("the pinned Python is not in cache/python (`bench.py fetch`); or name built drivers in BENCH_TEST_RUN")
        common.use_current(LIBRARIES)  # ours:current-tree and the like: the library in this checkout
        for library in LIBRARIES:
            if REFERENCES.get(library) == "python" and not python_executable():
                raise AssertionError(f"{library}: the pinned Python is not in cache/python")
            built(library)  # stops with the reason if a driver is missing or out of date
        cls.place = Path(tempfile.mkdtemp())
        arguments = Namespace(
            final=False, turbo=False, name="tiny", replace=False, points=[POINT], tasks=[TASK], libraries=LIBRARIES,
            rounds=1, samples=1, repeats=0, seconds=60, memory_gb=None, cpu=None,
        )  # fmt: skip
        printed = io.StringIO()
        with mock.patch.object(common, "RESULTS", cls.place), mock.patch.object(measure, "RESULTS", cls.place), contextlib.redirect_stdout(printed):
            cls.directory = measure.run(arguments)
            report.report(cls.directory)
        cls.printed = printed.getvalue()
        cls.environment, cls.records = read_lines(cls.directory / "results.jsonl.gz")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.place, ignore_errors=True)

    def test_description_of_the_run(self):
        environment = self.environment
        self.assertEqual(environment["run"], "tiny")
        self.assertEqual(environment["plan"], measure.ROUGH.__dict__ | {"rounds": 1, "samples": 1, "repeats": 0, "seconds": 60})
        self.assertTrue(environment["complete"], environment["missing"])
        self.assertEqual(sorted(environment["libraries"]), sorted(LIBRARIES))
        self.assertIn(POINT, environment["numbers"])
        self.assertEqual(environment["disturbed"], sum(bool(r["disturbed"]) for r in self.records))
        machine = environment["machine"]
        if LINUX:
            self.assertIsInstance(machine["cpu"], int)
            self.assertNotIn("uncontrolled", machine)
        else:
            self.assertIn("uncontrolled", machine)
        for library, note in environment["libraries"].items():
            self.assertTrue({"version", "compiler", "flags"} <= note.keys(), library)

    def test_one_process_for_each_library(self):
        self.assertEqual(sorted(r["library"] for r in self.records), sorted(LIBRARIES))
        size = next(point for point in POINTS if point.name == POINT).file.stat().st_size
        for record in self.records:
            with self.subTest(library=record["library"]):
                self.assertEqual((record["point"], record["task"], record["round"], record["kind"]), (POINT, TASK, 0, "rough"))
                self.assertEqual(record["status"], "ok", record.get("note"))
                self.assertEqual(record["bytes"], size)
                self.assertEqual(len(record["samples_ns"]), 1)
                self.assertGreater(record["samples_ns"][0], 0)
                self.assertGreater(record["first_ns"], 0)
                self.assertGreaterEqual(record["batch"], 1)
                self.assertRegex(record["digest"], DIGEST)
                self.assertGreater(record["max_rss_kb"], 0)
                self.assertEqual(record["attempt"], 0)
                self.assertIsInstance(record["disturbed"], list)
                for field in ("seconds", "waited", "preempted", "busy_elsewhere", "mhz", "temperature"):
                    self.assertIn(field, record["machine"])
                self.assertGreater(record["machine"]["seconds"], 0)
                # The digest is compared with that of the other libraries, or with itself alone.
                self.assertEqual(record["check"], NEAREST)

    def test_report(self):
        text = (self.directory / "report.md").read_text()
        self.assertIn("# Benchmark results: tiny (rough run, for orientation only)", text)
        self.assertIn(f"### `{TASK}`", text)
        self.assertIn(f"Processes measured: {len(LIBRARIES)}", text)
        for library in LIBRARIES:
            self.assertIn(f"| {library} |", text)


if __name__ == "__main__":
    unittest.main()
