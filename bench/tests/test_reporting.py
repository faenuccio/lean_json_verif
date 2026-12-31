"""`merge`, `report` and `speed` on the small results stored in `fixtures/`: what they write, not how the charts look.

The fixture is cut from `results/final-5`: two points (`small_containers`, `records`), two tasks (`read`, `write`) and three rounds, in two
parts. `part-a` has our library at the step `usual-runs` (its tree) and the five other libraries that the charts need, `part-b` the same
version all in Lean (`usual-runs-lean`), so that `merge` joins them and `speed` draws both lines of ours. The charts need uv, which installs
matplotlib for them; without it those tests are skipped.
"""

import contextlib
import gzip
import io
import json
import shutil
import statistics
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from suite import common, measure, report

FIXTURES = Path(__file__).resolve().parent / "fixtures"
PARTS = ["part-a", "part-b"]
OURS = ["ours:usual-runs-tree", "ours:usual-runs-lean-tree"]
OTHERS = ["lean-core", "serde", "yyjson", "simdjson", "python"]


def read(directory):
    with gzip.open(directory / "results.jsonl.gz", "rt") as file:
        environment, *records = map(json.loads, file)
    return environment, records


class Reporting(unittest.TestCase):
    def setUp(self):
        self.place = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.place)
        for part in PARTS:
            shutil.copytree(FIXTURES / part, self.place / part)
        for module in (common, measure):
            patch = mock.patch.object(module, "RESULTS", self.place)
            patch.start()
            self.addCleanup(patch.stop)

    def merged(self):
        return measure.merge("joined", PARTS)

    def quietly(self, function, *arguments):
        with contextlib.redirect_stdout(io.StringIO()):
            return function(*arguments)

    def test_merge(self):
        target = self.merged()
        environment, records = read(target)
        parts = [read(self.place / part) for part in PARTS]
        self.assertEqual(len(records), sum(len(found) for _, found in parts))
        self.assertEqual(environment["parts"], PARTS)
        # In the order of a single run: the steps of ours as in steps.toml, then the others as in common.REFERENCES.
        self.assertEqual(list(environment["libraries"]), [*OURS, *(name for name in common.REFERENCES if name in OTHERS)])
        self.assertEqual(environment["rounds_per_result"], [3])
        self.assertTrue(environment["complete"])
        self.assertEqual(set(environment["numbers"]), {"small_containers", "records"})

    def test_merge_refuses_what_does_not_fit(self):
        self.merged()
        with self.assertRaisesRegex(SystemExit, "results/joined exists"):
            self.merged()
        environment, records = read(self.place / "part-b")
        # Each change to part-b, and the words of the refusal.
        changes = [
            ({"plan": environment["plan"] | {"rounds": 5}}, "is a run of another kind"),
            ({"machine": environment["machine"] | {"uncontrolled": "not Linux"}}, "not both from an uncontrolled machine"),
            ({"machine": environment["machine"] | {"processor": "another"}}, "measured with another processor"),
            ({"machine": environment["machine"] | {"kernel": "another"}}, "measured with another kernel"),
            ({"libraries": environment["libraries"] | {"lean-core": {"version": "another"}}}, "measured another version of lean-core"),
        ]
        for change, words in changes:
            with self.subTest(words=words):
                common.write_lines(self.place / "part-b" / "results.jsonl.gz", [environment | change, *records])
                with self.assertRaisesRegex(SystemExit, words):
                    measure.merge("refused", PARTS, replace=True)

    def test_merge_of_another_kernel_when_allowed(self):
        environment, records = read(self.place / "part-b")
        common.write_lines(self.place / "part-b" / "results.jsonl.gz", [environment | {"machine": environment["machine"] | {"kernel": "6.99"}}, *records])
        joined, _ = read(measure.merge("joined", PARTS, other_kernel=True))
        self.assertEqual(joined["kernels"], sorted([environment["machine"]["kernel"], "6.99"]))

    def test_report(self):
        target = self.merged()
        self.quietly(report.report, target)
        text = (target / "report.md").read_text()
        environment, records = read(target)
        for heading in ("# Benchmark results: joined (final run)", "## Libraries", "## Speed", "### `read`", "### `write`"):
            self.assertIn(heading, text)
        for library in [*OURS, *OTHERS]:
            self.assertIn(f"| {library} |", text)
        self.assertIn(f"Processes measured: {len(records)}", text)
        self.assertIn("0 wrong", text)
        self.assertNotIn("This run is not complete", text)
        # One cell worked out from the records themselves: MB of input per second, the median over the rounds of the median of the samples.
        rounds = [r for r in records if (r["library"], r["point"], r["task"]) == ("yyjson", "records", "read")]
        time = statistics.median(statistics.median(r["samples_ns"]) for r in rounds)
        row = next(line for line in text.splitlines() if line.startswith("| records |"))
        self.assertIn(report.three(rounds[0]["bytes"] / time * 1000), row)

    def test_report_of_a_part(self):
        self.quietly(report.report, self.place / "part-a")
        self.assertIn("## Speed", (self.place / "part-a" / "report.md").read_text())

    @unittest.skipUnless(shutil.which("uv"), "the charts need uv (it installs matplotlib for them)")
    def test_charts(self):
        target = self.merged()
        self.quietly(report.charts, target)
        charts = sorted(path.name for path in (target / "charts").glob("*.svg"))
        self.assertEqual(charts, sorted(f"{point}-{task}.svg" for point in ("records", "small_containers") for task in ("read", "write")))
        for chart in (target / "charts").glob("*.svg"):
            self.assertTrue(chart.read_text().lstrip().startswith("<?xml"), chart)

    @unittest.skipUnless(shutil.which("uv"), "speed needs uv (it installs matplotlib and pillow for it)")
    def test_speed(self):
        target = self.merged()
        drawn = self.place / "drawn"
        drawn.mkdir()
        self.quietly(report.speed, [target], ["usual-runs", "usual-runs-lean"], drawn)
        for name, start in (("speed.png", b"\x89PNG"), ("time.png", b"\x89PNG"), ("speed.gif", b"GIF8"), ("time.gif", b"GIF8")):
            self.assertTrue((drawn / name).read_bytes().startswith(start), name)


if __name__ == "__main__":
    unittest.main()
