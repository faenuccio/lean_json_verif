"""The statistics and the decisions of the suite, against answers worked out by hand: medians and spreads over rounds, the formatting of
numbers, growth, drift, the comparison of layouts, and the rules by which a process counts as disturbed and is measured again."""

import contextlib
import gzip
import io
import json
import statistics
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

from suite import fuzzed, measure, passes, placement, report
from suite.measure import FINAL, ROUGH, Plan, Run


def record(library="a", point="p", task="read", samples=(100.0,), status="ok", disturbed=(), **more):
    return {"library": library, "point": point, "task": task, "status": status, "samples_ns": list(samples), "first_ns": 1000,
            "disturbed": list(disturbed), "faults": 0, **more}  # fmt: skip


class Formatting(unittest.TestCase):
    def test_three_significant_digits(self):
        self.assertEqual(report.three(0), "0")
        self.assertEqual(report.three(1234.4), "1234")
        self.assertEqual(report.three(12.345), "12.3")
        self.assertEqual(report.three(1.5), "1.50")
        self.assertEqual(report.three(0.012345), "0.0123")

    def test_ratio_always_three_decimals(self):
        self.assertEqual(report.ratio(1), "1.000")
        self.assertEqual(report.ratio(0.99949), "0.999")

    def test_duration(self):
        self.assertEqual(report.duration(1.5e9), "1.50 s")
        self.assertEqual(report.duration(2_500_000), "2.50 ms")
        self.assertEqual(report.duration(2500), "2.50 µs")
        self.assertEqual(report.duration(999), "999 ns")


class Rounds(unittest.TestCase):
    """How the rounds of one result are put together (`report.Summary`)."""

    def summary(self, records):
        return report.Summary(records, {"p": {"short": 10}}, ["a", "b"])

    def test_typical_is_the_median_of_the_samples(self):
        self.assertEqual(report.typical(record(samples=[5, 1, 3])), 3)
        self.assertEqual(report.typical(record(samples=[1, 2, 3, 10])), 2.5)
        self.assertEqual(report.typical(record(samples=[])), 1000)  # a long call: its first time

    def test_disturbed_rounds_are_left_out_where_there_are_others(self):
        s = self.summary([record(samples=[100]), record(samples=[300]), record(samples=[1000], disturbed=["waited"])])
        self.assertEqual(s.times(("p", "read", "a")), [100, 300])
        self.assertEqual(s.time("p", "read", "a"), 200)
        self.assertFalse(s.disturbed("p", "read", "a"))

    def test_only_disturbed_rounds_are_kept_and_marked(self):
        s = self.summary([record(samples=[100], disturbed=["waited"]), record(samples=[300], disturbed=["others busy"])])
        self.assertEqual(s.time("p", "read", "a"), 200)
        self.assertTrue(s.disturbed("p", "read", "a"))

    def test_spread_is_relative(self):
        s = self.summary([record(samples=[90]), record(samples=[100]), record(samples=[110])])
        self.assertAlmostEqual(s.spread("p", "read", "a"), 0.1)
        self.assertIsNone(self.summary([record()]).spread("p", "read", "a"))

    def test_failures(self):
        s = self.summary([record(), record(status="timeout"), record(library="b", status="unsupported")])
        self.assertEqual(s.failure("p", "read", "a"), "timeout")
        self.assertEqual(s.failure("p", "read", "b"), "")
        self.assertIsNone(s.time("p", "read", "b"))
        self.assertIsNone(s.time("p", "read", "nobody"))

    def test_adversarial_records_are_not_results_of_points(self):
        s = self.summary([record(size=1000)])
        self.assertEqual(s.groups, {})

    def test_cell_marks(self):
        # 1,000,000 bytes in 2,000,000 ns: 500 MB/s; rounds differ by 20 %, so `~`.
        s = self.summary([record(samples=[1.6e6]), record(samples=[2e6]), record(samples=[2.4e6])])
        self.assertEqual(report.cell(s, 1_000_000, "p", "read", "a"), "500 ~")
        self.assertEqual(report.cell(s, 1_000_000, "p", "read", "b"), "")

    def test_fastest(self):
        s = report.Summary(
            [record(library="ours:x", samples=[150]), record(library="b", samples=[100]), record(library="c", samples=[300])], {}, ["ours:x", "b", "c"]
        )
        self.assertEqual(report.fastest(s, "p", "read", ["ours:x", "b", "c"]), "1.500 b")
        self.assertEqual(report.fastest(s, "p", "read", ["ours:x", "nobody"]), "")


class Growth(unittest.TestCase):
    def test_exponent_between_the_two_largest(self):
        self.assertEqual(report.growth([(1000, 2e5), (4000, 8e5)]), "1.00")
        self.assertEqual(report.growth([(10, 1e5), (1000, 2e5), (2000, 8e5)]), "**2.00**")
        self.assertEqual(report.growth([(1000, 2e5), (2000, 2e5 * 2**1.1)]), "1.10")  # below 1.2, not marked

    def test_short_times_do_not_count(self):
        self.assertEqual(report.growth([(1000, 5e4), (4000, 2e5)]), "")

    def test_stopped(self):
        self.assertEqual(report.growth([(1000, 2e5)], stopped=(2000, 8e5)), "**≥ 2.00**")

    def test_middle(self):
        rounds = [record(samples=[3]), record(samples=[1]), record(samples=[2])]
        self.assertEqual(report.middle(rounds)["samples_ns"], [2])


class Disturbances(unittest.TestCase):
    """`Run.disturbances`: what may have made a process slower (the limits are explained in README.md)."""

    def run_with(self, plan=ROUGH, turbo=False, base=2000):
        run = Run.__new__(Run)
        run.plan, run.highest = plan, 0
        run.environment = {"machine": {"base_mhz": base, "turbo": turbo}}
        return run

    def state(self, **changes):
        return {"throttled": [], "busy_sibling": 0, "busy_elsewhere": 0, "waited": 0, "seconds": 1.0, "mhz": [None, None, None], "looks": 0} | changes

    def test_quiet(self):
        self.assertEqual(self.run_with().disturbances(self.state()), [])

    def test_each_cause(self):
        run = self.run_with()
        self.assertEqual(run.disturbances(self.state(throttled=["core"])), ["throttled (core)"])
        self.assertEqual(run.disturbances(self.state(busy_sibling=0.11)), ["sibling busy"])
        self.assertEqual(run.disturbances(self.state(busy_sibling=0.1)), [])
        self.assertEqual(run.disturbances(self.state(busy_elsewhere=2.1)), ["others busy"])  # a rough run allows 2
        self.assertEqual(self.run_with(FINAL).disturbances(self.state(busy_elsewhere=0.6)), ["others busy"])  # a final one 0.5
        # A process of 1 s may wait 5 ms + 5 %.
        self.assertEqual(run.disturbances(self.state(waited=0.056)), ["waited"])
        self.assertEqual(run.disturbances(self.state(waited=0.054)), [])

    def test_slow_clock_against_a_fixed_frequency(self):
        run = self.run_with(turbo=False, base=2000)
        self.assertEqual(run.disturbances(self.state(mhz=[0, 1899, 0], looks=4)), ["slow clock"])
        self.assertEqual(run.disturbances(self.state(mhz=[0, 1901, 0], looks=4)), [])
        self.assertEqual(run.disturbances(self.state(mhz=[0, 1000, 0], looks=3)), [], "too few looks to judge")

    def test_slow_clock_against_the_highest_seen(self):
        run = self.run_with(turbo=True)
        self.assertEqual(run.disturbances(self.state(mhz=[0, 3000, 0], looks=5)), [])
        self.assertEqual(run.disturbances(self.state(mhz=[0, 2849, 0], looks=5)), ["slow clock"])
        self.assertEqual(run.disturbances(self.state(mhz=[0, 2900, 0], looks=5)), [])
        self.assertEqual(run.highest, 3000)

    def test_fuzzed_and_placement_use_the_rough_rules(self):
        self.assertFalse(fuzzed.disturbed(self.state()))
        self.assertTrue(fuzzed.disturbed(self.state(busy_elsewhere=2.1)))
        self.assertTrue(fuzzed.disturbed(self.state(waited=0.06)))


class Repetition(unittest.TestCase):
    """`Run.once` measures a disturbed process again, up to `repeats` times, and keeps the last try."""

    def tries(self, disturbed, repeats=2):
        run = Run.__new__(Run)
        run.plan = Plan(**{**ROUGH.__dict__, "repeats": repeats})
        run.highest, run.cpu, run.output = 0, None, Path("unused")
        run.environment = {"machine": {"base_mhz": None, "turbo": None}}
        calls = []

        def measured(*arguments, **options):
            busy = disturbed[len(calls)]
            calls.append(arguments)
            return {"status": "ok", "samples_ns": [len(calls)], "machine": {"throttled": [], "busy_sibling": 1.0 if busy else 0, "busy_elsewhere": 0,
                    "waited": 0, "seconds": 1.0, "mhz": [None, None, None], "looks": 0}}  # fmt: skip

        with mock.patch.object(measure, "measure", measured), mock.patch.object(measure, "driver_command", lambda library: ["driver", library]):
            result = run.once("a", "read", Path("f.json"))
        return result, len(calls)

    def test_quiet_first_try(self):
        result, calls = self.tries([False])
        self.assertEqual((calls, result["attempt"], result["disturbed"]), (1, 0, []))

    def test_a_quiet_retry_replaces_the_first(self):
        result, calls = self.tries([True, False])
        self.assertEqual((calls, result["attempt"], result["disturbed"], result["samples_ns"]), (2, 1, [], [2]))

    def test_stays_disturbed(self):
        result, calls = self.tries([True, True, True], repeats=2)
        self.assertEqual((calls, result["attempt"], result["disturbed"]), (3, 2, ["sibling busy"]))

    def test_no_repeats(self):
        result, calls = self.tries([True], repeats=0)
        self.assertEqual((calls, result["disturbed"]), (1, ["sibling busy"]))

    def test_the_report_counts_them(self):
        records = [record(attempt=0), record(attempt=1), record(library="b", attempt=2, disturbed=["waited"])]
        text = "".join(report.repeated(records, Counter(["waited"]), repeats=2))
        self.assertIn("Processes measured: 3", text)
        self.assertIn("2 were measured again", text)
        self.assertIn("for 1 of them the try kept is undisturbed; 1 stayed disturbed after every try", text)
        self.assertIn("None was disturbed", "".join(report.repeated([record(attempt=0)], Counter())))
        self.assertIn("is not recorded", "".join(report.repeated([record()], Counter())))


class Drift(unittest.TestCase):
    """`passes.times` and `passes.drift`: the closing chunk of a pass against the first."""

    def write(self, place, name, times):
        directory = place / name
        directory.mkdir()
        with gzip.open(directory / "results.jsonl.gz", "wt") as file:
            file.write(json.dumps({"run": name}) + "\n")
            for (library, point), samples, *bad in times:
                file.write(json.dumps(record(library=library, point=point, samples=samples, disturbed=bad)) + "\n")

    def test_drift(self):
        with tempfile.TemporaryDirectory() as place, mock.patch.object(passes, "RESULTS", Path(place)):
            place = Path(place)
            self.write(place, "first", [(("a", "p"), [100]), (("a", "q"), [200]), (("a", "q"), [900], "waited"), (("b", "p"), [10])])
            self.write(place, "closing", [(("a", "p"), [110]), (("a", "q"), [242]), (("c", "p"), [5])])
            self.assertEqual(passes.times("first")[("a", "q", "read")], 200)
            target = place / "drift.md"
            with contextlib.redirect_stdout(io.StringIO()):
                passes.drift("x", "first", "closing", target)
            text = target.read_text()
            # 1.1 and 1.21: geometric mean 1.1^1.5 = 1.1537
            self.assertIn("| a | 2 | 1.154 | 1.10 to 1.21 |", text)
            self.assertNotIn("| b |", text)
            self.assertNotIn("| c |", text)


class Comparisons(unittest.TestCase):
    def test_layouts(self):
        self.assertEqual(placement.compare_layouts([10, 11], [12, 13])[2], "slower in every layout")
        self.assertEqual(placement.compare_layouts([10, 11], [8, 9])[2], "faster in every layout")
        low, high, verdict = placement.compare_layouts([10, 12], [11, 13])
        self.assertEqual(verdict, "placement")
        self.assertAlmostEqual(low, 11 / 12)
        self.assertAlmostEqual(high, 13 / 10)

    def test_percentile(self):
        values = list(range(1, 102))  # 1 to 101
        self.assertEqual(fuzzed.percentile(values, 0.05), 6)
        self.assertEqual(fuzzed.percentile(values, 0.5), statistics.median(values))
        self.assertEqual(fuzzed.percentile(values, 1), 101)
        self.assertEqual(fuzzed.percentile([3], 0.95), 3)


if __name__ == "__main__":
    unittest.main()
