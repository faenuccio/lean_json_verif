"""`bench.py affected`: which drivers a change selects, and why (`suite/affected.py`)."""

import contextlib
import io
import json
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest import mock

from suite import affected
from suite.affected import entries, everything, latest, representatives, select
from suite.build import INCLUDES
from suite.common import LATER, steps


def keys(*paths, base=None):
    return set(select(list(paths), base).keys)


class Rules(unittest.TestCase):
    def test_a_driver_selects_itself(self):
        self.assertEqual(keys("bench/drivers/cpp/yyjson.cpp"), {"cpp:yyjson"})
        self.assertEqual(keys("bench/drivers/rust/src/main.rs"), {"rust"})
        self.assertEqual(keys("bench/drivers/python/driver.py"), {"python"})
        self.assertEqual(keys("bench/drivers/ocaml/stubs.c"), {"yojson"})
        self.assertEqual(keys("bench/drivers/node/driver.mjs"), {"node"})
        self.assertEqual(keys("bench/drivers/java/Driver.java"), {"jackson"})

    def test_shared_files_of_a_language(self):
        self.assertEqual(keys("bench/drivers/cpp/harness.hpp"), {f"cpp:{name}" for name in INCLUDES})

    def test_lean(self):
        self.assertEqual(keys("bench/drivers/lean/core/Adapter.lean"), {"current"})
        everyone = {f"step:{name}" for name in representatives()} | {"current"}
        self.assertEqual(keys("bench/drivers/lean/Harness.lean"), everyone)
        v2 = keys("bench/drivers/lean/v2/Adapter.lean")
        self.assertTrue(v2 and all(next(s for s in steps() if f"step:{s.name}" == key).adapter == "v2" for key in v2))
        self.assertIn("current", keys("bench/drivers/lean/strict/Adapter.lean"))
        self.assertEqual(keys("json_lib/JsonLib.lean"), {"current"})

    def test_representatives_cover_every_adapter_and_toolchain(self):
        chosen = {step.name: step for step in steps() if step.name in representatives()}
        self.assertEqual({step.adapter for step in chosen.values()}, {step.adapter for step in steps()})
        self.assertIn(steps()[-1].name, chosen)
        self.assertLess(len(chosen), len({step.name for step in steps()}))

    def test_nothing(self):
        self.assertEqual(keys("bench/README.md", "bench/results/x/report.md", "bench/speed.png", "bench/tests/test_run.py",
                              "bench/passes.toml", "bench/stream/Main.lean", "docs/index.md", "bench/drivers/README.md"), set())  # fmt: skip

    def test_suite_code(self):
        shared = keys("bench/suite/preflight.py")
        self.assertLessEqual({f"cpp:{name}" for name in INCLUDES} | {"rust", "python", "current"} | set(LATER), shared)
        self.assertLessEqual({f"step:{name}" for name in latest()}, shared)
        self.assertEqual(keys("bench/suite/common.py"), shared)  # imported by preflight
        # The tiny run of every job goes through measure.py and process.py, which hold the stacks of Lean and OCaml.
        for module in ("measure", "process", "machine", "counters", "__init__"):
            self.assertEqual(keys(f"bench/suite/{module}.py"), shared, module)
        self.assertEqual(keys("bench/suite/speed.py"), set())  # only charts: bench.py test covers it
        self.assertEqual(keys("bench/suite/memory.py"), set())
        self.assertEqual(keys("bench/somewhere-new.txt"), shared, "unknown files count as code of the suite")
        self.assertEqual(keys(".github/workflows/bench.yml"), shared)

    def test_pins(self):
        with tempfile.TemporaryDirectory():
            base = "HEAD"  # sources.toml as committed against itself: nothing changed
            self.assertEqual(keys("bench/sources.toml", base=base), set())
            self.assertEqual(keys("bench/steps.toml", base=base), set())
        changed = {("libraries", "yyjson"), ("python", None), ("later", "node"), ("data", "nativejson")}
        with mock.patch.object(affected, "table_changes", lambda path, base: changed):
            self.assertEqual(keys("bench/sources.toml", base="x"), {f"cpp:{name}" for name in INCLUDES} | {"python", "node"})
        with mock.patch.object(affected, "table_changes", lambda path, base: {("step", "usual-runs-lean")}):
            self.assertEqual(keys("bench/steps.toml", base="x"), {"step:usual-runs", "step:usual-runs-lean"})
        with mock.patch.object(affected, "table_changes", lambda path, base: None):
            self.assertIn("rust", keys("bench/steps.toml", base="x"))


class Jobs(unittest.TestCase):
    def test_everything(self):
        jobs = entries(everything())
        ids = [job.id for job in jobs]
        self.assertEqual(ids[:7], ["cpp", "rust", "python", "yojson", "node", "jackson", "current"])
        for job in jobs:
            for check in job.checks:
                self.assertGreaterEqual(len(check), 2, "check compares at least two drivers")
                self.assertIn("python", check + ["python"] if job.id == "python" else check)
        matrix = affected.matrix(everything(), macos=True)
        mac = {job["id"] for job in matrix if job["os"] == "macos-latest"}
        self.assertEqual(mac, {"cpp", "rust", "python", "current", f"step-{latest()[0]}"})

    def test_twins_share_a_job(self):
        jobs = entries(select(["bench/drivers/lean/new/Adapter.lean"]))
        pair = next(job for job in jobs if job.id == f"step-{latest()[0]}")
        self.assertEqual(pair.checks, [latest() + ["lean-core", "python"]])

    def test_output(self):
        with tempfile.TemporaryDirectory() as place:
            output = Path(place) / "out"
            arguments = Namespace(all=False, base="HEAD", push=False, github_output=str(output))
            with contextlib.redirect_stdout(io.StringIO()) as printed:
                affected.affected(arguments)
            self.assertIn("No driver is affected", printed.getvalue())
            lines = dict(line.split("=", 1) for line in output.read_text().splitlines())
            self.assertEqual(json.loads(lines["matrix"]), {"include": []})
            self.assertEqual(lines["any"], "false")


if __name__ == "__main__":
    unittest.main()
