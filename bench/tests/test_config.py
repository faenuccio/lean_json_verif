"""steps.toml, passes.toml and sources.toml are valid, `bench.py pass --dry-run` works for every pass, and `bench.py list` works."""

import contextlib
import io
import re
import subprocess
import sys
import tomllib
import unittest
from argparse import Namespace
from unittest import mock

from suite import passes
from suite.common import BENCH, CURRENT, DRIVERS, LATER, LINUX, REFERENCES, REPOSITORY, load, steps
from suite.measure import chosen
from suite.points import POINTS, SERIES, TASKS

STEP_KEYS = {"commit", "name", "title", "directory", "package", "adapter", "pure", "modes"}
STEP_REQUIRED = {"commit", "name", "directory", "package", "adapter"}
MODES = {"tree", "document"}  # those that the adapters know (drivers/lean/*/Adapter.lean)
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


def git(*arguments, **options):
    return subprocess.run(["git", "-C", str(REPOSITORY), *arguments], capture_output=True, text=True, **options)


def shallow():
    return git("rev-parse", "--is-shallow-repository").stdout.strip() == "true"


class Steps(unittest.TestCase):
    """Every step of steps.toml names a commit of the history, and its options are valid."""

    @classmethod
    def setUpClass(cls):
        cls.entries = load("steps.toml")["step"]

    def test_options(self):
        names = set()
        for entry in self.entries:
            with self.subTest(step=entry.get("name")):
                self.assertLessEqual(STEP_REQUIRED, entry.keys(), "missing options")
                self.assertLessEqual(entry.keys(), STEP_KEYS, "unknown options")
                self.assertNotIn(entry["name"], names, "two steps of this name")
                names.add(entry["name"])
                self.assertRegex(entry["name"], r"^[a-z0-9][a-z0-9-]*$")
                self.assertNotIn(entry["name"], [*REFERENCES, *LATER, *CURRENT, "libraries"], "a name that `check` and `build` give another meaning")
                self.assertTrue((DRIVERS / "lean" / entry["adapter"] / "Adapter.lean").is_file(), f"no adapter drivers/lean/{entry['adapter']}")
                self.assertIsInstance(entry.get("pure", False), bool)
                self.assertIsInstance(entry.get("title", ""), str)
                modes = entry.get("modes", [])
                self.assertIsInstance(modes, list)
                self.assertLessEqual(set(modes), MODES, "unknown modes")
                self.assertEqual(len(modes), len(set(modes)))
                # `commit = "."` takes the files of the checkout: for trying out a change, not for steps.toml as committed.
                self.assertNotEqual(entry["commit"], ".", "a step of the files as they are now, not of a commit")

    def test_the_suite_reads_them(self):
        found = steps()
        self.assertEqual(len({step.name for step in found}), len(self.entries))
        self.assertEqual(len({step.library for step in found}), len(found), "two steps or modes with the same name")

    def test_commits_are_in_the_history(self):
        if shallow():
            self.skipTest("the checkout is shallow: the history is needed (in a workflow, `fetch-depth: 0`)")
        for entry in self.entries:
            with self.subTest(step=entry["name"], commit=entry["commit"]):
                found = git("rev-parse", "--verify", "--quiet", f"{entry['commit']}^{{commit}}")
                self.assertEqual(found.returncode, 0, "no such commit")
                commit = found.stdout.strip()
                # A commit of the branch, so that everybody who has the repository has it.
                self.assertEqual(git("merge-base", "--is-ancestor", commit, "HEAD").returncode, 0, "not in the history of HEAD")
                place = entry["directory"]
                # What `build` takes from the commit: the library, its toolchain, its lakefile and its main module.
                files = [f"{place}/lean-toolchain", f"{place}/{entry['package']}.lean"]
                for file in files:
                    self.assertEqual(git("cat-file", "-e", f"{commit}:{file}").returncode, 0, f"{file} is not in {commit[:10]}")
                lakefiles = [git("cat-file", "-e", f"{commit}:{place}/lakefile.{kind}").returncode for kind in ("lean", "toml")]
                self.assertIn(0, lakefiles, f"no lakefile in {place} at {commit[:10]}")


class Passes(unittest.TestCase):
    """Every pass of passes.toml names steps, libraries, points and tasks that exist, and `pass --dry-run` plans valid runs."""

    @classmethod
    def setUpClass(cls):
        cls.plans = load("passes.toml")["pass"]
        cls.step_names = {step.name for step in steps()}
        sys.path.insert(0, str(BENCH))
        import bench

        cls.parser = bench.make_parser()

    def test_names(self):
        self.assertTrue(self.plans)
        for number, plan in self.plans.items():
            with self.subTest(number=number):
                self.assertEqual(str(int(number)), number)
                for name in [*plan.get("latest", []), *plan["milestones"]]:
                    self.assertIn(name, self.step_names, "not a step of steps.toml")
                self.assertLessEqual(set(plan.get("libraries", [])), set(REFERENCES))
                self.assertLessEqual(set(plan.get("later", [])), set(LATER))
                self.assertGreater(plan["rounds"], 0)
                every = [plan] + ([plan["closing"]] if "closing" in plan else [])
                for part in every:
                    self.assertLessEqual(set(part["tasks"]), set(TASKS))
                    for pattern in part["points"]:
                        matched = [p.name for p in POINTS if chosen([p.name, p.group], [pattern])] + chosen([s.name for s in SERIES], [pattern])
                        self.assertTrue(matched, f"the point {pattern} matches nothing")
                self.assertLessEqual(set(plan["closing"]["libraries"]) if "closing" in plan else set(), set(REFERENCES))
                # A step with modes is measured in one chunk for each, on the tasks that its mode has.
                for name in plan["milestones"]:
                    for step in [step for step in steps() if step.name == name and step.mode]:
                        self.assertIn(step.mode, plan.get("modes", {}), f"{name} has the mode {step.mode}, the pass has no tasks for it")
                for tasks in plan.get("modes", {}).values():
                    self.assertLessEqual(set(tasks), set(plan["tasks"]))

    def test_needs(self):
        for number in self.plans:
            with self.subTest(number=number):
                for name in passes.needs(int(number)):
                    self.assertTrue(name in self.step_names or name in LATER or name == "libraries", name)

    def test_dry_run(self):
        """The commands that `pass N --dry-run` prints, for a prefix that has no results, parse and name what exists."""
        libraries = [step.library for step in steps()] + list(REFERENCES)
        for number in self.plans:
            with self.subTest(number=number):
                arguments = Namespace(
                    number=int(number), final=True, prefix="test-dry-run", only=None, again=False, points=None, rounds=None, cpu=0,
                    no_limit=True, dry_run=True,
                )  # fmt: skip
                printed = io.StringIO()
                with mock.patch.object(passes.machine, "choose_cpu", lambda: 0), contextlib.redirect_stdout(printed):
                    passes.passes(arguments)
                commands = [line.split()[2:] for line in printed.getvalue().splitlines() if line.startswith("$ bench/bench.py ")]
                plan, chunks = passes.chunks(int(number))
                runs = [command for command in commands if command[0] == "run"]
                self.assertEqual(len(runs), len(chunks) + ("closing" in plan))
                self.assertEqual([command[0] for command in commands[len(runs) :]], ["merge", "speed"])
                for command in commands:
                    parsed = self.parser.parse_args(command)
                    if parsed.command == "run":
                        self.assertTrue(parsed.final and parsed.cpu == 0 and parsed.rounds == plan["rounds"])
                        for pattern in parsed.libraries:
                            self.assertTrue(chosen(libraries, [pattern]) or pattern in LATER, f"{pattern} is no library")

    @unittest.skipUnless(LINUX, "`bench.py pass` stops at once elsewhere than on Linux (its in-process plan is tested above)")
    def test_dry_run_command(self):
        for number in self.plans:
            with self.subTest(number=number):
                command = [sys.executable, BENCH / "bench.py", "pass", number, "--dry-run", "--prefix", "test-dry-run", "--cpu", "0", "--no-limit"]
                done = subprocess.run(command, capture_output=True, text=True, timeout=120)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertIn("$ bench/bench.py run", done.stdout)


class Sources(unittest.TestCase):
    """Everything downloaded is pinned by a hash: a git commit or a SHA-256 checksum."""

    def test_every_download_has_a_hash(self):
        sources = load("sources.toml")
        found = []

        def visit(table, place):
            if "url" in table:
                found.append(place)
                with self.subTest(source=place):
                    self.assertTrue(table["url"].startswith("https://"))
                    if "commit" in table:
                        self.assertRegex(table["commit"], HEX40)
                    else:
                        checksums = table.get("sha256")
                        self.assertIsNotNone(checksums, "neither a commit nor a checksum")
                        for value in checksums.values() if isinstance(checksums, dict) else [checksums]:
                            self.assertRegex(value, HEX64)
            for name, value in table.items():
                if isinstance(value, dict):
                    visit(value, f"{place}.{name}" if place else name)

        visit(sources, "")
        self.assertGreaterEqual(len(found), len(sources["libraries"]) + len(sources["data"]))
        for name, library in sources["libraries"].items():
            with self.subTest(library=name):
                self.assertIn(name, REFERENCES)
                self.assertTrue(library["paths"] and library["version"])
        # uv checks the interpreter, opam the packages of OCaml: those are pinned by version.
        self.assertRegex(sources["python"], r"^\d+\.\d+\.\d+$")
        for name, version in sources["later"]["yojson"].items():
            self.assertRegex(version, r"^\d+(\.\d+)+$", name)

    def test_rust_crates_have_checksums(self):
        with open(DRIVERS / "rust/Cargo.lock", "rb") as file:
            packages = tomllib.load(file)["package"]
        for package in packages:
            if "source" in package:
                with self.subTest(crate=package["name"]):
                    self.assertRegex(package.get("checksum", ""), HEX64)


class List(unittest.TestCase):
    def test_list(self):
        done = subprocess.run([sys.executable, BENCH / "bench.py", "list"], capture_output=True, text=True, timeout=60)
        self.assertEqual(done.returncode, 0, done.stderr)
        for name in [*(step.library for step in steps()), *REFERENCES, *LATER, *(p.name for p in POINTS), *(s.name for s in SERIES), *TASKS]:
            self.assertIn(name, done.stdout)


if __name__ == "__main__":
    unittest.main()
