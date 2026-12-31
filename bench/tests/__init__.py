"""The tests of the suite itself: they check the setup of the benchmarks, not the speed of anything.

`bench.py test` runs them all, `bench.py test test_config test_check` only some modules;
`python -m unittest discover -s bench/tests -t bench` does the same. They need nothing but the standard library: no driver is
built. What needs more says so and is skipped: the tiny run needs a driver that is built (by default the pinned Python,
`bench.py fetch`), the charts need uv, and `pass --dry-run` as a command needs Linux.

* `test_config`: steps.toml, passes.toml and sources.toml are valid, and `bench.py list` works.
* `test_statistics`: medians, spreads, ratios, growth, drift, the rules for disturbed processes and their repetition, against
  known answers.
* `test_check`: how results are compared (`check.py`), and the agreement rules of `bench.py check` on fake drivers.
* `test_reporting`: report, merge and speed on the small stored results in `fixtures/`.
* `test_run`: a tiny real run, one process for each library named in `BENCH_TEST_RUN`, and the fields of its results.
* `test_affected`: which drivers a change selects for the workflow, and why (`suite/affected.py`).
"""

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def run_tests(modules=(), quiet=False):
    """Run the tests, all or those of the modules named; the exit code."""
    loader = unittest.TestLoader()
    if modules:
        suite = loader.loadTestsFromNames([f"tests.{name.removesuffix('.py')}" for name in modules])
    else:
        suite = loader.discover(str(HERE), top_level_dir=str(HERE.parent))
    result = unittest.TextTestRunner(stream=sys.stdout, verbosity=1 if quiet else 2).run(suite)
    return 0 if result.wasSuccessful() else 1
