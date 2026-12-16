#!/usr/bin/env python3
"""The benchmark suite: fetch, build, run, report. See README.md."""

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("fetch", help="download the pinned libraries and data files")
    build = commands.add_parser("build", help="build all drivers, or only our library at the steps named")
    build.add_argument("steps", nargs="*")
    commands.add_parser("list", help="list the points, adversarial series, tasks, libraries and steps")
    commands.add_parser("features", help="test what each library does and does not do")
    run = commands.add_parser("run", help="measure, and write results/NAME/results.jsonl.gz and report.md")
    run.add_argument("--final", action="store_true", help="for publication: needs a quiet machine, see README.md")
    run.add_argument("--turbo", action="store_true", help="with --final: allow turbo, and say so in the results")
    run.add_argument("--name", help="directory of the results (default: the kind of run and the date)")
    run.add_argument("--replace", action="store_true", help="write over the results of an earlier run of this name")
    run.add_argument("--points", nargs="+", metavar="P", help="points, groups or series; patterns such as 'size_*'")
    run.add_argument("--tasks", nargs="+", metavar="T", help="tasks (patterns)")
    run.add_argument("--libraries", nargs="+", metavar="L", help="libraries (patterns); ours are 'ours:STEP'")
    run.add_argument("--rounds", type=int, help="processes for each measurement")
    run.add_argument("--samples", type=int, help="samples in each process")
    run.add_argument("--repeats", type=int, help="how often a disturbed process is measured again")
    run.add_argument("--seconds", type=int, help="time limit of a process")
    run.add_argument("--memory-gb", type=float, help="memory limit of a process (default 4)")
    run.add_argument("--cpu", type=int, help="the processor to measure on (default: an idle fast core)")
    report = commands.add_parser("report", help="write the report and the charts of a run again")
    report.add_argument("run", type=Path, help="the directory of the results")
    arguments = parser.parse_args()
    if arguments.command not in ("list", "report"):
        from suite.common import lock

        locked = lock()  # noqa: F841 (held until the end)

    if arguments.command == "fetch":
        from suite.fetch import fetch

        fetch()
    elif arguments.command == "build":
        from suite.build import build

        build(arguments.steps)
    elif arguments.command == "list":
        from suite.report import overview

        print(overview())
    elif arguments.command == "features":
        from suite.features import features

        features()
    elif arguments.command == "run":
        from suite.measure import run
        from suite.report import report

        report(run(arguments))
    else:
        from suite.report import charts, report

        report(arguments.run)
        charts(arguments.run)


if __name__ == "__main__":
    main()
