#!/usr/bin/env python3
"""The benchmark suite: fetch, build, run, report. See README.md."""

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True


def make_parser():
    """The commands and their options; `tests/` parses with it too."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    fetch = commands.add_parser("fetch", help="download the pinned libraries and data files")
    fetch.add_argument("later", nargs="*", metavar="LIBRARY", help="only for these: yojson, node, jackson (see README.md)")
    build = commands.add_parser("build", help="build all drivers, or only our library at the steps named")
    build.add_argument("steps", nargs="*", help="steps of our library, `libraries` (the others, and Lean core), or yojson, node, jackson (see README.md)")
    build.add_argument("--pass", dest="pass_number", type=int, metavar="N", help="also everything that pass N of passes.toml measures")
    commands.add_parser("list", help="list the points, adversarial series, tasks, libraries and steps")
    check = commands.add_parser("check", help="before a run, on any system: each driver once on small points; the results must agree")
    check.add_argument("names", nargs="*", metavar="NAME", help="steps of our library (all their modes), or libraries such as ours:STEP-MODE, "
                       "lean-core or serde (default: the last two steps of steps.toml)")  # fmt: skip
    check.add_argument("--points", nargs="+", metavar="P", help="points (patterns; default: a few small ones of every kind, see README.md)")
    check.add_argument("--tasks", nargs="+", metavar="T", help="tasks (patterns; default: all that each point has)")
    check.add_argument("--no-build", action="store_true", help="use the drivers as they are built; stop if one is missing or out of date")
    check.add_argument("--self-test", action="store_true", help="build and run nothing: show on fake drivers that check refuses the cases planted in suite/selfcheck.py")
    features = commands.add_parser("features", help="test what each library does and does not do")
    features.add_argument("libraries", nargs="*", metavar="LIBRARY", help="only these, and print the table (such as yojson node jackson)")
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
    memory = commands.add_parser("memory", help="measure the memory of every task, and write results/NAME/memory.md")
    memory.add_argument("--name", required=True, help="directory of the results")
    memory.add_argument("--replace", action="store_true", help="write over an earlier run of this name")
    memory.add_argument("--steps", nargs="+", help="of our library (default: baseline and new)")
    memory.add_argument("--parallel", type=int, default=3, help="how many processes at a time")
    cores = commands.add_parser("cores", help="measure with 1, 2, 4 and 8 cores, and write results/NAME/cores.md")
    cores.add_argument("--name", required=True, help="directory of the results")
    cores.add_argument("--replace", action="store_true", help="write over an earlier run of this name")
    cores.add_argument("--steps", nargs="+", help="of our library (default: baseline and new)")
    cores.add_argument("--libraries", nargs="+", metavar="L", help="libraries (patterns)")
    cores.add_argument("--ways", nargs="+", choices=["own", "shared", "lines"])
    cores.add_argument("--tasks", nargs="+", choices=["read", "read-use", "use", "write"])
    cores.add_argument("--add", action="store_true", help="add to an earlier run of this name; with --replace, also measure again what it has")
    cores.add_argument("--rounds", type=int, default=3, help="processes for each measurement")
    cores.add_argument("--milliseconds", type=int, default=150, help="least duration")
    merge = commands.add_parser("merge", help="join runs of different points into results/NAME, and write the report")
    merge.add_argument("--name", required=True, help="directory of the results")
    merge.add_argument("--replace", action="store_true", help="write over an earlier run of this name")
    merge.add_argument("--other-kernel", action="store_true", help="allow parts measured under another kernel, after a step measured again under both has shown no difference; the kernels are listed in the results")
    merge.add_argument("parts", nargs="+", help="names of the runs; they are kept")
    report = commands.add_parser("report", help="write the report and the charts of a run again")
    report.add_argument("run", type=Path, help="the directory of the results")
    speed = commands.add_parser("speed", help="draw speed.png and speed.gif: our library at every step, beside four others")
    speed.add_argument("runs", nargs="*", type=Path, help="directories of results (default: all results/speed-*)")
    speed.add_argument("--steps", nargs="+", metavar="STEP", help="draw only these steps of steps.toml, in its order (default: all, which must all be measured)")
    speed.add_argument("--to", type=Path, help="the directory for the four files (default: this one)")
    passing = commands.add_parser("pass", help="a final run in passes of chunks, see passes.toml and README.md")
    passing.add_argument("number", type=int, help="the pass, as in passes.toml")
    passing.add_argument("--final", action="store_true", help="a final run (the machine prepared by final-on.sh); without it a rough one")
    passing.add_argument("--prefix", default="final", help="the results are in results/PREFIX-NUMBER-CHUNK, joined in results/PREFIX-NUMBER (default final)")
    passing.add_argument("--only", nargs="+", metavar="CHUNK", help="only these chunks, such as latest or direct-tree")
    passing.add_argument("--again", action="store_true", help="measure the chunks that are finished again")
    passing.add_argument("--points", nargs="+", metavar="P", help="other points than those of the pass: only for trials")
    passing.add_argument("--rounds", type=int, help="processes for each measurement, other than those of the pass: only for trials")
    passing.add_argument("--cpu", type=int, help="the processor to measure on (default: that of the finished chunks, or an idle fast core)")
    passing.add_argument("--no-limit", action="store_true", help="without the limit of 6 GB for the memory of each run (systemd-run)")
    passing.add_argument("--dry-run", action="store_true", help="only print the commands")
    fuzz = commands.add_parser("fuzzed", help="experimental: two builds of our library on random documents, see README.md")
    fuzz.add_argument("base", nargs="?", help="a revision of this repository: the build compared with; REVISION:pure builds it all in Lean, without the routines in C")
    fuzz.add_argument("new", nargs="?", help="a revision of this repository: the build measured against BASE")
    fuzz.add_argument("--draws", type=int, default=150, help="documents (default 150); 0 only builds")
    fuzz.add_argument("--seed", type=int, help="of the whole run, to repeat one (default: a new one, printed)")
    fuzz.add_argument("--tasks", nargs="+", choices=["Doc.parse", "tree", "write", "typed"])
    fuzz.add_argument("--samples", type=int, default=5, help="samples in each process (default 5)")
    fuzz.add_argument("--microseconds", type=int, default=2000, help="least duration of a sample (default 2000)")
    fuzz.add_argument("--worst", type=int, default=3, help="worst documents of each task measured again (default 3)")
    fuzz.add_argument("--repeats", type=int, default=5, help="how often they are measured again (default 5)")
    fuzz.add_argument("--adapter", default="new", help="the directory in drivers/lean/ that fits both builds (default new)")
    fuzz.add_argument("--cpu", type=int, help="the processor to measure on (default: an idle fast core)")
    fuzz.add_argument("--documents", nargs="+", type=int, metavar="SEED", help="measure these documents in place of random ones")
    fuzz.add_argument("--document", nargs=2, metavar=("SEED", "FILE"), help="only write the document of this seed to FILE")
    place = commands.add_parser("placement", help="whether a difference survives moving the code of our library, see README.md")
    place.add_argument("revisions", nargs="+", help="one or two revisions of this repository (REVISION:pure: all in Lean, without the routines in C); with two, the second against the first")
    place.add_argument("--points", nargs="+", metavar="P", help="points of the suite to measure on")
    place.add_argument("--files", nargs="+", metavar="FILE", help="other files to measure on")
    place.add_argument("--schema", help="the type of the files for typed tasks")
    place.add_argument("--tasks", nargs="+", default=["read", "write"], help="tasks of the driver (default: read write)")
    place.add_argument("--mode", default="tree", choices=["tree", "document"], help="mode of our library (default tree)")
    place.add_argument("--shifts", nargs="+", type=int, default=[16, 32, 48], help="bytes of padding in front of the library, besides none (default 16 32 48)")
    place.add_argument("--within", nargs="*", metavar="MODULE", help="modules (such as JsonLib.Names) to pad in front of inside the library "
                       "(default: those changed between the two revisions; none with one revision; give no module for none)")  # fmt: skip
    place.add_argument("--within-shifts", nargs="*", type=int, default=[1040, 2096, 3632], metavar="N",
                       help="bytes of padding in front of those modules, one layout each (default 1040 2096 3632; give none for none)")  # fmt: skip
    place.add_argument("--pointer", default="-", help="the pointer argument of the driver, for read-with such as /names=reject")
    place.add_argument("--rounds", type=int, default=3, help="processes for each layout (default 3)")
    place.add_argument("--samples", type=int, default=5, help="samples in each process (default 5)")
    place.add_argument("--microseconds", type=int, default=4000, help="least duration of a sample (default 4000)")
    place.add_argument("--adapter", default="new", help="the directory in drivers/lean/, taken as each revision has it (default new)")
    place.add_argument("--cpu", type=int, help="the processor to measure on (default: an idle fast core)")
    affected = commands.add_parser("affected", help="for the workflow: the drivers that a change can break, to build and check (see suite/affected.py)")
    affected.add_argument("--base", metavar="REVISION", help="the files changed between this revision and HEAD")
    affected.add_argument("--push", action="store_true", help="with --base, on master: everything if any driver is affected")
    affected.add_argument("--all", action="store_true", help="every driver, on Linux and on macOS")
    affected.add_argument("--github-output", metavar="FILE", help="also write the jobs for a matrix of GitHub Actions to FILE")
    test = commands.add_parser("test", help="the tests of the suite itself, in tests/: builds nothing, measures nothing that counts (see README.md)")
    test.add_argument("modules", nargs="*", metavar="MODULE", help="only these modules of tests/, such as test_run (default: all)")
    test.add_argument("--quiet", action="store_true", help="print only failures and the summary")
    return parser


def main():
    arguments = make_parser().parse_args()
    linux_only(arguments)
    # `test` holds the lock too: its tiny run uses cache/tmp and the generated points, as a run does.
    if arguments.command not in ("list", "report", "speed", "pass", "affected"):
        from suite.common import lock

        locked = lock()  # noqa: F841 (held until the end)

    if arguments.command == "test":
        from tests import run_tests

        raise SystemExit(run_tests(arguments.modules, arguments.quiet))
    elif arguments.command == "affected":
        from suite.affected import affected

        affected(arguments)
    elif arguments.command == "fetch":
        from suite.fetch import fetch

        fetch(arguments.later)
    elif arguments.command == "build":
        from suite.build import build

        names = arguments.steps
        if arguments.pass_number is not None:
            from suite.passes import needs

            names = list(dict.fromkeys([*names, *needs(arguments.pass_number)]))
            print("building", " ".join(names), flush=True)
        build(names)
    elif arguments.command == "check":
        if arguments.self_test:
            from suite.selfcheck import self_test

            self_test()
        else:
            from suite.preflight import check

            check(arguments)
    elif arguments.command == "list":
        from suite.report import overview

        print(overview())
    elif arguments.command == "features":
        from suite.features import features

        features(arguments.libraries)
    elif arguments.command == "memory":
        from suite.memory import memory

        memory(arguments)
    elif arguments.command == "cores":
        from suite.cores import cores

        cores(arguments)
    elif arguments.command == "merge":
        from suite.measure import merge
        from suite.report import report

        report(merge(arguments.name, arguments.parts, arguments.replace, arguments.other_kernel))
    elif arguments.command == "run":
        from suite.measure import run
        from suite.report import report

        report(run(arguments))
    elif arguments.command == "fuzzed":
        from suite.fuzzed import fuzzed

        fuzzed(arguments)
    elif arguments.command == "placement":
        from suite.placement import placement

        placement(arguments)
    elif arguments.command == "speed":
        from suite.report import speed

        speed(arguments.runs, arguments.steps, arguments.to)
    elif arguments.command == "pass":
        from suite.passes import passes

        passes(arguments)
    else:
        from suite.report import charts, report

        report(arguments.run)
        charts(arguments.run)


def linux_only(arguments):
    """Precise measurement needs Linux: stop at once elsewhere, with the reason, before anything is built or measured."""
    from suite.common import needs_linux

    reasons = {
        "memory": "memory reads the memory of each process from /proc/self/status and /proc/self/clear_refs",
        "cores": "cores pins each thread to a core of its own",
        "placement": "placement measures on one pinned core",
        "fuzzed": "fuzzed measures on one pinned core",
        "pass": "pass measures every chunk on the same pinned core",
    }
    if arguments.command in reasons:
        needs_linux(reasons[arguments.command])
    if arguments.command == "run" and arguments.final:
        needs_linux("run --final measures on a pinned core, at a fixed frequency, and reads its load and temperature")
    if arguments.command == "run" and arguments.cpu is not None:
        needs_linux("run --cpu pins the measured processes to a processor")


if __name__ == "__main__":
    main()
