"""`bench.py affected`: which drivers a change can break, and so which the workflow must build and check.

The workflow `.github/workflows/bench.yml` checks the setup of the benchmarks, not their speed: that every driver still builds, runs and
gives the same results as the others (`bench.py check`). Building every driver for every change would take long, so on a pull request
only those that the changed files can affect are checked. A file affects:

* a driver in C or C++, Rust, Python, OCaml, JavaScript or Java: its own driver, or all of its language if the file is shared there
  (`harness.hpp`, `schema.hpp`);
* a file of `drivers/lean/`: the steps of our library whose adapter it is; the files shared by all adapters (the harness, `Main.lean`, the
  lakefile, `native.c`) affect one step of each adapter and toolchain (`representatives`), and the library in this checkout;
* an entry of `sources.toml`: the library that it pins; `steps.toml`: the steps that are new or changed;
* `json_lib/`: our library as it is in this checkout, in both builds (`current`, `current-lean`), checked beside Lean core;
* the code of the suite that every job runs (`check`, `fetch`, and the tiny run through `measure.py` and `process.py`, which hold settings
  of each language such as the stacks of Lean and OCaml; found by following their imports), `suite/__init__.py`, `bench.py` and the
  workflow: every language, and of ours the latest step in both builds and the library in this checkout;
* the rest of the suite (reports, charts, passes, the other measuring commands) is covered by `bench.py test`, which runs on every change,
  and the documentation, the results and the other directories of `bench/` (`con-leche/`, `stream/`, `floors/`, `scripts/`) affect no driver.

A file in `bench/` that none of these rules knows counts as code of the suite, to be safe. Weekly, on a push to master that affects a
driver, and on demand everything is checked (`--all`): every driver, one step of each adapter and toolchain, on Linux; on macOS the
drivers that build there (see "Linux and elsewhere" in README.md).
"""

import ast
import functools
import hashlib
import json
import subprocess
import tomllib
from dataclasses import dataclass, field

from .build import INCLUDES
from .common import BENCH, LATER, REFERENCES, REPOSITORY, steps

UBUNTU, MACOS = "ubuntu-latest", "macos-latest"
LATER_DIRECTORIES = {"ocaml": "yojson", "node": "node", "java": "jackson"}
SHARED_LEAN = ("Harness.lean", "Main.lean", "lakefile.toml", "native.c")
# What is in bench/ but is no part of the drivers or of the code that checks them.
NOT_DRIVERS = ("bench/results/", "bench/con-leche/", "bench/stream/", "bench/floors/", "bench/scripts/", "bench/tests/")
DOCUMENTS = (".md", ".png", ".gif", ".svg")
# The drivers checked beside those of another language: Python's is the independent reference, and yyjson and simdjson read typed data of
# every schema, which Python's does not; two of them, so that no typed task is left to one driver alone, which `check` refuses (a digest
# compared with nothing).
BESIDE = ["python", "yyjson", "simdjson"]
LANGUAGES = {
    "rust": ["serde", "serde-roundtrip", "serde-exact"],
    "python": ["python", "python-exact"],
}


def git(*arguments):
    return subprocess.run(["git", "-C", str(REPOSITORY), *arguments], capture_output=True, text=True)


def modes_of(driver):
    """The libraries that a driver in C or C++ measures: one for each of its modes."""
    return [library for library, name in REFERENCES.items() if name == driver]


def suite_modules():
    """The modules of the suite that every job of the workflow runs: `check` (`preflight.py`), `fetch` and the tiny run (`measure.py`),
    and those that they import, and so on."""
    found, todo = set(), ["preflight", "fetch", "measure", "__init__"]
    while todo:
        name = todo.pop()
        if name in found:
            continue
        found.add(name)
        tree = ast.parse((BENCH / "suite" / f"{name}.py").read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom) and node.level == 1:
                todo += [node.module] if node.module else [alias.name for alias in node.names]
    return found


def toolchain(step):
    """The toolchain of a step, from its commit; None without the history."""
    return toolchain_at(step.commit, step.directory_in_repository)


@functools.cache
def toolchain_at(commit, directory):
    found = git("show", f"{commit}:{directory}/lean-toolchain")
    return found.stdout.strip() if found.returncode == 0 else None


def twins(names):
    """The names, with each step of the same commit as one of them (one commit built in two ways)."""
    every = {step.name: step for step in steps()}
    commits = {every[name].commit for name in names if name in every}
    return [name for name in every if name in names or every[name].commit in commits]


def representatives(adapter=None):
    """One step for each toolchain, adapter and place of the library (the last in steps.toml), with its twin: every way in which the
    Lean harness is compiled and the adapter is used. Only those of `adapter`, if one is given."""
    last = {}
    for step in {step.name: step for step in steps()}.values():
        if adapter is None or step.adapter == adapter:
            last[(toolchain(step), step.adapter, step.directory_in_repository, step.package)] = step.name
    return twins(list(last.values()))


def latest():
    """The last step of steps.toml, with its twin."""
    return twins([steps()[-1].name])


def table_changes(path, base):
    """For a TOML file: the names of the entries that differ between `base` and the checkout, as (table, name), or None if the file at
    `base` cannot be read."""
    before = git("show", f"{base}:{path}")
    if before.returncode != 0:
        return None
    old, new = tomllib.loads(before.stdout), tomllib.loads((REPOSITORY / path).read_text())
    if path.endswith("steps.toml"):
        old_steps = {step["name"]: step for step in old.get("step", [])}
        return {("step", step["name"]) for step in new["step"] if old_steps.get(step["name"]) != step}
    found = set()
    for table in set(old) | set(new):
        if isinstance(old.get(table), dict) or isinstance(new.get(table), dict):
            before, after = old.get(table, {}), new.get(table, {})
            found |= {(table, name) for name in set(before) | set(after) if before.get(name) != after.get(name)}
        elif old.get(table) != new.get(table):
            found.add((table, None))
    return found


@dataclass
class Selection:
    """The drivers selected, each with the reasons."""

    keys: dict = field(default_factory=dict)  # key: [reasons]; keys are `cpp:NAME`, `rust`, `python`, a library of LATER, `step:NAME`, `current`
    shared: list = field(default_factory=list)  # reasons for which every language is checked

    def add(self, keys, reason):
        for key in keys:
            self.keys.setdefault(key, [])
            if reason not in self.keys[key]:
                self.keys[key].append(reason)

    def add_shared(self, reason):
        if reason not in self.shared:
            self.shared.append(reason)
        self.add(every_language() + [f"step:{name}" for name in latest()], reason)


def every_language():
    return [f"cpp:{name}" for name in INCLUDES] + list(LANGUAGES) + list(LATER) + ["current"]


def select(paths, base=None):
    """The drivers that a change of these files (relative to the repository) can affect."""
    chosen = Selection()
    module_names = None
    for path in paths:
        if path.startswith("json_lib/"):
            chosen.add(["current"], "json_lib/ changed")
        elif path == ".github/workflows/bench.yml":
            chosen.add_shared(f"{path}: the workflow itself")
        elif not path.startswith("bench/"):
            continue
        elif path.startswith(NOT_DRIVERS) or path.endswith(DOCUMENTS) or path == "bench/.gitignore" or path == "bench/passes.toml":
            continue  # bench.py test covers the tests and passes.toml
        elif path.startswith("bench/drivers/cpp/"):
            name = path.rsplit("/", 1)[1].removesuffix(".cpp")
            if name in INCLUDES:
                chosen.add([f"cpp:{name}"], f"{path}: its driver")
            else:
                chosen.add([f"cpp:{name}" for name in INCLUDES], f"{path}: shared by the drivers in C and C++")
        elif path.startswith("bench/drivers/rust/"):
            chosen.add(["rust"], f"{path}: the driver of serde_json")
        elif path.startswith("bench/drivers/python/"):
            chosen.add(["python"], f"{path}: the driver of Python")
        elif path.startswith("bench/drivers/") and path.split("/")[2] in LATER_DIRECTORIES:
            chosen.add([LATER_DIRECTORIES[path.split("/")[2]]], f"{path}: its driver")
        elif path.startswith("bench/drivers/lean/"):
            part = path.split("/")[3]
            if part in SHARED_LEAN:
                reason = f"{path}: shared by every Lean driver, so one step of each adapter and toolchain"
                chosen.add([f"step:{name}" for name in representatives()] + ["current"], reason)
            elif part == "core":
                chosen.add(["current"], f"{path}: the adapter of Lean core")
            elif (BENCH / "drivers/lean" / part).is_dir() or part in {step.adapter for step in steps()}:
                reason = f"{path}: the adapter {part}, so one step of each toolchain that uses it"
                chosen.add([f"step:{name}" for name in representatives(part)] + (["current"] if part == "strict" else []), reason)
            else:
                chosen.add_shared(f"{path}: in drivers/lean/, not known to these rules")
        elif path in ("bench/sources.toml", "bench/steps.toml"):
            changes = table_changes(path, base) if base else None
            if changes is None:
                chosen.add_shared(f"{path}: no earlier version to compare with")
                continue
            for table, name in sorted(changes, key=str):
                if table == "step":
                    if name in {step.name for step in steps()}:
                        chosen.add([f"step:{step}" for step in twins([name])], f"{path}: the step {name} is new or changed")
                elif table == "libraries" and name in INCLUDES:
                    chosen.add([f"cpp:{name}"], f"{path}: the pin of {name}")
                elif table == "python":
                    chosen.add(["python"], f"{path}: the pinned Python")
                elif table == "later" and name in LATER:
                    chosen.add([name], f"{path}: the pins of {name}")
                elif table == "data":
                    # The data files are downloaded and checked by `bench.py fetch`, which the C and C++ drivers need first.
                    chosen.add([f"cpp:{n}" for n in INCLUDES], f"{path}: the data files {name}, downloaded and checked by fetch")
                else:
                    chosen.add_shared(f"{path}: [{table}] {name or ''}, not known to these rules")
        elif path == "bench/bench.py":
            chosen.add_shared(f"{path}: the commands of the suite")
        elif path.startswith("bench/suite/") and path.endswith(".py"):
            module_names = module_names or suite_modules()
            if path.rsplit("/", 1)[1].removesuffix(".py") in module_names:
                chosen.add_shared(f"{path}: run by check, fetch or the tiny run, for every driver")
            # Otherwise only reports, charts and measuring use it: bench.py test covers it.
        else:
            chosen.add_shared(f"{path}: in bench/, not known to these rules")
    return chosen


def everything():
    chosen = Selection()
    reason = "everything: weekly, after a push to master that affects a driver, or on demand"
    chosen.add(every_language() + [f"step:{name}" for name in representatives()] + [f"step:{name}" for name in latest()], reason)
    return chosen


# What every build depends on beside the drivers: the flags and the commands of build.py, and the points that the checks generate.
SUITE_BUILD = ("bench/suite/build.py", "bench/suite/common.py", "bench/suite/points.py", "bench/suite/generate.py")


def files_digest(*patterns):
    """A short checksum of the files of the repository that match the patterns: part of the key of a cache of builds."""
    total = hashlib.sha256()
    for pattern in (*patterns, *SUITE_BUILD):
        for file in sorted(REPOSITORY.glob(pattern)):
            if file.is_file() and ".lake" not in file.parts:
                total.update(str(file.relative_to(REPOSITORY)).encode() + hashlib.sha256(file.read_bytes()).digest())
    return total.hexdigest()[:16]


@dataclass
class Entry:
    """One job of the workflow: what it fetches, the checks it runs, and the libraries of its tiny run."""

    id: str
    family: str  # cpp, rust, python, later, lean
    checks: list  # each a list of names for `bench.py check`
    run: list  # libraries for the tiny run (`BENCH_TEST_RUN`)
    why: list
    fetch: str = ""  # what to fetch, in turn: `default` for `bench.py fetch`, a library of LATER for `bench.py fetch LIBRARY`
    builds: str = ""  # a checksum of what its builds are made from, for the key of its cache
    linux_only: bool = False


def entries(chosen):
    """The jobs for a selection, in a fixed order."""
    keys = chosen.keys
    found = []
    cpp = [name for name in INCLUDES if f"cpp:{name}" in keys]
    if cpp:
        libraries = [library for name in cpp for library in modes_of(name)]
        why = sorted({reason for name in cpp for reason in keys[f"cpp:{name}"]})
        found.append(Entry("cpp", "cpp", [libraries + ["python"]], libraries, why, "default", files_digest("bench/drivers/cpp/*", "bench/sources.toml")))
    if "rust" in keys:
        found.append(Entry("rust", "rust", [LANGUAGES["rust"] + BESIDE], LANGUAGES["rust"], keys["rust"], "default",
                           files_digest("bench/drivers/rust/**/*", "bench/sources.toml")))  # fmt: skip
    if "python" in keys:
        found.append(Entry("python", "python", [LANGUAGES["python"] + BESIDE[1:]], LANGUAGES["python"], keys["python"], "default",
                           files_digest("bench/drivers/python/*", "bench/drivers/cpp/*", "bench/sources.toml")))  # fmt: skip
    for name, directory in [(name, d) for d, name in LATER_DIRECTORIES.items()]:
        if name in keys:
            digest = files_digest(f"bench/drivers/{directory}/*", "bench/drivers/cpp/*", "bench/sources.toml")
            found.append(Entry(name, "later", [[name, *BESIDE]], [name], keys[name], f"default {name}", digest, True))
    if "current" in keys:
        found.append(Entry("current", "lean", [["current", "current-lean", "lean-core", "python"]], ["ours:current-tree", "ours:current-lean-tree", "lean-core"],
                           keys["current"], "", files_digest("bench/drivers/lean/**/*", "json_lib/**/*")))  # fmt: skip
    every = {step.name: step for step in steps()}
    groups = {}
    for name in every:
        if f"step:{name}" in keys:
            groups.setdefault(every[name].commit, []).append(name)
    for commit, names in groups.items():
        first = every[names[0]]
        run = [f"ours:{first.name}" + ("-tree" if any(s.mode for s in steps() if s.name == first.name) else "")]
        why = sorted({reason for name in names for reason in keys[f"step:{name}"]})
        builds = files_digest("bench/drivers/lean/**/*") + "-" + commit
        # Lean core beside the step: it reads typed data, which Python's driver does not, so no typed task has one driver alone.
        found.append(Entry(f"step-{names[0]}", "lean", [names + ["lean-core", "python"]], run, why, "", builds))
    return found


def matrix(chosen, macos=False):
    """The jobs on Linux, and with `macos` also on macOS those that build there."""
    include = []
    for entry in entries(chosen):
        systems = [UBUNTU] + ([MACOS] if macos and not entry.linux_only and (entry.family != "lean" or entry.id in macos_lean(chosen)) else [])
        for system in systems:
            include.append({
                "id": entry.id, "os": system, "family": entry.family, "fetch": entry.fetch, "builds": entry.builds,
                "checks": "|".join(" ".join(names) for names in entry.checks), "run": " ".join(entry.run), "why": "; ".join(entry.why),
            })  # fmt: skip
    return include


def macos_lean(chosen):
    """The Lean jobs that also run on macOS: the library in this checkout and the latest step, not the older ones."""
    return {"current", f"step-{latest()[0]}"}


def changed_files(base):
    found = git("diff", "--name-only", base, "HEAD")
    if found.returncode != 0:
        raise SystemExit(f"cannot compare with {base}: {found.stderr.strip()}")
    return [line for line in found.stdout.splitlines() if line]


def affected(arguments):
    if arguments.all:
        chosen, how = everything(), "everything"
    elif arguments.base:
        paths = changed_files(arguments.base)
        chosen = select(paths, arguments.base)
        since = arguments.base[:12] if len(arguments.base) == 40 else arguments.base
        how = f"the drivers that the {len(paths)} files changed since {since} can affect"
        # On master a change to a driver checks everything, so that the caches are filled and nothing waits a week.
        if arguments.push and set(chosen.keys) - {"current"}:
            chosen, how = everything(), f"everything, since a push to master changed drivers ({how})"
    else:
        raise SystemExit("give --base REVISION or --all")
    include = matrix(chosen, macos=arguments.all or (arguments.push and how.startswith("everything")))
    print(f"Selected: {how}.")
    if not include:
        print("No driver is affected: nothing to build or check beyond bench.py test.")
    for job in include:
        print(f"\n{job['id']} on {job['os']}:")
        for check in job["checks"].split("|"):
            print(f"  bench.py check {check}")
        print(f"  tiny run of {job['run']}")
        for reason in job["why"].split("; "):
            print(f"  because {reason}")
    if arguments.github_output:
        with open(arguments.github_output, "a") as out:
            out.write(f"matrix={json.dumps({'include': include})}\n")
            out.write(f"any={'true' if include else 'false'}\n")
