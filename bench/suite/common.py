"""Paths, pinned sources, libraries and steps."""

import fcntl
import gzip
import json
import os
import shlex
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

BENCH = Path(__file__).resolve().parent.parent
REPOSITORY = BENCH.parent
CACHE = BENCH / "cache"  # everything downloaded, built or generated; ignored by git
SOURCES = CACHE / "sources"
BUILD = CACHE / "build"
DATA = CACHE / "data"
DRIVERS = BENCH / "drivers"
OPAM = CACHE / "opam"  # the switch of opam that yojson is built with, made by `bench.py fetch yojson`
RESULTS = BENCH / "results"

# Precise measurement needs Linux: pinning to a core, the frequency, the load of each processor, the counters of the processor and
# the memory of a process are read from /proc and /sys. Elsewhere (macOS) the suite fetches, builds, checks (`bench.py check`) and
# makes rough runs, which say that they come from an uncontrolled machine. Every difference is behind this name, and on Linux
# nothing changes.
LINUX = sys.platform.startswith("linux")


def needs_linux(what):
    """Stop at once, before anything is measured, where precise measurement is not possible."""
    if not LINUX:
        raise SystemExit(f"needs Linux: {what} (see README.md, Linux and elsewhere)")


def lock():
    """Only one command at a time may use `cache/`. The lock ends with the process that keeps the file open."""
    CACHE.mkdir(exist_ok=True)
    file = open(CACHE / "lock", "w")
    try:
        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise SystemExit("another bench.py is running; both would use the same files in cache/") from None
    return file


def load(name):
    with open(BENCH / name, "rb") as file:
        return tomllib.load(file)


def run(*command, **options):
    """Run a command, stopping the suite if it fails."""
    return subprocess.run([str(part) for part in command], check=True, **options)


def output(*command, **options):
    return run(*command, capture_output=True, text=True, **options).stdout.strip()


def ocamlfind(*arguments):
    """A command of ocamlfind in the switch of opam in `cache/opam`."""
    return ["opam", "exec", f"--switch={OPAM}", "--", "ocamlfind", *arguments]


# The libraries compared, with the driver that measures each. A library with several modes appears
# once per mode: the name after the hyphen is the mode.
REFERENCES = {
    "simdjson": "simdjson",
    "simdjson-bigint": "simdjson",  # keeps integers of any size, as text
    "yyjson": "yyjson",
    "yyjson-raw": "yyjson",  # keeps every number as text
    "rapidjson": "rapidjson",
    "rapidjson-length": "rapidjson",  # the text given with its length instead of a zero at its end
    "rapidjson-strict": "rapidjson",  # correct rounding and UTF-8 validation
    "nlohmann": "nlohmann",
    "serde": "serde",
    "serde-roundtrip": "serde-roundtrip",  # the feature `float_roundtrip`: correct rounding
    "serde-exact": "serde-exact",  # the feature `arbitrary_precision`: keeps every number as text
    "python": "python",
    "python-exact": "python",  # reads decimals as `decimal.Decimal`
    "lean-core": "lean-core",
}

# Libraries measured only when they are named, by their full name, as in `--libraries node`: until the final measurements, they
# are not in the default runs nor in the charts. Each with the file in `cache/build/` that is its driver; `bench.py fetch` and
# `bench.py build` take their names as well.
LATER = {"yojson": "yojson", "node": "node.mjs", "jackson": "jackson.jar"}

# What the tree of a library holds for each kind of number: short ones (integers of 64 bits, and decimals
# like 0.5 that a 64-bit floating-point number is equal to), longer integers, and all other decimals.
# Libraries that are not here hold all numbers exactly.
ROUNDING = {"short": "exact", "long integers": "rounded", "decimals": "rounded"}
TEXT = {"short": "text", "long integers": "text", "decimals": "text"}
NUMBERS = {
    "simdjson": ROUNDING,
    "simdjson-bigint": ROUNDING | {"long integers": "text"},
    "yyjson": ROUNDING,
    "yyjson-raw": TEXT,
    "rapidjson": ROUNDING,
    "rapidjson-length": ROUNDING,
    "rapidjson-strict": ROUNDING,
    "nlohmann": ROUNDING,
    "serde": ROUNDING,
    "serde-roundtrip": ROUNDING,
    "serde-exact": TEXT,
    "python": ROUNDING | {"long integers": "exact"},
    "yojson": ROUNDING | {"long integers": "text"},  # `int` has 63 bits; a longer integer is kept as text
    # Every number is a 64-bit floating-point number, so integers beyond 2^53 are rounded too; the kinds cannot say so for those
    # of 64 bits, which count as short, and the check of the written text shows it.
    "node": ROUNDING,
    "jackson": ROUNDING | {"long integers": "exact"},  # integers of any size; decimals as `double`
}


def holds(library, kinds, task):
    """How a library holds numbers of these kinds in the tree of a task: "exact", "rounded" or "text"
    (kept as it stands, not converted)."""
    if library.endswith("-document"):  # our documents convert a number when it is asked for, and exactly
        return "text" if kinds and task == "read" else "exact"
    if library not in NUMBERS:
        return "exact"
    found = {NUMBERS[library][kind] for kind in kinds}
    if task == "read-use" and "text" in found:  # now converted: to 64 bits
        return "exact" if set(kinds) == {"short"} else "rounded"
    return next((way for way in ("rounded", "text") if way in found), "exact")


@dataclass(frozen=True)
class Step:
    """One recorded state of our library."""

    commit: str
    name: str
    adapter: str
    directory_in_repository: str
    package: str
    mode: str | None = None  # for a library with several ways of use; the driver sees it in the name
    title: str = ""  # for the animation
    pure: bool = False  # the library built all in Lean, without its routines in C

    @property
    def library(self):
        return f"ours:{self.name}" + (f"-{self.mode}" if self.mode else "")

    @property
    def directory(self):
        return BUILD / "steps" / self.name


# Our library as it is in this checkout, in both builds: `bench.py check current current-lean`. They are not in steps.toml, so nothing
# measures or draws them by default; a command that names them adds them to the steps (`use_current`). The adapter `strict` fits the
# interface now, so if the library changes its interface, checking them fails until the adapter follows.
CURRENT = {
    "current": {"title": "the library in this checkout"},
    "current-lean": {"title": "the library in this checkout, all in Lean", "pure": True},
}
current_used = set()  # the names of CURRENT that this command uses


def use_current(names):
    """Add the steps of CURRENT that `names` (steps or libraries) name to those that `steps` gives, for the rest of this command."""
    for name in names:
        step = name.removeprefix("ours:").removesuffix("-tree").removesuffix("-document")
        if step in CURRENT:
            current_used.add(step)


def steps():
    """The steps, each once for each of its modes."""
    found = []
    entries = load("steps.toml")["step"]
    entries += [
        {"commit": ".", "name": name, "directory": "json_lib", "package": "JsonLib", "adapter": "strict", "modes": ["tree", "document"]} | CURRENT[name]
        for name in CURRENT
        if name in current_used
    ]
    for step in entries:
        place = step.pop("directory")
        found += [Step(**step, directory_in_repository=place, mode=mode) for mode in step.pop("modes", [None])]
    return found


def python_executable():
    """The pinned interpreter whose `json` is measured."""
    version = load("sources.toml")["python"]
    return next((CACHE / "python").glob(f"cpython-{version}-*/bin/python3"), None)


def write_lines(file, lines):
    """Write values as lines of JSON, compressed; the old file stays until the new one is complete."""
    part = file.with_suffix(".part")
    with gzip.open(part, "wt") as out:
        for line in lines:
            out.write(json.dumps(line, ensure_ascii=False, separators=(",", ":")) + "\n")
    part.rename(file)


def read_lines(file):
    """The description of a run, and its records."""
    with gzip.open(file, "rt") as lines:
        environment, *records = map(json.loads, lines)
    return environment, records


def node_executable():
    """The pinned Node."""
    return CACHE / "node" / f"node-v{load('sources.toml')['later']['node']['version']}-linux-x64/bin/node"


def java_home():
    """The pinned JDK."""
    return CACHE / "jdk" / f"jdk-{load('sources.toml')['later']['jackson']['jdk']}"


def jackson_jars():
    return [CACHE / "jars" / name for name in load("sources.toml")["later"]["jackson"]["jars"]]


def executable(library):
    """The driver of a library that is compiled; for Node, the copy of the driver that is run, and for Java its archive."""
    if library.startswith("ours:"):
        return next(step for step in steps() if step.library == library).directory / ".lake/build/bin/driver"
    if library == "lean-core":
        return BUILD / "lean-core/.lake/build/bin/driver"
    return BUILD / (REFERENCES.get(library) or LATER[library])


def driver_command(library):
    """The command that starts the driver of a library, without its arguments."""
    if REFERENCES.get(library) == "python":
        return [str(python_executable()), "-I", str(DRIVERS / "python/driver.py"), library]
    if library == "node":
        # `--expose-gc` only makes `gc()` visible, which the measurement of memory calls.
        return [str(node_executable()), "--expose-gc", str(executable(library)), library]
    if library == "jackson":
        classes = ":".join(map(str, [executable(library), *jackson_jars()]))
        # The JVM takes half of the limit of address space for its heap, and reserves 1 GiB more for the data of classes, of
        # which Jackson and the driver use 1 MB. Under the limit of 4 GB the compilers then failed to get memory (in `records`,
        # `read-typed`), so 256 MiB are reserved; nothing else changes.
        return [str(java_home() / "bin/java"), "-XX:CompressedClassSpaceSize=256m", "-cp", classes, "Driver", library]
    return [str(executable(library)), library]


# The C library gives large blocks back to the system as soon as they are free, and then every call pays for new pages:
# up to 60 % of its time. With these limits (1 GiB) it keeps them, as a program that reads many texts does after a while, and as
# Lean's allocator does by itself. For measuring time only: `memory` leaves the default, since that is what a user gets.
KEEP_MEMORY = {"GLIBC_TUNABLES": "glibc.malloc.trim_threshold=1073741824:glibc.malloc.mmap_threshold=1073741824"}


def this_command():
    """The command that is running, for the report."""
    return shlex.join(["bench/bench.py", *sys.argv[1:]])


def new_results(name, replace):
    """The directory for the results of a new run; an earlier one of this name is only replaced if this is wanted."""
    directory = RESULTS / name
    if directory.exists() and not replace:
        raise SystemExit(f"results/{name} exists: give another --name, or --replace it")
    return directory


def environment():
    """A fixed environment for the measured processes."""
    return {"PATH": os.environ["PATH"], "HOME": os.environ["HOME"], "LC_ALL": "C.UTF-8"}
