"""Build the drivers: those of the reference libraries, and ours at each recorded step.

Beside each driver is a file NAME.json that says what it was built from and how. It is written at build time
and is what a run records. A driver is built again when anything in it changes.
"""

import hashlib
import json
import os
import platform
import shutil
import subprocess
import tarfile
from pathlib import Path

from .common import (
    BUILD,
    DRIVERS,
    LATER,
    LINUX,
    OPAM,
    REFERENCES,
    REPOSITORY,
    SOURCES,
    executable,
    jackson_jars,
    java_home,
    load,
    node_executable,
    ocamlfind,
    output,
    run,
    steps,
    use_current,
)

CXX = os.environ.get("CXX", "g++")
CC = os.environ.get("CC", "gcc")
FLAGS = ["-O3", "-DNDEBUG", "-march=native", "-pthread"]
INCLUDES = {
    "simdjson": "singleheader",
    "yyjson": "src",
    "rapidjson": "include",
    "nlohmann": "single_include",
}
# What a library has beside its headers, and the macros that it wants for its fast code.
EXTRA = {
    "simdjson": ["-DSIMDJSON_EXCEPTIONS=1", SOURCES / "simdjson/singleheader/simdjson.cpp"],
    "yyjson": [BUILD / "yyjson.o"],
    # SSE 4.2 is only on x86; on an ARM processor elsewhere than on Linux (a Mac), NEON in its place. Linux keeps SSE 4.2.
    "rapidjson": ["-DRAPIDJSON_SSE42" if LINUX or platform.machine() in ("x86_64", "AMD64") else "-DRAPIDJSON_NEON"],
    "nlohmann": [],
}
RUSTFLAGS = "-C target-cpu=native"
OCAMLFLAGS = ["-O3"]  # with flambda, as its manual recommends for speed
LATER_SOURCES = {"yojson": ["ocaml/driver.ml", "ocaml/stubs.c"], "node": ["node/driver.mjs"], "jackson": ["java/Driver.java"]}


def digest(*files):
    """A checksum of the content of files."""
    total = hashlib.sha256()
    for file in sorted(files):
        total.update(hashlib.sha256(file.read_bytes()).digest())
    return total.hexdigest()[:16]


def driver_sources(library, adapter=None):
    """The files of the suite that the driver of a library is made of."""
    if library in INCLUDES:
        return [DRIVERS / "cpp" / name for name in (f"{library}.cpp", "harness.hpp", "schema.hpp")]
    if library.startswith("serde"):
        return [DRIVERS / "rust" / name for name in ("src/main.rs", "Cargo.toml", "Cargo.lock")]
    if library in LATER:
        return [DRIVERS / name for name in LATER_SOURCES[library]]
    adapter = adapter or next((step.adapter for step in steps() if step.library == library), "core")
    shared = ("Harness.lean", "Main.lean", "lakefile.toml", "native.c")
    return [*(DRIVERS / "lean" / name for name in shared), DRIVERS / "lean" / adapter / "Adapter.lean"]


def note_file(binary):
    return binary.with_name(binary.name + ".json")


def up_to_date(binary, note):
    """Whether the driver was built exactly so. If not, the old note is removed, in case the build fails."""
    file = note_file(binary)
    if binary.exists() and file.exists():
        old = json.loads(file.read_text())
        if all(old.get(name) == value for name, value in note.items()) and old["binary"] == digest(binary):
            return True
    file.unlink(missing_ok=True)
    return False


def write_note(binary, note):
    """`note`, with the state of the suite and a checksum of the driver."""
    suite = output("git", "-C", REPOSITORY, "describe", "--always", "--dirty", "--abbrev=40")
    note_file(binary).write_text(json.dumps(note | {"suite": suite, "binary": digest(binary)}, indent=1) + "\n")


def built(library):
    """What the driver of a library was built from, checked against the driver itself and the present sources."""
    if REFERENCES.get(library) == "python":
        return {"version": load("sources.toml")["python"], "compiler": "", "flags": "prebuilt"}
    binary = executable(library)
    if not note_file(binary).exists():
        raise SystemExit(f"{library} is not built: run `bench.py build{f' {library}' if library in LATER else ''}`")
    note = json.loads(note_file(binary).read_text())
    if note["binary"] != digest(binary):
        raise SystemExit(f"{binary} is not what its note describes: run `bench.py build`")
    driver = REFERENCES.get(library, library)
    if driver in INCLUDES:
        now = cpp_note(driver)
    elif driver.startswith("serde"):
        now = rust_note(driver)
    elif driver in LATER:
        now = later_note(driver)
    else:
        now = {"driver": digest(*driver_sources(library))}
    if changed := [name for name, value in now.items() if note.get(name) != value]:
        raise SystemExit(f"since the driver of {library} was built, changed: {', '.join(changed)}; run `bench.py build`")
    step = next((step for step in steps() if step.library == library), None)
    if step and step.commit != "." and note["commit"] != commit_of(step):
        raise SystemExit(f"{library} was built from another commit than steps.toml names: run `bench.py build`")
    if step and step.commit == "." and note["sources"] != library_digest(REPOSITORY / step.directory_in_repository):
        raise SystemExit(f"the library changed since {library} was built: run `bench.py build`")
    return note


def cpp_note(name):
    """What the driver must be built from now."""
    library = load("sources.toml")["libraries"][name]
    macros = [part for part in EXTRA[name] if str(part).startswith("-D")]
    compiler = output(CXX, "--version").splitlines()[0]
    if name == "yyjson":
        compiler = f"{output(CC, '--version').splitlines()[0]} (the library); {compiler} (the driver)"
    return {
        "version": library["version"],
        "commit": (SOURCES / name / "FETCHED").read_text(),
        "compiler": compiler,
        "flags": " ".join([*FLAGS, *macros]),
        "driver": digest(*driver_sources(name)),
    }


def build_cpp(name):
    source, target = DRIVERS / f"cpp/{name}.cpp", BUILD / name
    note = cpp_note(name)
    if up_to_date(target, note):
        return
    print(f"building {name}", flush=True)
    include = SOURCES / name / INCLUDES[name]
    if name == "yyjson":
        run(CC, *FLAGS, "-c", include / "yyjson.c", "-o", BUILD / "yyjson.o")
    run(CXX, "-std=c++20", "-Wall", "-Wextra", *FLAGS, "-isystem", include, source, *EXTRA[name], "-o", target)
    write_note(target, note)


def rust_features(name):
    feature = name.removeprefix("serde").removeprefix("-")
    return ["--features", feature] if feature else []


def rust_note(name):
    serde = next(p for p in load("drivers/rust/Cargo.lock")["package"] if p["name"] == "serde_json")
    return {
        "version": serde["version"],
        "checksum": serde["checksum"],
        "compiler": output("rustc", "--version"),
        "flags": " ".join(["--release (opt-level 3, lto, codegen-units 1)", RUSTFLAGS, *rust_features(name)]),
        "driver": digest(*driver_sources(name)),
    }


def build_rust(name):
    note = rust_note(name)
    if up_to_date(BUILD / name, note):
        return
    print(f"building {name}", flush=True)
    directory = BUILD / "rust" / name
    command = ["cargo", "build", "--quiet", "--release", "--locked", "--manifest-path", DRIVERS / "rust/Cargo.toml"]
    run(*command, "--target-dir", directory, *rust_features(name), env=os.environ | {"RUSTFLAGS": RUSTFLAGS})
    shutil.copy2(directory / "release/serde-driver", BUILD / name)
    write_note(BUILD / name, note)


def later_note(name):
    """What the driver of a library that is measured only when named must be built from now. Stops the suite with a hint if its
    toolchain is missing."""
    try:
        return toolchain_note(name)
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"{name}: the toolchain is missing or fails ({error}): run `bench.py fetch {name}` and `bench.py build {name}`") from None


def toolchain_note(name):
    pins = load("sources.toml")["later"][name]
    if name == "yojson":
        found = {package: output(*ocamlfind("query", "-format", "%v", package)) for package in ("yojson", "ppx_deriving_yojson")}
        found["ocaml"] = output(*ocamlfind("ocamlopt", "-version"))
        if wrong := [f"{package} {version}" for package, version in found.items() if version != pins[package]]:
            raise SystemExit(f"opam has {', '.join(wrong)}, sources.toml pins other versions: see `bench.py fetch yojson`")
        if "flambda: true" not in output(*ocamlfind("ocamlopt", "-config")).splitlines():
            raise SystemExit(f"the compiler in {OPAM} has no flambda: remove it, and run `bench.py fetch yojson` again")
        compiler = f"ocamlopt {found['ocaml']} with flambda"
        version = f"yojson {found['yojson']}, ppx_deriving_yojson {found['ppx_deriving_yojson']}"
        flags = f"ocamlopt {' '.join(OCAMLFLAGS)}; yojson built by opam with flambda; the C stub with the flags of ocamlopt"
    elif name == "node":
        compiler, version, flags = f"Node {output(node_executable(), '--version')}", pins["version"], "--expose-gc"
    else:
        java = java_home() / "bin"
        compiler = f"{output(java / 'javac', '-version')}; {run(java / 'java', '-version', capture_output=True, text=True).stderr.splitlines()[1]}"
        version, flags = f"{pins['version']} ({', '.join(path.name for path in jackson_jars())})", "javac --release 25; java -XX:CompressedClassSpaceSize=256m, otherwise its defaults"
    return {"version": version, "compiler": compiler, "flags": flags, "driver": digest(*driver_sources(name))}


def build_later(name):
    """Build the driver of a library that is measured only when named. Node's is only copied, and checked for its syntax."""
    note = later_note(name)
    target = executable(name)
    if up_to_date(target, note):
        return
    print(f"building {name}", flush=True)
    directory = BUILD / "later" / name  # what is made on the way
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    if name == "yojson":
        for source in driver_sources(name):
            shutil.copyfile(source, directory / source.name)
        run(*ocamlfind("ocamlopt", *OCAMLFLAGS, "-package", "yojson,ppx_deriving_yojson", "-linkpkg", "stubs.c", "driver.ml", "-o", target), cwd=directory)
    elif name == "node":
        run(node_executable(), "--check", DRIVERS / "node/driver.mjs")
        shutil.copyfile(DRIVERS / "node/driver.mjs", target)
    else:
        java = java_home() / "bin"
        classpath = ":".join(map(str, jackson_jars()))
        run(java / "javac", "--release", "25", "-Xlint:all", "-Werror", "-cp", classpath, "-d", directory, DRIVERS / "java/Driver.java")
        run(java / "jar", "--create", "--file", target, "-C", directory, ".")
    write_note(target, note)


def update(source, target):
    """Copy a file if its content changed, so that Lake rebuilds only what is needed."""
    if not target.exists() or source.read_bytes() != target.read_bytes():
        shutil.copyfile(source, target)


def update_text(file, text):
    """Write a file only if this changes it, so that Lake does not build again without need."""
    if not file.exists() or file.read_text() != text:
        file.write_text(text)


# The Lean harness reads the memory of its process from /proc/self, which only Linux has. Elsewhere, and only there, the driver is
# built from a copy of the harness without these reads, and its fields of memory are 0; on Linux the harness is copied as it is, so
# that its driver is the same program, byte for byte, as before.
WITHOUT_PROC = {
    '(← IO.FS.readFile "/proc/self/status")': '("" : String)',
    'IO.FS.writeFile "/proc/self/clear_refs" "5"': "pure ()",
}


def harness_without_proc():
    """The text of the harness for a system without /proc."""
    text = (DRIVERS / "lean/Harness.lean").read_text()
    for old, new in WITHOUT_PROC.items():
        if old not in text:
            raise SystemExit(f"drivers/lean/Harness.lean no longer has {old}: change WITHOUT_PROC in suite/build.py to fit it")
        text = text.replace(old, new)
    return text


# A routine in C of our library, in `c/routines.c` from #122 (147f3b6) on and at every revision since. A driver built with the
# routines has it, one built all in Lean does not; so a wrong choice of option (`cRoutines` or `fast`, see `build_lean`) shows.
C_ROUTINE = "json_lib_slice"


def has_c_routine(binary):
    """Whether `binary` defines `C_ROUTINE`, by `nm` (on macOS with a leading underscore); None if there is no `nm`."""
    if shutil.which("nm") is None:
        return None
    for line in output("nm", binary).splitlines():
        fields = line.split()
        if len(fields) >= 2 and fields[-2] in ("T", "t") and fields[-1] in (C_ROUTINE, "_" + C_ROUTINE):
            return True
    return False


def check_c_routines(binary, library, pure):
    """Whether the driver of our library has its routines in C, checked against what it should have: the routines when the
    library at that revision has them (`C_ROUTINE` in its `c/routines.c`) and the step is not pure, none otherwise. Stops if
    they differ. None if `nm` is missing."""
    found = has_c_routine(binary)
    if found is None:
        print(f"no nm: whether {binary} has the routines in C is not checked", flush=True)
        return None
    routines = library / "c" / "routines.c"
    expected = not pure and routines.is_file() and C_ROUTINE in routines.read_text()
    if found != expected:
        raise SystemExit(
            f"{binary} {'has' if found else 'lacks'} the routine in C {C_ROUTINE}, but should {'' if expected else 'not '}have it: "
            "the option given to the library in build_lean (suite/build.py) does not fit this revision"
        )
    return found


def library_option(config, pure):
    """The option that the driver package passes to our library: `pure` for a step all in Lean; otherwise the one that puts the
    routines in C in, `cRoutines` where the lakefile reads it (#249 on) and `fast` for older revisions, which also build the routines
    by default (a lakefile ignores an option that it does not know)."""
    if pure:
        return "pure"
    return "cRoutines" if config.is_file() and "get_config? cRoutines" in config.read_text() else "fast"


def build_lean(library, adapter, directory, toolchain, package=None, pure=False, **source):
    """Build a driver in Lean. Lake finds out itself what must be built again. `package` is that of our library, which
    also has a module of this name; without one, the library is that of Lean core. With `pure`, our library is built
    all in Lean: the driver package passes the option `pure` to it. Otherwise it enables the C routines with the option
    supported by that revision. Lake reads the options again (`-R`), as it keeps the setting that it was last configured with.
    Then `check_c_routines` makes sure the driver has the routines in C exactly when it should, and the note says which."""
    directory.mkdir(parents=True, exist_ok=True)
    if LINUX:
        update(DRIVERS / "lean/Harness.lean", directory / "Harness.lean")
    else:
        update_text(directory / "Harness.lean", harness_without_proc())
    update(DRIVERS / "lean/Main.lean", directory / "Main.lean")
    update(DRIVERS / "lean" / adapter / "Adapter.lean", directory / "Adapter.lean")
    # What the adapter imports, so that an adapter fits the library under any name.
    update_text(directory / "Measured.lean", f"import {package or 'Lean.Data.Json'}\n")
    require = ""
    if package:
        option = library_option(directory / "library" / "lakefile.lean", pure)
        require = f'\n[[require]]\nname = "{package}"\npath = "library"\noptions = {{ {option} = "true" }}\n'
    update_text(directory / "lakefile.toml", (DRIVERS / "lean/lakefile.toml").read_text() + require)
    update(toolchain, directory / "lean-toolchain")
    binary = directory / ".lake/build/bin/driver"
    note_file(binary).unlink(missing_ok=True)
    native = directory / "native.c"
    if not native.exists() or native.read_bytes() != (DRIVERS / "lean/native.c").read_bytes() or not native.with_suffix(".o").exists():
        shutil.copyfile(DRIVERS / "lean/native.c", native)
        include = Path(output("lean", "--print-prefix", cwd=directory)) / "include"
        run(CC, "-O2", "-fPIC", "-I", include, "-c", "native.c", "-o", "native.o", cwd=directory)
        binary.unlink(missing_ok=True)
    run("lake", "-R", "build", "--wfail", "--quiet", cwd=directory)
    routines = check_c_routines(binary, directory / "library", pure) if package else None
    note = {
        "version": toolchain.read_text().strip(),
        **source,
        **({"routines_in_c": routines} if routines is not None else {"routines_in_c": False} if pure else {}),
        "compiler": output("lean", "--version", cwd=directory),
        "flags": "lake build (release: -O3, no -march)",
        "driver": digest(*driver_sources(library, adapter)),
    }
    write_note(binary, note)


def commit_of(step):
    return output("git", "-C", REPOSITORY, "rev-parse", "--verify", f"{step.commit}^{{commit}}")


def library_digest(directory):
    files = (file for file in directory.rglob("*") if file.suffix in (".lean", ".toml"))
    return digest(*(file for file in files if ".lake" not in file.parts))


def export_library(step):
    """Put the library as it was at the commit of `step` into the directory of the step."""
    library = step.directory / "library"
    marker = step.directory / "COMMIT"
    place = step.directory_in_repository
    if step.commit == ".":
        library.mkdir(parents=True, exist_ok=True)
        run("rsync", "--archive", "--delete", "--exclude=.lake", f"{REPOSITORY / place}/", f"{library}/")
        return library
    commit = commit_of(step)
    if marker.exists() and marker.read_text() == commit:
        return library
    shutil.rmtree(step.directory, ignore_errors=True)
    step.directory.mkdir(parents=True)
    archive = step.directory / "library.tar"
    run("git", "-C", REPOSITORY, "archive", f"--output={archive}", commit, place)
    with tarfile.open(archive) as tar:
        tar.extractall(step.directory, filter="data")
    archive.unlink()
    (step.directory / place).rename(library)
    marker.write_text(commit)
    return library


def build_step(step):
    print(f"building our library, step {step.name} ({step.commit})", flush=True)
    library = export_library(step)
    if step.commit == ".":
        head = output("git", "-C", REPOSITORY, "rev-parse", "HEAD")
        source = {"commit": f"{head} and the files as they were", "sources": library_digest(library)}
    else:
        source = {"commit": (step.directory / "COMMIT").read_text()}
    build_lean(step.library, step.adapter, step.directory, library / "lean-toolchain", step.package, step.pure, **source)


def build_references():
    """The drivers of the other libraries, and Lean core's."""
    for name in INCLUDES:
        build_cpp(name)
    for name in ("serde", "serde-roundtrip", "serde-exact"):
        build_rust(name)
    print("building lean-core", flush=True)
    build_lean("lean-core", "core", BUILD / "lean-core", REPOSITORY / "json_lib/lean-toolchain")


def build(only_steps=None):
    """Build everything that is measured by default, or only the steps named (and the drivers of the other libraries, if `libraries`
    is among the names), and the drivers of the libraries named that are measured only when named."""
    BUILD.mkdir(parents=True, exist_ok=True)
    names = only_steps or []
    use_current(names)
    for name in names:
        if name in LATER:
            build_later(name)
    only_steps = [name for name in names if name not in LATER and name != "libraries"]
    if "libraries" in names or not names:
        build_references()
    if names and not only_steps:
        return
    for step in {step.name: step for step in steps()}.values():  # all modes of a step are in one driver
        if not only_steps or step.name in only_steps:
            build_step(step)
