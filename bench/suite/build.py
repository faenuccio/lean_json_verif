"""Build the drivers: those of the reference libraries, and ours at each recorded step."""

import os
import shutil
import tarfile
import tomllib

from .common import BUILD, DRIVERS, REPOSITORY, SOURCES, output, run, steps

CXX = os.environ.get("CXX", "g++")
CC = os.environ.get("CC", "gcc")
FLAGS = ["-O3", "-DNDEBUG", "-march=native"]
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
    "rapidjson": ["-DRAPIDJSON_SSE42"],
    "nlohmann": [],
}
RUSTFLAGS = "-C target-cpu=native"


def flags(library):
    """The flags with which the driver of a library is built, recorded with each result."""
    if library.startswith(("ours", "lean")):
        return "lake build (release: -O3, no -march)"
    if library.startswith("serde"):
        return f"cargo build --release (opt-level 3, lto, codegen-units 1) {RUSTFLAGS}"
    if library.startswith("python"):
        return "prebuilt"
    driver = library.split("-")[0]
    macros = [part for part in EXTRA[driver] if str(part).startswith("-D")]
    return " ".join([CC if driver == "yyjson" else CXX, *FLAGS, *macros])


def newer(target, *sources):
    """Whether `target` is newer than all `sources`."""
    return target.exists() and all(target.stat().st_mtime > source.stat().st_mtime for source in sources)


def build_cpp(name):
    source, target = DRIVERS / f"cpp/{name}.cpp", BUILD / name
    shared = [DRIVERS / "cpp/harness.hpp", DRIVERS / "cpp/schema.hpp", SOURCES / name / "FETCHED"]
    if newer(target, source, *shared):
        return
    print(f"building {name}", flush=True)
    include = SOURCES / name / INCLUDES[name]
    if name == "yyjson":
        run(CC, *FLAGS, "-c", include / "yyjson.c", "-o", BUILD / "yyjson.o")
    run(CXX, "-std=c++20", "-Wall", "-Wextra", *FLAGS, "-isystem", include, source, *EXTRA[name], "-o", target)


def build_rust(name):
    environment = os.environ | {"RUSTFLAGS": RUSTFLAGS}
    feature = name.removeprefix("serde").removeprefix("-")
    features = ["--features", feature] if feature else []
    directory = BUILD / "rust" / name
    manifest = DRIVERS / "rust/Cargo.toml"
    run(
        "cargo",
        "build",
        "--quiet",
        "--release",
        "--locked",
        "--manifest-path",
        manifest,
        "--target-dir",
        directory,
        *features,
        env=environment,
    )
    shutil.copy2(directory / "release/serde-driver", BUILD / name)


def update(source, target):
    """Copy a file if its content changed, so that Lake rebuilds only what is needed."""
    if not target.exists() or source.read_bytes() != target.read_bytes():
        shutil.copyfile(source, target)


def build_lean(adapter, directory, toolchain):
    directory.mkdir(parents=True, exist_ok=True)
    update(DRIVERS / "lean/Harness.lean", directory / "Harness.lean")
    update(DRIVERS / "lean/Main.lean", directory / "Main.lean")
    for name in ("Adapter.lean", "lakefile.toml"):
        update(DRIVERS / "lean" / adapter / name, directory / name)
    update(toolchain, directory / "lean-toolchain")
    run("lake", "build", "--wfail", "--quiet", cwd=directory)


def export_library(step, package):
    """Put the library as it was at the commit of `step` into the directory of the step."""
    library = step.directory / "library"
    marker = step.directory / "COMMIT"
    if step.commit == ".":
        library.mkdir(parents=True, exist_ok=True)
        run("rsync", "--archive", "--delete", "--exclude=.lake", f"{REPOSITORY / package}/", f"{library}/")
        return library
    commit = output("git", "-C", REPOSITORY, "rev-parse", "--verify", f"{step.commit}^{{commit}}")
    if marker.exists() and marker.read_text() == commit:
        return library
    shutil.rmtree(step.directory, ignore_errors=True)
    step.directory.mkdir(parents=True)
    archive = step.directory / "library.tar"
    run("git", "-C", REPOSITORY, "archive", f"--output={archive}", commit, package)
    with tarfile.open(archive) as tar:
        tar.extractall(step.directory, filter="data")
    archive.unlink()
    (step.directory / package).rename(library)
    marker.write_text(commit)
    return library


def build_step(step):
    print(f"building our library, step {step.name} ({step.commit})", flush=True)
    with open(DRIVERS / "lean" / step.adapter / "adapter.toml", "rb") as file:
        package = tomllib.load(file)["library"]
    library = export_library(step, package)
    build_lean(step.adapter, step.directory, library / "lean-toolchain")


def build(only_steps=None):
    """Build everything, or only the steps named."""
    BUILD.mkdir(parents=True, exist_ok=True)
    if not only_steps:
        for name in INCLUDES:
            build_cpp(name)
        for name in ("serde", "serde-roundtrip", "serde-exact"):
            build_rust(name)
        print("building lean-core", flush=True)
        build_lean("core", BUILD / "lean-core", REPOSITORY / "json_lib/lean-toolchain")
    for step in steps():
        if not only_steps or step.name in only_steps:
            build_step(step)
