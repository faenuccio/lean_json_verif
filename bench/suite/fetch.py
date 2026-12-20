"""Download the pinned sources and data files into `cache/`."""

import hashlib
import shutil
import subprocess
import tarfile
import urllib.request

from .common import CACHE, DATA, DRIVERS, LATER, OPAM, SOURCES, load, ocamlfind, output, run


def fetch_library(name, library):
    """Fetch one commit, and of it only the paths needed. Git checks the content against the commit."""
    directory = SOURCES / name
    marker = directory / "FETCHED"
    if marker.exists() and marker.read_text() == library["commit"]:
        return
    directory.mkdir(parents=True, exist_ok=True)
    run("git", "init", "--quiet", directory)
    git = ["git", "-C", directory, "-c", "advice.detachedHead=false"]
    run(*git, "sparse-checkout", "set", "--no-cone", *library["paths"])
    run(*git, "fetch", "--quiet", "--depth=1", "--filter=blob:none", library["url"], library["commit"])
    # With a filter, the checkout downloads the files; it needs to know from where.
    run(*git, "config", "remote.origin.url", library["url"])
    run(*git, "config", "remote.origin.promisor", "true")
    run(*git, "checkout", "--quiet", library["commit"])
    marker.write_text(library["commit"])
    print(f"fetched {name} {library['version']} ({library['commit'][:10]})")


def fetch_file(url, checksum, target):
    if target.exists():
        return
    with urllib.request.urlopen(url) as response:
        content = response.read()
    found = hashlib.sha256(content).hexdigest()
    if found != checksum:
        raise SystemExit(f"{url}: checksum {found}, expected {checksum}")
    target.write_bytes(content)
    print(f"fetched {target.name}")


def fetch_archive(url, checksum, directory):
    """Download an archive and unpack it into `directory`, once."""
    marker = directory / "FETCHED"
    if marker.exists() and marker.read_text() == checksum:
        return
    shutil.rmtree(directory, ignore_errors=True)
    directory.mkdir(parents=True)
    archive = directory / url.rsplit("/", 1)[1]
    fetch_file(url, checksum, archive)
    with tarfile.open(archive) as tar:
        tar.extractall(directory, filter="data")
    archive.unlink()
    marker.write_text(checksum)


def fetch_opam(pins):
    """The OCaml compiler, with flambda, and the packages, in a switch of opam of their own in `cache/opam`, made once (in about
    10 minutes). opam checks what it downloads; here the versions are compared."""
    packages = [f"{name}.{version}" for name, version in pins.items() if name != "ocaml"]
    if not (OPAM / "_opam").exists():
        compiler = [f"ocaml-variants.{pins['ocaml']}+options", "ocaml-option-flambda", "ocamlfind"]
        run("opam", "switch", "create", OPAM, f"--packages={','.join(compiler + packages)}", "--no-install", "--yes")
    try:
        found = {"ocaml": output(*ocamlfind("ocamlopt", "-version"))}
        found |= {name: output(*ocamlfind("query", "-format", "%v", name)) for name in pins if name != "ocaml"}
    except (OSError, subprocess.CalledProcessError):
        found = {}
    if wrong := [f"{name} {version}" for name, version in pins.items() if found.get(name) != version]:
        raise SystemExit(f"not in {OPAM}: {', '.join(wrong)}. Remove it, and run `bench.py fetch yojson` again")
    print(f"found OCaml {pins['ocaml']} and {', '.join(f'{name} {v}' for name, v in pins.items() if name != 'ocaml')}")


def fetch_later(name):
    """What a library that is measured only when named needs."""
    pins = load("sources.toml")["later"][name]
    if name == "yojson":
        fetch_opam(pins)
    elif name == "node":
        fetch_archive(pins["url"], pins["sha256"], CACHE / "node")
    else:
        fetch_archive(pins["url"], pins["sha256"], CACHE / "jdk")
        (CACHE / "jars").mkdir(parents=True, exist_ok=True)
        for jar, source in pins["jars"].items():
            fetch_file(source["url"], source["sha256"], CACHE / "jars" / jar)


def fetch(names=()):
    """Everything for the libraries that are measured by default, or only for those named of the others."""
    if unknown := [name for name in names if name not in LATER]:
        raise SystemExit(f"bench.py fetch takes only these names: {', '.join(LATER)}; not {', '.join(unknown)}")
    for name in names:
        fetch_later(name)
    if names:
        return
    sources = load("sources.toml")
    for name, library in sources["libraries"].items():
        fetch_library(name, library)
    DATA.mkdir(parents=True, exist_ok=True)
    for source in sources["data"].values():
        for name, checksum in source["sha256"].items():
            fetch_file(source["url"] + name, checksum, DATA / name)
    # uv and cargo compare what they download with the checksums they know.
    run("uv", "python", "install", "--quiet", "--no-bin", "--install-dir", CACHE / "python", sources["python"])
    run("cargo", "fetch", "--quiet", "--locked", "--manifest-path", DRIVERS / "rust/Cargo.toml")
