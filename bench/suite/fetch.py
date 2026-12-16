"""Download the pinned sources and data files into `cache/`."""

import hashlib
import urllib.request

from .common import CACHE, DATA, DRIVERS, SOURCES, load, run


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


def fetch():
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
