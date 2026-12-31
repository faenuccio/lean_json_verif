# First release

**Planned; waits for the maintainers' go-ahead.** No tag, release or listing before then.

* Version 0.1.0 and the git tag `v0.1.0`. Reservoir, the Lean package registry, takes tags of the form `v` and a digit as
  versions by default.
* A listing on Reservoir. Checked on 2026-12-18 against its criteria. The repository is public, and GitHub recognises its
  licence (Apache 2.0). Reservoir also needs a `lake-manifest.json` at the top of the repository and at least two stars.
  - The packages are in subdirectories, so a package at the top is needed. It would require `json_spec` and `json_lib` by
    `path`. That should also work for users who get the repository by git, since they get all of it (to be tested).
  - The benchmarks and the fuzzing get `reservoir = false`.

## Done when

The tag exists and the package can be found on Reservoir.
