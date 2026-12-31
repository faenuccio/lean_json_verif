# Contributing guide

**Planned.** A `CONTRIBUTING.md` at the top of the repository. It has to be complete rather than quick, so it waits until each part
below has been checked against the code and CI.

What it must cover:

* **Layout.** The packages `json_spec`, `json_lib`, `json_lib_verif` and `json_lib_fuzz`, `examples/`, `bench/`, `docs/`. Each
  has its own lakefile: run `lake` inside the package directory. There is no lakefile at the root. The root `lean-toolchain`
  is the packages' one, which CI keeps equal to theirs, so that editors and tools started at the root get the same Lean.
* **Building.** The default build is all Lean. The C routines are opt-in with `-K cRoutines=true`. The option `pure`, which
  forces an all-Lean build, takes precedence if both are given.
* **Testing.**
  - `lake test`;
  - the growth checks (`ulimit -d` is not available on macOS; `GROWTH_LIMITED`);
  - fuzzing;
  - the sanitizers;
  - coverage.
* **Proofs.**
  - A guarantee is stated with `sorry` in `json_lib_verif/ChallengeLib.lean` and proved in `Guarantees.lean`.
  - It is listed in `comparator.json` and on the guarantees page of the site.
  - `check_listed`, `check_trusted` and `check_guide` must pass.
  - No axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
  - `autoImplicit = false` throughout.
  - The README's code blocks are mirrored in `Guide.lean`.
* **Review and merge.**
  - Two independent reviews of the exact head of a pull request, and green CI (the macOS job is advisory).
  - Then a squash merge that names that head, one merge at a time.
* **Measurements.**
  - A timing on a laptop is exploratory and never mixed with controlled data.
  - A controlled run is requested in a `[benchmark]` issue that names exact revisions, inputs, settings, correctness checks and
    where the results go. They come back as a pull request with raw data and a checked report under `bench/results/<name>/`.
  - That pull request gets two reviews: one recomputes the data, the other checks the conclusions.
  - A change that may affect speed or memory gets a step in `bench/steps.toml`.
  - Keep this part short if the [measurement system](measurement-system.md) is replaced first.
* **Writing.** How documents and pull request descriptions are written, and that data are indented with `indent 0` or written
  compact when deeply nested, since indentation grows with the square of the depth.

## Done when

The file exists, every rule in it is what CI and the reviews actually do, and the README links to it.
