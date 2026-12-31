# Measurement system

**Planned; later.** The present suite in [`bench/`](../bench/README.md) is well controlled, but each experiment is written by
hand. A request is a long issue in prose, the number of processes is fixed in advance, and merged passes are copies of the ones
before. A successor would keep the controls and remove the hand work. The ideas, to be turned into a proposal before any of it
is built:

* **Experiments as files.** One file per experiment: the builds (commit and options), the inputs (by hash), the design, the
  metrics, the analysis and the decision rule. A request points to the file; the runner writes the raw data and the report.
* **Results stored by what they measure:** commit, options, toolchain, machine profile and input hash. Repeated runs join
  without merged copies.
* **Statistics built in.**
  - Interleaved, randomised blocks and paired comparisons.
  - Confidence intervals.
  - A declared smallest effect that matters, which decides when enough runs have been made, instead of a fixed count.
* **Counters beside time.** Instructions, cycles and cache misses for every run, and memory (peak and allocations). Counts of
  instructions vary little from run to run, so a cheap check for regressions can run in CI on every pull request. Timings stay
  on the benchmark machine.
* **The machine checked, not only recorded.** Governor, turbo, temperature and a probe for noise before each session, and a
  fixed calibration workload to catch drift between sessions.
* **One policy for storage.**
  - Raw data and a generated report for each run.
  - Charts made from the data, not committed for every pass.
  - An index of every result: purpose, issue, superseded by.
* **Applications as experiments.** Whole programs such as the con-leche checker, with their phases timed, inside the system
  rather than in separate branches.
* **Requests that cannot overload or misuse the machine.**
  - A run starts only after a maintainer approves it, best by merging its experiment file; until then, by the label
    `bench-approved`.
  - Only exact commits from known repositories are built, by an unprivileged user without credentials, with the network used
    only to fetch.
  - One queue, a declared budget for each request with a cap, a time limit for each job, and the state of each request visible
    on the issue.
  - The rules proposed for the machine, and for checking that results came from it, are in
    [Policy for the benchmark machine](bench-machine-policy.md).

## Done when

A proposal is agreed, the system is built, and it reproduces a recent controlled run of the present suite.
