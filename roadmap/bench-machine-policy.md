# Policy for the benchmark machine

**Planned; a draft, with most decisions open.** Controlled runs are made on one machine kept for the purpose. It takes
`[benchmark]` issues from this repository and returns results as pull requests. Today nothing shows that a results folder came
from that machine, or that its files were not changed afterwards. This page sketches the rules; the details will be settled
later.

## Decided

A request runs only once its issue carries the label `bench-approved`. The machine checks in the issue's timeline who added it
(who may do so is question 4). The approval covers the issue text as it was when the label was added: an edit after that lapses
it. The machine reads only the issue text, never comments, and polls GitHub rather than accepting connections.

## Proposed

* **What it builds:** exact commits only, from an allowlist of repositories, with toolchains and inputs pinned by hash.
* **How it runs:** as an unprivileged user, with no credential present while code is built or run. A separate step uploads the
  results with a token whose only rights are to push to the machine's fork and open pull requests from it. The machine is never
  a self-hosted Actions runner.
* **How much:** one queue, a budget per request, and a cap per job and per day; a second label, `bench-long`, allows more.
* **Provenance:** results pull requests come from an identity kept for the machine. Each results folder holds a manifest of file
  hashes, the approved issue and the commits built, signed with a key that never leaves the machine (a file, not a commit
  signature, since squash merges drop those). A CI check, with the public key kept where only maintainers may change it, runs on
  every change to `bench/results/`: a machine-written file must match a signed manifest, and removing a manifest fails. Only
  files written by people and any unsigned earlier results (question 5) are left out.
* **Machine files and human files apart:** the generated report is never edited; conclusions written by people go in a separate
  file, such as `findings.md`.

## Questions

1. **Identity:** a GitHub App or a separate account?
2. **Key:** held in hardware from the start, or a key file at first?
3. **Budgets:** how many hours per job and per day (3 and 12 proposed)?
4. **Approvers:** anyone with write access, or named maintainers only?
5. **Earlier results:** keep those before a cut-off date as unsigned history?
6. **Operator code:** where does the code that runs the machine live, and who reviews it?
7. **Outsiders:** should the machine refuse issues opened by non-collaborators, even when labelled?
8. **Code from forks:** GitHub serves a fork's commits by hash through this repository. Must the commits built be reachable from
   a protected branch, or does the label mean that the approver has read the code?

## Done when

The questions are answered, the machine follows these rules, and the CI check of the signed manifests runs on every change to
`bench/results/`.
