# Policy for the benchmark machine

**Planned; a draft for decision.** Controlled runs are made on one machine kept for the purpose. It takes requests from this
repository and returns its results as pull requests. This page proposes rules for both directions:
- who may ask for a run, what the machine will build, and how much it will do;
- how anyone can check that a set of results really came from that machine and was not changed afterwards.

Each rule below is a **proposal**. The decisions still open are listed at the end. The rules belong with the
[measurement system](measurement-system.md), but most of them can be adopted before it is built.

## Why

Today a request is an issue titled `[benchmark]`, and the results come back as a pull request opened from a maintainer's
account. GitHub cannot tell those pull requests from ones a person opened by hand. Nothing in a results folder records which
machine produced it, or proves that its files are the ones the machine wrote. The results have been trustworthy because the
people involved are, not because anything shows it. That will not last once more people can open issues or send pull requests.

## 1. Who may ask

**Decided: a label.** A request stays an issue titled `[benchmark]`. The machine runs it only once the issue carries the label
`bench-approved`, and only after checking that the label was added properly:

* **Who added it:** the machine reads the issue's timeline and checks that the label was added by someone with write access to
  this repository. A label added by anyone else is ignored.
* **What was approved:** the approval covers the issue text as it was when the label was added. The machine records a hash of
  that text. If the text is edited after the label was added, the approval lapses: the machine does not run the request and
  says so on the issue, and a maintainer must remove the label and add it again.
* **Comments are not instructions.** The machine reads only the issue text, never its comments.
* **No inbound connections.** The machine polls GitHub for labelled issues. It needs no webhook and no open port.
* **Visible approval:** when it starts, the machine comments with the hash of the text it is running and who approved it.

The label can be added by anyone with write access, so who may approve is the question of who has that access (decision 4
below).

## 2. What it will build

**Proposal.**
* **Exact commits only.** A request names commits by their full hash, never a branch or a tag.
* **Known repositories only.** The machine builds only from repositories on an allowlist that is kept on `master`: this
  repository, and the forks used for application benchmarks.
* **Pinned toolchains and inputs.** Every download and input is named with its hash, as in `bench/sources.toml` today.

## 3. How it runs

**Proposal.**
* Each job runs as an unprivileged user in a fresh working directory. The network is open only while sources are fetched.
* No credential is present while code is built or run. Results are uploaded by a separate step after the job ends.
* That step holds the only token. The token belongs to an identity kept for the machine (section 5) and can do one thing:
  push branches under `bench-results/` and open pull requests from them. It is never a person's token.
* The machine is never a self-hosted Actions runner for this public repository. That would let any pull request run code on
  it.

## 4. How much it does

**Proposal.**
* **One queue:** jobs run one at a time, in the order they were approved.
* **A budget per request:** each request declares the number of processes and an estimated time.
* **Caps:** about 3 hours per job and 12 hours per day. A maintainer can approve more with a second label, `bench-long`.
* **Overruns:** a job that exceeds its budget is stopped. What it measured is kept and marked as partial.
* **Visible states:** the machine reports each request's state (queued, running, done, failed) in a comment on the linked
  issue.

## 5. Knowing the results came from the machine

**Proposal.** There are three layers, because each one alone leaves a gap.

1. **An identity of its own.** Results pull requests come from an account or GitHub App kept for the machine, not from a
   person. That separates the machine from people, but it only proves who held the token.
2. **A signed manifest in every results folder.**
   - **What it lists:** the SHA-256 hash of every file the machine wrote; the issue number and the hash of its approved
     text; the exact commits built, the toolchain and the machine profile; and when the job started and ended.
   - **How it is signed:** the machine signs it with `ssh-keygen -Y sign`, using a key that never leaves the machine, best
     held in hardware so that it cannot be copied.
   - **How it is checked:** the public key is kept in the repository, in an allowed-signers file.
   - **Why a manifest, not signed commits:** pull requests here are merged by squashing, which replaces the machine's commits
     and would drop their signatures. The manifest is a file, so it survives the merge.
3. **A check in CI on every change under `bench/results/`.** It:
   - verifies the signature against the key in the repository;
   - checks the hash of every file the manifest lists;
   - checks that the issue the manifest names carries `bench-approved`, and that the hash matches its text at approval;
   - regenerates the report from the raw data and requires an exact match.

   Any later edit of a file the machine wrote, by anyone, fails the check.

**Machine files and human files are kept apart.** The report the machine generates is never edited. Conclusions written by
people go in a separate file, for example `findings.md`. That file is reviewed like any document and is not covered by the
signature. Today a results report is sometimes corrected in place; under this policy the correction goes in `findings.md`.

**What this cannot prove.** A signature shows that the machine's key signed the files. It cannot show that the measurement
was designed well, or that the machine was not compromised: a key held in hardware cannot be copied, but it can still be
used on a compromised machine. Reviews still check the analysis and the conclusions. Counts of instructions depend little on
the machine, so they can be checked by running again elsewhere.

## Decisions to make

1. **Identity:** a GitHub App (fine-grained, revocable, clearly a bot) or a separate account (simpler to set up)?
2. **Key:** held in hardware from the start, or a key file at first?
3. **Budgets:** are 3 hours per job and 12 hours per day right?
4. **Approvers:** anyone with write access, or named maintainers only? Named maintainers would need a list on `master` that
   the machine checks besides write access.
5. **Earlier results:** keep everything before a cut-off date as unsigned history, and require signatures after it?

## Done when

The decisions are made. The machine follows sections 1–4. Results carry a signed manifest, and the check of section 5 runs
in CI on every change to `bench/results/`.
