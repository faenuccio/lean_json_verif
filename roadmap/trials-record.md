# Record of trials

**Planned.** Many ideas were tried and not adopted: some were slower, some gained too little for the proof they would need, and
some had no workload to show a gain. The evidence is kept, but it is spread over several places:

* `docs/proposals/performance.md`: 3,196 lines in the order the work happened, with each idea, its measurement and the decision
  (for example M1, M3, P2 and S7, "rejected").
* "Ideas to leave closed" in `docs/proposals/performance-followup.md`.
* The rows marked done in [issue #44](https://github.com/faenuccio/lean_json_verif/issues/44): short typed floats, wider float
  fusion, materialising escapes, the tree's construction floor, the typed fallback, retained documents.
* Result folders in `bench/results/` with no index, and branches such as `trial/typed-quick` and `trial/num64`.

The plan is one tidy record: a folder with a file for each trial. Each file gives:
- the idea and its expected gain;
- what was built (commit or branch);
- how it was measured (issue and results folder);
- the result;
- the decision and its reason;
- what would make it worth trying again.

An index lists them by area (reading, writing, numbers, strings, trees, typed data, memory). `performance.md` stays as the
history, and points to the record. A parked item of this roadmap links to its trial.

## Done when

Every idea that was measured and not adopted has a file, the index lists them, and the places above point to it.
