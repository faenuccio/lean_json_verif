# One large array, element by element

`lake exe streambench` measures `foldArrayOfFile` on a FeatureCollection of building footprints, next to the same features as JSON
Lines (`Doc.foldLinesOfFile` and a typed decode per line) and the whole text read at once with `fromBytes?`. Each run reads the
features into a typed record of a polygon and two properties, and prints the number of points, so that the decoded values are used.

The input of the measurements in [the proposal](../../docs/proposals/streaming.md#evidence) is `NewYork.geojson` from Microsoft's US
Building Footprints (release 2), 1,346,408,641 bytes with 4,972,497 features, SHA-256
`be98dc26355e97796b7701ab0799e89a139c4c81b0986cba6c3bb37ee8049c55`.

```
lake -R build
.lake/build/bin/streambench typed features NewYork.geojson   # the fold, typed
.lake/build/bin/streambench check features NewYork.geojson   # the fold, elements checked and dropped
.lake/build/bin/streambench json features NewYork.geojson    # the fold, trees
.lake/build/bin/streambench whole NewYork.geojson            # the whole text, typed
.lake/build/bin/streambench lines features NewYork.geojson NewYork.jsonl
.lake/build/bin/streambench jsonl NewYork.jsonl              # JSON Lines, typed
```

The library is built in its fast mode, with its routines in C (`options = { cRoutines = "true" }` in `lakefile.toml`), as it was measured
before they became opt-in; without that option it is all in Lean. `-R` has Lake read the options again, which it otherwise keeps.

Measure peak memory with `/usr/bin/time -v` (Linux) or `/usr/bin/time -l` (macOS). The whole-text run exits without freeing its
values, so its time leaves out the deallocation that the fold pays for each element. Controlled runs go through a `[benchmark]`
issue made from [the template](../../.github/ISSUE_TEMPLATE/precise-benchmark.md).
