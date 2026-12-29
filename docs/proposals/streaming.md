# Streaming JSON in JsonLib

**Status: decided on 2026-12-30.** Oliver handed the open scope question in issue #44 to the implementer, who decided it from the evidence below; Oliver can overrule it. The first streaming interface folds one array element by element: the top-level array, or the array value of one named member of a top-level object, such as `/features` in a GeoJSON FeatureCollection. This document states the contract, the evidence and the plan for proofs and measurements. The research that led to it is kept at the end. [Original streaming design](library-design.md#132-data-larger-than-memory)

## Decision

**Both shapes are in the first version.** The documented workload, a GeoJSON FeatureCollection, keeps its records in a root member, as do many API exports (`{"data": [...]}`). Database and archive exports often write a top-level array. With top-level arrays alone, the main workload would need a preprocessing step. The named member adds one state machine around the array: names, a colon, other member values that are checked and kept, and the end of the object. It needs no event interface and no general paths. `ArrayAt` names the target (`.root` or `.member name`), so deeper paths can be added later without changing existing calls.

The readers studied below can all reach `/features`, but by caller navigation (Jackson, Go), a path prefix (ijson) or a typed wrapper (serde, whose other fields come back after the whole value, the model for returned members). JsonLib fixes the path to one root member, which keeps the contract and its proof small. Unlike the defaults of those readers, it reports completion only after the end of the input.

**Other root members are returned, not observed.** An earlier draft proposed a callback for each non-target member. Instead the other members are checked, kept as `Json`, and returned with `complete`. An importer stages its writes, then checks metadata such as `type: "FeatureCollection"` after the fold completes and before it publishes. A missing or repeated member is then visible in one place, whether it stood before or after the array.

**Frame, then decode.** A scan that follows strings and brackets finds the bytes of each element. The element is then read alone by `fromBytes?` into the caller's type; a caller who wants trees uses `Json` through its `FromJson` instance. Separators, the array, the object and the end of the input are checked byte by byte. Decoding typed elements in place in the input block, without copying them, is deferred: it needs a proof that the reader from the text depends only on the bytes of the value. The measurements below bound its gain.

### Contract

- **Sources.** A pure reader takes the input in pieces cut anywhere (`ArrayReader.feed` and `finish`). `foldArray` reads an `IO.FS.Stream` to its end in blocks, and `foldArrayOfFile` a file. The callback has the type `β → α → m (ForInStep β)`: `.yield` goes on and `.done` stops. An exception raised in `m` ends the fold and is passed on.
- **Order and completion.** The callback runs once for each element, in order, as soon as the element has been read. `StreamEnd.complete acc count others` is returned only after the array, the enclosing object, trailing whitespace and the end of the input have been checked. `StreamEnd.stopped acc count` is returned when the callback asks to stop: no byte after the last byte of that element is examined, so it never means that the input was checked, and it carries no other members. A missing target, a target that is not an array, and every syntax, size, depth or decoding failure are errors. The callbacks that already ran may have had effects, so an importer that needs all or nothing stages its writes and publishes only after `complete`.
- **Options for an element.** Each element is read with the caller's `ReadOptions`, except that `skipBom` is off, `maxBytes` is lifted (the whole-input limit is checked by the reader), and `maxDepth` is reduced by the depth around the element: 1 for `.root`, 2 for `.member`. So `{"features": [[]]}` has depth 3, as for `Doc.parseBytes`.
- **Limits.** `maxElementBytes` (16 MiB by default) bounds one element, counted in source bytes from its first byte to its last; the error gives the element's index and starting position. `maxOtherBytes` (1 MiB by default) bounds the other members together, counted in source bytes of their names with quotes and of their values, before and after the array; the error is at the first byte beyond the limit. `maxDepth` and `maxBytes` apply to the whole input. As in `Limits`, a skipped byte order mark does not count toward `maxBytes`.
- **Other members.** `others` lists the other root members in source order, under `repeatedNames`: `reject` refuses a repeated name, `keepFirst` and `keepLast` keep the first or the last occurrence, and `keepAll` keeps every occurrence. Inside each kept value the rules of a tree apply, as in `Json.parseBytes`: there `keepAll` and `onAccess` act as `reject`. A repeated target member is always an error, whatever the policy, also when the two names are spelled with different escapes. Names are compared after decoding.
- **Shape errors.** For `.root`, a text that is a value but not an array fails with `notArray` at its first byte. For `.member`, a text that is not an object fails with `notObject` at its first byte, a target value that is not an array fails with `notArray` at its first byte, a missing target fails with `missingMember` once the end of the object has been read, and a repeated target fails with `repeatedMember` at the second name.
- **Positions.** Positions follow `Position` and refer to the whole input: offset in bytes from 0, line from 1, column in characters from 1. A byte order mark is skipped only at the start of the input and only with `skipBom`; positions count its three bytes, as `Doc.parseBytes` does. A decoding error is moved to the whole input: its path starts with the member name, for `.member`, and the element's index, and its position is shifted by the element's start.
- **Precedence.** The reader reports the first refusal it meets reading the input in order. A syntax error, a limit and a shape error stand at their byte. An element is decoded when its last byte has been read, so its decoding error, or a refusal by an option such as `repeatedNames := .reject`, comes before a syntax error later in the input. `Doc.parseBytes` checks the whole text first, so it reports a later syntax error instead. It also checks `maxBytes` before any syntax, while the reader reports a syntax error that stands before the limit. Apart from these orders, an error of the reader is the error of `Doc.parseBytes` on the whole text, with the same kind and position.
- **Memory.** The reader holds one input block, one element and its decoding temporaries, and the kept members. What the callback retains is the caller's.

### Evidence

These are exploratory local measurements on one Apple-silicon Mac, not controlled runs, with a warm page cache and the file read included. The input is the pinned New York building-footprints FeatureCollection (1,346,408,641 bytes, 4,972,497 features, SHA-256 `be98dc26355e97796b7701ab0799e89a139c4c81b0986cba6c3bb37ee8049c55`), read into a typed `Feature` record of a polygon and two properties. The prototype ran on JsonLib `ea05366`; the implementation PR adds it, its benchmark and the corpus generator.

| Read | Runs | Time | Peak RSS |
| --- | --: | --: | --: |
| Typed fold of `/features` (prototype) | 2 | 4.26 s | 42 MB |
| Whole file with `fromBytes?` into one typed collection | 1 | 2.17 s | 7.39 GB |
| The same features as JSON Lines, `Doc.foldLinesOfFile` and a typed decode per line | 1 | 3.63 s | 42 MB |

The fold reads at about 300 MB/s. Its peak memory equals that of JSON Lines and is mostly the fixed memory of the process. It was measured at one input size; the measurement plan below checks that it does not grow with the number of elements. The whole-file read exits without freeing its values, so its time leaves out the deallocation that takes about 14% of the fold's samples. In the fold's profile the framing scan takes about 18% of the samples, which bounds what decoding in place could save, together with the copy of each element.

A fixed acceptance corpus of 40 inputs covers both shapes, late syntax errors after many elements, repeated target members with literal and escaped names, missing and repeated metadata, oversized elements and other members, a byte order mark, invalid UTF-8 and typed field errors. The inputs under 4 KiB were read under every two-way cut and as one-byte pieces, and the larger ones in 64-byte, 4 KiB and 64 KiB blocks and in two halves: 4,572 runs in all. Each run was compared with a reference that parses the whole text with `Doc.parseBytes`, reads the target array's elements and the other members from that document, and applies the rules on shape and on a repeated target. Every run gave the same elements, other members, error kind and error position. No corpus input exercises the orders of precedence above, so the comparison was exact; the implementation tests add such inputs.

## Acceptance examples

These cases define the tests of the implementation. The import cases use a deterministic FeatureCollection of 2,050 valid features, a staging batch of 500 records and a limit of 1 MiB per feature.

| Case | Required result |
| --- | --- |
| A top-level array of three typed values, then an empty array | Three callbacks in order, then `complete`. The empty array returns the initial state with no callback, then `complete`. |
| A FeatureCollection with `features` before or after a valid `type` member | Each feature reaches the fold once, in order. `complete` returns `type` among the other members. |
| `features` missing, not an array, or repeated, also with an escaped name | `missingMember`, `notArray` or `repeatedMember`. A repeat after features have been delivered fails after those callbacks; never `complete`. |
| An import of the 2,050 features in batches of 500 | Four full batches and a tail of 50 are staged. The importer publishes exactly 2,050 records after `complete`. |
| After four batches: the root `}` missing, malformed metadata after `features`, or non-whitespace after the root | A syntax error at its position in the whole input. The importer discards the staged batches and publishes nothing. |
| `type` missing, wrong or repeated, or another metadata name repeated | `complete` returns the other members as the policy keeps them, and the importer refuses to publish. With `repeatedNames := .reject`, a repeated name is an error. |
| An element over 1 MiB, or an element with a typed field error | `elementTooLarge` before the element reaches the callback, or a decoding error with the element's index and the field's path. No publication. |
| The callback stops before an invalid later feature | `stopped`, distinct from `complete`. An importer cannot publish on it. |
| Input split inside UTF-8, an escape, an exponent or a delimiter, or an injected I/O failure | The same elements and outcome as the input in one piece. An I/O failure is an error, never `complete`. |
| Decoding and syntax errors in either order, and a text over `maxBytes` with an earlier syntax error | The first refusal in input order, as stated under precedence. |

## What works today

`Reader.feed` and `Doc.parseStream` accept arbitrarily split input, but `Reading` retains the bytes of the whole text. The fast path checks each chunk for an early syntax error and `finish` parses the collected bytes again to build the document. This handles incremental arrival, with the memory requirements of a whole `Doc`. [Reader implementation](../../json_lib/JsonLib/Reader.lean) · [Chunking guarantees](../../json_lib_verif/ChallengeLib.lean)

`Doc.foldLinesOfFile` already handles files larger than memory when they are JSON Lines. The separator is a newline and each record is its own JSON document. A single JSON array has different framing: newlines may appear between tokens, and commas may occur inside strings and nested values. Keep the existing line reader for NDJSON, including the con-leche experiment. [JSON Lines implementation](../../json_lib/JsonLib/Lines.lean) · [RFC 8259 array grammar](https://datatracker.ietf.org/doc/html/rfc8259#section-5) · [Con-leche benchmark plan](performance-followup.md#con-leche-benchmark)

## Implementation notes

The reader is a pure state machine fed with pieces. Between elements it reads byte by byte. Inside an element, or another member, a scan follows strings and brackets and records the depth and the kinds of the open brackets; a string that ends in the piece is passed over by the library's `stringEnd`, which checks it as it goes. When the element ends, its bytes go to `fromBytes?`, or to `Json` for another member, with the options above. The scan stops early at a bracket of the wrong kind or beyond the depth limit, so that `fromBytes?` reports the error where it stands. Lines and columns are not counted while reading: the reader keeps them for the start of the current piece, counts them in the piece only when a position is needed, and once at the end of each piece with the library's search for line ends. The existing JSON Lines reader stays the interface for newline-delimited input. [Existing stream guide](../../json_lib/README.md#streams)

## Proofs and measurements

The guarantees will be stated in `ChallengeLib.lean` as for the other readers:

- **Pieces.** However the input is cut, the fold gives the same result: `read ps = read [join ps]`.
- **Agreement.** If the fold completes, `Doc.parseBytes` with the element options above accepts the whole input, the target array's elements decode in order to the values the callback received, and the other members are those of the root, kept as `repeatedNames` says, without the target.
- **Errors.** An error is the first refusal in input order, as stated under precedence; where no element was decoded or refused before it, it is the error of `Doc.parseBytes` on the whole input.
- **Stop.** If the fold stops, the input up to the last delivered element is a prefix of a JSON text.

New proof work lies in relating the element read alone to the same bytes inside the whole input, positions included. Decoding in place, without the copy, needs a further theorem: the reader from the text depends only on the bytes of the value it reads. That theorem is the condition for taking up the deferred fused path.

Measure throughput, peak RSS as the input grows, and the time to the first element, with varying element and block sizes, an oversized element, a late error and nested values. Use JSON Lines with the same records as the framing comparison, and the whole-file read as the in-memory comparison. A Jackson array iterator is a useful external baseline if the adapters produce comparable typed results. [Benchmark method](../../bench/README.md#method)

A writer that emits `[` followed by one encoded value at a time can be a separate follow-up. It needs its own close and failure semantics, because an output error can leave a partial array. [Current writer](../../json_lib/JsonLib/Write.lean)

Use the [execution plan](performance-followup.md#execution-plan) for issue updates, claim-by-claim review and merging.

## Research before the decision

The sections below are the research that led to the decision, kept as written.

### Broader feature options

| Approach | What it buys | Cost and fit |
| --- | --- | --- |
| **Fold one top-level array element at a time** | Delivers one ordinary value or typed record to the caller. Existing decoding and per-object policies apply inside each element. | Fits exports made of bounded records. Jackson’s `ObjectReader.readValues` supports the same wrapped-sequence use case. [Jackson API](https://www.javadoc.io/static/tools.jackson.core/jackson-databind/3.2.4/tools.jackson.databind/tools/jackson/databind/ObjectReader.html) |
| **Expose a token or event stream** | Lets callers walk nested paths without materializing each complete element. A chunked string or number event could handle individual tokens larger than memory. | A separate interface and proof. Consumers need policies for incomplete streams, duplicate keys and large tokens. Applying last-wins or rejecting duplicates in a huge object may require retaining names or spilling to disk. An event interface can deliver encountered members in order. `ijson` illustrates both event streams and selecting elements at nested paths. [ijson interfaces](https://github.com/ICRAR/ijson) |
| **Keep an index or spill it to disk** | Could support random access on very large documents. | Serves a different workload. The current `Doc` assumes addressable in-memory bytes and an index. A file-backed representation needs its own ownership, random-access and failure model. |

### How other readers stream

| Reader | What it streams and how |
| --- | --- |
| **Jackson** | `ObjectReader.readValues(InputStream)` uses a buffered token parser and returns a `MappingIterator`. For a wrapped array, it binds one element at a time directly from parser tokens. The ordinary typed iterator is a comparable workload for our proposed fold. [Jackson 3.3.1 `ObjectReader`](https://github.com/FasterXML/jackson-databind/blob/jackson-databind-3.3.1/src/main/java/tools/jackson/databind/ObjectReader.java#L1681) |
| **Go `encoding/json`** | The caller consumes the opening bracket with `Token`, checks `More`, and calls `Decode` once per element. `Decode` scans a complete value into a reusable input buffer and unmarshals that byte range. This is a close precedent for framing first and decoding second. [Array streaming example](https://pkg.go.dev/encoding/json#example-Decoder-Token) · [Decoder implementation](https://github.com/golang/go/blob/master/src/encoding/json/stream.go) |
| **Serde JSON** | A `deserialize_seq` visitor calls `SeqAccess.next_element` to decode one element into the requested type and update an accumulator without a `Vec` for the array. With reader input, use a buffered source. `StreamDeserializer` is a separate iterator over successive top-level values. [Array visitor example](https://serde.rs/stream-array.html) · [StreamDeserializer](https://docs.rs/serde_json/latest/serde_json/struct.StreamDeserializer.html) |
| **RapidJSON and nlohmann/json** | Both offer SAX callbacks from stream input. The parser reports keys, scalar values and container boundaries, and the handler decides what to retain. RapidJSON has a fixed-size `FileReadStream` buffer and can drive one token at a time with `IterativeParseNext`. nlohmann’s `sax_parse` can read from a stream and report events without building a DOM. These paths differ from the DOM adapters used in our existing benchmarks. [RapidJSON input buffering](https://rapidjson.org/md_doc_stream.html) · [RapidJSON SAX API](https://github.com/Tencent/rapidjson/blob/master/doc/sax.md) · [nlohmann SAX API](https://nlohmann.github.io/json/api/basic_json/sax_parse/) |
| **ijson** | Provides chunk-fed parsing via YAJL or a pure Python backend. It exposes events or assembles only the values matching a prefix, such as `item` for a top-level array and `records.item` for a nested array. It supports both file reads and caller-fed chunks. [ijson APIs and backends](https://github.com/ICRAR/ijson) |
| **simdjson** | `parse_many` and `iterate_many` batch structural scans and reuse parser storage across documents in padded input. The caller can also feed successive buffers and carry the unfinished suffix forward. `comma_delimited_array` can yield elements of one array, but expects the whole array in the supplied buffer and does not enforce the full outer-array grammar. Its chunked comma-delimited example leaves outer framing to the caller. [Pinned `iterate_many` documentation](https://github.com/simdjson/simdjson/blob/e1aec421bdbb6c0c177ba2c7c8ebb353faa11f5b/doc/iterate_many.md) |
| **yyjson and Yojson** | yyjson’s incremental reader advances through a growing prefix of a full-size input buffer and returns a completed DOM. Yojson’s `seq_from_channel` and `lineseq_from_channel` return one complete top-level value per iteration, with the latter using newline framing. An array is one value for those APIs. CPython’s standard `json.load` reads the entire file before decoding. [yyjson incremental API](https://ibireme.github.io/yyjson/doc/doxygen/html/api.html#incremental-reading) · [Yojson sequence API](https://ocaml-community.github.io/yojson/yojson/Yojson/Safe/index.html) · [CPython `json.load`](https://github.com/python/cpython/blob/3.14/Lib/json/__init__.py) |

Use Go’s `Token` + `Decode` pattern to compare the cost of a scan followed by a decode. Use Jackson or Serde’s sequence visitor to compare a reader that binds each element from parser state. For both comparisons, verify that the harness consumes the closing bracket and checks end of input. SAX is a separate benchmark unless the handler also builds the same typed values. Reusing the current benchmark library names alone would leave the DOM versus streaming distinction out of the results.
