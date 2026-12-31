import VersoManual
import JsonLib

open Verso.Genre Manual

#doc (Manual) "Using JsonLib" =>
%%%
shortTitle := "Using JsonLib"
%%%

JsonLib is a JSON library for Lean. Choose an interface based on what you want to get back.

* {ref "typed-data"}[Typed data]. Read and write your own types when you know the shape you need.
* {ref "documents"}[Documents and nodes]. Check the whole input, then use a few values or inspect the original text.
* {ref "trees"}[JSON trees]. Build or edit a JSON value, or access array elements by index.

The choice affects how much is decoded up front, what stays in memory, and how much work later lookups take.

For streamed input, read a document in chunks, process JSON Lines, or fold over the elements of a large array. The {ref "streaming"}[streaming page] explains what each reader keeps in memory.

*Setup.* Use `JsonLib` for the library and `JsonLibVerif` for the proofs. The default build is all Lean. Set `cRoutines = "true"` in the Lake requirement options to enable optional C routines that can improve performance. See the [Lake configuration](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib/README.md#guide) and the [speed and memory benchmarks](https://github.com/faenuccio/lean_json_verif/blob/master/bench/README.md).

*Read policies.* By default, looking up a repeated name selects its last occurrence. For input you don’t control, bound what you read and choose suitable parser limits. See {ref "options-and-errors"}[Policies, limits, and errors].

*Conformance.* The parsers and writers are proved to conform to [JsonSpec](https://github.com/faenuccio/lean_json_verif/blob/master/json_spec/README.md), the formal specification of JSON (RFC 8259), under their declared policies and limits. See the [guarantees](../guarantees/) for the theorem statements and their scope.

# Typed data
%%%
tag := "typed-data"
file := "typed-data"
number := false
%%%

Read into a type that has a `FromJson` instance, and write values that have a `ToJson` instance. Derive these instances for your types, or supply your own. If you already have bytes, start with `fromBytes?`. If you already have a node, decode it directly.

See [layered configuration](https://github.com/faenuccio/lean_json_verif/blob/master/examples/Config.lean) and [bounded request bodies with structured errors](https://github.com/faenuccio/lean_json_verif/blob/master/examples/Orders.lean).

## Read and write

{docstring JsonLib.fromString?}

{docstring JsonLib.fromBytes?}

{docstring JsonLib.fromJson?}

{docstring JsonLib.toJsonString}

## Limit numeric expansion
%%%
tag := "typed-integer-expansion-budget"
%%%

Use these when the total cost of expanding decimal exponents matters. The budget counts zeros across the JSON input, including numbers in fields the decoder skips. It is separate from the byte limit and the per-number `maxZeros` setting.

{docstring JsonLib.fromStringWithin?}

{docstring JsonLib.fromBytesWithin?}

## Define the wire format for a type

For derived records, an absent field uses its default or, for an optional field without one, becomes `none`. An explicit `null` is decoded as a value. Use `@[json_names]` to rename fields or constructors and `@[json_strict]` to reject unknown fields. Apply strictness separately to nested types and select duplicate-name handling in the read options. Keep the tree or original bytes if you need to forward unknown fields.

{docstring JsonLib.FromJson +hideStructureConstructor}

{docstring JsonLib.ToJson +hideStructureConstructor}

# Documents and nodes
%%%
tag := "documents"
file := "documents"
number := false
%%%

Use a `Doc` when you need to inspect input or extract selected values. Parsing checks and indexes the whole input. Nodes let you inspect its structure, decode what you need, and refer back to the original text.

## Open a document

{docstring JsonLib.Doc +hideFields +hideStructureConstructor}

{docstring JsonLib.Doc.parse}

{docstring JsonLib.Doc.parseBytes}

{docstring JsonLib.Doc.root}

{docstring JsonLib.Doc.node?}

{docstring JsonLib.Doc.bytes}

{docstring JsonLib.Doc.options}

## Inspect a value

{docstring JsonLib.Doc.Node +hideFields}

{docstring JsonLib.Doc.Node.kind}

{docstring JsonLib.Doc.Node.isNull}

{docstring JsonLib.Doc.Node.isString}

{docstring JsonLib.Doc.Node.bool?}

{docstring JsonLib.Doc.Node.str?}

{docstring JsonLib.Doc.Node.units?}

{docstring JsonLib.Doc.Node.num?}

{docstring JsonLib.Doc.Node.int?}

{docstring JsonLib.Doc.Node.nat?}

{docstring JsonLib.Doc.Node.float?}

{docstring JsonLib.Doc.Node.size}

## Navigate

Use `find?` to distinguish a missing path from a navigation error, `lookup?` when both should count as absent, and `atPointer?` for JSON Pointers. Lookups scan members or elements. For repeated access to a large object, enumerate its members once or decode it into a map.

{docstring JsonLib.Doc.Node.get?}

{docstring JsonLib.Doc.Node.at?}

{docstring JsonLib.Doc.Node.find?}

{docstring JsonLib.Doc.Node.lookup?}

{docstring JsonLib.Doc.Node.atPointer?}

## Visit children

Use `allMembers?` to inspect every occurrence of a member name. Use `members?` for the names and values selected by the read policy. Arrays also support `for` iteration.

{docstring JsonLib.Doc.Node.elems?}

{docstring JsonLib.Doc.Node.foldElems}

{docstring JsonLib.Doc.Node.members?}

{docstring JsonLib.Doc.Node.allMembers?}

{docstring JsonLib.Doc.Node.foldMembers}

## Decode or convert

{docstring JsonLib.Doc.decode?}

{docstring JsonLib.Doc.Node.decode?}

{docstring JsonLib.Doc.Node.decodeAt?}

{docstring JsonLib.Doc.Node.decodeWithin?}

{docstring JsonLib.Doc.Node.zeros}

{docstring JsonLib.Doc.Node.zerosOf}

{docstring JsonLib.Doc.Node.toJson}

## Locate the original text

Use `source` to forward a selected value verbatim. Keep the original input bytes for exact whole-document forwarding. Use a source position when a path is ambiguous, such as when a name occurs more than once.

{docstring JsonLib.Doc.Node.source}

{docstring JsonLib.Doc.Node.position}

{docstring JsonLib.Doc.Node.entry}

## Build a custom decoder

{docstring JsonLib.Doc.Decode}

{docstring JsonLib.Doc.Node.field}

{docstring JsonLib.Doc.Node.fail}

{docstring JsonLib.Doc.Node.wrongType}

{docstring JsonLib.Doc.Error}

{docstring JsonLib.Doc.Error.locate}

# JSON trees
%%%
tag := "trees"
file := "trees"
number := false
%%%

Use a `Json` tree to construct or edit a JSON value. A tree keeps the value, so writing it can change formatting, member order, and number spelling. Use a document if you need to examine the original text.

## Parse or construct

Use `json%` for literals with optional Lean values or `mkObj` for keys and values built at runtime.

{docstring JsonLib.Json}

{docstring JsonLib.Json.parse}

{docstring JsonLib.Json.parseBytes}

{docstring JsonLib.Json.num}

{docstring JsonLib.Json.mkObj}

{docstring JsonLib.Names}

{docstring JsonLib.Names.ofKeys?}

## Inspect and navigate

Array access uses the index directly. Object lookup scans the keys. For many lookups in a large object, consider a map.

{docstring JsonLib.Json.kind}

{docstring JsonLib.Json.isNull}

{docstring JsonLib.Json.bool?}

{docstring JsonLib.Json.str?}

{docstring JsonLib.Json.num?}

{docstring JsonLib.Json.int?}

{docstring JsonLib.Json.nat?}

{docstring JsonLib.Json.elems?}

{docstring JsonLib.Json.members}

{docstring JsonLib.Json.get?}

{docstring JsonLib.Json.at?}

{docstring JsonLib.Json.find?}

{docstring JsonLib.Json.atPointer?}

## Edit or compare

Use `set` to assign a value, `modify` to update an existing value, and `erase` to remove one. A merge patch follows its own rules, including removal for null-valued object members in the patch. Tree equality with `==` compares values and ignores object member order.

{docstring JsonLib.Json.set}

{docstring JsonLib.Json.modify}

{docstring JsonLib.Json.erase}

{docstring JsonLib.Json.mergePatch}

{docstring JsonLib.Json.hash}

## Write

For canonicalizing received bytes, reject duplicate names and lone surrogates during parsing. `writeCanonical` refuses numbers whose shortest binary64 rendering would change their value. See the [canonicalization recipe](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib/README.md#a-tree).

{docstring JsonLib.Json.write}

{docstring JsonLib.Json.writeBytes}

{docstring JsonLib.Json.writeTo}

{docstring JsonLib.Json.appendTo}

{docstring JsonLib.Json.writeCanonical}

## Case analysis in proofs

{docstring JsonLib.Json.casesNum}

{docstring JsonLib.Json.num_or_not}

# Numbers
%%%
tag := "numbers"
file := "numbers"
number := false
%%%

`JsonNumber` preserves the exact value of a JSON number, including scientific notation. It stores the coefficient and exponent separately, so large exponents stay compact.

## Construct and inspect

{docstring JsonLib.JsonNumber}

{docstring JsonLib.JsonNumber.make}

{docstring JsonLib.JsonNumber.zero}

{docstring JsonLib.JsonNumber.ofInt}

{docstring JsonLib.JsonNumber.ofFloat?}

{docstring JsonLib.JsonNumber.isInteger}

{docstring JsonLib.JsonNumber.integerDigits}

{docstring JsonLib.JsonNumber.isShortest}

{docstring JsonLib.JsonNumber.compare}

## Convert to a number type

If you don’t control the input, use a {ref "bounded-number-conversions"}[bounded conversion] for an arbitrary-precision integer or rational. To limit expansion across an entire typed decode, use a {ref "typed-integer-expansion-budget"}[total expansion budget].

### Bounded conversions
%%%
tag := "bounded-number-conversions"
%%%

{docstring JsonLib.JsonNumber.toIntUpTo?}

{docstring JsonLib.JsonNumber.toNatUpTo?}

{docstring JsonLib.JsonNumber.toRatUpTo?}

### Unlimited conversions

{docstring JsonLib.JsonNumber.toInt?}

{docstring JsonLib.JsonNumber.toNat?}

{docstring JsonLib.JsonNumber.toRat}

### Floating-point and fixed-width conversions

{docstring JsonLib.JsonNumber.toFloat}

{docstring JsonLib.JsonNumber.toUInt8?}

{docstring JsonLib.JsonNumber.toUInt16?}

{docstring JsonLib.JsonNumber.toUInt32?}

{docstring JsonLib.JsonNumber.toUInt64?}

{docstring JsonLib.JsonNumber.toUSize?}

{docstring JsonLib.JsonNumber.toInt8?}

{docstring JsonLib.JsonNumber.toInt16?}

{docstring JsonLib.JsonNumber.toInt32?}

{docstring JsonLib.JsonNumber.toInt64?}

{docstring JsonLib.JsonNumber.toISize?}

# Policies, limits, and errors
%%%
tag := "options-and-errors"
file := "options-and-errors"
number := false
%%%

Choose read policies where input enters your application. A `Doc` can retain all member occurrences and the code units of escaped strings. A `Json` tree requires distinct names and Lean strings, so it rejects cases it cannot represent under the chosen policy.

## Read policies and limits

If you don’t control the input, bound how many bytes you receive before passing them to the parser. `maxBytes` limits the input handled by the parser. `Doc` checks the other text limits after indexing. Use the {ref "typed-integer-expansion-budget"}[expansion budget] when decoding arbitrary-precision integers.

{docstring JsonLib.ReadOptions}

{docstring JsonLib.RepeatedNames}

{docstring JsonLib.LoneSurrogates}

{docstring JsonLib.Limits}

## Write options

{docstring JsonLib.WriteOptions}

{docstring JsonLib.Layout}

## Error information

A parse error concerns the input text. A decode error concerns a requested value or type. Read errors distinguish these cases. Use a parser position for the input location and a decode path for the route to a value where available.

{docstring JsonLib.ReadError}

{docstring JsonLib.ParseError}

{docstring JsonLib.ParseError.Kind}

{docstring JsonLib.DecodeError}

{docstring JsonLib.DecodeError.Kind}

{docstring JsonLib.Position}

{docstring JsonLib.PathSegment}

{docstring JsonLib.Expected}

{docstring JsonLib.LimitKind}

{docstring JsonLib.JsonKind}

{docstring JsonLib.ParseError.Kind.describe}

{docstring JsonLib.DecodeError.Kind.describe}

{docstring JsonLib.describePath}

## JSON Pointers

{docstring JsonLib.Pointer}

{docstring JsonLib.Pointer.root}

{docstring JsonLib.Pointer.parse?}

{docstring JsonLib.Pointer.ofPath}

{docstring JsonLib.DecodeError.pointer}

# Streaming
%%%
tag := "streaming"
file := "streaming"
number := false
%%%

Choose a reader based on what can be processed independently. A chunked document reader checks and keeps one whole document. JSON Lines lets you process records separately, and the array fold lets you process elements without building the whole array in memory. Memory still depends on the elements, metadata, chunks, and results you retain.

## Read one document in chunks

`Doc.parseStream` waits for EOF before returning a document. When the bytes are already available, `Doc.parseBytes` avoids the incremental scan. For messages on an open connection, use framing such as JSON Lines.

{docstring JsonLib.Doc.parseStream}

{docstring JsonLib.Reader.start}

{docstring JsonLib.Reader.feed}

{docstring JsonLib.Reader.finish}

{docstring JsonLib.Reader.read}

{docstring JsonLib.Reader.readSource}

## Process JSON Lines

Use a fold to handle lines as they arrive. Use block reads when throughput matters and per-line delivery can wait for a block. `LineReader.readParallel` is for lines already in memory. See [JSON Lines with selective decoding](https://github.com/faenuccio/lean_json_verif/blob/master/examples/Logs.lean).

{docstring JsonLib.Doc.foldLines}

{docstring JsonLib.Doc.foldLinesOfFile}

{docstring JsonLib.LineReader.start}

{docstring JsonLib.LineReader.feed}

{docstring JsonLib.LineReader.finish}

{docstring JsonLib.LineReader.read}

{docstring JsonLib.LineReader.readParallel}

{docstring JsonLib.LineReader.foldSource}

## Process the elements of one array

Select the root array or an array under a named member of the root object. A fold can reduce peak memory, with a trade-off in throughput on some workloads. Stopping early leaves the suffix unchecked. A later error can arrive after earlier elements have been delivered, so stage effects until completion if the whole input must pass before you act.

{docstring JsonLib.foldArray}

{docstring JsonLib.foldArrayOfFile}

{docstring JsonLib.ArrayAt}

{docstring JsonLib.StreamOptions}

{docstring JsonLib.StreamError}

{docstring JsonLib.StreamEnd}

{docstring JsonLib.ArrayReader.start}

{docstring JsonLib.ArrayReader.feed}

{docstring JsonLib.ArrayReader.Fed}

{docstring JsonLib.ArrayReader.finish}

{docstring JsonLib.ArrayReader.foldPieces}

{docstring JsonLib.ArrayReader.foldSource}

{docstring JsonLib.ArrayReader.read}
