import VersoManual
import JsonLib
import ChallengeLib
import GuaranteesBlocks

open Verso.Genre Manual
open GuaranteesBlocks

#doc (Manual) "JsonLib guide" =>
%%%
shortTitle := "JsonLib guide"
%%%

JsonLib gives you three ways to work with JSON in Lean.

* {ref "typed-data"}[Typed data]. Read and write your own types when you know the shape you need.
* {ref "documents"}[Documents and nodes]. Inspect the original input or decode selected values.
* {ref "trees"}[JSON trees]. Build, edit, or navigate a JSON value without a fixed schema.

The choice affects how much is decoded up front, what stays in memory, and how much work later lookups take.

For streamed input, read a document in chunks, process JSON Lines, or fold over the elements of a large array. The {ref "streaming"}[streaming page] explains what each reader keeps in memory.

*Setup.* Use `JsonLib` for the library and `JsonLibVerif` for the proofs. The default build is all Lean. Set `cRoutines = "true"` in the Lake requirement options to enable optional C routines that can improve performance. See the [speed and memory benchmarks](https://github.com/faenuccio/lean_json_verif/blob/master/bench/README.md).

*Read policies.* The JSON specification leaves room for different handling of repeated object names, unpaired surrogate escapes, and a leading byte order mark. `ReadOptions` lets you choose how to handle these cases and set input limits. See {ref "options-and-errors"}[Policies, limits, and errors].

*Conformance.* The document and tree parsers and the tree writers are proved to conform to [JsonSpec](https://github.com/faenuccio/lean_json_verif/blob/master/json_spec/README.md), the formal specification of JSON (RFC 8259), under their declared policies and limits. Expand a guarantee beside the relevant API entry or task to see its Lean statement. See the {ref "proof-scope"}[scope of the proofs].

# Typed data
%%%
tag := "typed-data"
file := "typed-data"
number := false
%%%

Derive `FromJson` and `ToJson` for your types or supply your own instances. When you already have input bytes or a document node, use `fromBytes?` or {ref "document-decode"}[decode the node directly] to avoid building an intermediate tree.

## Read and write

{docstring JsonLib.fromString?}

{docstring JsonLib.fromBytes?}

:::guaranteesFor JsonLib.fromBytes?
{guaranteeDetails JsonLib.Guarantee.typed_right}

{guaranteeDetails JsonLib.Guarantee.typed_exists}

{guaranteeDetails JsonLib.Guarantee.typed_parse_error}

{guaranteeDetails JsonLib.Guarantee.typed_error}
:::

{docstring JsonLib.fromJson?}

{docstring JsonLib.toJsonString}

:::guaranteesFor JsonLib.toJsonString
{guaranteeDetails JsonLib.Guarantee.typed_write}

{guaranteeDetails JsonLib.Guarantee.typed_write_options}
:::

:::guarantees "Reading back typed data"
{guaranteeDetails JsonLib.Guarantee.typed_back}
:::

## Limit numeric expansion
%%%
tag := "typed-integer-expansion-budget"
%%%

The expansion budget counts zeros after the coefficient across all numbers in the input, including fields the decoder skips. It complements the input byte limit and the per-number `maxZeros` setting.

{docstring JsonLib.fromStringWithin?}

{docstring JsonLib.fromBytesWithin?}

:::guaranteesFor JsonLib.fromBytesWithin?
{guaranteeDetails JsonLib.Guarantee.typed_within}
:::

A part of a larger text, such as one line, is read with `fromSlice?`, in place where the reader from the text of the instance
reads it whole.

{docstring JsonLib.fromSlice?}

:::guaranteesFor JsonLib.fromSlice?
{guaranteeDetails JsonLib.Guarantee.slice_bytes}

{guaranteeDetails JsonLib.Guarantee.slice_text}
:::

## Define the wire format for a type

An absent field in a derived record uses its declared default, then `FromJson.onMissing` if available, or gives a missing-field error. A field of type `Option α` is `none` when its member is absent; a member that is there is read as an `α`, so an explicit `null` is an error unless `α` reads `null` itself. The derived writer leaves out a field that is `none`, and a default other than `none` for such a field is refused. `@[json_null_as_none]` gives the form of Lean core instead, where `null` is `none` too. A member whose name is of no field is an error; `@[json_allow_unknown]` on a type skips such members instead. Use `@[json_names]` to rename fields or constructors. {ref "options-and-errors"}[Read policies] control repeated names separately.

For guarantees about a derived reader or writer, `JsonLibVerif` supplies [deriving handlers for the proof instances](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib/README.md#what-is-proved-for-your-type).

{docstring JsonLib.FromJson +hideFields +hideStructureConstructor}

{docstring JsonLib.FromJson.read}

{docstring JsonLib.FromJson.onMissing}

{docstring JsonLib.ToJson +hideStructureConstructor}

:::guarantees "What deriving proves"
{guaranteeDetails JsonLib.Guarantee.derived_right}

{guaranteeDetails JsonLib.Guarantee.derived_instances}

{guaranteeDetails JsonLib.Guarantee.derived_back}
:::

# Documents and nodes
%%%
tag := "documents"
file := "documents"
number := false
%%%

Parsing a `Doc` checks and indexes the whole input. Use its nodes to inspect the structure, decode selected values, or recover their original bytes.

## Open a document

{docstring JsonLib.Doc +hideFields +hideStructureConstructor}

{docstring JsonLib.Doc.parse}

:::guarantees "Reading strings and UTF-8 bytes"
{guaranteeDetails JsonLib.Guarantee.strings_as_bytes}
:::

{docstring JsonLib.Doc.parseBytes}

:::guaranteesFor JsonLib.Doc.parseBytes
{guaranteeDetails JsonLib.Guarantee.doc_conforms}

{guaranteeDetails JsonLib.Guarantee.doc_accepts}

{guaranteeDetails JsonLib.Guarantee.doc_accepts_all}

{guaranteeDetails JsonLib.Guarantee.doc_enforces}

{guaranteeDetails JsonLib.Guarantee.doc_choices_forced}

{guaranteeDetails JsonLib.Guarantee.doc_limits_forced}

{guaranteeDetails JsonLib.Guarantee.index_size}
:::

See also {guaranteeRef JsonLib.Guarantee.doc_root}[what a returned document represents] and {guaranteeRef JsonLib.Guarantee.error_kind}[what parse errors report].

{docstring JsonLib.Doc.root}

:::guaranteesFor JsonLib.Doc.root
{guaranteeDetails JsonLib.Guarantee.doc_root}
:::

{docstring JsonLib.Doc.node?}

:::guaranteesFor JsonLib.Doc.node?
{guaranteeDetails JsonLib.Guarantee.doc_nodes}
:::

{docstring JsonLib.Doc.bytes}

{docstring JsonLib.Doc.options}

## Inspect a value

{docstring JsonLib.Doc.Node +hideFields}

{docstring JsonLib.Doc.Node.kind}

{docstring JsonLib.Doc.Node.isNull}

{docstring JsonLib.Doc.Node.isString}

{docstring JsonLib.Doc.Node.bool?}

:::guarantees "Checking the kind of a node"
{guaranteeDetails JsonLib.Guarantee.node_kind}
:::

{docstring JsonLib.Doc.Node.str?}

:::guaranteesFor JsonLib.Doc.Node.str?
{guaranteeDetails JsonLib.Guarantee.node_string}
:::

{docstring JsonLib.Doc.Node.units?}

:::guaranteesFor JsonLib.Doc.Node.units?
{guaranteeDetails JsonLib.Guarantee.node_units}
:::

{docstring JsonLib.Doc.Node.num?}

:::guaranteesFor JsonLib.Doc.Node.num?
{guaranteeDetails JsonLib.Guarantee.node_number}
:::

{docstring JsonLib.Doc.Node.int?}

{docstring JsonLib.Doc.Node.nat?}

:::guarantees "Reading integers from nodes"
{guaranteeDetails JsonLib.Guarantee.node_integer}

{guaranteeDetails JsonLib.Guarantee.node_integer_limit}

{guaranteeDetails JsonLib.Guarantee.node_integer_plain}
:::

{docstring JsonLib.Doc.Node.float?}

{docstring JsonLib.Doc.Node.size}

## Navigate

Use `find?` to distinguish a missing path from a navigation error, `lookup?` when both should count as absent, and `atPointer?` for JSON Pointers. Lookups scan members or elements. For repeated access to a large object, enumerate its members once or decode it into a map.

{docstring JsonLib.Doc.Node.get?}

:::guaranteesFor JsonLib.Doc.Node.get?
{guaranteeDetails JsonLib.Guarantee.node_member}
:::

{docstring JsonLib.Doc.Node.at?}

:::guaranteesFor JsonLib.Doc.Node.at?
{guaranteeDetails JsonLib.Guarantee.node_element}
:::

{docstring JsonLib.Doc.Node.find?}

:::guaranteesFor JsonLib.Doc.Node.find?
{guaranteeDetails JsonLib.Guarantee.node_find}
:::

{docstring JsonLib.Doc.Node.lookup?}

:::guaranteesFor JsonLib.Doc.Node.lookup?
{guaranteeDetails JsonLib.Guarantee.node_lookup}
:::

{docstring JsonLib.Doc.Node.atPointer?}

:::guaranteesFor JsonLib.Doc.Node.atPointer?
{guaranteeDetails JsonLib.Guarantee.pointer_node}

{guaranteeDetails JsonLib.Guarantee.pointer_doc_rfc}
:::

## Visit children

Use `allMembers?` to inspect every occurrence of a member name. Use `members?` for the names and values selected by the read policy. Arrays also support `for` iteration.

{docstring JsonLib.Doc.Node.elems?}

:::guaranteesFor JsonLib.Doc.Node.elems?
{guaranteeDetails JsonLib.Guarantee.node_elements}
:::

{docstring JsonLib.Doc.Node.foldElems}

{docstring JsonLib.Doc.Node.members?}

:::guaranteesFor JsonLib.Doc.Node.members?
{guaranteeDetails JsonLib.Guarantee.node_distinct_members}
:::

{docstring JsonLib.Doc.Node.allMembers?}

:::guaranteesFor JsonLib.Doc.Node.allMembers?
{guaranteeDetails JsonLib.Guarantee.node_members}

{guaranteeDetails JsonLib.Guarantee.node_name}
:::

{docstring JsonLib.Doc.Node.foldMembers}

:::guarantees "Which nodes have elements or members"
{guaranteeDetails JsonLib.Guarantee.node_parts}
:::

## Decode or convert
%%%
tag := "document-decode"
%%%

{docstring JsonLib.Doc.decode?}

{docstring JsonLib.Doc.Node.decode?}

:::guaranteesFor JsonLib.Doc.Node.decode?
{guaranteeDetails JsonLib.Guarantee.node_decode_right}

{guaranteeDetails JsonLib.Guarantee.node_decode_exists}

{guaranteeDetails JsonLib.Guarantee.node_decode_error}
:::

{docstring JsonLib.Doc.Node.decodeAt?}

:::guaranteesFor JsonLib.Doc.Node.decodeAt?
{guaranteeDetails JsonLib.Guarantee.node_decode_at}

{guaranteeDetails JsonLib.Guarantee.node_decode_at_error}
:::

{docstring JsonLib.Doc.Node.decodeWithin?}

:::guaranteesFor JsonLib.Doc.Node.decodeWithin?
{guaranteeDetails JsonLib.Guarantee.node_decode_within}
:::

{docstring JsonLib.Doc.Node.zeros}

{docstring JsonLib.Doc.Node.zerosOf}

{docstring JsonLib.Doc.Node.toJson}

:::guarantees "Agreement between node and tree lookups"
{guaranteeDetails JsonLib.Guarantee.node_child_tree}
:::

## Locate the original text

Use `source` to forward a selected value verbatim. Keep the original input bytes for exact whole-document forwarding. Use a source position when a path is ambiguous, such as when a name occurs more than once.

{docstring JsonLib.Doc.Node.source}

{docstring JsonLib.Doc.Node.position}

{docstring JsonLib.Doc.Node.entry}

:::guarantees "Locations and original bytes of document nodes"
{guaranteeDetails JsonLib.Guarantee.node_place}
:::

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

Use a `Json` tree to construct or edit a JSON value. Writing a tree generates fresh JSON text, including new formatting and number spellings. Use a {ref "documents"}[document] for the original text.

## Parse or construct

Use `json%` for literals with optional Lean values or `mkObj` for keys and values built at runtime.

{docstring JsonLib.Json}

{docstring JsonLib.Json.parse}

See also {guaranteeRef JsonLib.Guarantee.strings_as_bytes}[reading strings and UTF-8 bytes] and {guaranteeRef JsonLib.Guarantee.write_parse}[the result of reading back a written tree].

{docstring JsonLib.Json.parseBytes}

:::guaranteesFor JsonLib.Json.parseBytes
{guaranteeDetails JsonLib.Guarantee.json_conforms}

{guaranteeDetails JsonLib.Guarantee.json_enforces}

{guaranteeDetails JsonLib.Guarantee.json_choices_forced}

{guaranteeDetails JsonLib.Guarantee.json_limits_forced}

{guaranteeDetails JsonLib.Guarantee.json_error}

{guaranteeDetails JsonLib.Guarantee.json_error_option}
:::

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

:::guarantees "What tree accessors return"
{guaranteeDetails JsonLib.Guarantee.tree_accessors}

{guaranteeDetails JsonLib.Guarantee.tree_integer}
:::

{docstring JsonLib.Json.members}

{docstring JsonLib.Json.get?}

{docstring JsonLib.Json.at?}

{docstring JsonLib.Json.find?}

{docstring JsonLib.Json.atPointer?}

:::guaranteesFor JsonLib.Json.atPointer?
{guaranteeDetails JsonLib.Guarantee.pointer_step}

{guaranteeDetails JsonLib.Guarantee.pointer_tree_rfc}
:::

## Edit or compare

When building a large object, collect its members and call `mkObj`. Each `set` scans the keys. Tree equality with `==` compares values and ignores object member order.

{docstring JsonLib.Json.set}

{docstring JsonLib.Json.modify}

{docstring JsonLib.Json.erase}

{docstring JsonLib.Json.mergePatch}

:::guaranteesFor JsonLib.Json.mergePatch
{guaranteeDetails JsonLib.Guarantee.merge_patch_rfc7396}

{guaranteeDetails JsonLib.Guarantee.merge_patch_replace}

{guaranteeDetails JsonLib.Guarantee.merge_patch}
:::

{docstring JsonLib.Json.hash}

:::guarantees "What tree equality compares"
{guaranteeDetails JsonLib.Guarantee.equal_iff}
:::

## Write

To canonicalize received bytes, reject repeated names, unpaired surrogate escapes, and a leading byte order mark during parsing. Then call `writeCanonical`. See the [canonicalization recipe](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib/README.md#a-tree).

{docstring JsonLib.Json.write}

:::guaranteesFor JsonLib.Json.write
{guaranteeDetails JsonLib.Guarantee.write_conforms}

{guaranteeDetails JsonLib.Guarantee.write_ascii}

{guaranteeDetails JsonLib.Guarantee.write_layout}
:::

{docstring JsonLib.Json.writeBytes}

:::guaranteesFor JsonLib.Json.writeBytes
{guaranteeDetails JsonLib.Guarantee.writeBytes_conforms}
:::

{docstring JsonLib.Json.writeTo}

:::guaranteesFor JsonLib.Json.writeTo
{guaranteeDetails JsonLib.Guarantee.writeTo_pieces}
:::

{docstring JsonLib.Json.appendTo}

:::guarantees "Reading back a written tree"
{guaranteeDetails JsonLib.Guarantee.write_parse}
:::

{docstring JsonLib.Json.writeCanonical}

:::guaranteesFor JsonLib.Json.writeCanonical
{guaranteeDetails JsonLib.Guarantee.canonical_json}

{guaranteeDetails JsonLib.Guarantee.canonical_equal}

{guaranteeDetails JsonLib.Guarantee.canonical_exists}

{guaranteeDetails JsonLib.Guarantee.canonical_rfc8785}
:::

:::guarantees "Canonicalizing received bytes"
{guaranteeDetails JsonLib.Guarantee.canonical_strict_read}

{guaranteeDetails JsonLib.Guarantee.canonical_bytes}
:::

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

:::guaranteesFor JsonLib.JsonNumber.ofFloat?
{guaranteeDetails JsonLib.Guarantee.float_number}

{guaranteeDetails JsonLib.Guarantee.float_shortest}
:::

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

{docstring JsonLib.ConvertError}

### Unlimited conversions

{docstring JsonLib.JsonNumber.toInt?}

{docstring JsonLib.JsonNumber.toNat?}

{docstring JsonLib.JsonNumber.toRat}

### Floating-point and fixed-width conversions

{docstring JsonLib.JsonNumber.toFloat}

:::guaranteesFor JsonLib.JsonNumber.toFloat
{guaranteeDetails JsonLib.Guarantee.float_rounds}

{guaranteeDetails JsonLib.Guarantee.float_overflow}

{guaranteeDetails JsonLib.Guarantee.float_sign}
:::

:::guarantees "Converting a float to a JSON number and back"
{guaranteeDetails JsonLib.Guarantee.float_back}
:::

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

By default, a repeated name in an object is an error while parsing. Set `repeatedNames := .keepLast` to let its last occurrence count, or `.keepFirst` for its first. To inspect every occurrence, use a `Doc`. A `Doc` can also expose unpaired surrogate escapes as UTF-16 code units. A `Json` tree requires distinct names and Lean strings.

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

:::guarantees "What parse errors report"
{guaranteeDetails JsonLib.Guarantee.error_kind}

{guaranteeDetails JsonLib.Guarantee.error_not_json}

{guaranteeDetails JsonLib.Guarantee.error_found}

{guaranteeDetails JsonLib.Guarantee.error_limit_first}

{guaranteeDetails JsonLib.Guarantee.error_limit_bytes}

{guaranteeDetails JsonLib.Guarantee.error_option_first}

{guaranteeDetails JsonLib.Guarantee.error_line}
:::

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

:::guaranteesFor JsonLib.Pointer.parse?
{guaranteeDetails JsonLib.Guarantee.pointer_parse_rfc}
:::

:::guarantees "How JSON Pointers are represented as text"
{guaranteeDetails JsonLib.Guarantee.pointer_text}

{guaranteeDetails JsonLib.Guarantee.pointer_escapes}

{guaranteeDetails JsonLib.Guarantee.pointer_toString_rfc}
:::

{docstring JsonLib.Pointer.ofPath}

:::guarantees "Agreement between paths and JSON Pointers"
{guaranteeDetails JsonLib.Guarantee.pointer_path}
:::

{docstring JsonLib.DecodeError.pointer}

## Scope of the proofs
%%%
tag := "proof-scope"
%%%

The theorems describe the Lean definitions. Performance, memory use, the compiled code, and the optional C implementations lie outside their scope. The streaming proofs describe what happens for a sequence of chunks, with an empty chunk marking the end of input. Applying them to an `IO` stream assumes that each read returns the next bytes and signals EOF correctly.

:::guarantees "How the proofs are checked"
{challengeProse "How this is checked"}
:::

:::guarantees "What the proofs rely on"
{challengeProse "What has to be trusted"}
:::

# Streaming
%%%
tag := "streaming"
file := "streaming"
number := false
%%%

Choose a reader based on what can be processed independently. The chunked reader retains one whole document. JSON Lines and the array fold let you process one record or element at a time.

## Read one document in chunks

`Doc.parseStream` waits for EOF before returning a document. When the bytes are already available, `Doc.parseBytes` avoids the incremental scan.

{docstring JsonLib.Doc.parseStream}

:::guaranteesFor JsonLib.Doc.parseStream
{guaranteeDetails JsonLib.Guarantee.pieces_io}
:::

{docstring JsonLib.Reader.start}

{docstring JsonLib.Reader.feed}

{docstring JsonLib.Reader.finish}

{docstring JsonLib.Reader.read}

:::guaranteesFor JsonLib.Reader.read
{guaranteeDetails JsonLib.Guarantee.pieces_document}

{guaranteeDetails JsonLib.Guarantee.pieces_error}
:::

{docstring JsonLib.Reader.readSource}

:::guaranteesFor JsonLib.Reader.readSource
{guaranteeDetails JsonLib.Guarantee.pieces_source}
:::

## Process JSON Lines

Use `Doc.foldLines` for messages on an open stream. Use block reads when throughput matters and delivery can wait for a block. Use `LineReader.readParallel` when the entire input is already in memory.

{docstring JsonLib.Doc.foldLines}

{docstring JsonLib.Doc.foldLinesOfFile}

:::guarantees "Reading JSON Lines from streams and files"
{guaranteeDetails JsonLib.Guarantee.lines_io}
:::

{docstring JsonLib.LineReader.start}

{docstring JsonLib.LineReader.feed}

{docstring JsonLib.LineReader.finish}

{docstring JsonLib.LineReader.read}

:::guaranteesFor JsonLib.LineReader.read
{guaranteeDetails JsonLib.Guarantee.lines}

{guaranteeDetails JsonLib.Guarantee.lines_position}
:::

{docstring JsonLib.LineReader.readParallel}

:::guaranteesFor JsonLib.LineReader.readParallel
{guaranteeDetails JsonLib.Guarantee.lines_parallel}
:::

{docstring JsonLib.LineReader.foldSource}

:::guaranteesFor JsonLib.LineReader.foldSource
{guaranteeDetails JsonLib.Guarantee.lines_source}
:::

Typed lines give each line as a value of a type with `FromJson`, or its error, as the loops over documents and then
`Doc.decode?` give it; a line inside one piece is read in place where it can be.

{docstring JsonLib.foldLines}

{docstring JsonLib.foldLinesOfFile}

{docstring JsonLib.readLinesParallel}

:::guarantees "Typed JSON Lines"
{guaranteeDetails JsonLib.Guarantee.lines_typed}
:::

## Process the elements of one array

Select the root array or an array under a named member of the root object. The fold can reduce peak memory. Its working set includes the current element and any other members of the root object, plus whatever the callback retains. Stage effects until `StreamEnd.complete` if the whole input must pass before you act.

{docstring JsonLib.foldArray}

{docstring JsonLib.foldArrayOfFile}

:::guarantees "Folding arrays from streams and files"
{guaranteeDetails JsonLib.Guarantee.stream_io}
:::

{docstring JsonLib.ArrayAt}

{docstring JsonLib.StreamOptions}

{docstring JsonLib.StreamError}

{docstring JsonLib.StreamEnd}

{docstring JsonLib.ArrayReader.start}

{docstring JsonLib.ArrayReader.feed}

{docstring JsonLib.ArrayReader.Fed}

{docstring JsonLib.ArrayReader.finish}

{docstring JsonLib.ArrayReader.foldPieces}

:::guaranteesFor JsonLib.ArrayReader.foldPieces
{guaranteeDetails JsonLib.Guarantee.stream_pieces_fold}

{guaranteeDetails JsonLib.Guarantee.stream_stop}
:::

{docstring JsonLib.ArrayReader.foldSource}

:::guaranteesFor JsonLib.ArrayReader.foldSource
{guaranteeDetails JsonLib.Guarantee.stream_source}
:::

{docstring JsonLib.ArrayReader.read}

:::guaranteesFor JsonLib.ArrayReader.read
{guaranteeDetails JsonLib.Guarantee.stream_pieces}

{guaranteeDetails JsonLib.Guarantee.stream_agree}

{guaranteeDetails JsonLib.Guarantee.stream_agree_others}

{guaranteeDetails JsonLib.Guarantee.stream_agree_root}

{guaranteeDetails JsonLib.Guarantee.stream_agree_member}

{guaranteeDetails JsonLib.Guarantee.stream_errors}
:::
