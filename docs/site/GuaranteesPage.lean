/-
The page of the guarantees, in the manual genre of Verso. Everything on it is quoted from
`json_lib_verif/ChallengeLib.lean`, the statements that `lake comparator` checks; only the headings are written here.
`{guarantee NAME}` shows a theorem, its docstring and its statement as written, and `{challengeProse "TITLE"}` a module doc
(`GuaranteesBlocks.lean` defines both). `GuaranteesMain.lean` checks that the page shows exactly the theorems of
`json_lib_verif/comparator.json`, links the names to the API reference, and writes the page.
-/
import VersoManual
import ChallengeLib
import GuaranteesBlocks

open Verso.Genre Manual
open GuaranteesBlocks
open JsonLib JsonSpec

#doc (Manual) "What is proved about the library" =>
%%%
shortTitle := "Guarantees"
%%%

{challengeProse "What is proved about the library"}

# The parsers

{guarantee JsonLib.Guarantee.doc_conforms}

{guarantee JsonLib.Guarantee.json_conforms}

{guarantee JsonLib.Guarantee.doc_enforces}

{guarantee JsonLib.Guarantee.json_enforces}

{guarantee JsonLib.Guarantee.doc_choices_forced}

{guarantee JsonLib.Guarantee.json_choices_forced}

{guarantee JsonLib.Guarantee.doc_limits_forced}

{guarantee JsonLib.Guarantee.json_limits_forced}

{guarantee JsonLib.Guarantee.doc_accepts}

{guarantee JsonLib.Guarantee.strings_as_bytes}

# What a document returns

{guarantee JsonLib.Guarantee.doc_root}

{guarantee JsonLib.Guarantee.node_kind}

{guarantee JsonLib.Guarantee.node_string}

{guarantee JsonLib.Guarantee.node_units}

{guarantee JsonLib.Guarantee.node_number}

{guarantee JsonLib.Guarantee.node_integer}

{guarantee JsonLib.Guarantee.node_integer_limit}

{guarantee JsonLib.Guarantee.node_elements}

{guarantee JsonLib.Guarantee.node_element}

{guarantee JsonLib.Guarantee.node_members}

{guarantee JsonLib.Guarantee.node_name}

{guarantee JsonLib.Guarantee.node_parts}

{guarantee JsonLib.Guarantee.node_member}

{guarantee JsonLib.Guarantee.node_distinct_members}

{guarantee JsonLib.Guarantee.node_find}

{guarantee JsonLib.Guarantee.node_child_tree}

{guarantee JsonLib.Guarantee.node_place}

# Errors of the parsers

{guarantee JsonLib.Guarantee.error_kind}

{guarantee JsonLib.Guarantee.error_not_json}

{guarantee JsonLib.Guarantee.error_found}

{guarantee JsonLib.Guarantee.error_limit_first}

{guarantee JsonLib.Guarantee.error_limit_bytes}

{guarantee JsonLib.Guarantee.index_size}

{guarantee JsonLib.Guarantee.doc_nodes}

{guarantee JsonLib.Guarantee.error_option_first}

{guarantee JsonLib.Guarantee.error_line}

{guarantee JsonLib.Guarantee.json_error}

{guarantee JsonLib.Guarantee.json_error_option}

# Writing a tree

{guarantee JsonLib.Guarantee.write_conforms}

{guarantee JsonLib.Guarantee.writeBytes_conforms}

{guarantee JsonLib.Guarantee.writeTo_pieces}

{guarantee JsonLib.Guarantee.write_ascii}

{guarantee JsonLib.Guarantee.write_layout}

{guarantee JsonLib.Guarantee.equal_iff}

{guarantee JsonLib.Guarantee.write_parse}

# Floating-point numbers

{guarantee JsonLib.Guarantee.float_rounds}

{guarantee JsonLib.Guarantee.float_overflow}

{guarantee JsonLib.Guarantee.float_sign}

{guarantee JsonLib.Guarantee.float_number}

{guarantee JsonLib.Guarantee.float_back}

{guarantee JsonLib.Guarantee.float_shortest}

# The canonical form

{guarantee JsonLib.Guarantee.canonical_json}

{guarantee JsonLib.Guarantee.canonical_equal}

{guarantee JsonLib.Guarantee.canonical_exists}

The three statements below compare the canonical text with the specification of RFC 8785 in
`json_spec/JsonSpec/Spec/Rfc8785.lean`, and rest on it: `Rfc8785.Canonical`, `Rfc8785.RoundsNumbers` and
`Rfc8785.Canonicalizes`, with the numbers of ECMA-262 §7.1.12.1 and its Note 2.

{guarantee JsonLib.Guarantee.canonical_rfc8785}

{guarantee JsonLib.Guarantee.canonical_strict_read}

{guarantee JsonLib.Guarantee.canonical_bytes}

# Typed data

{guarantee JsonLib.Guarantee.typed_right}

{guarantee JsonLib.Guarantee.typed_exists}

{guarantee JsonLib.Guarantee.typed_parse_error}

{guarantee JsonLib.Guarantee.typed_error}

{guarantee JsonLib.Guarantee.typed_write}

{guarantee JsonLib.Guarantee.typed_back}

# Typed data from a node, and lookups by a path

{guarantee JsonLib.Guarantee.node_decode_right}

{guarantee JsonLib.Guarantee.node_decode_exists}

{guarantee JsonLib.Guarantee.node_decode_error}

{guarantee JsonLib.Guarantee.node_lookup}

{guarantee JsonLib.Guarantee.node_decode_at}

{guarantee JsonLib.Guarantee.node_decode_at_error}

{guarantee JsonLib.Guarantee.node_decode_within}

{guarantee JsonLib.Guarantee.typed_within}

# Derived instances

{guarantee JsonLib.Guarantee.derived_right}

{guarantee JsonLib.Guarantee.derived_instances}

{guarantee JsonLib.Guarantee.derived_back}

# Texts in pieces, and JSON Lines

{guarantee JsonLib.Guarantee.pieces_document}

{guarantee JsonLib.Guarantee.pieces_error}

{guarantee JsonLib.Guarantee.lines}

{guarantee JsonLib.Guarantee.lines_position}

{guarantee JsonLib.Guarantee.lines_parallel}

{guarantee JsonLib.Guarantee.stream_pieces}

{guarantee JsonLib.Guarantee.stream_pieces_fold}

{guarantee JsonLib.Guarantee.stream_agree}

{guarantee JsonLib.Guarantee.stream_agree_others}

{guarantee JsonLib.Guarantee.stream_agree_root}

{guarantee JsonLib.Guarantee.stream_agree_member}

{guarantee JsonLib.Guarantee.stream_stop}

{guarantee JsonLib.Guarantee.stream_errors}

# The loops that read a stream

{guarantee JsonLib.Guarantee.pieces_io}

{guarantee JsonLib.Guarantee.pieces_source}

{guarantee JsonLib.Guarantee.lines_io}

{guarantee JsonLib.Guarantee.lines_source}

{guarantee JsonLib.Guarantee.stream_io}

{guarantee JsonLib.Guarantee.stream_source}

# JSON Pointer (RFC 6901)

{guarantee JsonLib.Guarantee.pointer_text}

{guarantee JsonLib.Guarantee.pointer_escapes}

{guarantee JsonLib.Guarantee.pointer_step}

{guarantee JsonLib.Guarantee.pointer_node}

{guarantee JsonLib.Guarantee.pointer_path}

The four statements below compare the pointers of the library with the specification of RFC 6901 in
`json_spec/JsonSpec/Spec/Rfc6901.lean`, and rest on it: its grammar, `JsonPointer` and `IsJsonPointer`, and its evaluation,
`Rfc6901.Evaluates`.

{guarantee JsonLib.Guarantee.pointer_parse_rfc}

{guarantee JsonLib.Guarantee.pointer_toString_rfc}

{guarantee JsonLib.Guarantee.pointer_tree_rfc}

{guarantee JsonLib.Guarantee.pointer_doc_rfc}

# Trees: accessors, JSON Merge Patch, and writing typed data with options

{guarantee JsonLib.Guarantee.tree_accessors}

{guarantee JsonLib.Guarantee.tree_integer}

{guarantee JsonLib.Guarantee.merge_patch_replace}

{guarantee JsonLib.Guarantee.merge_patch}

The statement below compares `mergePatch` with the specification of RFC 7396 in `json_spec/JsonSpec/Spec/Rfc7396.lean`, and
rests on it: `Rfc7396.mergePatch`, the pseudocode of its section 2.

{guarantee JsonLib.Guarantee.merge_patch_rfc7396}

{guarantee JsonLib.Guarantee.typed_write_options}


# How this is checked

{challengeProse "How this is checked"}

# What has to be trusted

{challengeProse "What has to be trusted"}
