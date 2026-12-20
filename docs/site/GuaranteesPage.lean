/-
The page of the guarantees, in the manual genre of Verso. Each `{docstring}` block shows a theorem of
`json_lib_verif/ChallengeLib.lean`, the statements that `lake comparator` checks: its docstring, and its statement as Lean
elaborates it, with the type and docstring of each name on hover. Nothing of a statement is copied here. The prose is that of
the comments of `ChallengeLib.lean`. `GuaranteesMain.lean` checks that the page shows exactly the theorems of
`json_lib_verif/comparator.json`, links the names to the API reference, and writes the page.
-/
import VersoManual
import ChallengeLib

open Verso.Genre Manual
open JsonLib JsonSpec

#doc (Manual) "What is proved about the library" =>
%%%
shortTitle := "Guarantees"
%%%

Each statement below is a theorem about the public interface of the library `JsonLib`, proved in Lean. CI (continuous
integration) checks the proofs on every change with `lake comparator`, which admits no axioms but the three standard ones
of Lean, `propext`, `Classical.choice` and `Quot.sound`. Each name is explained in
[the API reference](../api/JsonLib.html) of the documentation site, and this file is
[on GitHub](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib_verif/ChallengeLib.lean).

*What the theorems are not about.* They are about functions as Lean defines them, and not about compiled code, time,
memory or the stack. Nothing is proved about `Doc.parseStream` and `Doc.foldLines`, which read from a stream; they use
the functions of the section on texts in pieces. Where a text has to be shorter than `USize.size`, this is the number of bytes that
the machine can address (2^64 or 2^32), so no text in memory is excluded.

This is a choice of the main theorems. The head of each file in `JsonLibVerif/` says what else is proved. How the
proofs are checked, and which definitions a reader has to trust, is said in the last two sections.

# The parsers

{docstring JsonLib.Guarantee.doc_conforms}

{docstring JsonLib.Guarantee.json_conforms}

{docstring JsonLib.Guarantee.doc_enforces}

{docstring JsonLib.Guarantee.json_enforces}

{docstring JsonLib.Guarantee.doc_choices_forced}

{docstring JsonLib.Guarantee.json_choices_forced}

{docstring JsonLib.Guarantee.doc_limits_forced}

{docstring JsonLib.Guarantee.json_limits_forced}

{docstring JsonLib.Guarantee.doc_accepts}

{docstring JsonLib.Guarantee.strings_as_bytes}

# What a document returns

{docstring JsonLib.Guarantee.doc_root}

{docstring JsonLib.Guarantee.node_kind}

{docstring JsonLib.Guarantee.node_string}

{docstring JsonLib.Guarantee.node_units}

{docstring JsonLib.Guarantee.node_number}

{docstring JsonLib.Guarantee.node_integer}

{docstring JsonLib.Guarantee.node_elements}

{docstring JsonLib.Guarantee.node_element}

{docstring JsonLib.Guarantee.node_members}

{docstring JsonLib.Guarantee.node_name}

{docstring JsonLib.Guarantee.node_parts}

{docstring JsonLib.Guarantee.node_member}

{docstring JsonLib.Guarantee.node_distinct_members}

{docstring JsonLib.Guarantee.node_find}

{docstring JsonLib.Guarantee.node_child_tree}

{docstring JsonLib.Guarantee.node_place}

# Errors of the parsers

{docstring JsonLib.Guarantee.error_kind}

{docstring JsonLib.Guarantee.error_not_json}

{docstring JsonLib.Guarantee.error_found}

{docstring JsonLib.Guarantee.error_limit_first}

{docstring JsonLib.Guarantee.error_limit_bytes}

{docstring JsonLib.Guarantee.error_option_first}

{docstring JsonLib.Guarantee.error_line}

{docstring JsonLib.Guarantee.json_error}

{docstring JsonLib.Guarantee.json_error_option}

# Writing a tree

{docstring JsonLib.Guarantee.write_conforms}

{docstring JsonLib.Guarantee.writeBytes_conforms}

{docstring JsonLib.Guarantee.writeTo_pieces}

{docstring JsonLib.Guarantee.write_ascii}

{docstring JsonLib.Guarantee.equal_iff}

{docstring JsonLib.Guarantee.write_parse}

# Floating-point numbers

{docstring JsonLib.Guarantee.float_rounds}

{docstring JsonLib.Guarantee.float_overflow}

{docstring JsonLib.Guarantee.float_number}

{docstring JsonLib.Guarantee.float_back}

{docstring JsonLib.Guarantee.float_shortest}

# The canonical form

{docstring JsonLib.Guarantee.canonical_json}

{docstring JsonLib.Guarantee.canonical_equal}

{docstring JsonLib.Guarantee.canonical_exists}

# Typed data

{docstring JsonLib.Guarantee.typed_right}

{docstring JsonLib.Guarantee.typed_exists}

{docstring JsonLib.Guarantee.typed_parse_error}

{docstring JsonLib.Guarantee.typed_error}

{docstring JsonLib.Guarantee.typed_write}

{docstring JsonLib.Guarantee.typed_back}

# Typed data from a node, and lookups by a path

{docstring JsonLib.Guarantee.node_decode_right}

{docstring JsonLib.Guarantee.node_decode_exists}

{docstring JsonLib.Guarantee.node_decode_error}

{docstring JsonLib.Guarantee.node_lookup}

{docstring JsonLib.Guarantee.node_decode_at}

{docstring JsonLib.Guarantee.node_decode_at_error}

# Derived instances

{docstring JsonLib.Guarantee.derived_right}

{docstring JsonLib.Guarantee.derived_instances}

{docstring JsonLib.Guarantee.derived_back}

# Texts in pieces, and JSON Lines

{docstring JsonLib.Guarantee.pieces_document}

{docstring JsonLib.Guarantee.pieces_error}

{docstring JsonLib.Guarantee.lines}

{docstring JsonLib.Guarantee.lines_position}

{docstring JsonLib.Guarantee.lines_parallel}

# JSON Pointer (RFC 6901)

{docstring JsonLib.Guarantee.pointer_text}

{docstring JsonLib.Guarantee.pointer_escapes}

{docstring JsonLib.Guarantee.pointer_step}

{docstring JsonLib.Guarantee.pointer_node}

{docstring JsonLib.Guarantee.pointer_path}

# Trees: accessors, JSON Merge Patch, and writing typed data with options

{docstring JsonLib.Guarantee.tree_accessors}

{docstring JsonLib.Guarantee.tree_integer}

{docstring JsonLib.Guarantee.merge_patch_replace}

{docstring JsonLib.Guarantee.merge_patch}

{docstring JsonLib.Guarantee.typed_write_options}


# How this is checked

This file, `json_lib_verif/ChallengeLib.lean`, states the theorems without their proofs: `sorry` stands in their place,
and the documentation site shows the statements alone. The theorems are proved under the same names in
`JsonLibVerif/Guarantees.lean`. `lake comparator` checks that the package `json_lib_verif` proves exactly these
statements, with no axioms but the three standard ones, and has the kernel check the proofs again. To run it, on Linux
with `bubblewrap` installed: `bash json_lib_verif/scripts/check_library.sh`, from the root of the repository. The file
is not part of the package: `lake build` does not build it, and nothing imports it.

# What has to be trusted

A statement says no more than the words in it. Somebody has to read these definitions and
agree that they mean what their names say. (`scripts/check_trusted.lean` checks that none is missing in this list.)
First the specification, `json_spec/JsonSpec/Spec/`: what a JSON text is, what it says, and what `Parser.Conforms`,
`Parser.Enforces` and `Generator.Conforms` demand; for floats also `JsonSpec/Related/Interoperability.lean`. Then, of
this package (directory `JsonLibVerif/`):

* _The declarations_ `Doc.declaration` and `Json.declaration` (`Conforms.lean`), with `ReadOptions.limit`
  (`Limit.lean`), `ReadOptions.treatment` (`Refuse.lean`) and `ReadOptions.policy` (`Tree.lean`). They say which choices
  a parser makes for which options. A parser conforms only to what it declares. `ReadOptions.AdmitsShort` (`Forced.lean`) is a
  hypothesis on the limits of the options.
* _Numbers_: `JsonNumber.decimal` (`Number.lean`), the number that a `JsonNumber` stands for, with `Internal.JsonNumber.signed` of the
  library. Every statement about a number of the library goes through it.
* _Strings_: `ReadOptions.text` (`Read.lean`), the string for code units, with lone surrogates replaced or refused.
  `Doc.stringOf` (`Strings.lean`) is the same for the options of a document, and `Doc.named` the values of the members
  with a name.
* _The views_ `Json.value` (`Tree.lean`) and `Doc.view` (`Conforms.lean`), with `Doc.content?` (`Doc.lean`), what the
  root of a document says. They say what returned data mean. What a user gets from a document is said in the section
  "What a document returns". A tree can be looked at directly.
* _Nodes._ `Doc.Node.Says n c` (`Doc.lean`) is defined by the index of the document: the entry of the node `n` describes
  a part of the text, and this part says the content `c`. `Doc.Node.SaysString us` is the same as `Says (.string us)`
  (`node_name`), and is used for the names of members. `Doc.HasText`: the characters of the document. The index need not
  be understood. `doc_root` and the statements about elements and members give `Says` for the nodes that a user meets,
  and the others conclude from it what each accessor returns. So it can be neither too strong nor too weak.
  `Doc.Contains` (`Walk.lean`): which nodes are reached from the root `Doc.root`.
* `outcome` (`Conforms.lean`): which errors say "this is not JSON", and which "this is refused".
* For errors: `Doc.Reason`, `Doc.body` and `Doc.bodyStart` (`Conforms.lean`), with `Internal.Within` (`Limit.lean`),
  within the limits, and `Internal.FirstLone` (`Refuse.lean`), the first lone surrogate; `ParseError.Kind.Found`
  (`Found.lean`), `Doc.OverLimitAt`, `Doc.RefusedAt` and `ReadOptions.accepting` (`First.lean`), `Doc.Error.IsTrue`
  (`Kinds.lean`), `Doc.Leads` (`Locate.lean`), `Doc.Node.Stands` (`Source.lean`), `lastLine` (`Position.lean`), and
  `Internal.Json.treeOptions` of the library (`JsonLib/Json.lean`): the options that count for a tree. Each with the
  definitions that stand before it in the same file and that it uses.
* For the canonical form: `CanonicalText` (`Canonical.lean`), and `floatValue` (`Float.lean`). `JsonNumber.ofFloat?` of the
  library, in `Doc.Error.IsTrue`, is described by the section on floats.
* _For typed data_ `Means` (`Read.lean`, `TreeMap.lean`), with `MeansField` and `ReadOptions.member` (`Fields.lean`):
  which datum is right for which content. And `Ok` (`Lawful.lean`): which data come back when they are written and read.
  Both are defined for each type. Whoever writes an instance by hand can define them too weakly, and then the theorems
  say little.
* _The classes that the theorems on typed data assume_: `FromJsonSpec` (`Read.lean`), the reader of a type agrees with
  `Means` and with `absent`, which says what an absent field stands for; `FromJsonErrors` (`Kinds.lean`), its errors are
  true (`Doc.Error.Holds`) when it reads a value of a document (`Doc.IsValue`, `Locate.lean`); `LawfulJson`
  (`Lawful.lean`), data with `Ok` are read back from each text that has their value (`ReadOptions.Gives`). Each is
  stated by a second class with `Below` in its name (`FromJsonSpecBelow`, `FromJsonErrorsBelow`, `LawfulJsonBelow`),
  which bounds the size `Internal.Doc.Node.rest` of the node, for recursive types; `Doc.Decode` is the type of what a reader
  returns. They are hypotheses: they decide to which types a theorem applies. The library has instances for its types,
  `deriving` makes them for others, and `derived_instances` shows it for one.
* For pieces and lines: `join` (`Reader.lean`), `splitLines` and `Internal.Line.results` (`Lines.lean`), which uses
  `Line.result?` of the library (`JsonLib/Lines.lean`).

Of the library itself the types are needed: the options (`Options.lean`), the errors (`Errors.lean`), the tree
(`Types.lean`), `JsonNumber` (`Number.lean`), and the byte order mark `Internal.bom` (`Doc.lean`). The functions that
read and write need not be read, though some of the definitions above use them: `Doc.Contains`, `Doc.Leads`,
`Doc.OverLimitAt`, `Doc.RefusedAt`, `Doc.Error.IsTrue` and `Doc.Node.Stands` speak of a document by means of the
accessors of its nodes, `elems?`, `allMembers?`, `units?`, `str?`, `kind`, `start`, `source` and `position`. What these
return is stated in the section "What a document returns". For JSON Pointer, the type `Pointer` (`JsonLib/Pointer.lean`)
is a list of tokens; the statements say what its text is, relate `toString` and `Pointer.parse?` to each other, say what
`atPointer?` finds, token by token, and relate it to `find?`.
