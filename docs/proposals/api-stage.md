# Stage D2: the interface, for people who use the library

State of 2026-12-18, at commit ba7f3b7. This is the first step of stage D2: three example programs, what was awkward in
them, a review of every public name, and a plan for the rest of the stage. No code of the library has changed.

Decided before: no command-line tool; `JsonLib.Json` need not stay compatible with earlier versions; one meaning per text,
and the last of repeated names wins by default; no `sorry` and no new axioms.

**Marked ⚠ below: what changes a statement in `json_lib_verif/ChallengeLib.lean` (the guarantees), or takes something
away from users.** These need a decision; they are collected in [Decisions](#decisions).

## 1. The examples

[`examples/`](../../examples) is a Lake package that requires `json_lib` by path, as `bench/floors` does. Each program is
written as a newcomer would write it after reading [`json_lib/README.md`](../../json_lib/README.md) only. `sh run.sh` builds
them, runs them on the files in `data/`, and compares what they print with `expected/`.

| Program | Lines | What it does |
|---|--:|---|
| `config` ([`Config.lean`](../../examples/Config.lean)) | 69 | Reads the configuration of a service into typed data, with defaults, an enumeration, `@[json_strict]` and limits. Prints it with every default filled in. Override files are merged into the base as trees, then read as typed data. |
| `logs` ([`Logs.lean`](../../examples/Logs.lean)) | 58 | Goes through JSON Lines (one JSON text in each line) from a file (`Doc.foldLinesOfFile`) or the standard input (`Doc.foldLines`). Looks up three strings in each line's document without a tree, and reads one member as typed data. Counts the lines that are not JSON. |
| `orders` ([`Orders.lean`](../../examples/Orders.lean)) | 66 | Reads bodies of requests as typed data, with a check in a hand-written reader and an inductive type. Answers like a web service: 201, or 400, 413, 422 with an error in JSON that has a message, the place as a JSON Pointer (RFC 6901), line and column. |

What went well, and should stay as it is:

* Typed reading with `deriving FromJson` and defaults took no thought. The errors are good enough to show to a user as they
  are: `line 3, column 44, at database.port: expected number, found string`; `unknown constructor "verbose", expected one of
  "debug", "info", "warn", "error"`; `missing field "user"`.
* `ReadOptions` with limits is one short `where` block (`Config.lean:30`, `Orders.lean:37`).
* `Doc.foldLinesOfFile` and `Doc.foldLines` fit the task exactly; a bad line ends only its line, and its error has the line
  number of the stream.
* A check inside a reader (`Orders.lean:13`) is four lines, and its error gets a path and position like any other.
* Matching on the error types to choose a status (`Orders.lean:59`) works, and reads well.

## 2. What was awkward

Ranked by how much it would matter to a user. The first four are cheap to fix, in steps 1 to 3 of the plan; the fifth is
costly (step 11).

1. **A lookup in a document gives `Except d.Error (Option d.Node)`.** To get "the string here, or nothing", a program
   needs a helper with a three-way match (`Logs.lean:20`):

   ```lean
   def text? (d : Doc) (path : Array PathSegment) : Option String :=
     match d.root.find? path with
     | .ok (some n) => n.str?.toOption
     | _ => none
   ```

   The `Except` is there for the rare case of a node that is no object (or a repeated name under `keepAll`). `Json.get?`
   gives an `Option`. The common need is a value of a type at a path, absent or present.

2. **No typed reading of one node.** `Doc.decode?` reads the root only. To read the member `http` as a structure, a user
   has to find the class method and convert the error by hand (`Logs.lean:28`):

   ```lean
   | .ok (some n) => (FromJson.read n).map some |>.mapError (toString ·.locate)
   ```

   The first thing tried was `n.decode? Http`, which does not exist. Since an error of type `d.Error` depends on the
   document, it cannot leave the function in which `d` is known, which makes the conversion compulsory.

3. **The parts of an error are not public in a form for clients.** An answer to a client wants the message, the place and
   the position apart. The message without the place is `e.kind.describe` (`Orders.lean:60`), which the README lists as
   internal ("the functions `describe…`, whose texts may change"). The place as a JSON Pointer had to be written by hand,
   with its escapes (`Orders.lean:42`):

   ```lean
   def pointer (path : Array PathSegment) : String :=
     path.foldl (init := "") fun s step =>
       match step with
       | .name k => s ++ "/" ++ (k.replace "~" "~0").replace "/" "~1"
       | .index i => s ++ "/" ++ toString i
   ```

4. **The names of the ways in do not follow one rule.** `fromString? Config s`, `fromBytes? Config b` and `d.decode?
   Config` take the type as an explicit argument; `fromJson?` takes it implicitly, so `Config.lean:58` reads
   `fromJson? (α := Config) j`. `Json.parse` takes a `String` and `Json.parseBytes` bytes, but `Doc.parse` takes bytes and
   `Doc.parseString` a `String`. Reading a file into a tree is `Json.parseBytes (← IO.FS.readBinFile path)`
   (`Config.lean:43`); into a document it is `Doc.parse (…)`.

5. **Inductive types have one form only, that of Lean core** (`Orders.lean:23`): `{"courier": {"address": "1 Main St"}}`.
   The interfaces of most web services use a member that names the case, `{"type": "courier", "address": "1 Main St"}`, or
   a plain string for a case without arguments. There is no option for it; the user writes the reader and the writer by
   hand, and loses the derived proofs.

6. **No merge of trees.** Layered configuration needs one (`Config.lean:34`, 8 lines). `set` returns an `Option` even where
   the caller has just matched an object, hence `(acc.set k merged).getD acc` (`Config.lean:39`). Lean core had
   `mergeObj`; the README lists it as missing. Once trees are merged, errors have a path but no line and column
   (`config data/config.json data/config-bad-override.json` prints `database.port: not a value of type Nat`); that cannot be
   helped, but the guide could say it.

7. **Writing with indentation needs a tree**: `(toJson c).write { layout := .indent }` (`Config.lean:65`). `toJsonString`
   has no options.

8. **A check in a reader needs a type of its own** (`Orders.lean:10`, `Quantity`), with a hand-written reader, and for
   writing a hand-written writer too. That is acceptable; a short note in the guide would help.

9. **Each program writes its own limits for untrusted input**, with numbers that it has to guess (`Config.lean:31`,
   `Logs.lean:52`, `Orders.lean:39`). A named preset would show what is reasonable.

10. Small points. The path of an `unknownField` error is the object, not the member: the pointer is `""` for an unknown
    member `coupon`, though the position is that of the name. The guide converts errors of a document with
    `(toString ·.locate)`, where `toString` alone does the same (there is `ToString d.Error`). Lean's own `uncaught
    exception:` prefix appears unless `main` catches errors itself; the guide could show a `main` that does.

## 3. The three ways in, and how they fit

There are three ways to read a text: typed data, a document (`Doc`, values decoded when asked for), and a tree (`Json`,
which can be changed). The conversions today:

| From \ to | typed `α` | document | tree | text |
|---|---|---|---|---|
| `String` | `fromString? α s` | `Doc.parseString s` | `Json.parse s` | |
| bytes | `fromBytes? α b` | `Doc.parse b` | `Json.parseBytes b` | |
| document, root | `d.decode? α` | | `d.root.toJson` | `d.bytes` |
| node | — (`FromJson.read n`, then `locate`) | | `n.toJson` | `n.source` |
| tree | `fromJson? α j` | | | `j.write`, `writeBytes`, `writeTo` |
| typed `α` | | | `toJson x` | `toJsonString x` (compact only) |

Lookups: on a node `get?`, `at?`, `find?` give `Except d.Error (Option d.Node)`, and `str?`, `num?`, … give `Except d.Error`.
On a tree `get?`, `at?`, `find?` give `Option Json`, and there is no `str?`, `bool?`, `nat?` or `elems?` (only `num?`); a
`match` takes a tree apart.

How they should fit:

* **One rule for names.** The type is always an explicit argument (`fromJson? α j`). `parse` takes a `String` and
  `parseBytes` bytes, for `Doc` as for `Json` ⚠ (renames `Doc.parse`, which the guarantees name).
* **Every node can be read as typed data**: `n.decode? α : Except DecodeError α`, and `Doc.decode? d α` is
  `d.root.decode? α`.
* **A lookup that answers the common question**: the value of a type at a path, or nothing. Proposed:
  `n.decodeAt? α path : Except DecodeError (Option α)`, which is `none` where the path leads nowhere, and an error where the
  value is there but not of type `α`; and `n.lookup? path : Option d.Node`, which treats a node of the wrong kind as no
  path. New names keep the proved `get?`, `at?` and `find?` as they are. Both are short definitions on top of `find?`; their
  theorems follow from those of `find?` and `FromJsonSpec`.
* **The same accessors on a tree as on a node** where they make sense: `Json.str?`, `bool?`, `nat?`, `int?`, `elems?`,
  `kind`, each an `Option` (a tree has no position to report). Small, with one-line theorems.
* **One place type for errors and lookups**: a path (`Array PathSegment`) as it is now, and a JSON Pointer that can be
  printed from a path and parsed into reference tokens (see step 2 of the plan).

## 4. The public surface

`JsonLib` and `JsonLib.Interop` declare 2,582 constants. Leaving out `JsonLib.Internal`, `JsonLib.Deriving`, recursors and
what Lean generates (`ctorIdx`, `noConfusionType`, `match_`, `proof_`, the functions of derived `Repr` and `DecidableEq`, the
parsers of the `json%` syntax), 323 definitions and types remain, with 68 constructors, 113 instances and 300 theorems. They were listed with the dump of
section 5.2. Below, each is given one of: **keep** (and document where the docstring is missing or thin), **rename**,
**hide** (move into `JsonLib.Internal`, where it stays public, because derived readers in a user's module and the proofs call
it), or **add**.

The rule for hiding is that a user never needs to type the name. Names that derived code calls stay public, under
`Internal`. Moving a name that `ChallengeLib.lean` states something with changes the text of a guarantee, not its meaning ⚠.
Such names are marked †: `Json.treeOptions`, which statements use, and `JsonNumber.signed` and `Doc.Node.rest`, which the
challenge file names among the definitions to be trusted. Definitions that only those
use, such as `Doc.index`, move without a change in the challenge.

### Typed data

| Name | Verdict |
|---|---|
| `FromJson` (`read`, `onMissing`), `ToJson` (`toJson`, `append`, `append_eq`), `fromString?`, `fromBytes?`, `toJsonString`, `deriving FromJson, ToJson`, `@[json_names]`, `@[json_strict]` | keep |
| `fromJson?` | rename the argument: `α` explicit, as in `fromString?` |
| `Doc.decode?` | keep; define as `d.root.decode? α` |
| `Doc.Node.decode?` | add |
| `toJsonString` with `WriteOptions` | add an optional argument; with `layout := .compact` as now, otherwise through the tree |
| `Doc.Node.field`, `fail`, `wrongType` | keep (for readers by hand) |
| `Doc.Node.fieldAt`, `fieldFast`, `fieldSlot?`, `firstRoom`, `readArray`, `floatNamed?`, `numeral?`, `natInString?`, `notNat`, `natOrDigits?`, `uint64?`, `uint64Fast?`, `uint64Slow?`, `int64?`, `int64Fast?`, `int64Slow?`, `intOfBits?`, `natOfBits?` | hide |
| What derived readers consist of (`Fields.lean`): `Doc.Decode.andThen`, `done`, `inside`; `Doc.Node.FirstAt`, `display`, `distinctNames`, `entries`, `entriesFast`, `entriesFrom`, `entriesSlow`, `isAt`, `items`, `nameError`, `place`, `placeAgain`, `placeAt`, `placeFast`, `placeLen`, `placeNear`, `placeNearAt`, `placeNearFast`, `placeNearLen`, `plainEntries`, `plainEntriesFrom`, `rest`†, `variant`, `variantFast`, `variantPlace`, `variantSlow` | hide |

### Documents and nodes

| Name | Verdict |
|---|---|
| `Doc`, `Doc.bytes`, `Doc.options`, `Doc.root`, `Doc.node?`, `Doc.parseStream` | keep |
| `Doc.parse` (bytes), `Doc.parseString` | rename to `Doc.parseBytes` and `Doc.parse` ⚠ (the guarantees name `Doc.parse` 27 times, and theorems such as `Doc.parse_conforms` carry the name) |
| `Doc.Node`: `entry`, `kind`, `isNull`, `bool?`, `str?`, `units?`, `num?`, `int?`, `nat?`, `float?`, `elems?`, `foldElems`, `for x in n`, `at?`, `members?`, `allMembers?`, `foldMembers`, `get?`, `find?`, `size`, `source`, `position`, `toJson` | keep |
| `Doc.Node.start` | keep, documented as the offset of the node's text: the challenge file counts it among the accessors a user meets, though the README lists it as internal |
| `Doc.Node.is` | rename to `isString`: the name says nothing of what is compared (a node with a string) |
| `Doc.Node.lookup?`, `decodeAt?` (first named `value?`) | add (section 3) |
| `Doc.Decode`, `Doc.Error` (`node`, `kind`), `Doc.Error.locate` | keep |
| `Doc.packed`, `index`, `offset`, `above`, `parseFrom` (and `parseFrom.go`), `pathTo` (and `pathTo.child`), `replaces` | hide |
| `Doc.Node.slot`, `code`, `second`, `stop` (and `stop.close`), `endOf`, `stopSlot`, `entriesInside`, `longWord`, `word`, `intSlow?`, `intFast?`, `natSlow?`, `natFast?`, `floatFast?`, `getSlow?`, `getFast?`, `at?.find`, `choose`, `slotFrom`, `slotOf`, `convertError`, `foldFrom`, `foldMembersFrom` | hide |

### Streams

| Name | Verdict |
|---|---|
| `Reader` (`start`, `feed`, `finish`, `read`), `LineReader` (`start`, `feed`, `finish`, `read`), `Doc.foldLines`, `Doc.foldLinesOfFile` | keep |
| The fields of `LineReader` (`options`, `number`, `line`), `LineReader.feedFrom`, `readFrom`, `foldFrom`, `foldPiece`; the constructors of `Reader` | hide; making the constructors private takes them away from users ⚠ (nobody should need them) |

### Trees

| Name | Verdict |
|---|---|
| `Json` and its constructors, `Json.num`, `num?`, `casesNum`, `parse`, `parseBytes`, `mkObj`, `members`, `get?`, `at?`, `find?`, `set`, `erase`, `modify`, `write`, `writeBytes`, `writeTo`, `appendTo`, `writeCanonical`, `isNull`, `hash`; `json%` | keep |
| `Json.str?`, `bool?`, `nat?`, `int?`, `elems?`, `kind` | add |
| `Json.mergePatch` | add, after RFC 7396 (JSON Merge Patch): objects are merged member by member, `null` removes a member |
| `Json.beq` (behind `==`), `child?`, `canonical?`, `treeOptions`†, `parseBytesFast`, `writeFast`, `appendToFast`, `writeToFast`, `writeCanonicalFast` | hide |
| `Names` (`keys`, `distinct`), `Names.ofKeys?` | keep |
| `Names.empty`, `absent`, `distinctPairs`, `distinctFrom`, `distinctKeys`, `hashOf`, `probes`, `probe`, `hashesFrom`, `hashesDistinct`, `Stored`, `ofKeysLike?` | hide |
| The syntax of `json%`: the categories `jsonTree`, `jsonName`, the helpers `coreTree`, `jsonQuote` | hide the helpers; give the syntax a docstring (none of its seven rules has one, so hovering over `json%` shows nothing) |

### Numbers

| Name | Verdict |
|---|---|
| `JsonNumber` (`neg`, `coeff`, `exp`, `reduced`), `make`, `ofInt`, `ofFloat?`, `zero`, `toInt?`, `toNat?`, `toRat`, `toIntUpTo?`, `toNatUpTo?`, `toRatUpTo?`, `toUInt8?` … `toISize?`, `toFloat`, `isShortest`, `compare`; `ConvertError` | keep |
| `JsonNumber.ofNat` | keep (the README lists it as internal, but `ofInt` is public, and the coercion from `Nat` is this) |
| `JsonNumber.anyFloat`, `compareAbs`, `compareScaled`, `cutFloat`, `floatOf`, `limited`, `makeSlow`, `nearestFloat`, `scaled`, `signed`†, `stripOne`, `stripPowers`, `powerExponent`, `powerExponentFast`, `powerExponents`, `powerWord`, `powerWordFast`, `powerWords`, `wordFloat`, `toIntOfBits?`, `toNatOfBits?`, `toInt64Fast?`, `Leading` (and its fields), `leading`, `leadingBig`, `leadingOf`, `ofBinary`, `ofDigits?`, `ofNatFast`, `ofInt64`, `ofInt64Fast`, `isShortestFast`, `isShortestParts`, `searchFloat?` | hide |

### Options and errors

| Name | Verdict |
|---|---|
| `ReadOptions`, `RepeatedNames`, `LoneSurrogates`, `Limits`, `WriteOptions`, `Layout` and their fields | keep |
| `Layout.space` | hide |
| `ReadOptions.untrusted` | add, maybe: a preset with limits for input from others (the values need a decision) |
| `ParseError` (`pos`, `kind`), `DecodeError` (`path`, `pos`, `kind`), `ReadError`, `ParseError.Kind`, `DecodeError.Kind`, `Position`, `PathSegment`, `LimitKind`, `JsonKind`; `ToString` of all errors | keep |
| `Expected` | keep, but declare it in `JsonLib` and not in `JsonLib.Internal`: today it is `Internal.Expected`, exported, so the documentation shows a public constructor (`ParseError.Kind.unexpected`) with an internal type |
| `ParseError.Kind.describe`, `DecodeError.Kind.describe` | keep and document as public: the message without the place. Their texts may change, which the docstring says |
| `describePath` | keep, as `PathSegment.render`, with `PathSegment.toPointer` beside it |
| `JsonKind.describe`, `LimitKind.describe`, `describeExpected`, `describeByte`, `describeName` | hide |

### `JsonLib.Interop`

| Name | Verdict |
|---|---|
| `Json.toLean`, `toLeanUpTo?`, `ofLean`, the same for `JsonNumber`, `ToJson.ofLean`, `FromJson.ofLean` | keep |
| `Json.parts`, `leanOf`, `leanParts`, `ofParts` | hide |

### Instances and theorems

Instances are kept; the linter does not ask for their docstrings, and doc-gen4 lists them under their types. Of the 300
theorems outside `Internal`, those that the README names for proofs (`num_inj`, `casesNum`, …) are kept; the `csimp` lemmas
(`field_fast`, `lineEnd_fast`, …) and the lemmas that only serve them move with the functions they speak of.

### The README's own list

The README's list of what is internal though outside `Internal` misses names that the dump finds: `Doc.Node.getFast?`,
`getSlow?`, `placeAgain`, `placeAt`, `placeFast`, `placeLen`, `placeNearAt`, `placeNearFast`, `placeNearLen`, `isAt`,
`FirstAt`, `JsonNumber.isShortestFast`, `isShortestParts`, `searchFloat?`, `Json.parseBytesFast`, `coreTree`, `jsonQuote`.
It is a list kept by hand, and it falls behind every speed change. After the move into `Internal` it is not needed.

### 4.1 What step 5 did, and what it could not do

**Done (option B).** These moved into `JsonLib.Internal`, where they stay public: `Json.beq`, `child?`, `canonical?`,
`treeOptions`†, `parts`, `leanOf`, `leanParts`, `ofParts` and the `…Fast` functions of `Json`; the helpers of `Names`
(`empty`, `absent`, `distinctKeys`, `hashOf`, `Stored`, `ofKeysLike?` and their lemmas); the helpers of `JsonNumber`
(`signed`†, `scaled`, `floatOf`, `Leading`, `ofDigits?`, `ofInt64`, `powerWord`, `isShortestParts`, `searchFloat?` and the
others of the table above); `Layout.space`; `JsonKind.describe`, `LimitKind.describe`, `describeExpected`, `describeByte`,
`describeName`; `Doc.Node.rest`†, which stays public because derived readers name it in `termination_by`; the syntax
names `coreTree` and `jsonQuote`. `Expected` went the other way, from `JsonLib.Internal` to `JsonLib`. Each module under
`JsonLib/Internal/` says in its docstring that it is not part of the interface and may change without notice.

The guarantees change in their text only: `Json.treeOptions` becomes `Internal.Json.treeOptions` in the statement of
`json_error_option` and its comment, and the list of trusted definitions names `Internal.JsonNumber.signed` and
`Internal.Doc.Node.rest`. With the new names mapped back, `ChallengeLib.lean` is the same as before.

Public names, from the dump of §5.2, leaving out `JsonLib.Internal` and `JsonLib.Deriving` (generated names included):
975 before (433 definitions, 326 theorems, 117 instances, 69 constructors, 28 types, 2 opaque), 890 after (365, 297,
117, 81, 28, 2). 117 names left; the 32 that came in are `Expected`, its 13 constructors and what Lean generates for them.

**Not possible while the library is `@[expose]`.** Every module of the library is an `@[expose] public section`, so that
the proofs can unfold its definitions by `rfl`. In such a section a public definition cannot use a private name (a
definition, a field or a constructor): Lean refuses it. Making the definitions not exposed would allow it, but then the
proofs in `json_lib_verif` can no longer unfold them by `rfl` or by `simp` with their equations taken as definitional; only
an explicit `unfold` works, and the proofs use the first throughout. Hence:

* the constructors of `Reader` (`waiting`, `reading`) stay public (decision 4 is not done): `Reader.start` and `feed`,
  which are exposed, build them;
* the fields stay public: `Doc.packed`, `offset`, `above`, `Doc.Node.slot`, the fields of `LineReader`. A field cannot
  move to another namespace either;
* what derived readers consist of (`Doc.Node.place`, `entries`, `variant`, `items`, `Doc.Decode.done`, `andThen`, …) and
  the helpers that public functions of `Doc.Node` call (`intFast?`, `fieldAt`, `slotOf`, …) stay where they are, as the
  README lists them. Moving them is option A below; a one-line note in each docstring was not added, as about 70 names
  would need one by hand.

**Left for a decision.** (A) Move the rest into `Internal` as well: the same kind of renames as option B, about 70 more
names and many more mentions in the proofs and the deriving handlers, with fields and constructors staying anyway.
(C) Leave the names and hide them in the documentation pages only. Or leave the rest as it is.

**Decided: C** (Oliver, 2026-12-19), and done. The names stay where they are, and are marked where they are defined:
`@[json_internal]`, a tag attribute of the library (`JsonLib/Internal/Tag.lean`), on definitions and theorems, and
`attribute [json_internal]` after the structure for fields and constructors, as an attribute cannot stand on a field. A
marked name and every name below it (`Doc.pathTo.child`, `Doc.Node.place.induct_unfolding`) is not part of the interface.
144 names are marked or below a marked one in `json_lib/api/JsonLib.api`: the parts of `Doc` (`packed`, `offset`,
`above`, `small`, `valid`, the constructor `mk`, `index`, `parseFrom`, `pathTo`, `replaces`), the helpers of `Doc.Node`
(`slot`, `code`, `start`, the `…Fast` and `…Slow` functions, `place` and the other parts of derived readers, the
lemmas about them), `Doc.Decode.done`, `andThen`, `inside`, the fields, constructor and helpers of `LineReader`, the
constructors of `Reader`, `JsonNumber.ofNat`, `FromJson.fromText`, and the `csimp` lemmas `…_fast` of `Json` and
`JsonNumber`. `json_lib/scripts/api_dump.lean` leaves them out of `JsonLib.api` (561 lines before, 417 after), and lists
them with `--marked`. `docs/site/build.sh` leaves them out of the API reference with `hide-internal` of `docs/site/scripts/pages.lean`:
their entries go from the pages of their modules, the search data, and the lists of names, and links to them become
text. The build fails if a marked name in the search data has no entry to remove, or if one is still found. A marked
name that the guarantees page links to would stay, so that its links do not break; there is none today. The fields of
`Doc` shown are `bytes` and `options`.

## 5. Tools for the documentation, tried here

### 5.1 Every public name has a docstring: `linter.missingDocs`

Core's linter, set in `json_lib/lakefile.toml` as `linter.missingDocs = true` under `[leanOptions]`. CI builds with
`--wfail`, so a warning fails the build. Tried on a copy of `json_lib` with Lean v4.37.0: it builds, and gives 169
warnings. 81 are in `JsonLib.Internal` modules, 28 in the deriving handlers (`Deriving.lean`, `DerivingToJson.lean`), and
60 elsewhere, nearly all helpers that are to be hidden (`Frames`, `Cache`, `Trail`, `Pairs`, the `…Slow?` and `…Fast`
functions, the fields of `Reader.Reading`). The seven rules of the `json%` syntax are among them. Public functions that a
user calls all have docstrings already. The linter checks definitions, structures, fields, constructors and syntax; not
instances or theorems.

Hiding moves names into `Internal` but leaves them public, so the linter still asks for their docstrings. Either they
get one line each, or the linter is switched off for `Internal` modules with `set_option linter.missingDocs false` at
their head. The second is proposed: the guide says that `Internal` can change without notice.

(Done, as step 6. `linter.missingDocs = true` is set for the library `JsonLib` in `json_lib/lakefile.toml`, and the
library builds without a warning, so CI keeps it so. It is switched off with `set_option linter.missingDocs false`, with
a one-line comment, in the 18 modules under `JsonLib/Internal/` and the two deriving modules, and in each
`namespace Internal` block of the other modules (16 blocks in 13 modules), where the scope of the option ends with the
block. Nothing else is switched off: every other module is checked in full. New docstrings: the seven rules of the `json%`
syntax; the root module `JsonLib`, which doc-gen4 shows as the landing page of the API reference (the three ways in, and a
link to the guarantees page); and one line each for the internals outside `Internal` that had none, which says that they
are internal and may change: `Doc.Node.intSlow?`, `natSlow?`, `getSlow?`, `int64?`, `uint64Slow?`, `int64Slow?`,
`uint64Fast?`, `int64Fast?`, and in `Internal`, `Json.writeFast`, `appendToFast`, `writeToFast` and the fields of
`JsonNumber.Leading`, which are declared outside an `Internal` block. The other internals outside `Internal` that the
README lists (the parts of derived readers, the helpers of `Doc.Node`) already had docstrings; whether they move (option
A of §4.1) is still open.)

### 5.2 The public names do not change unnoticed: a dump compared in CI

No tool of Lean, Lake or doc-gen4 does this. A script of 30 lines does
([`public-api.md`](public-api.md) §5 described it; it was tried here): `lake env lean --run api_dump.lean JsonLib
JsonLib.Interop` imports the modules, goes through `env.constants`, keeps those whose module is `JsonLib` or below it, drops
private names, `isInternalDetail`, recursors and `noConfusion`, and prints one sorted line for each: module, kind, name,
and whether it has a docstring. Two points that had to be found: `importModules` with `loadExts := true` needs
`enableInitializersExecution` first, which is `unsafe`, so the script's `main` is `unsafe def`; and it runs in a few
seconds. CI would run it and compare with a committed `json_lib/api/JsonLib.api`; a change then shows in the diff of the
pull request. The script is committed as [`json_lib/scripts/api_dump.lean`](../../json_lib/scripts/api_dump.lean); it lists
2,520 names, those of `Internal` included, so that a name moving out of `Internal` is seen. Nothing runs it yet. To pin
signatures too, each line can carry the type, printed with `Meta.ppExpr`.

(Done, as step 7. The committed `json_lib/api/JsonLib.api` has one line for each public name, sorted by name: its kind, the
name and its type, printed by `Meta.ppExpr` on one line. It leaves out `JsonLib.Internal`, `JsonLib.Deriving` and what Lean
generates (`sizeOf_spec`, `injEq`, equation lemmas, the functions of derived instances, the parsers of syntax rules): 560
lines, 55 KB. The job `base` of CI runs the script after the build and fails with the diff if the result differs. With
`--all` the script gives the former list, with modules, `Internal` and docstrings.)

### 5.3 Documentation pages: doc-gen4

doc-gen4 has the tag `v4.37.0` (commit 550c927), whose `lean-toolchain` is `leanprover/lean4:v4.37.0`. Tried in a separate
directory, so that `json_lib` keeps no dependencies: a `lakefile.toml` that requires `JsonLib` by path and
`leanprover/doc-gen4` at `rev = "v4.37.0"`, then `lake build JsonLib:docs`. It works: on this
machine (8 threads) the whole run took four and a half minutes, nearly all for the pages of Lean's own `Init`, `Std` and `Lean`,
which doc-gen4 makes for every library it documents (251 MB in all; those of `JsonLib` are 3.7 MB). Of 98 warnings two are
about the library: doc-gen4 could not compute the equations of `JsonNumber.isShortest` and `isShortestParts` (maximum
recursion depth); the pages are made all the same. doc-gen4 found the remote on GitHub and links each declaration to its
source at the commit.

doc-gen4 shows the module docstring of each module, and the docstrings in Markdown. As TODO.md §7 notes, it accepts
Verso docstrings but renders them by conversion to Markdown; nothing here needs them. doc-gen4 leaves out private names,
but lists everything under `Internal`, so the module docstring of each `Internal` module should say that it is not the
interface.

### 5.4 The documentation site, as built

Step 8 was done ahead of steps 5 to 7, so that the site is ready when GitHub Pages is enabled. `docs/site/` is a Lake package
that requires `JsonLibVerif` by path, doc-gen4 `v4.37.0` and Verso `v4.37.0`; `json_lib` gets no dependency.
`bash docs/site/build.sh` builds the site; the workflow `.github/workflows/docs.yml` builds it for every pull request and
publishes it from `master`.

*Later:* the page of the guarantees is now a page of Verso's manual genre (`docs/site/GuaranteesPage.lean`), which quotes the
docstrings, the statements as written and the module docs of `ChallengeLib.lean`; the first item below describes the page before.

* *The guarantees* are the page that matters most: what is proved about the interface, grouped by what a user does. It is
  `json_lib_verif/ChallengeLib.lean` itself, rendered by Verso's literate pages (`lake build :literateHtml`, configured in
  `docs/site/literate.toml`): its module docs are the prose, the docstring of each theorem stands as a sentence before the
  statement, and each name in a statement shows its type and docstring on hover and links to its entry in the API
  reference. So the page shows exactly the statements that `lake comparator` checks, and cannot drift from them.
  `guarantees` of `docs/site/scripts/pages.lean` removes the `:= sorry` of each statement and Lean's warning about it, adds the
  links, and shows the names of the theorems without `JsonLib.Guarantee.`; it fails unless the page shows exactly the
  theorems of `comparator.json` and every name has an entry in the API reference. For the page, the head of
  `ChallengeLib.lean` became a module docstring after its imports, which opens with what is proved and how it is checked;
  the details of the file, and the list of what has to be trusted, moved to the last two sections, "How this is checked"
  and "What has to be trusted"; `check_trusted.lean` reads the second.
* Tried and not taken: the page of `ChallengeLib.lean` that doc-gen4 makes (the statements as Lean prints them back, with
  all names in full, and the docstring after the statement); a Verso manual with `{docstring}` blocks or statements
  copied into `lean` blocks (each new theorem would have to be added by hand, or the statements copied a third time);
  `recall`, which is Mathlib's and not in core.
* *The API reference*: doc-gen4 for `JsonLib`, `JsonLib.Interop`, `JsonSpec` (without the corpus theorems) and
  `JsonLibVerif`, in one run of `doc-gen4 fromDb`, so that navigation and search cover all three. The definitions in which
  the guarantees are stated are in `JsonSpec` and `JsonLibVerif`, so their pages are there too.
* The pages of Lean's own `Init`, `Std`, `Lake` and `Lean` are kept. They are 250 MB of the 266 MB, but 15 MB compressed,
  as the artifact is sent; links to them stay exact for the toolchain, and search finds them. Removing them would need
  every link rewritten to the official pages, which describe another version.
* *Times*, on this machine with 8 threads: a first build, from a fresh clone, 5.5 minutes (Verso and doc-gen4 compiled,
  doc-gen4 reading Lean's modules, `JsonLibVerif` built); after a public definition is added to `JsonLib/Types.lean`, which
  every module imports, a minute; nothing changed, 13 seconds. CI caches `docs/site/.lake` and the `.lake` of the three packages, keyed on the toolchain
  and the manifest of `docs/site/`, then on the sources. Only pushes to `master` save the cache (2.7 GB before compression);
  pull requests restore it.

## 6. The plan for the rest of D2

Ranked by value to a user. Cost is working time; "proofs" says whether proofs in `json_lib_verif` change, and "guarantees"
whether `ChallengeLib.lean` changes.

| # | Step | Cost | Proofs | Guarantees |
|--:|---|---|---|---|
| 1 | (done) **Typed reading of a node and lookups that answer the common question**: `Doc.Node.decode?`, `Doc.decode?` through it, `Doc.Node.lookup?` and `decodeAt?`; the guide and the examples use them. | 1 d | new small theorems, from those of `find?` and `FromJsonSpec` | six new guarantees, `node_decode_right` to `node_decode_at_error`, in public names only: a node that `find?` reaches from the root stands for "a value of the document" |
| 2 | (done) **JSON Pointer (RFC 6901), and errors for clients.** A pointer is a list of reference tokens (strings), not a path: whether `"0"` is a name or an index depends on the value it is applied to. So: `Pointer` with `parse?` (from `/a/~1b/0`, with the escapes `~0`, `~1`) and `toString`; `Pointer.ofPath`; `Json.atPointer?` and `Doc.Node.atPointer?`, which take each token as a name in an object and as an index in an array (digits without a leading zero; `-` leads nowhere), through `get?` and `at?`, as `find?` does. `DecodeError.pointer`. The `describe` functions of the two kinds become public. | 2 d | new: parsing and printing are inverse; `atPointer? (ofPath p)` is `find? p` on trees and on reached nodes (from `Reached.find?_locate`) | decided: three guarantees, `pointer_text`, `pointer_step` (what a pointer finds in a tree, token by token) and `pointer_path` |
| 3 | (done) **One rule for names**: (3a, done) `fromJson? α j`; (3b, done) `Doc.parse` for a `String`, `Doc.parseBytes` for bytes; `Doc.Node.is` → `isString`. | 1 d, mechanical (about 180 mentions of `Doc.parse`, 26 of `fromJson?` in the proofs, the guide, the fuzzer and the benchmarks) | renames | ⚠ the text of the statements about `Doc.parse` and the names of their theorems |
| 4 | (done) **Accessors on trees**: `Json.str?`, `bool?`, `nat?`, `int?`, `elems?`, `kind`; `Json.mergePatch` (RFC 7396); `toJsonString` with `WriteOptions`. | 1 d | one-line theorems; `mergePatch` a theorem on the members it gives | five new guarantees, `tree_accessors` to `typed_write_options` |
| 5 | (done: option B, then C, §4.1) **Hide what is internal**: move the names marked "hide" in section 4 into `JsonLib.Internal` (public, as derived code needs them); `Expected` out of it; the constructors of `Reader` private. | 2–3 d, mostly renames across 33,000 lines of proofs | renames | ⚠ the names marked † appear in statements; the meaning does not change |
| 6 | (done) **A docstring on every public name, checked**: `linter.missingDocs = true` for the library, off at the head of `Internal` modules; docstrings for what remains, the `json%` syntax first; the docstring of the root module `JsonLib` as the landing page, with the three ways in and the guarantees. After step 5, so that no docstring is written for a name that moves. | 1 d | none | none |
| 7 | (done) **The API dump in CI**: `json_lib/scripts/api_dump.lean`, the committed `json_lib/api/JsonLib.api`, one CI step that compares. After step 5, else the first dump is soon stale. | 0.5 d | none | none |
| 8 | **Documentation pages**: a `docs/api/` package with doc-gen4 `v4.37.0`, built by a CI job; published, if wanted, on GitHub Pages. **Done, before steps 5 to 7** (§5.4): `docs/site/`, with the guarantees rendered by Verso. | 0.5 d | none | none |
| 9 | (done) **The examples in CI**, and the toolchain check extended to `examples/lean-toolchain`. | 1 h | none | none |
| 10 | **A preset for untrusted input**, `ReadOptions.untrusted`, used by the examples. | 1 h, once the values are decided | none | none |
| 11 | **Tagged forms of inductive types** (`@[json_tag "type"]`): the case named by a member. The deriving handlers of both directions and the derived proofs (`FromJsonSpec`, `FromJsonErrors`, `LawfulJson`) all need a second form. | 1–2 weeks | new derived proofs | none, but `Means` for such types is new |

Value, in brief: steps 1 to 3 remove what the three examples stumbled on. Step 4 closes the gap between a tree
and a node. Steps 5 to 8 are what makes the library look finished to someone who opens the documentation: fewer names, each
explained, and no silent change. Step 11 is of high value for web services but of high cost, and could be a stage of its
own.

Order of work: 9 first (an hour, and it guards the rest); then 1, 2, 3, 4, which change the interface; then 5; then 6, 7, 8,
which describe and pin the interface as it then is.

## Decisions

Each of these needs a yes or no before its step starts.

1. ⚠ **Rename `Doc.parse` (bytes) to `Doc.parseBytes`, and `Doc.parseString` to `Doc.parse`** (step 3). It changes the
   text of guarantee statements and the names of theorems (`Doc.parse_conforms` and others), and breaks every user's call.
   Proposed: yes, before the first release. The alternative is to leave both as they are and only document the asymmetry.
   (Done, as step 3b. The theorems about the bytes keep their names, `Doc.parse_conforms` and the others, as those of
   `Json.parseBytes` are `Json.parse_conforms` and the others; `Doc.parseString_ok` and `Doc.parseString_exists` became
   `Doc.parse_ok` and `Doc.parse_exists`, as for `Json.parse`. No guarantee changes its name.)
2. **`fromJson?` takes the type explicitly** (step 3). No guarantee names it. Calls of the form `fromJson? (α := T) j`
   still compile, since a named argument may be explicit; only calls that leave the type to be inferred break. Proposed: yes.
   (Done, as step 3a.)
3. ⚠ **Move the internal names into `JsonLib.Internal`** (step 5), including those that the guarantees mention (†). The
   statements change in their text only. Proposed: yes. The alternative, much cheaper: leave the names, keep the README's
   list, and accept them in the documentation pages.
   (Done: option B, then option C for the rest, decided by Oliver on 2026-12-19, §4.1.)
4. ⚠ **Make the constructors of `Reader` private** (step 5). It takes them away from users; nobody should need them.
   (Not done: it cannot be done while the library is `@[expose]`; see §4.1.)
5. ⚠ **JSON Pointer in the challenge** (step 2): whether the theorems about pointers are added to `ChallengeLib.lean`, as
   guarantees, or stay theorems of the proof package.
6. **Tagged forms of inductive types** (step 11): in this stage, later, or not at all.
7. **The values of `ReadOptions.untrusted`** (step 10), if there is to be one. The examples used `maxBytes` of 64 KB, 1 MB
   and 4 KB, and `maxDepth` of 8 and 16: the right values depend on the use, which is an argument against a preset.
8. **Where the documentation pages are published** (step 8): on GitHub Pages, at `https://faenuccio.github.io/lean_json_verif/`.
   The workflow is ready; it publishes once the setting is made: Settings, Pages, Source: GitHub Actions. Until then it
   keeps the site as an artifact of each run.

Not proposed: changing `Doc.Node.get?`, `at?` and `find?` to return an `Option` alone. It would change proved statements
(`Says.get?_error`, `Says.find?_toJson`) and lose the error for `keepAll`; step 1 adds what users need beside them.
