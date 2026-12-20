# Proposal: the public API of `JsonLib`

Superseded by [`library-design.md`](library-design.md), which has been carried out. `JsonLib` below is the earlier library, last
at commit 2bf5f23.

Former names: since PR #23 `JsonText`, `IsJsonText` and `NumberText` as used below, with limits as an argument, are
`JsonTextWithin`, `IsJsonTextWithin` and `NumberText` in `json_spec/JsonSpec/Relations/`, and their `Limits` and
`Limits.none` are `NumberLimits` and `NumberLimits.none`. In the specification `JsonText` and `IsJsonText` have no
limits, and `JsonSpec.Limits` is the declaration of an implementation (`Limits.Admits`).

Status: proposal, 2026-12-01. Scope: TODO.md §7 ("Public API and user experience"). Source read:
`origin/master` (ccc5a5b). The grammar is referred to as `JsonSpec` (package `json_spec`, open
PR #4); nothing below depends on its current path `JsonLib/Grammar`.

Since written (as of 2026-12-16): PR #4 is merged, and PR #6 changed `JsonNumber.lt`,
`escapeTable` and the message of `setObjVal!`. Line numbers below are those of ccc5a5b.

Summary of the recommendation:

1. Users get a small surface: `Json`, `JsonNumber`, `Json.parse`, `Json.compress`,
   `Json.pretty`, the accessors, `ToJson`/`FromJson` with deriving, `json%`, streams, and
   the opt-in `JsonLib.Interop`. Everything else moves to `JsonLib.Internal` and is public but
   **not exposed**, or becomes module-private where no proof states anything about it.
2. The proofs reach the bodies with `import all JsonLib.<Module>`, as they already do for core.
   This works on v4.37.0-rc1. It was checked on scratch modules, including `partial_fixpoint`
   definitions and their `fixpoint_induct`. One restriction applies (§2.3).
3. Errors become structured. `ParseError` has a position (offset, line, column) and a kind.
   `DecodeError` has a path and a kind, with "missing field" distinct from "wrong type".
4. Documentation is enforced by `linter.missingDocs` with `--wfail`. The public surface is
   pinned by a committed API dump that CI diffs.

---

## 1. Inventory of the current public surface

Every file is a `module`. These open `@[expose] public section`, so every declaration is public
and its body is exported: `Basic.lean:19`, `Parser.lean:13`, `Printer.lean:15`,
`Interop.lean:21` and `Parsec/Order.lean:27`. These open `public section` without
`@[expose]`, so declarations are public and definition bodies are not exported:
`FromToJson/Basic.lean:15`, `FromToJson/Extra.lean:12`, `Elab.lean:11`, `Stream.lean:13` and
`TreeMapWf.lean:17`. `Deriving.lean:22` opens `public meta section`.

"Proofs" means a use in `json_lib_verif/JsonLibVerif` outside `Examples/` and the generated
`SpecTests/Part*` (found by grep and checked by reading the proof files). "Ex." means a use in
`Examples/` only. "Implicit" means the declaration is used without being named: an instance,
a `wf_preprocess` lemma, or the order instances behind `partial_fixpoint`.

### `JsonLib/Basic.lean`

| Declaration | Line | Used by proofs | Proposed |
|---|---|---|---|
| `JsonNumber` (structure, `mantissa`, `exponent`, derived `DecidableEq`, `Hashable`) | 25–28 | yes (`toValue`, every number lemma) | public; see the exponent proposal for the type |
| `JsonNumber.fromNat`, `fromInt` | 32–33 | `fromInt`: `Parser/Number.lean` | public |
| `Coe Nat/Int JsonNumber`, `OfNat JsonNumber` | 35–37 | ex. | public, exposed |
| `JsonNumber.maxExponent` | 41 | yes (`Json/Value.lean` `implLimits`, `Parser/Number.lean`) | becomes a field of a public `JsonLib.Limits` (§3.1) |
| `JsonNumber.countDigits` (+ `.loop`) | 43–51 | yes (`Printer/Number.lean`) | `Internal` |
| `JsonNumber.normalize` | 54–67 | no | `Internal` or private |
| `JsonNumber.lt` | 70–92 | no | `Internal`; users get `<`, `compare` |
| `ltProp`, `Decidable (a < b)`, `Ord` | 94–104 | ex. | public |
| `JsonNumber.toString` | 106–129 | yes (`Printer/Number.lean`, `Printer/Compress.lean`) | public, not exposed, documented by `toString_numberText` |
| `JsonNumber.shiftl`, `shiftr` | 132–140 | yes (`Parser/Number.lean`) | `Internal` (removed by the exponent proposal) |
| `ToString`, `Repr`, `OfScientific`, `Neg`, `Inhabited` instances | 142–157 | `ToString` implicitly (`compress`) | public |
| `JsonNumber.toFloat` | 159 | ex. | public |
| `JsonNumber.fromPositiveFloat!` | 165 | no | private |
| `JsonNumber.fromFloat?` | 172 | no | public |
| `strLt` | 185 | no (dead code) | delete |
| `Json` (inductive) | 187–194 | yes | public |
| `BEq Json`, `Hashable Json` (`beq'` and `hash'` are already private) | 216, 229 | no | public |
| `Json.mkObj`, `Coe … Json`, `OfNat Json` | 232–239 | ex. | public |
| `isNull`, `getObj?`, `getArr?`, `getStr?`, `getNat?`, `getInt?`, `getBool?`, `getNum?`, `getObjVal?`, `getArrVal?`, `getObjValD`, `setObjVal!`, `mergeObj` | 241–300 | ex. (some) | public; error type changes (§4.2) |
| `Json.Structured` and its `Coe`s | 302–307 | no | public but deprecated (kept for core parity) |

### `JsonLib/Parser.lean`

Every declaration from `hexChar` to `anyCore` is named in `Parser/String.lean`,
`Parser/Number.lean` or `Parser/Value.lean`. They are `hexChar` 20, `finishSurrogatePair` 31,
`escapedChar` 47, `strCore` 75, `str` 93, `natCore` 95, `natCoreNumDigits` 108, `lookahead` 122,
`natNonZero` 130, `natNumDigits` 135, `natMaybeZero` 140, `numSign` 145, `nat` 154,
`numWithDecimals` 163, `exponent` 181, `num` 201, `arrayCore`/`objectCore`/`anyCore` 207–278
and `any` 282. All move to `JsonLib.Internal.Parser`. `Json.parse` (292) stays public, is
used by the proofs (`Verif.parse`), and is not exposed.

### `JsonLib/Printer.lean`

| Declaration | Line | Used by proofs | Proposed |
|---|---|---|---|
| `escapeTable`, `escapeAux`, `needEscape` (+`.go`), `escape` | 25–87 | yes (`Printer/Escape.lean`, `Printer/Compress.lean`) | `Internal` |
| `renderString` | 90 | yes (`Printer/Compress.lean`, `Printer/Text.lean`, `Printer/Escape.lean`) | `Internal` (a public `Json.quote : String → String` may wrap it) |
| `render` | 97 | no | `Internal`; users reach it through `ToFormat Json` |
| `pretty` | 116 | ex. | public |
| `CompressWorkItemKind`, `CompressWorkItemQueue` and its six methods | 119–169 | yes (`Printer/Compress.lean`) | `Internal` |
| `compress` (+`.go`) | 171 | yes | public, not exposed |
| `ToFormat Json`, `ToString Json` | 238–239 | no | public |

### `JsonLib/FromToJson/Basic.lean` and `Extra.lean`

| Declaration | Line | Used by proofs | Proposed |
|---|---|---|---|
| `FromJson`, `ToJson`, `fromJson?`, `toJson` | 30–77 | ex. | public (signature changes, §4.2) |
| Instances for `Json`, `JsonNumber`, `Unit`, `Empty`, `Bool`, `Nat`, `Int`, `String`, `String.Slice`, `FilePath` | 79–109 | ex. | public |
| `JsonLib.Array/List/Option/Prod.fromJson?`/`toJson` (protected defs behind the instances) | 112–171 | no | private (`instance … where fromJson? := private …`, the idiom already used in `Extra.lean:32–36`) |
| `JsonLib.Name.fromJson?`, `NameMap.fromJson?`/`toJson` + instances | 174–207 | no | instances public, defs private |
| `bignumFromJson?`, `bignumToJson` | 212, 218 | no | `Internal` |
| `USize`/`UInt64`/`Float` defs + instances | 222–264 | ex. (`Float`) | instances public, defs private |
| `Json.Structured.fromJson?`/`toJson`, `toStructured?` | 269–284 | no | follow `Structured` |
| `getObjValAs?`, `setObjValAs!`, `opt` | 287–293 | ex. | public (`opt` is also emitted by deriving) |
| `getTag?` | 298 | no | public (emitted by deriving) |
| `parseTagged` | 304 | no | delete (core's "TODO: delete after rebootstrap") |
| `parseCtorFields` | 340 | no | `Internal.Deriving` (generated code calls it, so it must stay public) |
| `TreeMap` instances (`Extra.lean:32–36`) | | no | public |

### Other files

* `Elab.lean`: `declare_syntax_cat jsonLib` (36), the `syntax` rules 38–59 and `macro_rules` 62.
  The proofs do not use them; examples do. Public. The category and `jsonIdent`/`jsonField`
  stay public because they are syntax.
* `Deriving.lean`: `mkToJsonHeader` … `mkFromJsonInstanceHandler` (29–258) are `public meta`
  and unused outside. All become non-public. Only the `initialize` registration (260) matters.
* `Stream.lean`: `readUTF8` 21, `readJson` 27, `writeJson` 32. Ex. Public, `readUTF8` internal.
* `Interop.lean`: `JsonNumber.toLean`/`ofLean` 30/33, `Json.toLean`/`ofLean` 40/54, and the
  low-priority bridge instances 70/74. Ex. Public, opt-in module.
* `TreeMapWf.lean`: `sizeOf_lt_of_mem_toList` (48) is used by proofs (`Json/Value.lean`,
  `Printer/Compress.lean`, `Printer/Text.lean`). `sum_sizeOf_toList_add_length_lt` (102) is used
  by `Printer/Compress.lean`. `foldl_wfParam` and `toList_wfParam` (60, 70) are used
  implicitly by every `termination_by` through a tree map (`render`, `toValue`, `WF`,
  `Interop`). They are lemmas about `Std` types, not JSON API: move them to
  `JsonLib.Internal.TreeMapWf` and keep them public, because `wf_preprocess` must fire in
  json_lib_verif. Upstreaming them to core is the long-term home.
* `Parsec/Order.lean`: `ParseResult.bot`, the five order instances, `bot_ne_success`,
  `admissible_eq_success` and `Inhabited (Sigma String.Pos)` (30–80). The library uses them
  implicitly for `partial_fixpoint`. They are **orphan instances on core types**, and today
  every user of `Std.Internal.Parsec` who imports `JsonLib` inherits them. Make them
  `scoped instance` in `JsonLib.Internal.ParsecOrder`, with `open scoped` in `Parser.lean` and
  in the proofs (checked, §2.2).

---

## 2. Mechanism: `Internal`, non-public, `@[expose]`, `import all`

### 2.1 Rules

* **Public and exposed (`@[expose]`)** only where the body *is* the specification and users
  may reasonably unfold it: literal and coercion instances, the one-line accessors
  (`getStr?` …), `mkObj`, `isNull`. Algorithmic definitions (`parse`, `compress`, `pretty`,
  `JsonNumber.toString`, `compare`) are public and **not exposed**. Theorems specify them.
* **Public, not exposed, in `JsonLib.Internal.*`** for every internal that a proof names in a
  statement (the parser and printer helpers, `countDigits`, the work-list queue). They appear
  in the API dump and in doc-gen4 under `Internal`, and the entry page says that `Internal`
  carries no stability guarantee.
* **Module-private** (no `public`) for helpers no proof states anything about
  (`fromPositiveFloat!`, the deriving meta code, the instance bodies).

Replace `@[expose] public section` at the top of each file by: a plain `public section` for the
API, a `namespace Internal … end` block inside it, and `@[expose]` on individual declarations.

### 2.2 Feasibility, checked on v4.37.0-rc1

I compiled scratch modules with `lean --root=. -o` and no `lake build`. The results:

| Experiment | Result |
|---|---|
| Public, non-exposed `def` whose body uses a module-private `def` | compiles |
| Other module, `public import` + `import all`: `simp [L.parse, L.natCore]` in a **public** theorem whose statement mentions only public names | OK |
| Public theorem whose *statement* mentions a public, non-exposed `L.Internal.shift` | OK |
| Public theorem whose *statement* mentions a **module-private** `L.natCore`, even with `import all` | **error**: "A private declaration `L.natCore` … would need to be public" |
| Plain `import` (user): `#check L.parse` OK; `L.natCore` unknown; `simp [L.parse]` → "Expected a definition with an exposed body" | as intended |
| `partial_fixpoint` def in `Internal`, public and not exposed: `rw [loop]`, `loop.fixpoint_induct`, `loop.eq_1` from another module with `import all` | OK |
| `#guard`/`#eval` (with `meta import`) on non-exposed public defs, including `@[inline]` | OK (code is compiled whatever the exposure) |
| Parsec order instances made `scoped`; a `partial_fixpoint` parser with `open scoped`; `fixpoint_induct` in a proof module | OK. A user module without `open scoped` fails `#synth CCPO (Parsec …)`, as intended |
| `decide` in a public theorem on a non-exposed def, with `import all` | OK |
| Term-mode `:= rfl` in a public theorem on a non-exposed def, with `import all` | **error**: "This theorem is exported … definitions that need to be unfolded … must be exposed" |

Consequences:

* Internals that appear in theorem statements must be **public** (in `Internal`), not private.
  Otherwise every lemma about them would have to be private, and every verification file
  using such lemmas would need `import all` of the previous verification file.
* The verification files add `import all JsonLib.Basic`, `import all JsonLib.Parser`,
  `import all JsonLib.Printer`, … next to the existing `import all Std.Internal.Parsec.*`.
* The defeq check on exported theorems rejects term-mode `rfl` that unfolds a non-exposed
  definition. Such proofs must go through `unfold`/`simp`, or through a non-public auxiliary
  lemma. Grep for `:= rfl` and `exact rfl` in the proof files before migrating. A second
  experiment with tactic `by rfl` and `unfold … ; rfl` was killed by memory pressure on the
  machine and is untested.
* `import all` across packages works: json_lib_verif already does it for core.

### 2.3 What the theorems may mention

`Theorems.lean` should mention only public, non-`Internal` names: `Json.parse`,
`Json.compress`, `Json`, `JsonNumber`, `ParseError`, `JsonLib.Limits`, `JsonSpec.*` and the
verification's own `toValue`/`WF`/`implLimits`. CI can check this by printing the constants
in each statement (`Expr.getUsedConstants`) and rejecting `JsonLib.Internal.*`.

---

## 3. Parse errors

### 3.1 Types

```lean
namespace JsonLib

/-- Limits the parser enforces (RFC 8259 §6 and §9). -/
structure Limits where
  maxExponent : Nat := 4300        -- see the exponent proposal
  maxDigits   : Nat := 1_000_000   -- integer plus fraction digits of one number
  maxDepth    : Nat := 512         -- nesting of arrays and objects
  deriving Repr, DecidableEq

/-- A position in the input. `offset` counts Unicode scalar values (the index into
`s.toList`, which is what the theorems speak about); `byteOffset` is the UTF-8 offset (cheap to
seek). `line` and `column` are 1-based; a line ends at LF; column counts scalar values. -/
structure Position where
  offset     : Nat
  byteOffset : Nat
  line       : Nat
  column     : Nat
  deriving Repr, DecidableEq

/-- What the parser expected at the failure position. -/
inductive Expected where
  | value                      -- start of a value
  | digit | digit19 | hexDigit
  | literal (s : String)       -- `true`, `false`, `null`: the expected remainder
  | commaOrClose (close : Char)  -- `,` or `]` / `}`
  | colon | memberName         -- `:` after a name; `"` starting a name
  | endOfInput
  deriving Repr, DecidableEq

inductive ParseError.Kind where
  | unexpectedEnd (expected : Expected)
  | unexpectedChar (found : Char) (expected : Expected)
  | invalidEscape (found : Char)               -- `\x`
  | controlCharInString (found : Char)         -- U+0000..U+001F unescaped
  | exponentTooLarge (limit : Nat)
  | tooManyDigits (limit : Nat)
  | nestingTooDeep (limit : Nat)
  deriving Repr, DecidableEq

structure ParseError where
  pos  : Position
  kind : ParseError.Kind
  deriving Repr, DecidableEq

instance : ToString ParseError   -- "line 3, column 7: expected ',' or ']', found '2'"

def Json.parse (s : String) (limits : Limits := {}) : Except ParseError Json
```

`line`/`column` are computed only on failure, by one scan of the prefix (`Position.ofOffset s
off`). The success path stays as fast as before. `Position.ofOffset` is a total function of
`s.toList.take offset`, so the theorems can state it.

### 3.2 Implementation path

`Std.Internal.Parsec.Error` is `eof | other String` (core `Std/Internal/Parsec/Basic.lean:22`),
and `Parser.run` already prints only `offset {byteIdx}: {msg}` (`String.lean:39`). There are
two options:

* **(a) Interim:** keep `Parsec`, encode `Kind` in `.other` with a private, total
  `Kind.encode`/`decode` pair, and build the `ParseError` in `Json.parse`. This is cheap, and
  the proofs change only in the error branch, which the success-oriented lemmas ignore.
* **(b) Final:** a parser monad of our own over bytes, with `Kind` as its error type. TODO §6
  already asks for this ("parse bytes directly rather than through `Parsec`"), and the
  "Known issues" list `Std.Internal.Parsec` as unstable. `Parsec/WP.lean` (309 lines) and
  `Parsec/Order.lean` are ported to it.

Recommendation: (a) now, (b) together with the performance work.

**Required fix for meaningful positions.** Several failures happen *after* `any` has consumed
the offending character, so the reported offset is one past it. Examples: `arrayCore`
(`Parser.lean:210`, fail at 218), `objectCore` (227/235), `escapedChar` (48/73) and `hexChar`
(21/29). `skipString "false"` reports the literal's start, not the first mismatching
character. These must `peek!` before `skip`, and literals must be matched character by
character.

### 3.3 Theorems

T1, T2, T3 and T5 are unchanged, since they only mention `.ok`. T1' and T1'' keep their shape
with the new type:

```lean
theorem parse_error_of_not_isJsonText (s : String) (h : ¬ IsJsonText implLimits s.toList) :
    ∃ e : ParseError, parse s = .error e
```

The pair T1/T2 is better stated once:

```lean
theorem parse_isOk_iff (s : String) : (parse s).isOk ↔ IsJsonText implLimits s.toList
```

New theorems about errors. Write `cs := s.toList` and `Viable L p := ∃ t, IsJsonText L (p ++ t)`
(a prefix of some JSON text):

```lean
/-- T6, the position of a syntax error: the text up to the reported position can still be
completed to a JSON text, and the character there (if any) cannot. -/
theorem parse_error_pos (h : parse s = .error e) (hk : ¬ e.kind.IsLimit) :
    e.pos.offset ≤ cs.length ∧
    Viable Limits.none (cs.take e.pos.offset) ∧
    (e.pos.offset < cs.length → ¬ Viable Limits.none (cs.take (e.pos.offset + 1))) ∧
    (e.kind matches .unexpectedEnd _ ↔ e.pos.offset = cs.length)

/-- T7, limit errors: the text is JSON (or a prefix of it) without limits, and a number
starting at the reported position, or an opening bracket there, violates the limit. -/
theorem parse_error_limit (h : parse s = .error e) (hk : e.kind.IsLimit) :
    Viable Limits.none (cs.take (e.pos.offset + 1)) ∧ ViolatesAt implLimits cs e.pos.offset e.kind

/-- Line and column are those of the offset. -/
theorem parse_error_lineCol (h : parse s = .error e) :
    e.pos = Position.ofOffset s e.pos.offset
```

T6 is the precise reading of TODO §7's "the reported position is where the text stops being a
prefix of a JSON text". It holds for an LL(1) parser that never fails after consuming the
offending character (§3.2). The proof is a new invariant in the existing weakest-precondition
specs: the error postcondition (today `fun _ _ => True`) becomes "the consumed input is
viable and the next character is not". This touches every parser spec, but uniformly.
`Viable` needs a decidable or constructive characterisation in `JsonSpec`, which the
checker's prefix behaviour can provide.

---

## 4. Decode (`FromJson`) errors

### 4.1 Today

`fromJson? : Json → Except String α` (`FromToJson/Basic.lean:30`). Deriving prefixes the
message with `TypeName.field: ` (`Deriving.lean:112`). There is no array index. A missing
field becomes `null` through `getObjValD` (`Basic.lean:287`) and reports the type error of
`null` (TODO "Known issues"). Messages are free text.

### 4.2 Types

```lean
inductive PathSegment where
  | key (k : String)
  | index (i : Nat)
  deriving Repr, DecidableEq

/-- Root first. `toString` gives `config.servers[2].port` (keys that are not identifiers are
quoted: `a["x y"]`). -/
abbrev Path := Array PathSegment

inductive JsonKind | null | bool | number | string | array | object
  deriving Repr, DecidableEq

inductive DecodeError.Kind where
  | typeMismatch (expected : String) (found : JsonKind)  -- expected names a Lean type or JSON kind
  | missingField (name : String)
  | outOfRange (expected : String) (value : JsonNumber)  -- 1.5 as Nat, 300 as UInt8, 1e400 as Int
  | unknownTag (expected : Array String) (found : String)
  | wrongArity (expected found : Nat)
  | custom (msg : String)
  deriving Repr

structure DecodeError where
  path : Path := #[]
  kind : DecodeError.Kind
  deriving Repr

instance : ToString DecodeError  -- "config.servers[2].port: expected Nat, found string"

/-- Prefix the path of an error with a segment. -/
def DecodeError.under (seg : PathSegment) : Except DecodeError α → Except DecodeError α

class FromJson (α : Type u) where
  fromJson? : Json → Except DecodeError α
  /-- The value used when an object field of this type is absent; `none` means the field is
  required. `Option α` sets `some none`. -/
  onMissing : Option α := none
```

The default for `onMissing` keeps `⟨f⟩` instances compiling. The deriving handler generates
this for each field:

```lean
match kvs.get? "port" with
| some v => DecodeError.under (.key "port") (fromJson? v)
| none   => match FromJson.onMissing (α := Nat) with
            | some d => .ok d
            | none   => .error { path := #[.key "port"], kind := .missingField "port" }
```

The array and list instances use `mapIdxM` with `.under (.index i)`. Accessors such as
`getNat?` return `Except DecodeError _` with an empty path. `getObjVal?` reports
`missingField`. Interop wraps core's string errors as `.custom`.

Open choice: keep `String` in `ToJson`-adjacent helpers like `getObjValAs?`. I suggest using
`DecodeError` everywhere for uniformity.

### 4.3 Theorems

Define the subvalue at a path, `Json.at? : Json → Path → Option Json`, which is the seed of a
JSON Pointer (RFC 6901) API (TODO §7). The local-blame property:

```lean
/-- The error names a place in the input that is actually at fault. -/
def DecodeError.Blames (j : Json) (e : DecodeError) : Prop :=
  ∃ v, j.at? e.path = some v ∧
    match e.kind with
    | .typeMismatch _ k => v.kind = k
    | .missingField k  => ∃ kvs, v = .obj kvs ∧ kvs.get? k = none
    | .outOfRange _ n  => v = .num n
    | _                => True

class LawfulFromJson (α) [FromJson α] : Prop where
  blames : ∀ j e, fromJson? (α := α) j = .error e → e.Blames j
```

There are instances for the base types and closure lemmas for `Array`, `List`, `Option`,
`Prod` and the `TreeMap`s, proved once. Structures: the derived code is a sequence of
`under (.key k)` binds, so a `deriving LawfulFromJson` handler can close the goal with one
tactic per field. Recursive types are derived as `partial def` today (`Deriving.lean:187,
209`), and nothing can be proved about them. The handler would have to emit structural or
well-founded recursion first. That is a separate item and the main cost here.

Statement for users (Theorems module):

```lean
theorem fromJson_error_blames [FromJson α] [LawfulFromJson α] {j : Json} {e : DecodeError}
    (h : fromJson? (α := α) j = .error e) : e.Blames j
```

---

## 5. Documentation and CI

* **Docstrings.** Every public, non-`Internal` declaration gets a docstring with three parts:
  what it does; the guarantee, if any, with the theorem, for example "Accepts exactly the JSON
  texts of RFC 8259 within `limits` (`Verif.parse_isOk_iff`)"; and the limits or failure
  modes. `Internal` declarations get one line saying what they are for.
* **Entry page.** Use the module docstring of the root `JsonLib.lean`, mirrored by
  `json_lib/README.md`. It lists the API by task (parse, print, decode, build, streams,
  interop), states the guarantees T1–T7 in prose with links, and says that `Internal` is
  unstable. doc-gen4's index page is fixed boilerplate (`DocGen4/Output/Index.lean`, checked
  at cc1a619), so the module page of `JsonLib` is the real landing page.
* **Missing-docs check.** Core's `linter.missingDocs` flags public `def`s, structures and
  fields without docstrings. It ignores non-public declarations, instances and theorems. It
  was checked on v4.37.0-rc1: it warned exactly for the public `def`, the structure and its
  field, and not for the module-private `def`. Set it in `json_lib/lakefile.lean`, in the
  `leanOptions` of `lean_lib JsonLib`: ``⟨`linter.missingDocs, true⟩``. CI already builds with `--wfail`, so an
  undocumented public declaration fails the build. An alternative is Batteries' `docBlame`
  env-linter (`Batteries/Tactic/Lint/Misc.lean:83`, run with `lake exe runLinter`). It skips
  private names, auto-declarations and instances, but it needs Batteries, which json_lib does
  not depend on. The core linter is enough.
* **doc-gen4.** It drops names for which `Name.isInternal` holds, which includes private names
  (`_private…`), as well as auxiliary recursors, `noConfusion`, matchers
  (`DocGen4/Process/DocInfo.lean:132`). Public `Internal.*` names will be listed, so give them
  a module docstring that says so.
* **Surface pinning.** No API-diff tool exists in Lean, Lake or doc-gen4. A 30-line script
  works. It was prototyped as `lean --run ApiDump.lean <modules>`: `importModules`, iterate
  `env.constants`, keep the constants whose module is in the list, drop `isPrivateName` and
  `isInternalDetail`, and print `module kind name doc=<bool> : type` sorted. The
  auto-generated `casesOn`/`noConfusion`/`ctorIdx` also need dropping (`isAuxRecursor`,
  `isNoConfusion`). CI runs it on `JsonLib` and `JsonLib.Interop` and diffs the output against
  a committed `json_lib/api/JsonLib.api`. Any change shows in the pull request diff and must
  be committed deliberately. The same dump can list exposure: under the public import view,
  `ConstantInfo.value?` is absent for non-exposed definitions. That pins `@[expose]` too.

---

## 6. Migration

| Step | Content | Breaks for users | Effort |
|---|---|---|---|
| 1 | Delete `strLt` and `parseTagged`. Make the deriving meta code and the instance helper defs private. Make the Parsec order instances `scoped`. | Only code naming those helpers | 0.5 d |
| 2 | Move the parser and printer internals, `countDigits`, `normalize`, `lt`, `shiftl/r`, `bignum*` and `parseCtorFields` into `JsonLib.Internal`. Replace the file-level `@[expose]` by per-declaration `@[expose]`. In json_lib_verif add `import all JsonLib.*`, rename references and fix `rfl` proofs (§2.2). | Code calling internals | 1–2 d (mostly mechanical renames across about 4 000 lines of proofs) |
| 3 | Docstrings everywhere, `linter.missingDocs`, entry page, API dump in CI | none | 1–2 d |
| 4 | `ParseError` and `Limits` via the interim encoding, peek-before-fail fixes, `parse_isOk_iff`, restated T1'/T1'' | `match` on the error `String`; `Except String` callers need `.mapError toString` | 2 d + 3–5 d for T6/T7 |
| 5 | `DecodeError`, `onMissing`, deriving changes, accessor signatures | Hand-written `FromJson` instances returning `String` errors (use `throw (.custom msg)` or a `ofString` coercion); do-blocks in `Except String` | 2–3 d; `LawfulFromJson` for non-recursive types +3 d |
| 6 | Own parser monad (with TODO §6) | none beyond step 4 | part of the performance work |

Users who only `parse`, `compress`, derive and use `json%` are affected by steps 4–5 only
through the error types. Providing `ToString` on both error types and keeping `Except` keeps
most code compiling with at most a `.mapError toString`.

## 7. Open decisions for the owner

1. Internals: public in `Internal` (recommended, needed for public lemma statements), or
   module-private with private lemmas and `import all` chains between verification files?
2. Defaults of `Limits` (`maxDigits`, `maxDepth`), and whether `parse` takes them as a
   parameter (proposed) or they are fixed.
3. Interim string-encoded error kinds now, or wait for the own parser monad.
4. Whether `Json.Structured` and the `Name`/`NameMap` instances (core parity) stay in the
   public API.
5. Whether to invest in `deriving LawfulFromJson`, which requires non-`partial` derived
   decoders.
