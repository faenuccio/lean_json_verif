# Proposal: closing the gaps in the specification of `JsonLib`

Superseded by [`library-design.md`](library-design.md), which has been carried out. `JsonLib` below is the earlier library, last
at commit 2bf5f23.

Former names: since PR #23 `JsonText`, `IsJsonText` and `NumberText` as used below, with limits as an argument, are
`JsonTextWithin`, `IsJsonTextWithin` and `NumberText` in `json_spec/JsonSpec/Relations/`, and their `Limits` and
`Limits.none` are `NumberLimits` and `NumberLimits.none`. In the specification `JsonText` and `IsJsonText` have no
limits, and `JsonSpec.Limits` is the declaration of an implementation (`Limits.Admits`).

Done since, in PR #11: the `Decimal` of the specification is now coefficient · 10^exponent, with a
signed exponent and in lowest terms. `⟨mantissa, scale⟩` and `Decimal.Equiv` below are the former
definitions.

Superseded by item 3 of the roadmap in `TODO.md`: the modes `strict` and `liberal` and the relation
`Select` no longer exist, nor is there need of the mode `.resolved` proposed below. Every text has one
content, and the choices of the parser are the policy `Verif.implPolicy`; theorem T1 states the value
that it returns under this policy, which is what `parse_exact` was to achieve up to the order of members.

Status: proposal, 2026-12-01. Basis: the working tree at `ccc5a5b` (one commit behind
`origin/master`, which changes only proofs and the toolchain). The grammar is referred to by the
names it will have after PR #4 (package `json_spec`, namespace `JsonSpec`, corpus theorems in
`JsonSpec.Tests`); the paths cited below are those of `ccc5a5b`, where the same definitions live
in `json_lib/JsonLib/Grammar/` under the namespace `Grammar`, and the checker's proofs in
`json_lib_verif/JsonLibVerif/Grammar/`.

Since written (as of 2026-12-16): PR #4 is merged, so the grammar and the checker's proofs are
now in `json_spec/JsonSpec/`. PR #6 fixed `JsonNumber.lt` (the first defect of §2.5, phase 0 (a)
of the plan), the message of `setObjVal!` and the surrogate comments. The other defects of §2.5
remain, and `lt_iff`/`compare_eq` are still to be proved.

Goal (TODO.md §4 and §7): theorems, stated over the public API only, that determine the
behaviour of the library completely.

Abbreviations: RFC (Request for Comments), JCS (JSON Canonicalization Scheme, RFC 8785), ES
(ECMAScript, the language standard whose `Number.prototype.toString` JCS uses for numbers),
IEEE 754 (the floating-point standard), UTF-8/UTF-16 (Unicode Transformation Formats),
BOM (byte order mark), DoS (denial of service), WF (`Json.WF`, all tree maps well-formed).

## Summary

* **`parse` is already determined far more tightly than T1–T5 say.** Numbers are exact (the
  intermediate lemmas `num_sound`/`num_complete` give the exact `JsonNumber`), strict strings are
  exact, and the liberal checker `JsonSpec.check .liberal` makes *the same* liberal choices as the
  parser (last duplicate wins, U+FFFD for unpaired surrogates). The only reasons T3 says
  `Value.Equiv` rather than equality are member order (tree map order versus textual order) and
  the fact that the soundness invariants were stated relationally. One theorem,
  `parse_exact` (§3.1), would subsume T1, T1', T2 and T3.
* **`compress` is already exactly determined, but by an implementation-side definition**:
  `compress_eq_toText` (`Printer/Compress.lean:457`) proves `compress j = j.toText` for every
  `j`, and `toList_renderString` (`Printer/Escape.lean:306`) gives the exact escaping. What is
  missing is a statement over the specification: the printed text denotes the datum *with its
  numbers reduced*, exactly; and `compress a = compress b ↔ Value.Equiv a.toValue b.toValue`
  (a canonical form).
* **Three defects found while checking the code** (§2.5): `JsonNumber.lt` is wrong whenever
  exactly one operand is zero (core has since fixed its copy); `fromFloat?` keeps only six
  decimals, so the `Float` round trip fails; `pretty` reverses member order (known).
* **Nothing outside `parse`/`compress` is proved.** Instances, `BEq`/`Hash`, accessors, `Ord`,
  number conversions, `Interop`, `json%`, streams and `pretty` are covered by `#guard` examples
  at best; the fuzzer covers only `parse`, `compress` and `pretty`.

Top five proposed theorems, in order of priority:

| # | Theorem | Priority | Difficulty |
|---|---------|----------|------------|
| 1 | `parse_exact` (§3.1) | high | medium: strengthen the existing invariants |
| 2 | `compress_exact` + `compress_eq_iff` (§3.2) | high | medium: number part new, rest exists |
| 3 | `JsonNumber.lt_iff`/`compare_eq` after fixing `lt` (§3.5) | high (bug) | low |
| 4 | `LawfulJson` for built-in instances + derived non-recursive types (§3.4) | high | medium (built-ins), high (deriving) |
| 5 | `Json.beq_iff`/`hash_eq_of_beq` after making `beq'`/`hash'` structural (§3.5) | medium | low–medium |

## 1. Coverage map

Legend: **P** proved, **T** tested (fuzz property or `#guard`), **—** neither. Theorem names are
in `JsonLibVerif` (`Verif` namespace) unless stated. "Fuzz" refers to
`json_lib_fuzz/jsonfuzz/properties.py`.

### 1.1 Parser and printers

| API | Proved | Tested only | Neither |
|-----|--------|-------------|---------|
| `Json.parse` (`Parser.lean:292`) | T1 `parse_sound` (`Theorems.lean:41`): liberal `JsonText` within `implLimits`, and `j.WF`. T1'/T1'' (`:46`, `:53`): rejection. T2 (`:58`): acceptance. T3 (`:63`): strict texts, up to `Value.Equiv`. Stronger, not promoted: exact number (`Parser/Number.lean:599` `num_sound`, `:642` `num_complete`), exact strict strings (`Parser/String.lean:1115` `str_complete`), WF in every mode (`Parser/Value.lean:1402` `any_complete`). Corpus: JSONTestSuite theorems are about the grammar (`JsonSpec.Tests`), transferred to `parse` by T1/T2. | Fuzz: acceptance ≡ `check` (l. 20), no crash/hang (l. 26), value ≡ `check` up to equivalence (l. 52), whitespace/member-order invariance (l. 58). Last-wins: `#guard` at `Parser/Value.lean:1468`. Errors: `Examples/Errors.lean:21–42`. | Which duplicate is kept and the U+FFFD choice (not in any statement); the error message and position; time and stack. |
| `Json.compress` (`Printer.lean:171`) | T4/T4'/T4'' (`Theorems.lean:71`, `:77`, `:83`): strict JSON text, no positive exponent, denoting the datum up to `Value.Equiv`. T5 (`:92`): round trip up to `Value.Equiv`. Exact: `compress_eq_toText` (`Printer/Compress.lean:457`), `toList_renderString` (`Printer/Escape.lean:306`), `escapeChar` (`:50`), members distinct (`Printer/Text.lean:262`). | Fuzz: valid (l. 32), round trip (l. 38), idempotent re-printing `compress ∘ parse ∘ compress = compress` (l. 45). `#guard`s in `Printer/Compress.lean:474–483`, `Examples/Numbers.lean:41–44`. | Statement over the spec of the exact text (canonical form); length bound over `JsonLib` (TODO §4). |
| `Json.pretty`, `Json.render`, `ToString Json`, `ToFormat Json` (`Printer.lean:97`, `:116`, `:238–239`) | — | Fuzz: valid and same value (l. 65). `#eval` in `Examples/Basics.lean:39`. | Everything; member order is reversed (`Printer.lean:107`). |
| `JsonNumber.toString` (`Basic.lean:106`) | `JsonNumber.toString_numberText` (`Printer/Number.lean:482`): a `NumberText` denoting an equivalent decimal; `toString_head` (`:530`), `mem_toString` (`:545`). | `Examples/Numbers.lean:41–44`. | Which representative is printed (it is the reduced one, §3.2); that it depends only on the value. |
| `Json.renderString`, `escape` | exact (`Printer/Escape.lean:306`, `:315`) | | |

### 1.2 Data, accessors, numbers

| API | Proved | Tested only | Neither |
|-----|--------|-------------|---------|
| `getObj?`, `getArr?`, `getStr?`, `getBool?`, `getNum?`, `isNull` (`Basic.lean:241–271`) | — | partly (`Examples/Basics.lean:69–78`) | Specs are definitional but not stated over `toValue`. |
| `getNat?`, `getInt?` (`:257`, `:261`) | — | `Examples/Numbers.lean:56–58` (`⟨15,1⟩` is not a `Nat`) | That they accept exactly exponent 0: `parse "1.0"` is not a `Nat`, `parse "1e0"` is. |
| `getObjVal?`, `getArrVal?`, `getObjValD`, `getObjValAs?` (`:273–288`, `FromToJson/Basic.lean:287`) | — | `Examples/Basics.lean:69–77` | Composition with `parse` ("the last member named `k`"). |
| `setObjVal!`, `mergeObj`, `mkObj` (`Basic.lean:290`, `:297`, `:232`) | — | `Examples/Basics.lean:56`, `:77–78` | WF preservation; last-wins in `mkObj`; the panic message of `setObjVal!` is not interpolated (`:292`, no `s!`). |
| `BEq Json` (`Basic.lean:198–217`, `private partial`) | — (opaque) | `#guard`s use it | Reflexivity, symmetry, transitivity; agreement with `toValue`. Not `LawfulBEq` (tree shapes). |
| `Hashable Json` (`:219–230`, `private partial`) | — | | `a == b → hash a = hash b`. |
| `DecidableEq`, `Hashable JsonNumber` (derived, `:28`) | structural, by construction | | that `==` is representation equality (`⟨10,1⟩ ≠ ⟨1,0⟩`) while `compare` is value order. |
| `JsonNumber.lt`, `<`, `Ord` (`:70–104`) | — | `Examples/Numbers.lean:65–66` | Correctness — **false today** (§2.5). |
| `JsonNumber.toFloat` (`:159`) | — | `Examples/Numbers.lean:61` | Correct rounding. |
| `JsonNumber.fromFloat?`, `fromPositiveFloat!` (`:165–181`) | — | — | **Lossy** (§2.5). |
| `OfScientific`, `Neg`, `Coe`, `OfNat JsonNumber` (`:35–157`) | — | `Examples/Numbers.lean:51–53` | Agreement with `parse` on literal texts. |
| `shiftl`, `shiftr`, `normalize`, `countDigits` | used in proofs (`countDigits_eq_length`, `Printer/Number.lean:107`; `applyExp_shiftl/shiftr`, `Parser/Number.lean:479–487`) | | internal; to be made private (TODO §7). |

### 1.3 Classes, instances, syntax, I/O, interop

| API | Proved | Tested only | Neither |
|-----|--------|-------------|---------|
| `ToJson`/`FromJson` for `Json`, `JsonNumber`, `Bool`, `Nat`, `Int`, `String`, `Unit`, `Empty`, `Array`, `List`, `Option`, `Prod` | — | `Examples/Instances.lean:33–83`, `Examples/Deriving.lean` | Round trip; WF of `toJson`. `Option (Option α)` does not round-trip (documented, `FromToJson/Basic.lean:56–59`). |
| `Float` (`FromToJson/Basic.lean:248–265`) | — | — | Round trip fails beyond six decimals (§2.5). |
| `UInt64`, `USize`, `Name`, `NameMap`, `FilePath`, `String.Slice`, `Structured`, `TreeMap String α` (`FromToJson/Basic.lean:105–282`, `FromToJson/Extra.lean:230–234`) | — | — | Round trip (`Name` relies on `Name.toString`/`String.toName` agreeing; spot checks with `«»` and numeric components succeed). |
| `deriving ToJson, FromJson` (`Deriving.lean`) | — | `Examples/Deriving.lean:37–89` (structure, enum, constructor with fields, nested, recursive `Tree`), `Examples/Instances.lean:61–74` | Round trip; `FromJson` of a recursive type is a `partial def` (`Deriving.lean:206–209`), hence unprovable as generated. Error message for a missing field (known issue). |
| `json%` (`Elab.lean:172–196`) | — | `Examples/Syntax.lean:28–44` | Agreement with `parse` on the common sublanguage. |
| `readJson`, `writeJson`, `readUTF8` (`Stream.lean:21–35`) | — | `Examples/Files.lean:42`, `:58` (`#eval`) | Short reads (`h.read` may return fewer bytes), BOM, `USize.ofNat` truncation of `nBytes`. |
| `Json.toLean`, `Json.ofLean`, `JsonNumber.toLean/ofLean`, bridge instances (`Interop.lean:30–75`) | — | `Examples/Interop.lean:38–74` | Round trips, WF of `ofLean`. |

Fuzz properties do not touch any row of §1.2–1.3.

## 2. Gaps in what is proved for `parse` and `compress`

### 2.1 Where `Value.Equiv` hides something

`Value.Equiv` (`Grammar/Value.lean:206`) identifies (a) decimals with the same rational value
and (b) objects with the same name→value map, in any order. Applied to the theorems:

* **T3 (parse, strict).** Numbers: nothing is lost in fact, since `num_complete`
  (`Parser/Number.lean:642`) returns exactly the decimal of `NumberText`, whose representative is
  unique (`NumberText.unique`, `Grammar/Complete.lean:1005`): mantissa = all digits of int and
  frac, scale = `|frac|` adjusted by the exponent, trailing zeros kept (`"1.500"` ↦ `⟨1500,3⟩`,
  `"1.5e1"` ↦ `⟨15,0⟩`). But T3 does not *say* this. Member order: `toValue` lists members in
  tree-map order (ascending `compare` on `String`), the strict grammar in textual order; this is
  the one genuine difference, and it is not a loss of information once `j.WF` is known.
* **T1 (parse, liberal).** The liberal `Select` (`Grammar/Grammar.lean:63`) admits any choice
  among repeated names and `CharsText.loneHigh/loneLow` (`Grammar/Chars.lean:105`) any scalar
  value for an unpaired surrogate escape. The parser fixes both:
  * last duplicate wins: `objectCore` does `kvs.insert k v` (`Parser.lean:230`, `:233`), and
    `Std.TreeMap.Raw.insert` replaces an existing binding;
  * unpaired surrogates become U+FFFD: lone low (`Parser.lean:68–70`), lone high when
    `attempt (finishSurrogatePair val)` fails (`:67`), with backtracking so that the following
    escape is read afresh (`"\uD800\uD800"` ↦ two U+FFFD, checked).

  Neither choice appears in a theorem; the only evidence is the `#guard` at
  `Parser/Value.lean:1468`. The checker `JsonSpec.check .liberal` makes the same two choices
  (`selectLast`, `Grammar/Decide.lean:258`; `loneSurrogate`, `:92`), so the gap can be closed
  by a theorem relating `parse` to `check` (§3.1). (The comments at `Parser.lean:64`, `:69` call
  D800–DBFF "low" and DC00–DFFF "high"; the code is right, the comments are swapped.)
* **T4/T5 (compress).** The printed number is equivalent, not equal, to the datum's: `compress`
  prints the *reduced* representative (trailing zeros of the mantissa removed while the scale is
  positive): `⟨1500,3⟩` ↦ `"1.5"` ↦ `⟨15,1⟩`, `⟨10,1⟩` ↦ `"1"`, `⟨15,300⟩` ↦
  `"0.00000000015e-289"` ↦ `⟨15,300⟩`. Strings and member order are exact. So T4 can be
  strengthened to an equation with `Value.normalize` (§3.2), and T5 to
  `(parse (compress j)).map toValue = .ok (normalize j.toValue)`.
* **Errors.** T1' gives only `∃ msg`. The message is `s!"offset {byteIdx}: {err}"` from
  `Std.Internal.Parsec.String.Parser.run`; the offset is a UTF-8 byte offset. Measured (`#eval`
  on `ccc5a5b`'s sources):

  | text | message | first non-viable char |
  |------|---------|-----------------------|
  | `fals` | `offset 0: expected: false` | none (premature end at 4) |
  | `[1 2]` | `offset 4: unexpected character in array` | 3 |
  | `"\x"` | `offset 3: illegal \u escape` | 2 (and the message is wrong) |
  | `"é\q"` | `offset 5: illegal \u escape` | byte 4 |
  | `01` | `offset 1: expected end of input` | 1 |
  | `[1,]` | `offset 3: unexpected input` | 3 |
  | `{"a" 1}` | `offset 5: expected :` | 5 |
  | `1e9999` | `offset 6: exp too large` | (limit) |

  So the position is at the offending character after `peek!`/`lookahead`, one past it after
  `any`, at the start of a literal after `skipString` (`Parser.lean:264–270`, `pstring` does not
  report the mismatch position), and after the whole number for limit errors. No tight theorem
  holds of the current parser; §3.3 proposes small parser changes that make one hold.

### 2.2 Intermediate results that can be promoted cheaply

| Result | Where | What it gives beyond T1–T5 | Cost of promotion |
|--------|-------|----------------------------|-------------------|
| `compress_eq_toText` | `Printer/Compress.lean:457` | `compress` exactly, for every `j` (not only WF) | none: re-export; but `toText` is implementation-side, so pair it with §3.2 |
| `toList_renderString`, `escapeChar` | `Printer/Escape.lean:306`, `:50` | the exact escaping | none |
| `num_sound`, `num_complete` | `Parser/Number.lean:599`, `:642` | parsed number = the `NumberText` representative | low: lift through `anyCore` (the `anyComp_number_exact` case, `Parser/Value.lean:969`, already uses equality) |
| `str_complete` (strict) | `Parser/String.lean:1115` | strict strings exact | low |
| `any_complete` | `Parser/Value.lean:1402` | WF in every mode; with `.strict`, equivalence | none |
| `JsonText.strict_unique_eq`, `check_eq_of_strict` | `Grammar/Complete.lean:849`, `:807` | strict value is a function of the text | none (spec side) |
| `NumberText.unique` | `Grammar/Complete.lean:1005` | the decimal of a number text is unique | none |
| `JsonNumber.toString_numberText` | `Printer/Number.lean:482` | printed number valid and equivalent | medium to strengthen to "denotes `reduce n`" (the proof already computes the stripping, `strip_zeros`, `:349`, `equiv_of_natAbs`, `:364`) |

A cheap first step that needs no new proof: `parse_equiv_of_strict` plus `num_complete` already
give "strict text ⇒ `toValue` equals the strict value with members sorted" once the object
invariant `MembersEquiv` (`Parser/Value.lean:316`) is replaced by equality of sorted member
lists (`Covers` already has the right shape for that).

### 2.3 Representation: what "exactly" can mean

`Json.obj` holds a `Std.TreeMap.Raw`. Two WF maps with the same `toList` can differ as trees, so
`parse s = .ok j` cannot be pinned down up to `=` without fixing the tree shape, which is an
artefact. Every public observation (`get?`, `toList`, folds, `compress`, `==`, `hash`) depends
only on `toList` for WF maps. Proposal: take **`toValue` equality on WF data** as "exact", and
prove once

```lean
/-- `toValue` is injective on well-formed data up to equivalence of tree maps. -/
theorem Json.toValue_inj {a b : Json} (ha : a.WF) (hb : b.WF) (h : a.toValue = b.toValue) :
    Json.SameShapeUpTo Std.TreeMap.Raw.Equiv a b
```

(`SameShapeUpTo` being the obvious structural relation using `Std.DTreeMap.Raw.Equiv` at
objects). Numbers then are exact, since `toValue (.num n) = .number ⟨n.mantissa, n.exponent⟩`.

Alternatively make WF part of the type (`Json.obj (kvs : Std.TreeMap String Json)`, bundled);
this removes every `hj : j.WF` hypothesis from the public theorems but is a large change to a
nested inductive. Recommended only together with the public-API redesign (TODO §7).

### 2.4 Hypotheses users must discharge

T4/T5 assume `j.WF`. Users build data with `mkObj`, `setObjVal!`, `mergeObj`, `json%`,
`toJson`, `ofLean`; none has a WF lemma. Needed (all low difficulty):
`mkObj_WF`, `setObjVal!_WF`, `mergeObj_WF`, `ofLean_WF`, `LawfulJson.wf_toJson` (§3.4).

### 2.5 Defects found during this review

1. **`JsonNumber.lt` is wrong when exactly one argument is zero** (`Basic.lean:70–92`).
   `normalize` returns sign `0` for zero, and `lt` only distinguishes the sign pairs `(-1, 1)`
   and `(1, -1)`. Measured: `lt 0 0.001 = false`, `lt (-1) 0 = false`, `lt 0 (-1) = true`,
   `compare (-1) 0 = .gt`. Core's `Lean.JsonNumber.lt` in v4.37.0-rc1 has been rewritten
   (`if as ≠ bs then as < bs else if as = 0 then false …`) and returns the right answers; the copy
   in `JsonLib` is stale. Fix: port core's version, then prove §3.5.
2. **`fromFloat?` loses precision** (`Basic.lean:165–181`): it goes through `toString x`, which
   for `Float` prints six decimals (`toString 0.1234567890123 = "0.123457"`). Hence
   `fromFloat? 0.1234567890123 = .inr ⟨123457, 6⟩`, `fromFloat? 5e-324 = .inr ⟨0, 6⟩`, and
   `fromJson? (toJson x) ≠ .ok x` for most finite `x`. Inherited from core (same result there).
   Fix: exact conversion from the binary representation (`x = ±m·2^e` ⇒ `⟨±m·5^k, k⟩` with
   `k = -e` when `e < 0`), or a shortest-round-trip algorithm.
3. `pretty` lists members in reverse order (`Printer.lean:107`; known issue).
4. Minor: `setObjVal!` panic message lacks `s!` (`Basic.lean:292`); every bad escape reports
   "illegal \u escape" (`Parser.lean:73`); `readUTF8` duplicates the body of `readJson`.

## 3. Proposed theorems

Conventions: `parse`, `compress`, `pretty` are `Json.parse` etc.; `implLimits` is
`Verif.implLimits` (`Json/Value.lean:29`), to be replaced by the public limits value once the
limits are redesigned. Statements are sketches; those marked ✓ elaborate against the `json-spec`
branch (checked with `sorry` proofs in a scratch file, with local stand-ins for `toValue`/`WF`).

New spec-side definitions (in `JsonSpec`, no implementation content):

```lean
namespace JsonSpec

/-- Remove trailing zeros of the mantissa while the scale is positive: the canonical
representative of the decimal's class under `Decimal.Equiv`. -/
def Decimal.reduce : Decimal → Decimal
  | ⟨m, s + 1⟩ => if m % 10 = 0 then Decimal.reduce ⟨m / 10, s⟩ else ⟨m, s + 1⟩
  | d => d
termination_by d => d.scale

/-- Members of every object sorted by name, in the order of `compare` on `String`
(Unicode scalar value order, which is also UTF-8 byte order). -/
def Value.sortMembers : Value → Value   -- recursive; `List.mergeSort` on names

/-- `sortMembers`, and every number reduced. `Value.Equiv a b ↔ a.normalize = b.normalize`
on values with distinct names (a lemma to prove). -/
def Value.normalize : Value → Value

end JsonSpec
```

### 3.1 `parse` exactly

```lean
/-- ✓ **P1.** The parser computes the liberal checker, up to the order of object members.
Together with `check_sound`/`check_complete` this subsumes T1, T1', T2 and T3. -/
theorem parse_exact (s : String) :
    (parse s).toOption.map Json.toValue =
      (check .liberal implLimits s.toList).map Value.sortMembers

theorem parse_wf {s : String} {j : Json} (h : parse s = .ok j) : j.WF   -- exists (T1)
```

`parse_exact` makes the liberal choices part of the specification only through `check`, a
decision procedure. Since `check` belongs to the trusted package, it should be characterised
relationally too. Proposal for the grammar (TODO §3, "Liberal mode"): a third mode

```lean
inductive Mode where
  | strict
  | resolved   -- liberal texts; last duplicate wins; unpaired surrogate escape ↦ U+FFFD
  | liberal
```

with `Select .resolved ms ms' := ms' = selectLast ms`, `loneHigh`/`loneLow` restricted to
`c = '�'` when `m = .resolved`, `Mode.Le strict resolved`, `Mode.Le resolved liberal`, and
the spec-side theorems `JsonText.resolved_unique_eq` (as `strict_unique_eq`) and
`check .liberal L cs = some v ↔ JsonText .resolved L cs v` (rename the checker's mode argument
accordingly). Then

```lean
/-- **P1'** (relational form, no reference to the checker). -/
theorem parse_resolved (cs : List Char) :
    match parse (String.ofList cs) with
    | .ok j => j.WF ∧ ∃ v, JsonText .resolved implLimits cs v ∧ j.toValue = v.sortMembers
    | .error _ => ¬ IsJsonText implLimits cs
```

Corollaries worth stating for users (public API only):

```lean
/-- ✓ Looking up a name in a parsed object finds the value of its last occurrence. -/
theorem getObjVal?_parse (s k : String) (j : Json) (h : parse s = .ok j) :
    (j.getObjVal? k).toOption.map Json.toValue =
      match check .liberal implLimits s.toList with
      | some (.object ms) => (Value.lookup ms k.toList).map Value.sortMembers
      | _ => none

/-- ✓ The exact number: the mantissa is the digit string, the scale the fraction length adjusted
by the exponent. Follows from `num_complete`; useful because `getNat?` depends on it. -/
theorem parse_number {cs : List Char} {d : Decimal} (h : NumberText implLimits cs d) :
    parse (String.ofList cs) = .ok (.num ⟨d.mantissa, d.scale⟩)
```

(`parse_number` is a genuine equation: no tree map is involved.)

* Priority: high. Difficulty: medium. The soundness proofs must carry "equals `checkString`" /
  "equals `selectLast`" instead of `CharsText .liberal`/`Covers`. Strings: `escapedChar_sound`
  (`Parser/String.lean:710`) already distinguishes the five cases; replace `EscapeDenotes` by the
  checker's step. Objects: invariant `members kvs' = sortMembers-of (selectLast (members kvs ++
  ms))`, using `Std.TreeMap.Raw.toList_insert` lemmas. Alternatively, prove *completeness* with
  an exact postcondition in `.resolved` mode (the `AnyComp` machinery, `Parser/Value.lean:882`,
  already threads a mode) and combine with soundness for acceptance.
* Dependencies: the `.resolved` mode is a grammar change (do it in the `json_spec` restructure,
  before the proof work); `parse_exact` itself needs none. Must be restated when the digit/depth
  limits land (only `implLimits` changes).
* Public API: yes, given `toValue` and `WF` are public (they should be: they are the bridge).

### 3.2 `compress` exactly: canonical form

```lean
/-- ✓ **C1.** The printed text is a strict JSON text whose value is exactly the datum with
reduced numbers (members are already sorted). Strengthens T4. -/
theorem compress_exact (j : Json) (hj : j.WF) :
    check .strict Limits.none (compress j).toList = some j.toValue.normalize

/-- ✓ **C2.** Canonical form: two data print alike iff they denote equivalent values. -/
theorem compress_eq_iff (a b : Json) (ha : a.WF) (hb : b.WF) :
    compress a = compress b ↔ Value.Equiv a.toValue b.toValue

/-- ✓ **C3.** Exact round trip (strengthens T5); and idempotence, currently only fuzzed. -/
theorem parse_compress_exact (j : Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    (parse (compress j)).toOption.map Json.toValue = some j.toValue.normalize
theorem compress_parse_compress (j : Json) (hj : j.WF) (hlen : (compress j).length ≤ USize.size) :
    (parse (compress j)).map compress = .ok (compress j)
```

C1–C3 say *which* text is printed only up to "the canonical text of the value". To determine the
characters, define the canonical text on the spec side, independently of `JsonNumber.toString`:

```lean
/-- The canonical text of a value with sorted, distinct names. -/
def Value.canonText : Value → List Char   -- no whitespace, "," and ":" only, members in order
def canonString (s : List Char) : List Char  -- '"' ++ s.flatMap canonChar ++ '"'
def canonNumber (d : Decimal) : List Char    -- see below

/-- **C0.** `compress` is the canonical printer. -/
theorem compress_canonText (j : Json) (hj : j.WF) : (compress j).toList = j.toValue.canonText
```

The current format, read off `Basic.lean:106–129` and `escapeAux` (`Printer.lean:37`), is: with
`⟨m, s⟩ = reduce d`, `a = |m|`, `k` the number of digits of `a`,

* `m = 0`: `0`;
* `s = 0`: `[-]a`;
* `0 < s ≤ 9 + k`: `[-]` `a / 10^s` `.` (`a % 10^s` padded to `s` digits);
* `s > 9 + k`: `[-]0.` nine zeros, the digits of `a`, `e-` `(s − 9 − k)`;

and strings escape `"` `\` as `\"` `\\`, LF and CR as `\n` `\r`, every other character below
U+0020 as `\u00xx` (lowercase hex), and nothing else. `toString` depends only on the value (the
threshold `9 + k − e` is invariant under `⟨10m, e+1⟩`), which is why C2 holds.

**Comparison with RFC 8785 (JCS).**

| Aspect | JCS | `compress` | Change needed for JCS |
|--------|-----|------------|-----------------------|
| whitespace | none | none | — |
| duplicate names | excluded (I-JSON) | impossible (WF) | — |
| member order | by UTF-16 code units of the names | by Unicode scalar values (`compare` on `String`) | differs only when the first differing characters are one supplementary (≥ U+10000) and one in U+E000–U+FFFF; sort at print time by a UTF-16 comparator |
| string escapes | `\b \t \n \f \r \" \\`, other controls `\u00xx` lowercase | `\n \r \" \\`, all other controls `\u00xx` | use `\b \t \f` |
| numbers | ES `Number::toString` of an IEEE 754 double: shortest round-trip digits; plain if `−6 < n ≤ 21` (n = decimal point position); otherwise `d.ddde±x` with explicit `+` | exact decimal, reduced; plain unless more than 9 leading zeros after the point; exponent form `0.000000000ddde-x`; never a positive exponent | see below |

With exact decimals there is no rounding step: the "shortest digits" of JCS become the reduced
mantissa. The natural adaptation ("JCS for decimals") applies ES's layout rules to the reduced
decimal: with digit string `D` (length `k`) and point position `n` (value `= D × 10^(n−k)`):
`k ≤ n ≤ 21` ⇒ `D` and `n−k` zeros; `0 < n ≤ 21` ⇒ `D` with a point after `n` digits;
`−6 < n ≤ 0` ⇒ `0.`, `−n` zeros, `D`; otherwise `D₀[.D₁…]e±(n−1)`. Consequences:
(i) for every decimal that is the shortest representation of a double, the output coincides
with JCS (a theorem only with a formal model of double-to-shortest-decimal; otherwise a
differential test against an RFC 8785 implementation); (ii) numbers outside double range or
precision print canonically instead of being rejected; (iii) positive exponents appear, so T4's
limit `maxExp = some 0` becomes `maxExp = some (digits of the exponent bound)` and T5's
proviso changes; (iv) it implements TODO §5 "canonical scientific form" (`1.5e-288`), and makes
the printed length linear in the decimal's digit count (today `1e4300` prints 4 301 characters).

Recommendation: adopt "JCS for decimals" with JCS escapes, keep scalar-value member order by
default (it is what the tree map gives for free) and offer a JCS-order variant; state C0 for
whichever is chosen.

* Priority: high (C1–C3), medium (C0). Difficulty: C1 medium (number part: strengthen
  `toString_numberText` to an equation with `reduce`; strings and order follow from
  `toList_renderString` and `nodup_names_toList`); C2 low given C1 and a lemma
  `Value.Equiv a b ↔ a.normalize = b.normalize`; C3 low given C1 and P1; C0 low for the current
  format (`toText` is already structural), medium after a format change.
* Dependencies: number-format change (TODO §5) and the arbitrary-exponent redesign change
  `canonNumber`; do C1–C3 now (format-independent), C0 after the format is settled.
* Public API: yes.

### 3.3 Errors

Proposed parser changes (each small, proofs adapt locally): a structured error
`structure ParseError where pos : String.Pos; kind : ParseError.Kind` with `toString` giving the
current text; check characters with `peek!` before consuming them (escape, array/object
separators, string body); match literals character by character instead of `skipString`.

```lean
/-- `cs` can be continued to a JSON text (grammar only, no limits). -/
def Viable (cs : List Char) : Prop := ∃ cs', IsJsonText Limits.none (cs ++ cs')

/-- The error position as a character index. -/
def ParseError.index (s : String) (e : ParseError) : Nat := (s.toList.takeWhile …).length
  -- or: the unique `i` with `(String.ofList (s.toList.take i)).utf8ByteSize = e.pos.byteIdx`

/-- **E1.** Everything before the error position can be continued to a JSON text. -/
theorem parse_error_viable {s : String} {e : ParseError} (h : parse s = .error e) :
    Viable (s.toList.take (e.index s))

/-- **E2.** Outside the limits, the error is at the first character that cannot be continued,
or at the end of the text. -/
theorem parse_error_maximal {s : String} {e : ParseError} (h : parse s = .error e)
    (hk : e.kind ≠ .limit) :
    e.index s = s.length ∨ ¬ Viable (s.toList.take (e.index s + 1))

/-- **E3.** A limit error is reported at the start of a number token that respects the grammar
but not `implLimits`. -/
theorem parse_error_limit {s : String} {e : ParseError} (h : parse s = .error e)
    (hk : e.kind = .limit) :
    ∃ ns rest d, s.toList.drop (e.index s) = ns ++ rest ∧ NumberText Limits.none ns d ∧
      ¬ NumberText implLimits ns d
```

E1 and E2 together pin the position to the length of the longest viable prefix (viability is
prefix-closed). For the current parser, E1 fails after `any` (`[1 2]` reports offset 4, and
`[1 2` is not viable) and E2 fails for literals (`[tru]` reports the start of `tru`, although
`[tru` is viable). A weaker statement provable today: the reported index lies between the start
of the token containing the first non-viable character and that character's index plus one.

* Priority: medium. Difficulty: medium–high: needs a decidable `Viable` (a prefix checker in
  `JsonSpec`, proved against the grammar), and the failure postconditions of every triple,
  which today are `fun _ _ => True` or `¬ Limits.Weaker …`.
* Dependencies: the structured error type (TODO §7); the new limits (digits, depth) add
  `.limit` cases; best done after the limits so that it is proved once.
* Public API: yes.

### 3.4 `ToJson`/`FromJson` round trips

```lean
/-- ✓ A lawful pair of instances: decoding inverts encoding, and encodings are well formed. -/
class LawfulJson (α : Type u) [ToJson α] [FromJson α] : Prop where
  fromJson?_toJson (a : α) : fromJson? (toJson a) = .ok a
  wf_toJson (a : α) : (toJson a).WF

/-- Decoding depends only on the value (not on tree shapes). -/
class FromJson.Invariant (α : Type u) [FromJson α] : Prop where
  congr {a b : Json} : a.WF → b.WF → a.toValue = b.toValue → (fromJson? a : Except String α) = fromJson? b

/-- Encodings use only reduced numbers, so they survive printing. -/
class ToJson.Canonical (α : Type u) [ToJson α] : Prop where
  normalize (a : α) : (toJson a).toValue.normalize = (toJson a).toValue.sortMembers

/-- Text round trip, from C3 and the three classes. -/
theorem fromJson?_parse_compress [ToJson α] [FromJson α] [LawfulJson α] [FromJson.Invariant α]
    [ToJson.Canonical α] (a : α) (hlen : (compress (toJson a)).length ≤ USize.size) :
    (parse (compress (toJson a)) >>= fromJson?) = .ok a
```

Instances and their status:

* Lawful, easy: `Json` (with WF), `Bool`, `Nat`, `Int`, `String`, `Unit`, `Empty`, `JsonNumber`
  (not `Canonical`: `⟨10,1⟩` prints as `1`), `Array`, `List`, `Prod`, `UInt64`, `USize`
  (needs `Syntax.decodeNatLitVal? (toString n) = some n`), `FilePath`, `Structured`.
* Conditional: `Option α` needs `∀ a, toJson a ≠ .null` (class `ToJson.NonNull`), which excludes
  `Option (Option β)`; `TreeMap String α compare` up to `Std.TreeMap.Equiv`, so state
  `fromJson?_toJson` with `Except.map toList`; `String.Slice` up to `copy`.
* Needs investigation: `Name`, `NameMap` (relies on `String.toName (Name.toString n) = n`, true
  for the spot checks `` `a.«b.c» `` and `` `a.1 `` but not known in general).
* False today: `Float` (§2.5). After an exact `fromFloat?`: lawful for finite non-zero `x`
  (`-0.0 ↦ 0`, NaN payloads lost), stated with `Float.toBits` or over `Float.Model`.
* Value-level specs for getters, which explain user-visible behaviour:

  ```lean
  theorem getNat?_num (n : JsonNumber) (k : Nat) :          -- ✓
      (Json.num n).getNat? = .ok k ↔ n = ⟨k, 0⟩
  ```

  i.e. `"1.0"` and `"10e-1"` are not natural numbers while `"1e1"` is. If that is not intended,
  change `getNat?`/`getInt?` to accept any integral value and prove
  `getNat? j = .ok k ↔ ∃ n, j = .num n ∧ Decimal.Equiv ⟨n.mantissa, n.exponent⟩ ⟨k, 0⟩`.

**Derived instances.** The generated code (`Deriving.lean`) is concrete, so for a given type the
round trip is a finite computation over `mkObj`/`getObjValAs?`/`parseCtorFields`. Proposal:

1. Lemma library: `getObjVal? (mkObj l) k` for distinct keys, `getTag? (mkObj [(c, v)]) = some c`,
   `getTag? (str c) = some c`, `parseCtorFields` on the derived shape.
2. A tactic `lawful_json` that proves `LawfulJson T` from `LawfulJson` of the field types by
   unfolding the two generated functions and `simp` with the library.
3. The handler emits `instance : LawfulJson T := by lawful_json` alongside the instances
   (opt-in flag, or `deriving LawfulJson`), failing with a warning rather than an error.

Side conditions to check in the handler: JSON field names distinct after stripping trailing `?`
(`Deriving.lean:40` strips *all* trailing `?`; `x` and `x?` collide, `mkObj` keeps the last);
`?`-fields of type `Option β` with `ToJson.NonNull β`. Recursive types: the derived `FromJson`
is a `partial def` (`Deriving.lean:206`) and nothing can be proved about it. Change the handler
to emit well-founded recursion on `sizeOf json` (needs `sizeOf` lemmas for the payloads returned
by `getObjVal?`/`getArr?`, i.e. `sizeOf_lt_of_mem_toList`, `JsonLib/TreeMapWf.lean:48`) or
`partial_fixpoint` over `Except String` (needs order instances analogous to
`JsonLib/Parsec/Order.lean`); then `lawful_json` proceeds by induction. Nested inductives
(`usePartial`, `Deriving.lean:184`) need the same change for `ToJson`.

* Priority: high for built-ins, high for non-recursive derived, medium for recursive.
  Difficulty: low (built-ins), medium (tactic), high (recursive handler).
* Dependencies: exact `fromFloat?`; the decision on `getNat?`; synchronisation with core's
  handler (TODO §2 notes the copy).
* Public API: yes.

### 3.5 `BEq`, `Hash`, `Ord`

```lean
/-- ✓ -/
theorem Json.beq_iff {a b : Json} (ha : a.WF) (hb : b.WF) :
    (a == b) = true ↔ a.toValue = b.toValue
/-- ✓ -/
theorem Json.hash_eq_of_beq {a b : Json} (ha : a.WF) (hb : b.WF) (h : (a == b) = true) :
    hash a = hash b
-- hence `EquivBEq`/`LawfulHashable` on `{ j : Json // j.WF }` (or on `Json` once WF is bundled)
```

`LawfulBEq Json` is false (tree shapes; and on non-WF maps with a repeated key `beq'` is not even
reflexive). Prerequisite: replace `private partial def beq'`/`hash'` (`Basic.lean:198`, `:219`)
by structural or well-founded definitions (same bodies; `sizeOf_lt_of_mem_toList` gives
termination as for `render`). `==` on numbers is representation equality; if value equality is
wanted, `hash` must normalise (reduce) first, and `beq_iff` changes to `Value.Equiv`.

```lean
def JsonNumber.toRat (n : JsonNumber) : Rat := n.mantissa / (10 : Rat) ^ n.exponent   -- ✓

/-- ✓ after porting core's fixed `lt` -/
theorem JsonNumber.lt_iff (a b : JsonNumber) : a < b ↔ a.toRat < b.toRat
theorem JsonNumber.compare_eq (a b : JsonNumber) :
    compare a b = compareOfLessAndEq a.toRat b.toRat
-- hence `Std.TransCmp`/`Std.OrientedCmp` for `compare` (not `LawfulEqCmp`: 1.0 vs 1)
```

(`Rat` is in core, `Init.Data.Rat`; it has no `Ord` instance, hence `compareOfLessAndEq`.)
Priority: high (it is a bug fix). Difficulty: low.

### 3.6 Number conversions

```lean
/-- `toFloat` rounds correctly: it is the model's conversion of the exact value. -/
theorem JsonNumber.toFloat_eq (n : JsonNumber) :
    n.toFloat = (if n.mantissa ≥ 0 then 1.0 else -1.0) *
      Float.ofModel (Float.Model.ofScientific n.mantissa.natAbs (-(n.exponent : Int)))
/-- ✓ (shape) after the exact rewrite of `fromFloat?`. -/
theorem JsonNumber.fromFloat?_exact (x : Float) (n : JsonNumber)
    (h : JsonNumber.fromFloat? x = .inr n) : x.isFinite → x ≠ 0 → n.toFloat = x
```

`toFloat_eq` is nearly definitional except for the fast path of `Float.ofScientific`
(`m < 2^53 ∧ e ≤ 22`, hardware division), which needs core's axioms linking `Float` operations
to `Float.Model`; correct rounding then rests on core proving `UnpackedFloat.ofScientific`
correct (no such theorem in v4.37.0-rc1). Until then: differential tests against Python's
`float()`. Note: `toFloat` on `⟨1, 10^6⟩` is fast (measured), so no DoS there.

Priority: medium. Difficulty: low for `fromFloat?_exact` with the exact algorithm; depends on
core for `toFloat_eq`. Dependency: arbitrary-exponent redesign changes `toFloat`
(saturation).

### 3.7 `Interop`

```lean
theorem Json.ofLean_wf (j : Lean.Json) : (Json.ofLean j).WF
/-- ✓ -/
theorem Json.toValue_ofLean_toLean (j : Json) (hj : j.WF) :
    (Json.ofLean j.toLean).toValue = j.toValue
theorem Json.ofLean_toLean_ofLean (j : Lean.Json) :
    (Json.ofLean (Json.ofLean j).toLean).toValue = (Json.ofLean j).toValue
theorem JsonNumber.ofLean_toLean (n : JsonNumber) : JsonNumber.ofLean n.toLean = n   -- rfl
```

The core side has no `toValue`; `ofLean ∘ toLean` is not `id` on `Lean.Json` (tree shapes, and a
non-WF core map with a repeated key is collapsed by `ofList`), so the second law is stated through
`ofLean`. The bridge instances (`Interop.lean:70`, `:74`) are lawful if core's are and core's
`fromJson?` is invariant under tree-map equivalence: state it with those two hypotheses. Not
claimed: `compress (ofLean j) = Lean.Json.compress j` (false for zero mantissas with large
exponents while core keeps the `0.e-N` bug). Priority: low–medium; difficulty: low.

### 3.8 `pretty`

A full layout specification of `Std.Format.pretty` needs a theory of `Format` (Wadler-style
groups and widths) that does not exist. A reasonable specification separates content from
layout:

```lean
/-- `t'` is `t` with whitespace (`IsWs`) inserted between tokens, never inside a string,
number or literal. -/
inductive WsExpand : List Char → List Char → Prop

theorem JsonText.of_wsExpand {t t' cs : List Char} {m L v} :
    WsExpand t t' → JsonText m L t v → JsonText m L t' v           -- spec side

/-- **R1.** `pretty` is `compress` with whitespace added. -/
theorem pretty_wsExpand (j : Json) (w : Nat) : WsExpand (compress j).toList (pretty j w).toList
```

R1 gives validity and value preservation (what the fuzzer tests, l. 65) and fixes the member
order; it is false today because of the reversed order, so it doubles as the acceptance test for
that fix. Layout: either leave it unspecified, or replace `render` by an own printer with a
fixed, structurally defined layout (e.g. two-space indentation, one member per line, as
`JSON.stringify(v, null, 2)`) proved equal to a reference function; then
`lineWidth` disappears or becomes a documented heuristic. Priority: medium; difficulty: R1
medium (a lemma about `Format.pretty` on `group`/`line`/`nest` producing only spaces and
newlines between the pieces), own printer low–medium.

### 3.9 `json%`, streams

* `json%` is a macro; its specification is the translation table at `Elab.lean:175–196`. State
  the agreement with `parse` on the common sublanguage as a generated corpus of `#guard`s or
  `example`s (`json% t` versus `parse "t"` for each text `t` of a corpus); facts measured:
  scientific literals agree exactly with `parse` (`1.50e1` ↦ `⟨150,1⟩` both, `-0.0` ↦ `⟨0,1⟩`
  both), duplicate keys: last wins in both (`mkObj` uses `ofList`). Plus the ordinary theorem
  `Json.mkObj_toValue : (mkObj l).toValue = .object (sortMembers (selectLast (l.map …)))`.
  Differences to document: identifier keys, `$(…)` antiquotations, Lean's string escapes and
  numeric literal syntax (`0x10`, `1_000`).
* Streams: `IO` is opaque, so the useful statements are the definitional ones
  (`writeJson h j = h.putStr j.compress *> h.flush`, by `rfl`), which reduce them to `compress`
  and `parse`. Behaviour to fix and then test with `IO.FS.Stream.ofBuffer`: short reads (loop
  until `nBytes` or end of stream), BOM (§8.1: parsers may ignore it), `USize.ofNat` truncation.

## 4. What the specification cannot see

| Concern | Today | Where it belongs |
|---------|-------|------------------|
| Quadratic digit conversion (`natCore`, `Parser.lean:95`; 200 000 digits: 9 s) | known issue | **Grammar limits** (`maxDigits` for int+frac, `maxExpDigits`), so that `parse_exact` characterises the accepted set exactly; plus the linear-time conversion (TODO §5) proved equal to `natCore`; plus a **benchmark** |
| Nesting depth (stack overflow near 10⁶ levels) | known issue | **Grammar limit** `maxDepth` (depth of `ValueText` derivations) with error kind `.limit`; a theorem that recursion depth of `anyCore` ≤ nesting depth + 1 (a property of the derivation); the native stack per frame only by **tests** (compiled, default thread and `Task` stack sizes) |
| Number amplification: `1e4300` (6 bytes) becomes a 4 301-digit `Nat`, and prints as 4 301 characters | not recorded | arbitrary-exponent redesign removes it; meanwhile document, and a **benchmark** case `[1e4300,…]` |
| Recursion in `pretty`/`render`, `beq'`, `hash'`, `toLean`/`ofLean` on deep data | not recorded | **tests** with the depth limit's maximum; `compress` is iterative and safe |
| Time of `parse`/`compress` | — | **cost model**: run `Parser` in an instrumented monad (step counter in the state), prove `steps ≤ c·|s|` for structural steps; bignum arithmetic accounted separately (`natCore` does `n` multiply-adds on ≤ `n`-digit numbers), giving `O(|s|·maxDigits)` under the digit limit. Worth it only for the DoS-relevant claims; otherwise **benchmarks** (TODO §6) |
| Memory | — | **benchmarks** |
| `Float` behaviour | lossy `fromFloat?`, `toFloat` via core | theorems over `Float.Model` where core provides them (§3.6), else **differential tests** |
| I/O (`Stream`) | — | **tests** on in-memory streams; definitional theorems only |
| Encoding: UTF-8, BOM, invalid bytes | `JsonSpec.Spec.Bytes`: UTF-8 and the mark are modelled | `ByteArray` entry point; fuzz invalid UTF-8 at the stream layer |

## 5. Plan

Rough effort in person-days for someone fluent in the codebase.

**Phase 0: fixes that make true statements possible (2–3 days, parallel).**
(a) port core's `JsonNumber.lt` (0.5); (b) structural `beq'`/`hash'` (1); (c) exact
`fromFloat?` (1); (d) `pretty` member order (0.5); (e) parser error positions and structured
error type (§3.3, 2; can wait for phase 2).

**Phase 1: promotions over the current grammar (5–8 days).** Two people in parallel:
* A: `parse_number`, then `parse_exact` (§3.1) with `getObjVal?_parse` (4–6).
* B: `Decimal.reduce`, `Value.normalize`, `Value.Equiv ↔ normalize` lemma, then C1–C3 (§3.2)
  (3–4); `toValue_inj` and the WF lemmas for constructors (§2.3–2.4) (1–2).
* Either: `JsonNumber.lt_iff`/`compare_eq` (1), `beq_iff`/`hash_eq_of_beq` (1–2).

**Phase 2: grammar changes in `json_spec` (first, they ripple).** `.resolved` mode with
`resolved_unique_eq` and the checker characterisation (2–3); new limits (digits, exponent
digits, depth) with checker support (3–5); `Viable` and its decision procedure (3–4). Then
restate P1 relationally (P1') and T1/T2 with the new limits (3–5), and E1–E3 (4–6).
Parallelisable: limits and `Viable` are independent.

**Phase 3: instances (parallel with phase 2; one person).** `LawfulJson` and the three helper
classes, built-in instances (3–4); lemma library and `lawful_json` tactic for non-recursive
derived types (4–6); handler change for recursive types (5–8, can be deferred).

**Phase 4: format and canonical form (after the number-format decision).** Choose "JCS for
decimals" or keep the present format; `canonNumber`, `canonString`, `Value.canonText` in
`json_spec`; C0 (3–5). `pretty`: R1 (3–4) or own printer (3).

**Phase 5: resources and the rest.** Benchmarks (TODO §6), depth/stack tests, cost model if
wanted (5–10), `Interop` laws (1–2), `json%` corpus (1), stream fixes and tests (1–2),
`toFloat_eq` when core's model allows.

Dependencies at a glance: P1 and C1–C3 need nothing new and should go first; P1', E1–E3 and the
restated T1/T2 wait for the grammar changes; C0 waits for the number format; everything about
numbers' representation will be restated once more if the arbitrary-exponent redesign changes
`JsonNumber`, so keep those statements in terms of `toValue` and `Decimal` where possible.
