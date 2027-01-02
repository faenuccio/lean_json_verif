module

public import JsonLibVerif.First
public import JsonLibVerif.IndexSize
public import JsonLibVerif.Members
public import JsonLibVerif.Found
public import JsonLibVerif.WriteAscii
public import JsonLibVerif.WriteLayout
public import JsonLibVerif.CanonicalError
public import JsonLibVerif.Forced
public import JsonLibVerif.Lines
public import JsonLibVerif.ExampleTypes
public import JsonLibVerif.TreeAccess
public import JsonLibVerif.Lookup
public import JsonLibVerif.Pointer
public import JsonLibVerif.PointerSpec
public import JsonLibVerif.Budget
public import JsonLib.Stream
public import JsonSpec.Spec.Rfc8785
public import JsonSpec.Spec.Rfc7396

/-!
# What is proved about the library

Each statement below is a theorem about the public interface of the library `JsonLib`, proved in Lean. CI (continuous
integration) checks the proofs on every change with `lake comparator`, which admits no axioms but the three standard ones
of Lean, `propext`, `Classical.choice` and `Quot.sound`. Each name is explained in
[the API reference](https://faenuccio.github.io/lean_json_verif/api/JsonLib.html) of the documentation site, and this file is
[on GitHub](https://github.com/faenuccio/lean_json_verif/blob/master/json_lib_verif/ChallengeLib.lean).

**What the theorems are not about.** They are about functions as Lean defines them, and not about compiled code, time,
memory or the stack. `Doc.parseStream`, `Doc.foldLines` and `foldArray`, which read from a stream, are loops over any monad
that take their pieces from reads of the stream (`pieces_io`, `lines_io`, `stream_io`). What is proved is what these loops
give for the pieces of a list, if no piece in it is empty (`pieces_source`, `lines_source`, `stream_source`): what the
readers of the section on texts in pieces give for the list. That a read of the stream gives its next bytes, and an empty
piece only at its end, is not proved, since the logic does not describe what a read in `IO` returns; nor that the loop ends,
since a stream need not end. Where a text has to be shorter than `USize.size`, this is the number of bytes that the machine
can address (2^64 or 2^32), so no text in memory is excluded.

This is a choice of the main theorems. The head of each file in `JsonLibVerif/` says what else is proved. How the
proofs are checked, and which definitions a reader has to trust, is said in the last two sections.
-/

public section

open JsonSpec

/-! ## The parsers -/

/-- `Doc.parseBytes`, which returns a document, is a parser that conforms to RFC 8259 §9 for all options,
with the choices that `Doc.declaration` states for them. -/
theorem JsonLib.Guarantee.doc_conforms (o : ReadOptions) :
    Parser.Conforms (Doc.declaration o) Doc.view (fun a => outcome (Doc.parseBytes a o)) := sorry

/-- `Json.parseBytes` conforms to RFC 8259 §9 with the choices declared by `Json.declaration`. -/
theorem JsonLib.Guarantee.json_conforms (o : ReadOptions) :
    Parser.Conforms (Json.declaration o) (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o)) :=
  sorry

/-- A document is never returned for a JSON text that is beyond a limit of the options. -/
theorem JsonLib.Guarantee.doc_enforces
    (o : ReadOptions) : Parser.Enforces (Doc.declaration o) (fun a => outcome (Doc.parseBytes a o)) :=
  sorry

/-- `Json.parseBytes` refuses JSON text that exceeds a declared limit. -/
theorem JsonLib.Guarantee.json_enforces
    (o : ReadOptions) : Parser.Enforces (Json.declaration o) (fun a => outcome (Json.parseBytes a o)) :=
  sorry

/-- `Doc.parseBytes` does not conform to a declaration with another treatment of lone surrogates or repeated
names, or with another choice on the byte order mark, and the rest as declared. (The limits of the options have to admit two short
texts in which the choices can be seen, `ReadOptions.AdmitsShort`.) -/
theorem JsonLib.Guarantee.doc_choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { Doc.declaration o with ignoresMark := m, treatment := t }
      Doc.view (fun a => outcome (Doc.parseBytes a o))) : m = o.skipBom ∧ t = o.treatment := sorry

/-- If the limits admit the short inputs in `ReadOptions.AdmitsShort`, `Json.parseBytes` cannot conform to a different
choice for the byte order mark or the treatment of repeated names and lone surrogates. -/
theorem JsonLib.Guarantee.json_choices_forced {o : ReadOptions} (ho : o.AdmitsShort) {m : Bool} {t : Treatment}
    (h : Parser.Conforms { Json.declaration o with ignoresMark := m, treatment := t }
      (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o))) :
    m = o.skipBom ∧ t = o.policy.treatment := sorry

/-- Any other limits that `Doc.parseBytes` conforms to and enforces admit the same JSON texts, of those that
the treatment does not refuse. -/
theorem JsonLib.Guarantee.doc_limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { Doc.declaration o with limits := L } Doc.view (fun a => outcome (Doc.parseBytes a o)))
    (h' : Parser.Enforces { Doc.declaration o with limits := L } (fun a => outcome (Doc.parseBytes a o))) {T : List Char}
    {c : Content} (hT : JsonText T c) (ht : (c.treat? o.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c := sorry

/-- Any other limits that `Json.parseBytes` conforms to and enforces admit the same JSON texts among those its treatment
accepts. -/
theorem JsonLib.Guarantee.json_limits_forced {o : ReadOptions} {L : JsonSpec.Limits}
    (h : Parser.Conforms { Json.declaration o with limits := L } (fun j => some j.value.content) (fun a => outcome (Json.parseBytes a o)))
    (h' : Parser.Enforces { Json.declaration o with limits := L } (fun a => outcome (Json.parseBytes a o))) {T : List Char}
    {c : Content} (hT : JsonText T c) (ht : (c.treat? o.policy.treatment).isSome) : L.Admits T c ↔ o.limit.Admits T c := sorry

/-- Without options `Doc.parseBytes` accepts exactly the JSON texts in UTF-8 in which no name is repeated in an object, if
they are shorter than `USize.size`. -/
theorem JsonLib.Guarantee.doc_accepts (a : ByteArray) : (∃ d, Doc.parseBytes a = .ok d) ↔
    (∃ c, JsonBytes a.data.toList c ∧ (c.treat? ⟨none, some .reject⟩).isSome) ∧ a.size < USize.size :=
  sorry

/-- With `repeatedNames := .keepAll` `Doc.parseBytes` accepts exactly the JSON texts in UTF-8, if they are shorter than
`USize.size`. -/
theorem JsonLib.Guarantee.doc_accepts_all (a : ByteArray) :
    (∃ d, Doc.parseBytes a { repeatedNames := .keepAll } = .ok d) ↔ IsJsonBytes a.data.toList ∧ a.size < USize.size :=
  sorry

/-- The functions for a `String` do the same as those for its bytes. -/
theorem JsonLib.Guarantee.strings_as_bytes (s : String) (o : ReadOptions) :
    Doc.parse s o = Doc.parseBytes s.toUTF8 o ∧ Json.parse s o = Json.parseBytes s.toUTF8 o := sorry

/-! ## What a document returns -/

/-- The root of a document says what the text says, and the document keeps the options. (`n.Says c`: the node `n` stands
for the content `c`. The next theorems say what this means for a user.) -/
theorem JsonLib.Guarantee.doc_root
    {a : ByteArray} {o : ReadOptions} {d : Doc} {T : List Char} {c : Content} (h : Doc.parseBytes a o = .ok d)
    (hT : (Doc.declaration o).Says a T c) : d.options = o ∧ d.root.Says c := sorry

/-- `kind`, `isNull` and `bool?` say what the content is. -/
theorem JsonLib.Guarantee.node_kind {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    n.kind = (match c with
      | .null => .null | .bool _ => .bool | .number _ => .number | .string _ => .string | .array _ => .array
      | .object _ => .object) ∧
    (n.isNull = true ↔ c = .null) ∧ ∀ b, n.bool? = .ok b ↔ c = .bool b := sorry

/-- `str?` returns a string exactly for a string, and the right one. (`text` gives `none` if a surrogate stands alone,
unless the option is to replace it.) -/
theorem JsonLib.Guarantee.node_string {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {s : String} :
    n.str? = .ok s ↔ ∃ us, c = .string us ∧ d.options.text us = some s := sorry

/-- `units?` returns the code units of a string in UTF-16, always, also where a surrogate stands alone. -/
theorem JsonLib.Guarantee.node_units {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {us : Array UInt16} :
    n.units? = .ok us ↔ c = .string us.toList := sorry

/-- `num?` returns a number exactly for a number, and exactly this number. -/
theorem JsonLib.Guarantee.node_number {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) {x : JsonNumber} :
    n.num? = .ok x ↔ c = .number x.decimal := sorry

/-- `int?` returns an integer exactly for a number that is this integer, and `nat?` likewise for a natural number, if the number
is written as the option `integers` asks. With `.plain`, the default, it must be written in plain digits, `-?(0|[1-9][0-9]*)` and
not `-0` (`WrittenPlain`), and then it is read whatever its size. With `.whole`, every number that is an integer is read, if it
has no more zeros at its end than the option `maxZeros` says, and in any case fewer than 2^32. (For an integer these are the
`exponent` zeros after its other digits.) -/
theorem JsonLib.Guarantee.node_integer {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    (∀ i : Int, n.int? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ (d.options.integers = .whole →
        (∀ z, d.options.maxZeros = some z → x.exponent.toNat ≤ z) ∧ x.exponent.toNat < 2 ^ 32) ∧
      (d.options.integers ≠ .whole → n.WrittenPlain)) ∧
    ∀ i : Nat, n.nat? = .ok i ↔ ∃ x, c = .number x ∧ x.toRat = i ∧ (d.options.integers = .whole →
        (∀ z, d.options.maxZeros = some z → x.exponent.toNat ≤ z) ∧ x.exponent.toNat < 2 ^ 32) ∧
      (d.options.integers ≠ .whole → n.WrittenPlain) := sorry

/-- With `integers := .whole` and a limit, `maxZeros = some z` below 2^32, a number that is an integer is given as exactly this
integer by `int?` if it has at most `z` zeros at its end, and otherwise refused with the error `tooManyZeros z`; nothing else can
happen to it. The same for `nat?` and a natural number. -/
theorem JsonLib.Guarantee.node_integer_limit {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hw : d.options.integers = .whole) {z : Nat}
    (hz : d.options.maxZeros = some z) (hz' : z < 2 ^ 32) {x : Decimal} (hc : c = .number x) :
    ((∃ i : Int, x.toRat = i) → (x.exponent.toNat ≤ z ∧ ∃ i : Int, n.int? = .ok i ∧ x.toRat = i) ∨
        (z < x.exponent.toNat ∧ n.int? = n.fail (.tooManyZeros z))) ∧
    ((∃ i : Nat, x.toRat = i) → (x.exponent.toNat ≤ z ∧ ∃ i : Nat, n.nat? = .ok i ∧ x.toRat = i) ∨
        (z < x.exponent.toNat ∧ n.nat? = n.fail (.tooManyZeros z))) := sorry

/-- With `integers := .plain`, the default, a number not written in plain digits is refused by `int?` and `nat?` with the error
`notPlainInteger`, whatever its value. -/
theorem JsonLib.Guarantee.node_integer_plain {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (hw : d.options.integers ≠ .whole)
    {x : Decimal} (hc : c = .number x) (hp : ¬ n.WrittenPlain) :
    n.int? = n.fail (.notPlainInteger "Int") ∧ n.nat? = n.fail (.notPlainInteger "Nat") := sorry

/-- `elems?` returns the elements of an array, all of them and in order. -/
theorem JsonLib.Guarantee.node_elements {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) :
    ∃ ns, n.elems? = .ok ns ∧ ns.size = cs.length ∧ ∀ i (h : i < ns.size) (h' : i < cs.length), ns[i].Says cs[i] :=
  sorry

/-- `at?` returns the element with a number, counted from 0, and says if there is none. -/
theorem JsonLib.Guarantee.node_element {d : Doc} {n : d.Node} {cs : List Content} (h : n.Says (.array cs)) (i : Nat) :
    match cs[i]? with
    | some c => ∃ m, n.at? i = .ok (some m) ∧ m.Says c
    | none => n.at? i = .ok none := sorry

/-- `allMembers?` returns the members of an object, all of them and in order, those with repeated names included. Each is a
node for the name and one for the value. (`m.SaysString us`: the node `m` stands for a string or name with the code
units `us`. The next theorem says what this means.) -/
theorem JsonLib.Guarantee.node_members {d : Doc} {n : d.Node} {cs : List (List UInt16 × Content)}
    (h : n.Says (.object cs)) : ∃ ms, n.allMembers? = .ok ms ∧ ms.size = cs.length ∧
      ∀ i (h : i < ms.size) (h' : i < cs.length), ms[i].1.SaysString cs[i].1 ∧ ms[i].2.Says cs[i].2 := sorry

/-- The node of a name is a string like any other. So all statements about `Says` hold for it. -/
theorem JsonLib.Guarantee.node_name {d : Doc} {n : d.Node} {us : List UInt16} : n.SaysString us ↔ n.Says (.string us) := sorry

/-- Only arrays have elements, and only objects have members. -/
theorem JsonLib.Guarantee.node_parts {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) :
    ((∃ ns, n.elems? = .ok ns) ↔ ∃ cs, c = .array cs) ∧ (∀ i, (∃ r, n.at? i = .ok r) ↔ ∃ cs, c = .array cs) ∧
    ((∃ ms, n.allMembers? = .ok ms) ↔ ∃ cs, c = .object cs) ∧
    ∀ ms, n.members? = .ok ms → ∃ cs, c = .object cs := sorry

/-- `get?` returns the member with a name, and of several the one that the options choose (`ReadOptions.member`). If
there is none it says so. It is an error if the node is no object, or if the name is repeated and the option is
`keepAll`. -/
theorem JsonLib.Guarantee.node_member {d : Doc} {n : d.Node} {c : Content} (h : n.Says c) (name : String) :
    match d.options.member c name with
    | some (some c') => ∃ m, n.get? name = .ok (some m) ∧ m.Says c'
    | some none => n.get? name = .ok none
    | none => ∃ e, n.get? name = .error e := sorry

/-- `members?` returns each name once, in the order in which the names first occur in the object, with the node that `get?`
gives for it. It is an error only if a name has no string, or if `get?` is an error for some name. -/
theorem JsonLib.Guarantee.node_distinct_members {d : Doc} {n : d.Node} {cs : List (List UInt16 × Content)}
    (h : n.Says (.object cs)) :
    (∀ ms, n.members? = .ok ms → (∃ ks : List String, cs.map (fun m => d.options.text m.1) = ks.map some ∧
      ms.toList.map (·.1) = ks.eraseDups) ∧ ∀ k m, (k, m) ∈ ms ↔ n.get? k = .ok (some m)) ∧
    ((∀ m ∈ cs, (d.options.text m.1).isSome) → (∀ k, d.options.member (.object cs) k ≠ none) →
      ∃ ms, n.members? = .ok ms) := sorry

/-- `find?` follows a path, step by step, with `get?` for a name and `at?` for a number. It is an error if a step is one. -/
theorem JsonLib.Guarantee.node_find {d : Doc} {n : d.Node} (path : Array PathSegment) (s : PathSegment) :
    n.find? #[] = .ok (some n) ∧
    n.find? (path.push s) = match n.find? path, s with
      | .ok (some m), .name k => m.get? k
      | .ok (some m), .index i => m.at? i
      | .ok none, _ => .ok none
      | .error e, _ => .error e := sorry

/-- **A name or an index looked up in a document gives what it gives in the tree** of the node (`Doc.Node.toJson`). That tree is
one for what the node says (`ReadOptions.Gives`), so it is the right one. The lookup gives a value whose tree means the same (`==`),
or none. Where the tree has none, the document may give an error instead, but only for a name in what is no object or a number in
what is no array. With `node_find` it follows for a path, step by step. So a value can be looked up without the tree being built.
The trees are compared with `==`, which says that they mean the same JSON value (numbers by value, members in any order), not with
`=`. -/
theorem JsonLib.Guarantee.node_child_tree {d : Doc} {n : d.Node} {c : Content} {j : Json} (h : n.Says c)
    (hj : n.toJson = .ok j) (k : String) (i : Nat) :
    d.options.Gives c j ∧
    (match n.get? k, j.get? k with
      | .ok (some m), some j' => ∃ t, m.toJson = .ok t ∧ (t == j') = true
      | .ok none, none => True
      | .error _, none => ∀ ns vs, j ≠ .obj ns vs
      | _, _ => False) ∧
    (match n.at? i, j.at? i with
      | .ok (some m), some j' => ∃ t, m.toJson = .ok t ∧ (t == j') = true
      | .ok none, none => True
      | .error _, none => ∀ es, j ≠ .arr es
      | _, _ => False) := sorry

/-- Every node that is reached from the root (`Doc.Contains`) is a value or a name, and it has its place in the text: `start`
is the number of bytes before it, `source` is its own text, and `position` is the line and column (`Doc.Node.Stands`). Its
own text is a JSON text that says what the node says, or a string of the grammar, without whitespace around it. -/
theorem JsonLib.Guarantee.node_place {d : Doc} {k : Nat} {n : d.Node} (h : d.Contains k n) :
    ∃ A x B, n.Stands A x B ∧ ((∃ c, n.Says c ∧ JsonText x c ∧ (∀ a ∈ x.head?, ¬ IsWs a) ∧ ∀ a ∈ x.getLast?, ¬ IsWs a) ∨
      ∃ us, n.SaysString us ∧ Rfc8259.Matches .string x us) := sorry

/-! ## Errors of the parsers -/

/-- The kind of an error is true: what `Doc.Reason` says about it holds. For instance, a text that is called no JSON is
none, and a text that is called too deep is JSON and deeper than the limit. -/
theorem JsonLib.Guarantee.error_kind {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) :
    Doc.Reason a o e.kind := sorry

/-- The place where a text stops being JSON. Let `i` be the reported place, counted after a byte order mark that is
skipped. What stands before `i` can be continued to a JSON text, and with the byte at `i` it no longer can. Or `i` is
the end, and the text is not JSON as it stands. -/
theorem JsonLib.Guarantee.error_not_json
    {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hn : outcome (Doc.parseBytes a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      (∃ R, IsJsonBytes ((Doc.body a o).data.toList.take i ++ R)) ∧
      (i < (Doc.body a o).size → ∀ R, ¬ IsJsonBytes ((Doc.body a o).data.toList.take (i + 1) ++ R)) ∧
      (i = (Doc.body a o).size → ¬ IsJsonBytes (Doc.body a o).data.toList) := sorry

/-- What stands at this place is what the error names: the byte found or the end of the text, a control character, or a
byte with which no text in UTF-8 goes on (`ParseError.Kind.Found`). -/
theorem JsonLib.Guarantee.error_found {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hn : outcome (Doc.parseBytes a o) = .notJson) : ∃ i, e.pos.offset = Doc.bodyStart a o + i ∧ i ≤ (Doc.body a o).size ∧
      e.kind.Found (Doc.body a o) i := sorry

/-- If a text is over a limit other than that on the bytes, the reported place is the first at which it is over one.
(The places are those in the document `d` that the same text gives without limits.) -/
theorem JsonLib.Guarantee.error_limit_first {a : ByteArray} {o : ReadOptions} {p : Position} {l : LimitKind} {n : Nat}
    (h : Doc.parseBytes a o = .error ⟨p, .overLimit l n⟩) (hl : l ≠ .bytes) :
    ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧ p.offset = Doc.bodyStart a o + i ∧
      d.OverLimitAt o.limits i (.overLimit l n) ∧ ∀ i' k', d.OverLimitAt o.limits i' k' → i ≤ i' := sorry

/-- If a text is longer than `maxBytes`, the reported place is the first byte too many. (A text of the length
`USize.size` is reported at its start.) -/
theorem JsonLib.Guarantee.error_limit_bytes {a : ByteArray} {o : ReadOptions} {p : Position} {n : Nat}
    (h : Doc.parseBytes a o = .error ⟨p, .overLimit .bytes n⟩) : n < (Doc.body a o).size ∧
      (o.limits.maxBytes = some n ∧ p.offset = Doc.bodyStart a o + n ∨ n = USize.size - 1 ∧ p.offset = 0) := sorry

/-- **The index of a text of `n` bytes has at most `n` entries**, whether the text is JSON or not. `Doc.parseBytes` checks
`maxBytes` first; then it indexes the text with `Internal.indexText`, and only after that checks the other limits and the
options. The indexer returns at most one entry for each byte of the text, and where it stops at an error, at most as many open
arrays and objects as entries (for a complete index the depth is 0 by definition, so this part says something only where the
indexer stops). The statement is about the index returned; the proof (`go_size` in `JsonLibVerif/IndexSize.lean`)
keeps the bounds as an invariant of each step, and since the indexer only appends entries, no index it holds on the way is
larger than the one it returns. The bound counts entries; what an entry costs in memory is not proved. With `cRoutines`, the
C routine is trusted to give the same index (see `json_lib/README.md`, "Options and untrusted input"). -/
theorem JsonLib.Guarantee.index_size (a : ByteArray) (hs : a.size < USize.size) :
    (Internal.indexText a).entries ≤ a.size ∧ (Internal.indexText a).depth ≤ (Internal.indexText a).entries := sorry

/-- **A document has at most one node for each byte of its text.** `Doc.node?` accepts only even entries (`Doc.Node.entry` is
twice the place of the node in the index), so an entry below `2 * d.bytes.size` for every node means at most `d.bytes.size`
nodes, values and names together. -/
theorem JsonLib.Guarantee.doc_nodes (d : Doc) (e : Nat) (h : (d.node? e).isSome) : e < 2 * d.bytes.size := sorry

/-- If a text is refused for a repeated name or a lone surrogate, the reported place is the first at which the options
refuse it. -/
theorem JsonLib.Guarantee.error_option_first
    {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e)
    (hk : (∃ s, e.kind = .repeatedName s) ∨ ∃ u, e.kind = .loneSurrogate u) :
    ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧ e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt o i e.kind ∧ ∀ i' k', d.RefusedAt o i' k' → i ≤ i' := sorry

/-- Line and column belong to the reported place: if the text before it is `A`, the line is the number of line ends in
`A` plus one, and the column the number of characters after the last of them plus one. (Nothing is said about a place in
the middle of a character, which can occur for invalid UTF-8 and for the limit on the bytes.) -/
theorem JsonLib.Guarantee.error_line
    {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) {A : List Char}
    {R : List UInt8} (hA : (Doc.body a o).data.toList = utf8String A ++ R)
    (hp : e.pos.offset = Doc.bodyStart a o + (utf8String A).length) :
    e.pos.line = A.count '\n' + 1 ∧ e.pos.column = (lastLine '\n' A).length + 1 := sorry

/-- A text of which no document can be made gives the same error when it is read as a tree. -/
theorem JsonLib.Guarantee.json_error {a : ByteArray} {o : ReadOptions} {e : ParseError} (h : Doc.parseBytes a o = .error e) :
    Json.parseBytes a o = .error e := sorry

/-- If there is a document but no tree, the text has a repeated name or a lone surrogate that a tree cannot keep. The
error is true, and its place is the first such place. (`Internal.Json.treeOptions`: for a tree `keepAll` and `onAccess` mean
`reject`.) -/
theorem JsonLib.Guarantee.json_error_option
    {a : ByteArray} {o : ReadOptions} {d₀ : Doc} {e : ParseError} (h₀ : Doc.parseBytes a o = .ok d₀)
    (h : Json.parseBytes a o = .error e) :
    Doc.Reason a (Internal.Json.treeOptions o) e.kind ∧ ∃ d i, Doc.parseBytes a o.accepting = .ok d ∧
      e.pos.offset = Doc.bodyStart a o + i ∧
      d.RefusedAt (Internal.Json.treeOptions o) i e.kind ∧ ∀ i' k', d.RefusedAt (Internal.Json.treeOptions o) i' k' → i ≤ i' := sorry

/-! ## Writing a tree -/

/-- `write` conforms to RFC 8259 §10, for all options and all trees: it writes a JSON text that says what the tree
means, with its numbers exactly. -/
theorem JsonLib.Guarantee.write_conforms (o : WriteOptions) :
    Generator.Conforms .string (fun j : Json => some j.value.content) (fun j => some (j.write o)) := sorry

/-- `writeBytes` writes the tree's value as UTF-8 JSON according to RFC 8259 §10, with its numbers exactly. -/
theorem JsonLib.Guarantee.writeBytes_conforms (o : WriteOptions) :
    Generator.Conforms .utf8Array (fun j : Json => some j.value.content) (fun j => some (j.writeBytes o)) := sorry

/-- `writeTo` gives the text of `write` to the stream, in pieces and in order, and nothing else. -/
theorem JsonLib.Guarantee.writeTo_pieces (h : IO.FS.Stream) (j : Json) (o : WriteOptions) :
    ∃ ps : List String, ps.flatMap String.toList = (j.write o).toList ∧ j.writeTo h o = ps.forM h.putStr := sorry

/-- With the option `asciiOnly` all characters written are below U+0080. -/
theorem JsonLib.Guarantee.write_ascii
    (j : Json) {o : WriteOptions} (ho : o.asciiOnly = true) : ∀ c ∈ (j.write o).toList, c.toNat < 0x80 :=
  sorry

/-- **`write` puts whitespace where the options say, and nowhere else.** The text is exactly that of the model
`Json.layoutText`: in the compact layout no whitespace at all. With `indent w` each element and member stands on a line
of its own, after `w` spaces for each level of depth, the closing bracket of an array or object with elements on a line
of its own, at the depth of the opening one, and one space follows each colon. With `indent 0` the line breaks stay,
without spaces. An empty array or object is `[]` or `{}`. Strings and names are written by `stringText`, with
`asciiOnly` the characters from U+0080 on as `\u` escapes, and numbers by `numberText`: in plain digits with at most
`plainZeros` zeros at their end, else with an exponent. -/
theorem JsonLib.Guarantee.write_layout (j : Json) (o : WriteOptions) :
    (j.write o).toList = j.layoutText o.layout o.asciiOnly o.plainZeros 0 := sorry

/-- `==` says that two trees mean the same value. The order of members does not count. -/
theorem JsonLib.Guarantee.equal_iff {a b : Json} : (a == b) = true ↔ Value.Equiv a.value b.value := sorry

/-- What was written is read back as an equal tree, with all options for writing, and with all for reading that set no
limit. -/
theorem JsonLib.Guarantee.write_parse (j : Json) (o : WriteOptions) {r : ReadOptions} (hr : r.limits = {})
    (hs : (j.write o).utf8ByteSize < USize.size) : ∃ j', Json.parse (j.write o) r = .ok j' ∧ (j' == j) = true := sorry

/-! ## Floating-point numbers -/

/-- A number in the range of the format binary64 becomes the nearest float, and of two that are equally near the even
one. -/
theorem JsonLib.Guarantee.float_rounds {n : JsonNumber} (h : n.decimal.InBinary64Range) :
    ∃ x, RoundsToBinary64 n.decimal x ∧ floatValue n.toFloat = some x.toRat := sorry

/-- A number beyond this range becomes an infinity with its sign. -/
theorem JsonLib.Guarantee.float_overflow {n : JsonNumber} (h : ¬ n.decimal.InBinary64Range) :
    n.toFloat = if n.neg then -Float.inf else Float.inf := sorry

/-- The float has the sign of the number: its sign bit, bit 63 of `Float.toBits`, is set exactly for a negative number. So a
negative number that is rounded to zero, such as `-1e-400`, becomes -0.0, not 0.0. With the value that `float_rounds` gives
this determines the float, since two floats with a value are equal if their values and signs are. A `JsonNumber` that is 0 is
never negative, so the text `-0` becomes 0.0. -/
theorem JsonLib.Guarantee.float_sign (n : JsonNumber) : n.toFloat.toBits >>> 63 = if n.neg then 1 else 0 := sorry

/-- `ofFloat?` makes a number of every float except the infinities and NaN ("not a number"), which have no value. -/
theorem JsonLib.Guarantee.float_number {x : Float} : (∃ n, JsonNumber.ofFloat? x = some n) ↔ ∃ v, floatValue x = some v := sorry

/-- The number that is made of a float gives this float again, except that -0.0 becomes 0.0. -/
theorem JsonLib.Guarantee.float_back
    {x : Float} {n : JsonNumber} (h : JsonNumber.ofFloat? x = some n) (hx : x ≠ -0.0) : n.toFloat = x :=
  sorry

/-- It is the shortest: no number that gives the same float has fewer digits in its coefficient. And among those that
have no more digits none is nearer to the value of the float. -/
theorem JsonLib.Guarantee.float_shortest
    {x : Float} {n n' : JsonNumber} (h : JsonNumber.ofFloat? x = some n) (h' : n'.toFloat = x) :
    (∀ k, n'.coeff < 10 ^ k → n.coeff < 10 ^ k) ∧ ∀ v, floatValue x = some v →
      (∀ k, n.coeff < 10 ^ k → n'.coeff < 10 ^ k) → (n.decimal.toRat - v).abs ≤ (n'.decimal.toRat - v).abs := sorry

/-! ## The canonical form -/

/-- `writeCanonical` writes a JSON text with the value of the tree, up to the order of members, and it follows the rules
of RFC 8785 as `CanonicalText` states them. -/
theorem JsonLib.Guarantee.canonical_json {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v, Value.Equiv v j.value ∧ StrictText s.toList v ∧ CanonicalText v s.toList := sorry

/-- Of two trees that have a canonical text, the texts are the same exactly if the trees are equal. -/
theorem JsonLib.Guarantee.canonical_equal
    {a b : Json} {s t : String} (ha : a.writeCanonical = .ok s) (hb : b.writeCanonical = .ok t) :
    s = t ↔ (a == b) = true := sorry

/-- A tree has a canonical text exactly if each of its numbers is the shortest form of a float. Otherwise
`writeCanonical` gives an error, and does not round. -/
theorem JsonLib.Guarantee.canonical_exists {j : Json} : (∃ s, j.writeCanonical = .ok s) ↔
    ∀ x ∈ j.value.content.numbers, ∃ f n, JsonNumber.ofFloat? f = some n ∧ n.decimal = x := sorry

/-! ### Against the specification of RFC 8785

`Rfc8785.Canonical`, `Rfc8785.RoundsNumbers` and `Rfc8785.Canonicalizes` are defined in `json_spec/JsonSpec/Spec/Rfc8785.lean`,
with the numbers of ECMA-262 §7.1.12.1 and its Note 2, independently of the library. -/

/-- The canonical text is the canonical text of RFC 8785 of the tree's value, up to the order of the members. RFC 8785
rounds the numbers to binary64 first (`RoundsNumbers`); `writeCanonical` does not round, and refuses a number that is not
the shortest form of a float (`canonical_exists`). Its error is then `notCanonical`, with a path to such a number: that is
`Json.writeCanonical_error`, proved in `JsonLibVerif.CanonicalError` but not one of the statements compared here. -/
theorem JsonLib.Guarantee.canonical_rfc8785 {j : Json} {s : String} (h : j.writeCanonical = .ok s) :
    ∃ v w, Value.Equiv v j.value ∧ Rfc8785.RoundsNumbers v w ∧ Rfc8785.Canonical w s.toList := sorry

/-- With the strict options a text is read only if it is a JSON text with no lone surrogate and no repeated name, after
the escapes are decoded, and with no byte order mark. So `{"a":true,"\u0061":false}` is refused before a tree is built. -/
theorem JsonLib.Guarantee.canonical_strict_read {a : ByteArray} {j : Json}
    (hp : Json.parseBytes a { repeatedNames := .reject, loneSurrogates := .reject } = .ok j) :
    ∃ v, StrictBytes a.data.toList v ∧ Value.Equiv v j.value := sorry

/-- **From bytes to the canonical text.** If the bytes are read with the strict options and the tree has a canonical text,
then the text, in UTF-8, is the canonical form of the bytes by RFC 8785. Two texts with equivalent values give the same
canonical text (`canonical_equal`). -/
theorem JsonLib.Guarantee.canonical_bytes {a : ByteArray} {j : Json} {s : String}
    (hp : Json.parseBytes a { repeatedNames := .reject, loneSurrogates := .reject } = .ok j)
    (hw : j.writeCanonical = .ok s) : Rfc8785.Canonicalizes a.data.toList (utf8String s.toList) := sorry

/-! ## Typed data -/

/-- Whatever is read is right: the input is a JSON text, and the datum is right for what it says, in the sense of
`Means`. -/
theorem JsonLib.Guarantee.typed_right
    {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {x : α} (h : fromBytes? α a o = .ok x) :
    ∃ T c, (Doc.declaration o).Says a T c ∧ Means o c x := sorry

/-- And something is read whenever the text gives a document, its integers are written as the option `integers` asks, and there
is a datum that is right for it. `Doc.PlainIntegers` is about every number of the document whose value is whole, not only those
that the type reads as integers: unless the option is `.whole`, each must be in plain digits, so a document with `1.0` or `1e3`
anywhere, even where a `Float` is read, does not meet it. -/
theorem JsonLib.Guarantee.typed_exists
    {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {a : ByteArray} {o : ReadOptions}
    {T : List Char} {c : Content} (hT : (Doc.declaration o).Says a T c) {d : Doc}
    (hd : Doc.parseBytes a o = .ok d) (hp : d.PlainIntegers) (hx : ∃ x : α, Means o c x) : ∃ x, fromBytes? α a o = .ok x := sorry

/-- An error of the text is reported exactly if `Doc.parseBytes` reports it. -/
theorem JsonLib.Guarantee.typed_parse_error {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {e : ParseError} :
    fromBytes? α a o = .error (.parse e) ↔ Doc.parseBytes a o = .error e := sorry

/-- Any other error is true. There is a node `n` of the document of which the kind of the error holds (`IsTrue`). This
is a claim about the document, and not about what the type `α` would accept. So `missingField`, `unknownField` and
`constructorForm` say which names the object at `n` has, or that `n` is this name, as a string that is a value or as the
name of a member, but not that the type has such a field, has none, or has such a constructor; `wrongType` says that the
value is of none of the kinds in the message, but not that those are all that is accepted. The kind `custom`, the
message of a reader written by hand, says nothing. The position is where the text of `n` begins. The path leads from the
root to `n`, or, if `n` is the name of a member, to the object that has it. -/
theorem JsonLib.Guarantee.typed_error {α : Type} [FromJson α] [FromJsonErrors α] {a : ByteArray} {o : ReadOptions}
    {e : DecodeError} (h : fromBytes? α a o = .error (.decode e)) :
    ∃ (d : Doc) (n : d.Node), Doc.parseBytes a o = .ok d ∧ Doc.Error.IsTrue ⟨n, e.kind⟩ ∧
      (∃ A x B, n.Stands A x B ∧ e.pos = some n.position) ∧
      (d.Leads e.path n ∨ ∃ m ms v, d.Leads e.path m ∧ m.allMembers? = .ok ms ∧ (n, v) ∈ ms) := sorry

/-- `toJsonString` writes the text of the tree that `toJson` gives, and this text has the value of the tree. -/
theorem JsonLib.Guarantee.typed_write {α : Type} [ToJson α] (x : α) :
    toJsonString x = (toJson x).write ∧ StrictText (toJsonString x).toList (toJson x).value := sorry

/-- What was written is read back as the same datum, if `Ok` holds for it, with all options that set no limit on the
text. (`Ok` takes into account the zeros that the options allow, `zerosAllowed`: with `integers := .whole` those of `maxZeros`,
which limit the conversion to `Int` and `Nat`.) `hw`: the options read integers as `.whole`, or each number of the tree has at
most 5000 zeros at its end, so that the writer puts its integers in plain digits (`WriteOptions.plainZeros`). -/
theorem JsonLib.Guarantee.typed_back
    {α : Type} [ToJson α] [FromJson α] [JsonOk α] [LawfulJson α] (x : α) {r : ReadOptions}
    (hx : Ok r.zerosAllowed x) (hr : r.limits = {}) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : r.integers = .whole ∨ (toJson x).ZerosWithin (some 5000)) :
    fromString? α (toJsonString x) r = .ok x := sorry

/-! ## Typed data from a node, and lookups by a path -/

/-- **Typed data from any node.** What `decode?` reads is right for what the node says. -/
theorem JsonLib.Guarantee.node_decode_right {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) {x : α} (hx : n.decode? α = .ok x) : Means d.options c x := sorry

/-- And `decode?` reads something whenever something is right for what the node says, if the integers of the document are
written as the option `integers` asks (`Doc.PlainIntegers`, about every whole-valued number of the document, not only those read
as integers). -/
theorem JsonLib.Guarantee.node_decode_exists {α : Type} [FromJson α] [JsonMeans α] [FromJsonSpec α] {d : Doc} {n : d.Node}
    {c : Content} (h : n.Says c) (hp : d.PlainIntegers) (hx : ∃ x : α, Means d.options c x) : ∃ x, n.decode? α = .ok x := sorry

/-- An error of `decode?` on a node that `find?` reaches from the root is true, as in `typed_error`: its kind is true of a
node `m` of the document, its position is where the text of `m` begins, and its path leads from the root to `m`, or, if `m` is
the name of a member, to the object that has it. -/
theorem JsonLib.Guarantee.node_decode_error {α : Type} [FromJson α] [FromJsonErrors α] {d : Doc} {n : d.Node}
    {p : Array PathSegment} (hn : d.root.find? p = .ok (some n)) {e : DecodeError} (he : n.decode? α = .error e) :
    ∃ m : d.Node, Doc.Error.IsTrue ⟨m, e.kind⟩ ∧ (∃ A x B, m.Stands A x B ∧ e.pos = some m.position) ∧
      (d.Leads e.path m ∨ ∃ m' ms v, d.Leads e.path m' ∧ m'.allMembers? = .ok ms ∧ (m, v) ∈ ms) := sorry

/-- **Lookups by a path.** `lookup?` finds exactly what `find?` finds, and `none` where `find?` gives `none` or an error. -/
theorem JsonLib.Guarantee.node_lookup {d : Doc} {n m : d.Node} {p : Array PathSegment} :
    n.lookup? p = some m ↔ n.find? p = .ok (some m) := sorry

/-- `decodeAt?` gives `none` exactly where `find?` gives `none`, and otherwise reads with `decode?` the node that `find?`
finds. -/
theorem JsonLib.Guarantee.node_decode_at {α : Type} [FromJson α] {d : Doc} {n : d.Node} {p : Array PathSegment} :
    (n.decodeAt? α p = .ok none ↔ n.find? p = .ok none) ∧
    ∀ x : α, n.decodeAt? α p = .ok (some x) ↔ ∃ m, n.find? p = .ok (some m) ∧ m.decode? α = .ok x := sorry

/-- An error of `decodeAt?` from a node that `find?` reaches from the root is true, as in `node_decode_error`. It is an error
of `find?` on the way (a name looked up in something that is no object, an index in something that is no array, or a name
that is repeated under `.keepAll`), or of `decode?` at the end of the path. -/
theorem JsonLib.Guarantee.node_decode_at_error {α : Type} [FromJson α] [FromJsonErrors α] {d : Doc} {n : d.Node}
    {p q : Array PathSegment} (hn : d.root.find? p = .ok (some n)) {e : DecodeError} (he : n.decodeAt? α q = .error e) :
    ∃ m : d.Node, Doc.Error.IsTrue ⟨m, e.kind⟩ ∧ (∃ A x B, m.Stands A x B ∧ e.pos = some m.position) ∧
      (d.Leads e.path m ∨ ∃ m' ms v, d.Leads e.path m' ∧ m'.allMembers? = .ok ms ∧ (m, v) ∈ ms) := sorry

/-- **A budget for the zeros of all integers.** `maxZeros` bounds the zeros that a conversion to `Int` or `Nat` writes out for
one number; `decodeWithin?` also bounds their sum. It adds up the zeros of all numbers in the value, `n.zeros`, and holds them
against the budget `b`: within it, it gives what `decode?` gives; beyond it, the error `expansionBudget b` at a number that
needs zeros (`IsTrue`). `n.zeros` is `Content.zeros` of what the node says: the sum over all its numbers, also those under a
name that is repeated; for a single number its exponent, the zeros that `maxZeros` counts (`node_integer_limit`). That the
reader of `α` does not run beyond the budget, so that no integer is computed, holds by construction and is not stated here. -/
theorem JsonLib.Guarantee.node_decode_within {α : Type} [FromJson α] {d : Doc} {n : d.Node} {b : Nat} :
    (n.zeros ≤ b → n.decodeWithin? α b = n.decode? α) ∧
    (b < n.zeros → ∃ m : d.Node, Doc.Error.IsTrue ⟨m, .expansionBudget b⟩ ∧
      n.decodeWithin? α b = .error (Doc.Error.locate ⟨m, .expansionBudget b⟩)) ∧
    ∀ c : Content, n.Says c → n.zeros = c.zeros := sorry

/-- `fromBytesWithin?` reports the same parse errors as `Doc.parseBytes`, and otherwise gives what `fromBytes?`
gives if the numbers of the document need at most `b` zeros in all, and the error `expansionBudget b` if they need more. -/
theorem JsonLib.Guarantee.typed_within {α : Type} [FromJson α] {a : ByteArray} {o : ReadOptions} {b : Nat} :
    (∀ e, fromBytesWithin? α a b o = .error (.parse e) ↔ Doc.parseBytes a o = .error e) ∧
    ∀ d, Doc.parseBytes a o = .ok d →
      (d.root.zeros ≤ b → fromBytesWithin? α a b o = fromBytes? α a o) ∧
      (b < d.root.zeros → ∃ e : DecodeError, fromBytesWithin? α a b o = .error (.decode e) ∧
        e.kind = .expansionBudget b) := sorry

/-! ## Derived instances -/

/-- What `deriving FromJsonSpec` defines, for the example `structure Person where (name : String) (boss : Option Person)
(team : List (String × Person) := [])`: a person is right for a content if the content is an object with no member
of another name, and each field is right for the member with its name. If there is no such member, the third argument
counts: `none` is an error, `some y` is the default `y`. The field `boss` of type `Option Person` is read as
`Internal.OptionField Person`: a member is read as a `Person`, so that `null` is an error, and no member is `none`. -/
theorem JsonLib.Guarantee.derived_right {o : ReadOptions} {c : Content} {x : ExampleTypes.Person} :
    Means o c x ↔ o.Only c #["name", "boss", "team"] ∧ MeansField o c "name" none x.name ∧
      MeansField (α := Internal.OptionField ExampleTypes.Person) o c "boss" (some none) x.boss ∧
      MeansField o c "team" (some []) x.team := sorry

/-- Deriving the proof instances for `Person` gives `FromJsonSpec`, `FromJsonErrors`, and `LawfulJson`. -/
theorem JsonLib.Guarantee.derived_instances : FromJsonSpec ExampleTypes.Person ∧ FromJsonErrors ExampleTypes.Person ∧
    LawfulJson ExampleTypes.Person := sorry

/-- Every person that is written is read back, however the persons are nested, if each number of the tree has at most 5000 zeros at
its end (`hw`). -/
theorem JsonLib.Guarantee.derived_back (x : ExampleTypes.Person) (hs : (toJsonString x).utf8ByteSize < USize.size)
    (hw : (toJson x).ZerosWithin (some 5000)) :
    fromString? ExampleTypes.Person (toJsonString x) = .ok x := sorry

/-! ## Texts in pieces, and JSON Lines -/

/-- However a text is cut into pieces, the pieces give a document exactly if the whole text does, and the same one. -/
theorem JsonLib.Guarantee.pieces_document {ps : List ByteArray} {o : ReadOptions} {d : Doc} :
    Reader.read ps o = .ok d ↔ Doc.parseBytes (join ps) o = .ok d := sorry

/-- They also give the same error, if the text is not longer than `maxBytes`. (If it is longer, both give an error, but
it may be another one, since the pieces are read before the length is known.) -/
theorem JsonLib.Guarantee.pieces_error
    {ps : List ByteArray} {o : ReadOptions} (hs : (Doc.body (join ps) o).size < USize.size)
    (hm : ∀ m, o.limits.maxBytes = some m → (Doc.body (join ps) o).size ≤ m) :
    Reader.read ps o = Doc.parseBytes (join ps) o := sorry

/-- `LineReader` gives, for each line of the text and in their order, its number and what `Doc.parseBytes` gives for this
line alone, but with this number as the line of all positions. It leaves out the lines that are only whitespace, if they
are not longer than `maxBytes`. The options hold for each line, but a byte order mark is skipped only in the first.
Where the text is cut does not matter. -/
theorem JsonLib.Guarantee.lines (ps : List ByteArray) (o : ReadOptions) :
    (LineReader.read ps o).toList = Internal.Line.results o 1 (splitLines (join ps).data.toList) := sorry

/-- So the positions have the line of the whole text: those of errors, and those of the nodes of a document. -/
theorem JsonLib.Guarantee.lines_position {ps : List ByteArray} {o : ReadOptions} {k : Nat} {r : Except ParseError Doc}
    (h : (k, r) ∈ LineReader.read ps o) :
    (∀ e, r = .error e → e.pos.line = k) ∧ ∀ d, r = .ok d → ∀ n : d.Node, n.position.line = k := sorry

/-- `LineReader.readParallel` gives what `LineReader.read` gives for the whole text, with `f` applied to each pair of a line number
and a result, in the same order, whatever the number of tasks. -/
theorem JsonLib.Guarantee.lines_parallel {β : Type} (a : ByteArray) (f : Nat → Except ParseError Doc → β) (o : ReadOptions)
    (tasks : Nat) : LineReader.readParallel a f o tasks = (LineReader.read [a] o).map fun r => f r.1 r.2 := sorry

/-- `fromSlice?` reads the part of a text from `start` to `stop` as `fromBytes?` reads a copy of it. -/
theorem JsonLib.Guarantee.slice_bytes {α : Type} [FromJson α] (a : ByteArray) (start stop : Nat) (o : ReadOptions) :
    fromSlice? α a start stop o = fromBytes? α (a.extract start stop) o := sorry

/-- **Reading in place**: for every instance of `FromJson`, derived, of the library or written by hand, where its reader from
the text, started at `start` in `a`, reads a value that ends by `stop` and is followed by nothing but white space up to `stop`,
`fromBytes?` gives this value for the copy of the part from `start` to `stop`, if the options allow this reader
(`Internal.sliceFits`). This is what `fromSlice?`, `foldLines`, `foldLinesOfFile` and `readLinesParallel` do to read a part or a
line in place, with no copy. -/
theorem JsonLib.Guarantee.slice_text {α : Type} [inst : FromJson α] {a : ByteArray} {start stop : Nat} {o : ReadOptions}
    {x : α} {e : USize} (hf : Internal.sliceFits a start stop o = true)
    (h : inst.fromText.text o a start.toUSize = .ok x e) (he : e.toNat ≤ stop) (hw : stop ≤ (Internal.skipWs a e).toNat) :
    fromBytes? α (a.extract start stop) o = .ok x := sorry

/-- However a text is cut into pieces, `ArrayReader` gives the same elements and other members, or the same error, as for the
text in one piece, if the text is shorter than `USize.size`. -/
theorem JsonLib.Guarantee.stream_pieces {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions}
    (hs : (join ps).size < USize.size) : ArrayReader.read α ps o = ArrayReader.read α [join ps] o := sorry

/-- How the input is split into chunks does not affect the elements or their order, the final result, or the effects of the
callback to `ArrayReader.foldPieces` in a lawful monad. -/
theorem JsonLib.Guarantee.stream_pieces_fold {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} [FromJson α]
    (f : β → α → m (ForInStep β)) (init : β) {ps : List ByteArray} {o : StreamOptions} (hs : (join ps).size < USize.size) :
    ArrayReader.foldPieces f (ArrayReader.start o) init ps = ArrayReader.foldPieces f (ArrayReader.start o) init [join ps] :=
  sorry

/-- If `ArrayReader` reads the whole text, and the text is shorter than `USize.size`, then `Doc.parseBytes` with the same
options accepts it. The target array is the root, or the value of the one member of the root that has the target name, as
`str?` reads names. Each element of this array, read alone from its bytes by `fromBytes?`, gives the value that the reader
returned at its place. The options for an element are those of the text, with neither a byte order mark nor a limit on the bytes,
and with a limit on the depth that is lower by 1 for the array, or by 2 for the array and the object around it. The elements
are compared through their bytes (`source`), since an instance of `FromJson` may look at positions. This holds in one
direction only: the reader refuses some texts that `Doc.parseBytes` accepts, for example those with an element or other
members beyond `maxElementBytes` or `maxOtherBytes`, with the target name repeated, with a name that has a lone surrogate under
`onAccess` (the reader reads names as strings), with another member whose value a `Json` tree cannot hold (a lone surrogate
under `onAccess`, a repeated name under `keepAll`), or with an element that its instance does not decode. For the array at the
root, of these refusals only an element beyond `maxElementBytes` and an element that its instance does not decode can
occur, and they are the only ones: `stream_agree_root` is the converse there. For the array in a member, these, with a root that is
not an object, a missing target name and a target that is not an array, are the only refusals: `stream_agree_member` is the
converse there. The other members are those of `stream_agree_others`. -/
theorem JsonLib.Guarantee.stream_agree {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {xs : Array α}
    {others : Array (String × Json)} (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .ok (xs, others)) :
    ∃ d, Doc.parseBytes (join ps) o.read = .ok d ∧ ∃ (arr : d.Node) (ns : Array d.Node), arr.elems? = .ok ns ∧
      (match o.target with
        | .root => arr = d.root
        | .member name => ∃ ms, d.root.allMembers? = .ok ms ∧
            (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) ∧
      ns.mapM (fun n => fromBytes? α n.source { o.read with
        skipBom := false
        limits := { o.read.limits with
          maxBytes := none
          maxDepth := o.read.limits.maxDepth.map (· - match o.target with | .root => 1 | .member _ => 2) } }) =
        .ok xs := sorry

/-- If `ArrayReader` reads the whole text, and the text is shorter than `USize.size`, then the other members that it returns
are those of the document that `Doc.parseBytes` reads with the same options. For the array at the root there are none. For the
array that is the value of the member `name`, take the other members of the root, those whose name, as `str?` reads it, is
not `name`, in their order: each name is read by `str?`, and each value, read alone from its bytes by `fromBytes?` as a
`Json`, with the options of the text with neither a byte order mark nor a limit on the bytes, and with a limit on the depth that
is lower by 1. Of these pairs, the reader returns those that `repeatedNames` keeps: with `keepFirst` the first of each name,
with `keepLast` the last of each name, at its own place, and with `reject` and `keepAll` all of them. -/
theorem JsonLib.Guarantee.stream_agree_others {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {xs : Array α}
    {others : Array (String × Json)} (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .ok (xs, others)) :
    match o.target with
    | .root => others = #[]
    | .member name => ∃ (d : Doc) (ms : Array (d.Node × d.Node)) (pairs : List (String × Json)),
        Doc.parseBytes (join ps) o.read = .ok d ∧ d.root.allMembers? = .ok ms ∧
        (ms.toList.filter fun m => m.1.str?.toOption != some name).map (fun m => (m.1.str?, fromBytes? Json m.2.source
          { o.read with
            skipBom := false
            limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } })) =
          pairs.map (fun p => (.ok p.1, .ok p.2)) ∧
        others.toList = (pairs.zipIdx.filter fun q => match o.read.repeatedNames with
          | .keepFirst => !(pairs.take q.2).any (·.1 == q.1.1)
          | .keepLast => !(pairs.drop (q.2 + 1)).any (·.1 == q.1.1)
          | _ => true).map (·.1) := sorry

/-- The converse of `stream_agree`, for the array at the root: if `Doc.parseBytes` accepts the text with the options of the
reader, and the text is shorter than `USize.size`, if the root is an array, each of its elements is within `maxElementBytes`,
and each element, read alone from its bytes by `fromBytes?` with the options of `stream_agree`, gives a value, then
`ArrayReader` reads the whole text and returns these values, in order, and no other members. The two hypotheses on the
elements are the refusals of the reader that concern the array at the root: an element beyond `maxElementBytes`, and an
element that its instance does not decode. -/
theorem JsonLib.Guarantee.stream_agree_root {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {d : Doc}
    {ns : Array d.Node} {xs : Array α} (hs : (join ps).size < USize.size) (hroot : o.target = .root)
    (hd : Doc.parseBytes (join ps) o.read = .ok d) (hns : d.root.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } }) = .ok xs) :
    ArrayReader.read α ps o = .ok (xs, #[]) := sorry

/-- The converse of `stream_agree`, for the array in the member `name`: if `Doc.parseBytes` accepts the text with the options
of the reader, and the text is shorter than `USize.size`, if the root is an object whose names are all read by `str?`, exactly
one of which is `name`, with an array as its value, if each element of this array is within `maxElementBytes` and, read alone
from its bytes by `fromBytes?` with the options of `stream_agree`, gives a value, if the value of each other member, read alone
from its bytes by `fromBytes?` as a `Json` with the options of `stream_agree_others`, gives a tree, and if the names, with their
quotation marks, and the values of the other members are within `maxOtherBytes` together, then `ArrayReader` reads the whole
text and returns these values, in order; the other members are those of `stream_agree_others`. The hypotheses are the refusals
of the reader that concern the array in a member: a root that is not an object, a missing or repeated target name, or a target that is not an array, a name
that `str?` refuses (a lone surrogate under `onAccess`), another value that a tree cannot hold (a lone surrogate under
`onAccess`, a repeated name under `keepAll`), other members beyond `maxOtherBytes`, an element beyond `maxElementBytes`, and
an element that its instance does not decode. -/
theorem JsonLib.Guarantee.stream_agree_member {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {name : String} {d : Doc}
    {ms : Array (d.Node × d.Node)} {arr : d.Node} {ns : Array d.Node} {xs : Array α} (hs : (join ps).size < USize.size)
    (ht : o.target = .member name) (hd : Doc.parseBytes (join ps) o.read = .ok d) (hms : d.root.allMembers? = .ok ms)
    (hnames : ∀ m ∈ ms, m.1.str?.isOk)
    (harr : (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) (hns : arr.elems? = .ok ns)
    (hsize : ∀ n ∈ ns, n.source.size ≤ o.maxElementBytes)
    (hx : ns.mapM (fun n => fromBytes? α n.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 2) } }) = .ok xs)
    (hothers : ∀ m ∈ ms, m.1.str?.toOption != some name → (fromBytes? Json m.2.source { o.read with
      skipBom := false
      limits := { o.read.limits with maxBytes := none, maxDepth := o.read.limits.maxDepth.map (· - 1) } }).isOk)
    (hroom : ((ms.toList.filter fun m => m.1.str?.toOption != some name).map
      fun m => m.1.source.size + m.2.source.size).sum ≤ o.maxOtherBytes) :
    ∃ others, ArrayReader.read α ps o = .ok (xs, others) := sorry

/-- If `f` stops the fold of `ArrayReader` over the pieces `ps`, after `n` elements, then the reader looked at only the
first `p` bytes: any pieces that begin with these bytes stop the fold in the same way. The first `q` bytes, closed by `]` (or
by `]}` for the array in a member), make a text that `Doc.parseBytes` accepts, with the same options but no limit on the
bytes. Its target array has `n` elements; read alone from their bytes by `fromBytes?`, with the options of `stream_agree`,
they give the values that `f` received, in order: `f` went on for all but the last, and stopped at the last. The first `q`
bytes end with the last element, and `p` is `q`, or `q + 1` for a number, which ends only at the byte after it. That byte
need not continue a JSON text: `[1}` stops after `1`. The text must be shorter than `USize.size` by more than 2, for the
closing bytes. -/
theorem JsonLib.Guarantee.stream_stop {α β : Type} [FromJson α] (f : β → α → Id (ForInStep β)) (init : β) {ps : List ByteArray}
    {o : StreamOptions} {acc : β} {n : Nat} (hs : (join ps).size + 2 < USize.size)
    (h : Id.run (ArrayReader.foldPieces f (ArrayReader.start o) init ps) = .ok (.stopped acc n)) :
    ∃ q p, q ≤ p ∧ p ≤ (join ps).size ∧
      (∀ ps' : List ByteArray, (join ps').size < USize.size → (join ps').extract 0 p = (join ps).extract 0 p →
        Id.run (ArrayReader.foldPieces f (ArrayReader.start o) init ps') = .ok (.stopped acc n)) ∧
      ∃ d, Doc.parseBytes ((join ps).extract 0 q ++ (match o.target with | .root => "]" | .member _ => "]}").toUTF8)
          { o.read with limits := { o.read.limits with maxBytes := none } } = .ok d ∧
        ∃ (arr : d.Node) (ns : Array d.Node) (vs : Array α) (m : d.Node), arr.elems? = .ok ns ∧
          (match o.target with
            | .root => arr = d.root
            | .member name => ∃ ms, d.root.allMembers? = .ok ms ∧
                (ms.filter fun m => m.1.str?.toOption == some name).map (·.2) = #[arr]) ∧
          ns.mapM (fun n => fromBytes? α n.source { o.read with
            skipBom := false
            limits := { o.read.limits with
              maxBytes := none
              maxDepth := o.read.limits.maxDepth.map (· - match o.target with | .root => 1 | .member _ => 2) } }) =
            .ok vs ∧ n = vs.size ∧
          (∃ (ys : Array α) (y : α) (a : β), vs = ys.push y ∧
            ys.toList.foldlM (fun b y => match Id.run (f b y) with | .yield b' => some b' | .done _ => none) init =
              some a ∧ Id.run (f a y) = .done acc) ∧
          ns.back? = some m ∧ (∃ A, (join ps).extract 0 q = A ++ m.source) ∧
          (p = q ∨ (p = q + 1 ∧ ∃ b, m.source[0]? = some b ∧ (b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39)))) := sorry

/-- **Errors.** If `ArrayReader` refuses the text with an error of syntax, of a kind that `Doc.parseBytes` also makes for a
text that is not JSON (an unexpected byte or end, a control character in a string, bytes that are not UTF-8), or because it is
longer than `maxBytes`, and the text is shorter than `USize.size`, then `Doc.parseBytes` with the same options refuses it too.
The kind and the place of the error need not be the same. The errors that only the reader makes are not covered: those beyond
`maxElementBytes` or `maxOtherBytes`, a repeated target name, a missing member, a root of the wrong kind, an element that its
instance does not decode; nor the refusals of JSON texts by the options (a limit on the depth, the digits or the length of a
string, a repeated name, a lone surrogate), for which that `Doc.parseBytes` refuses too is left for later. -/
theorem JsonLib.Guarantee.stream_errors {α : Type} [FromJson α] {ps : List ByteArray} {o : StreamOptions} {e : ParseError}
    (hs : (join ps).size < USize.size) (h : ArrayReader.read α ps o = .error (.parse e))
    (hk : (∃ x f, e.kind = .unexpected x f) ∨ (∃ b, e.kind = .controlCharacter b) ∨ e.kind = .invalidUtf8 ∨
      ∃ n, e.kind = .overLimit .bytes n) :
    ∃ e', Doc.parseBytes (join ps) o.read = .error e' := sorry

/-! ## The loops that read a stream -/

/-- `Doc.parseStream` is `Reader.readSource` with reads of 64 KB from the stream as its pieces: it asks for pieces until one is
empty, which is the end of the stream. -/
theorem JsonLib.Guarantee.pieces_io (h : IO.FS.Stream) (o : ReadOptions) :
    Doc.parseStream h o = Reader.readSource (h.read 65536) (Reader.start o) := sorry

/-- Given the pieces of a list one after the other, by a state monad, and then an empty piece, `Reader.readSource` gives what
`Reader.read` gives for this list, if no piece in it is empty. So, with `pieces_io` and `pieces_document`, `Doc.parseStream` gives
what `Doc.parseBytes` gives for the bytes of the stream, if each read gives the next bytes of the stream, and an empty piece only
at its end. This is stated in `StateM` only, since `Reader.readSource` calls no function that could have effects; the loops
with a function `f` are stated for every monad of `lines_source`. -/
theorem JsonLib.Guarantee.pieces_source {ps : List ByteArray} (o : ReadOptions) (hp : ∀ p ∈ ps, 0 < p.size) :
    ((Reader.readSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateM (List ByteArray) ByteArray)
      (Reader.start o)).run' ps).run = Reader.read ps o := sorry

/-- `Doc.foldLines` is `LineReader.foldSource` with pieces from the stream: blocks of 64 KB with `blocks := true`, and otherwise
the pieces of `Internal.readLinePiece`, which reads one byte at a time up to the end of a line or 64 KB. `Doc.foldLinesOfFile`
is `Doc.foldLines` on the file, with `blocks := true`. -/
theorem JsonLib.Guarantee.lines_io {β : Type} (h : IO.FS.Stream) (f : β → Nat → Except ParseError Doc → IO β) (init : β)
    (o : ReadOptions) (blocks : Bool) :
    Doc.foldLines h f init o blocks =
        LineReader.foldSource (if blocks then h.read 65536 else Internal.readLinePiece h) f (LineReader.start o) init ∧
      ∀ path, Doc.foldLinesOfFile path f init o =
        IO.FS.withFile path .read fun h => Doc.foldLines (.ofHandle h) f init o (blocks := true) := sorry

/-- Given the pieces of a list one after the other, by a state monad, and then an empty piece, `LineReader.foldSource` gives
`f` what `LineReader.read` gives for this list, in order, if no piece in it is empty: `f` is called on these lines and on no
others, with the same effects. This holds in each monad `m` that obeys the monad laws and has `Lean.Order.MonadTail`, in which the
loop can be unfolded, such as `Id`, `Option`, `Except ε`, `IO`, and `StateT`, `ReaderT`, `ExceptT` and `OptionT` over these. -/
theorem JsonLib.Guarantee.lines_source {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {β : Type}
    (f : β → Nat → Except ParseError Doc → m β) (init : β) (o : ReadOptions) {ps : List ByteArray}
    (hp : ∀ p ∈ ps, 0 < p.size) :
    (LineReader.foldSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateT (List ByteArray) m ByteArray) f
      (LineReader.start o) init).run' ps = (LineReader.read ps o).foldlM (fun acc r => f acc r.1 r.2) init := sorry

/-- The typed loops over JSON Lines give `f` what the loops over documents give, with each document decoded as `Doc.decode?`
decodes it (`Internal.Line.decode`): `foldLines` what `Doc.foldLines` gives, and `foldLinesOfFile` what `Doc.foldLinesOfFile`
gives; so `lines_io` and `lines_source` hold for them, with `f` after `Internal.Line.decode`. `readLinesParallel` gives what
`LineReader.read` gives for the whole text, decoded, whatever the number of tasks. -/
theorem JsonLib.Guarantee.lines_typed {α β γ : Type} [FromJson α] (h : IO.FS.Stream) (f : β → Nat → Except ReadError α → IO β)
    (init : β) (o : ReadOptions) (blocks : Bool) (a : ByteArray) (g : Nat → Except ReadError α → γ) (tasks : Nat) :
    foldLines α h f init o blocks = Doc.foldLines h (fun acc k r => f acc k (Internal.Line.decode α r)) init o blocks ∧
      (∀ path, foldLinesOfFile α path f init o =
        Doc.foldLinesOfFile path (fun acc k r => f acc k (Internal.Line.decode α r)) init o) ∧
      readLinesParallel α a g o tasks = (LineReader.read [a] o).map fun r => g r.1 (Internal.Line.decode α r.2) := sorry

/-- `foldArray` is `ArrayReader.foldSource` with reads of `blockSize` bytes (at least 1) from the stream as its pieces: it asks
for pieces until one is empty, which is the end of the stream, or until the fold ends. `foldArrayOfFile` is `foldArray` on the
file. -/
theorem JsonLib.Guarantee.stream_io {α β : Type} [FromJson α] (h : IO.FS.Stream) (f : β → α → IO (ForInStep β))
    (init : β) (o : StreamOptions) (blockSize : Nat) :
    foldArray α h f init o blockSize =
        ArrayReader.foldSource (h.read (max blockSize 1).toUSize) f (ArrayReader.start o) init ∧
      ∀ path, foldArrayOfFile α path f init o blockSize =
        IO.FS.withFile path .read fun h => foldArray α (.ofHandle h) f init o blockSize := sorry

/-- Given the pieces of a list one after the other, by a state monad, and then an empty piece, `ArrayReader.foldSource` gives
what `foldPieces` gives for this list, if no piece in it is empty: `f` gets the same elements in the same order, with the same
effects, and the fold ends in the same way. In the monads of `lines_source`. So, with `stream_io`, the theorems on `foldPieces`
hold for `foldArray`, if each read gives the next bytes of the stream, and an empty piece only at its end. -/
theorem JsonLib.Guarantee.stream_source {m : Type → Type} [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] {α β : Type}
    [FromJson α] (f : β → α → m (ForInStep β)) (init : β) (o : StreamOptions) {ps : List ByteArray}
    (hp : ∀ p ∈ ps, 0 < p.size) :
    (ArrayReader.foldSource (modifyGet fun ps => (ps.headD .empty, ps.tail) : StateT (List ByteArray) m ByteArray) f
      (ArrayReader.start o) init).run' ps = ArrayReader.foldPieces f (ArrayReader.start o) init ps := sorry

/-! ## JSON Pointer (RFC 6901) -/

/-- **A pointer has one text.** What `toString` writes, `Pointer.parse?` reads back as the same pointer; and a pointer that is
read is written as the text it was read from. So the escapes `~0` and `~1` are decoded and written as RFC 6901 says, and no two
pointers have the same text. -/
theorem JsonLib.Guarantee.pointer_text (p : Pointer) (s : String) :
    Pointer.parse? (toString p) = some p ∧ (Pointer.parse? s = some p → toString p = s) := sorry

/-- **The text of a pointer**, token by token: the empty pointer `Pointer.root` has the empty text, and each token adds `/` and
the token, with `~` written as `~0` and `/` as `~1` (RFC 6901, section 3). -/
theorem JsonLib.Guarantee.pointer_escapes (ts : Array String) (t : String) :
    toString Pointer.root = "" ∧ toString (⟨ts.push t⟩ : Pointer) = toString (⟨ts⟩ : Pointer) ++ "/" ++
      String.ofList (t.toList.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]) := sorry

/-- **What a pointer finds**, token by token, in a tree (RFC 6901, section 4). The empty pointer finds the whole value. A token
is an index in an array if it is the decimal digits of a number without a zero in front (so `-`, `01` or `1_0` find nothing), a
name in an object, and finds nothing in anything else. With the first conjunct, for the empty pointer, this says what
`atPointer?` gives for every pointer. -/
theorem JsonLib.Guarantee.pointer_step (j : Json) (ts : Array String) (t : String) :
    j.atPointer? ⟨#[]⟩ = some j ∧
    (j.atPointer? ⟨ts⟩ = none → j.atPointer? ⟨ts.push t⟩ = none) ∧
    ∀ v, j.atPointer? ⟨ts⟩ = some v →
      (∀ es, v = .arr es → (∀ i : Nat, t = toString i → j.atPointer? ⟨ts.push t⟩ = v.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → j.atPointer? ⟨ts.push t⟩ = none)) ∧
      (∀ ns vs, v = .obj ns vs → j.atPointer? ⟨ts.push t⟩ = v.get? t) ∧
      ((∀ es, v ≠ .arr es) → (∀ ns vs, v ≠ .obj ns vs) → j.atPointer? ⟨ts.push t⟩ = none) := sorry

/-- **What a pointer finds in a document**, token by token, as in a tree (`pointer_step`), with `kind`, `at?` and `get?` of the
node reached. An error on the way stays. And an error comes only from `get?` where a name is repeated under the option
`.keepAll`. -/
theorem JsonLib.Guarantee.pointer_node {d : Doc} (n : d.Node) (ts : Array String) (t : String) :
    (n.atPointer? ⟨#[]⟩ = .ok (some n) ∧
    (∀ e, n.atPointer? ⟨ts⟩ = .error e → n.atPointer? ⟨ts.push t⟩ = .error e) ∧
    (n.atPointer? ⟨ts⟩ = .ok none → n.atPointer? ⟨ts.push t⟩ = .ok none) ∧
    ∀ m, n.atPointer? ⟨ts⟩ = .ok (some m) →
      (m.kind = .array → (∀ i : Nat, t = toString i → n.atPointer? ⟨ts.push t⟩ = m.at? i) ∧
        ((∀ i : Nat, t ≠ toString i) → n.atPointer? ⟨ts.push t⟩ = .ok none)) ∧
      (m.kind = .object → n.atPointer? ⟨ts.push t⟩ = m.get? t) ∧
      (m.kind ≠ .array → m.kind ≠ .object → n.atPointer? ⟨ts.push t⟩ = .ok none)) ∧
    ∀ (p : Pointer) (e : d.Error), n.atPointer? p = .error e → d.options.repeatedNames = .keepAll := sorry

/-- **The pointer of a path finds what the path finds**, in a tree and in a document. So the place of an error
(`DecodeError.pointer`, made by `Pointer.ofPath` from its path) leads to the value of the error wherever its path does. -/
theorem JsonLib.Guarantee.pointer_path {path : Array PathSegment} :
    (∀ (j v : Json), j.find? path = some v → j.atPointer? (Pointer.ofPath path) = some v) ∧
    (∀ (d : Doc) (n m : d.Node), n.find? path = .ok (some m) → n.atPointer? (Pointer.ofPath path) = .ok (some m)) := sorry

/-! ### Against the specification of RFC 6901

The statements above describe pointers in the library's own terms. The four below compare them with the specification of
RFC 6901 in `json_spec/JsonSpec/Spec/Rfc6901.lean`: its grammar (`JsonPointer cs ts`: the text `cs` is a pointer whose
tokens, decoded, are `ts`) and its evaluation (`Rfc6901.Evaluates n c ts r`: in what a text says, `c`, the tokens `ts` refer
to `r`, a part of `c`, or nothing, or a name that is not unique, where `n` says what is done then). These rest on that
specification, which has to be read with them. -/

/-- **`Pointer.parse?` reads exactly the texts of the grammar of RFC 6901**, and gives their reference tokens, decoded (`~1`
as `/` and `~0` as `~`). It refuses every other text. -/
theorem JsonLib.Guarantee.pointer_parse_rfc (s : String) (p : Pointer) :
    (Pointer.parse? s = some p ↔ JsonPointer s.toList (p.tokens.toList.map String.toList)) ∧
    (Pointer.parse? s = none ↔ ¬ IsJsonPointer s.toList) := sorry

/-- **`toString` writes a text of the grammar of RFC 6901** whose reference tokens are those of the pointer. -/
theorem JsonLib.Guarantee.pointer_toString_rfc (p : Pointer) :
    JsonPointer (toString p).toList (p.tokens.toList.map String.toList) := sorry

/-- **In a tree, `atPointer?` evaluates a pointer as RFC 6901 says** (section 4), in the value of the tree: what it finds is
what the pointer refers to, and `none` means that the pointer refers to nothing. A tree has distinct names, so this holds
for every choice `n` for names that are not unique. -/
theorem JsonLib.Guarantee.pointer_tree_rfc (n : Rfc6901.NonUniqueNames) (j : Json) (p : Pointer) :
    Rfc6901.Evaluates n j.value.content (p.tokens.toList.map String.toList)
      (match j.atPointer? p with
        | some v => .value v.value.content
        | none => .nonexistent) := sorry

/-- **In a document, `atPointer?` evaluates a pointer as RFC 6901 says** (section 4), in what the node says: a node that it
finds says what the pointer refers to, `.ok none` means that the pointer refers to nothing, and an error that a name on the
way is not unique. Where a name is not unique, RFC 6901 says that evaluation fails: the library does so under the option
`keepAll`, and otherwise declares a choice, the first member under `keepFirst` and the last under `keepLast`. Under
`reject` a text with a repeated name is refused, so the choice of the last, which the statement names for it, is never
used. Names are compared as code points if lone surrogates are not replaced: replaced by U+FFFD, `"\uD800"` would be found
by the token `"\uFFFD"`, which the RFC says matches nothing. -/
theorem JsonLib.Guarantee.pointer_doc_rfc {d : Doc} {m : d.Node} {c : Content} (h : m.Says c)
    (hs : d.options.loneSurrogates ≠ .replace) (p : Pointer) :
    let n : Rfc6901.NonUniqueNames := match d.options.repeatedNames with
      | .keepFirst => .first
      | .keepAll => .fail
      | .keepLast | .reject => .last
    let ts := p.tokens.toList.map String.toList
    match m.atPointer? p with
    | .ok (some m') => ∃ c', m'.Says c' ∧ Rfc6901.Evaluates n c ts (.value c')
    | .ok none => Rfc6901.Evaluates n c ts .nonexistent
    | .error _ => Rfc6901.Evaluates n c ts .nonUnique := sorry

/-! ## Trees: accessors, JSON Merge Patch, and writing typed data with options -/

/-- **The accessors of a tree** return their part exactly for a value of their kind, and `kind` says which kind a value
is. -/
theorem JsonLib.Guarantee.tree_accessors (j : Json) :
    (∀ b, j.bool? = some b ↔ j = .bool b) ∧ (∀ s, j.str? = some s ↔ j = .str s) ∧
    (∀ es, j.elems? = some es ↔ j = .arr es) ∧
    (j.kind = .null ↔ j = .null) ∧ (j.kind = .bool ↔ ∃ b, j = .bool b) ∧ (j.kind = .number ↔ ∃ x, j = .num x) ∧
    (j.kind = .string ↔ ∃ s, j = .str s) ∧ (j.kind = .array ↔ ∃ es, j = .arr es) ∧
    (j.kind = .object ↔ ∃ ns vs, j = .obj ns vs) := sorry

/-- `int?` returns an integer exactly for a number that is this integer, and `nat?` likewise for a natural number, as for a
node with `integers := .whole` (`node_integer`): a tree does not say how its numbers are written. If `maxZeros` is given, the
number may have no more zeros at its end than it says, and in any case fewer than 2^32 (`exp`, the exponent of the number
written with a coefficient that has no zero at its end). -/
theorem JsonLib.Guarantee.tree_integer (j : Json) (z : Option Nat) :
    (∀ i : Int, j.int? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧
      (∀ k, z = some k → x.exp.toNat ≤ k) ∧ x.exp.toNat < 2 ^ 32) ∧
    ∀ i : Nat, j.nat? z = some i ↔ ∃ x, j = .num x ∧ x.decimal.toRat = i ∧
      (∀ k, z = some k → x.exp.toNat ≤ k) ∧ x.exp.toNat < 2 ^ 32 := sorry

/-- **JSON Merge Patch** (RFC 7396, section 2). A patch that is no object replaces the target. -/
theorem JsonLib.Guarantee.merge_patch_replace {target patch : Json} (h : ∀ ns vs, patch ≠ .obj ns vs) :
    target.mergePatch patch = patch := sorry

/-- A patch that is an object gives an object, member by member: a name that the patch does not have keeps the member of
the target, if the target is an object (`get?` is `none` for anything else); a member of the patch with the value `null`
removes the member of that name; any other member of the patch is merged into the member of the target of that name, or into
`null` where there is none. (Merging into `null` is merging into nothing: a patch that is no object replaces it, and one that
is an object starts from an empty object.) The order of the members is not said. -/
theorem JsonLib.Guarantee.merge_patch (target : Json) (ns : Names) (vs : Array Json) :
    (∃ ns' vs', target.mergePatch (.obj ns vs) = .obj ns' vs') ∧ ∀ k,
      (target.mergePatch (.obj ns vs)).get? k = match (Json.obj ns vs).get? k with
        | none => target.get? k
        | some v => if v.isNull then none else some (((target.get? k).getD .null).mergePatch v) := sorry

/-- **`mergePatch` is the function `MergePatch` of RFC 7396** (section 2), as `Rfc7396.mergePatch` in
`json_spec/JsonSpec/Spec/Rfc7396.lean` transcribes its pseudocode: the value of the result is exactly what the function gives
for the values of target and patch, the order of the members included. So it says more than `merge_patch`, which leaves the
order of the members unsaid. There is no condition: the names of a tree are distinct, so the cases that the RFC leaves
undefined never arise. -/
theorem JsonLib.Guarantee.merge_patch_rfc7396 (target patch : Json) :
    (target.mergePatch patch).value = Rfc7396.mergePatch (some target.value) patch.value := sorry

/-- `toJsonString` with options writes the tree that `toJson` gives, with these options. (With the default options it builds
no tree, `typed_write`.) -/
theorem JsonLib.Guarantee.typed_write_options {α : Type} [ToJson α] (x : α) (o : WriteOptions) :
    toJsonString x o = (toJson x).write o := sorry

/-! ## How this is checked

This file, `json_lib_verif/ChallengeLib.lean`, states the theorems without their proofs: `sorry` stands in their place,
and the documentation site shows the statements alone. The theorems are proved under the same names in
`JsonLibVerif/Guarantees.lean`. `lake comparator` checks that the package `json_lib_verif` proves exactly these
statements, with no axioms but the three standard ones, and has the kernel check the proofs again. To run it, on Linux
with `bubblewrap` installed: `bash json_lib_verif/scripts/check_library.sh`, from the root of the repository. The file
is not part of the package: `lake build` does not build it, and nothing in the package imports it.
-/

/-! ## What has to be trusted

A statement says no more than the words in it. Somebody has to read these definitions and
agree that they mean what their names say. (`scripts/check_trusted.lean` checks that none is missing in this list.)
First the specification, `json_spec/JsonSpec/Spec/`: what a JSON text is, what it says, and what `Parser.Conforms`,
`Parser.Enforces` and `Generator.Conforms` demand, and what a JSON Pointer is and refers to (`Spec/Rfc6901.lean`); for
floats also `JsonSpec/Related/Interoperability.lean`. Then, of this package (directory `JsonLibVerif/`):

* *The declarations* `Doc.declaration` and `Json.declaration` (`Conforms.lean`), with `ReadOptions.limit`
  (`Limit.lean`), `ReadOptions.treatment` (`Refuse.lean`) and `ReadOptions.policy` (`Tree.lean`). They say which choices
  a parser makes for which options. A parser conforms only to what it declares. `ReadOptions.AdmitsShort` (`Forced.lean`) is a
  hypothesis on the limits of the options.
* *Numbers*: `JsonNumber.decimal` (`Number.lean`), the number that a `JsonNumber` stands for, with `Internal.JsonNumber.signed` of the
  library. Every statement about a number of the library goes through it.
* *Strings*: `ReadOptions.text` (`Read.lean`), the string for code units, with lone surrogates replaced or refused.
  `Doc.stringOf` (`Strings.lean`) is the same for the options of a document, and `Doc.named` the values of the members
  with a name.
* *The views* `Json.value` (`Tree.lean`) and `Doc.view` (`Conforms.lean`), with `Doc.content?` (`Doc.lean`), what the
  root of a document says. They say what returned data mean. What a user gets from a document is said in the section
  "What a document returns". A tree can be looked at directly.
* *Nodes.* `Doc.Node.Says n c` (`Doc.lean`) is defined by the index of the document: the entry of the node `n` describes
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
* For the canonical form: `CanonicalText` (`Canonical.lean`), and `floatValue` (`Float.lean`); against RFC 8785, the
  definitions of `json_spec/JsonSpec/Spec/Rfc8785.lean` and `json_spec/JsonSpec/Spec/Binary64.lean`. `JsonNumber.ofFloat?` of the
  library, in `Doc.Error.IsTrue`, is described by the section on floats.
* *For the budget of zeros*: `Content.zeros` (`Budget.lean`), the zeros of all numbers of a content. `node_decode_within`
  says that `Doc.Node.zeros` of the library, which `typed_within` holds against the budget, is `Content.zeros` of what the node
  says, so the code of `Doc.Node.zeros`, which goes through the index, need not be read.
* *For integers in plain digits*: `PlainNumeral` (`Plain.lean`), the texts `-?(0|[1-9][0-9]*)` other than `-0`, and
  `Doc.Node.WrittenPlain`, that the node stands for such a text (`Doc.Node.TextIs`, with `Doc.Node.endOf` of the library and
  `Internal.pos`, `Describes.lean`, the number of bytes of a text). `Doc.PlainIntegers` (`Numbers.lean`): every number of a
  document whose value is whole is so written, not only those that are read as integers, or the option `integers` is `.whole`; a
  hypothesis where something has to be read. `ReadOptions.zerosAllowed`
  (`Numbers.lean`), with `Internal.JsonNumber.zeroBound` of the library: the zeros that `Ok` counts for `Int` and `Nat`.
  `Json.ZerosWithin` (`WrittenPlain.lean`), with `Json.AllNumbers` and `Internal.ZerosFit` (`WriteNumber.lean`): each number of a
  tree has at most so many zeros at its end, the condition under which the writer puts an integer in plain digits.
* *For typed data* `Means` (`Read.lean`, `TreeMap.lean`), with `MeansField`, `ReadOptions.member` and `ReadOptions.Only` (`Fields.lean`):
  which datum is right for which content. And `Ok` (`Lawful.lean`): which data come back when they are written and read.
  Both are defined for each type. Whoever writes an instance by hand can define them too weakly, and then the theorems
  say little.
* *The classes that the theorems on typed data assume*: `FromJsonSpec` (`Read.lean`), the reader of a type agrees with
  `Means` and with `absent`, which says what an absent field stands for; `FromJsonErrors` (`Kinds.lean`), its errors are
  true (`Doc.Error.Holds`) when it reads a value of a document (`Doc.IsValue`, `Locate.lean`); `LawfulJson`
  (`Lawful.lean`), data with `Ok` are read back from each text that has their value (`ReadOptions.Gives`). Each is
  stated by a second class with `Below` in its name (`FromJsonSpecBelow`, `FromJsonErrorsBelow`, `LawfulJsonBelow`),
  which bounds the size `Internal.Doc.Node.rest` of the node, for recursive types; `Doc.Decode` is the type of what a reader
  returns. They are hypotheses: they decide to which types a theorem applies. The library has instances for its types,
  `deriving` makes them for others, and `derived_instances` shows it for one.
* *For the layout of what is written*: `Json.layoutText` (`WriteLayout.lean`), with the definitions before it in that
  file: where `write` puts line breaks and spaces. It writes strings and names with `stringText` (`WriteText.lean`) and
  numbers with `numberText` (`WriteNumber.lean`), each with the definitions before it in its file that it uses, which
  use only Lean's core library (`Nat.toDigits`) and the specification (`utf16`). `float_sign` needs no definition of its
  own: `Float.toBits` is of Lean's core library.
* For pieces and lines: `join` (`Reader.lean`), `splitLines` and `Internal.Line.results` (`Lines.lean`), which uses
  `Line.result?` of the library (`JsonLib/Lines.lean`). For typed lines, `Internal.Line.decode` of the library, which is
  `Doc.decode?`. For reading in place, `Internal.sliceFits` (`JsonLib/FromJson.lean`), the options that allow it, and the reader
  from the text of an instance, `FromJson.fromText`, which need not be read: `slice_text` holds for every reader.
* For the size of the index: `Internal.Stack.depth`, `Internal.Indexed.entries` and `Internal.Indexed.depth`
  (`IndexSize.lean`), with `Internal.indexText` of the library (`JsonLib/Internal/Index.lean`), the indexer that
  `Doc.parseBytes` runs (`Doc.parseFrom`, `JsonLib/Doc.lean`).

Of the library itself the types are needed: the options (`Options.lean`), the errors (`Errors.lean`), the tree
(`Types.lean`), `JsonNumber` (`Number.lean`), and the byte order mark `Internal.bom` (`Doc.lean`). The functions that
read and write need not be read, though some of the definitions above use them: `Doc.Contains`, `Doc.Leads`,
`Doc.OverLimitAt`, `Doc.RefusedAt`, `Doc.Error.IsTrue` and `Doc.Node.Stands` speak of a document by means of the
accessors of its nodes, `elems?`, `allMembers?`, `units?`, `str?`, `num?`, `kind`, `start`, `source` and `position`. What these
return is stated in the section "What a document returns". For JSON Pointer, the type `Pointer` (`JsonLib/Pointer.lean`)
is a list of tokens; the statements say what its text is, relate `toString` and `Pointer.parse?` to each other, say what
`atPointer?` finds, token by token, and relate it to `find?`. The four statements that end in `_rfc` also rest on the
specification of RFC 6901, `json_spec/JsonSpec/Spec/Rfc6901.lean` (`JsonPointer`, `IsJsonPointer`, `Rfc6901.Evaluates`),
and on `Json.value` and `Doc.Node.Says` above. `merge_patch_rfc7396` rests on the specification of RFC 7396,
`json_spec/JsonSpec/Spec/Rfc7396.lean` (`Rfc7396.mergePatch`), and on `Json.value`.
-/
