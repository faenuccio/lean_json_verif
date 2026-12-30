/-
# A cursor: a value of a known shape, read in one pass

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice. Experimental.

A reader that knows the shape of what it reads, such as a record whose members come in a known order, can read it in one pass
over the text, without the index, and give up at anything else. Its caller then reads the text in the ordinary way
(`Doc.parseBytes` and a decoder), which gives the same value where the cursor gives one, and every error. The cursor is a
state machine over the text and a position, built from the steps of the readers from the text (`JsonLib.Internal.FromText`,
`JsonLib.Internal.FromFields`):

* structure: `openObj`, `key` (the next member has this name, without escapes; after `{` if `first`, else after `,`),
  `closeObj`, `keyAt` (the name of the next member, without escapes, for the caller to compare), `ends` (the rest of a line
  is white space). A name that needs no escape (`plainName`) is compared byte for byte with the text, quote included, with
  no call of `stringEnd` (`rawNameFrom`, `rawStringFrom`): that is where most of the time of a member goes;
* values (`TextReader`s): `natAt` and `intAt` (an integer written as digits, with no fraction or exponent), `stringFromText`,
  `boolFromText`, `stringIs` (a string equal to a given one, without escapes), `natsAt` (an array of `natAt`),
  `arrayFromText` for other elements, `skipAt` (any value);
* the composition in continuation-passing style: `obj`, `field`, `optField`, `close`; `line` runs a reader on the part of a
  text from `start` to `stop`.

Positions are `USize`; a step that gives a position gives 0 where it gives up (no step that succeeds ends at 0). A value
comes with the position after it in a `TextResult`.

What the cursor checks is what the index checks for the bytes that it reads: the strings by `stringEnd` and `scanned?`
(UTF-8, escapes, control characters, and lone surrogates under the options), the numbers by the grammar of JSON, white space,
and `true` and `false`. It gives up where the options ask for more than it checks (`fits`): limits, a byte order mark to skip,
a refused lone surrogate or repeated name. A repeated name never reaches the caller: the names that a reader expects in one
object must be distinct, and each is expected at most once, so an object with a repeated name has a member that is not the one
expected. Names with escapes make it give up too.

The proof planned for it: where the cursor reads the whole text (`line` from 0 to the end) with `fits`, `Doc.parseBytes` gives
a document in which the decoder gives the same value. The steps are those of `FromText` and `FromFields`, whose laws
(`TextLaw`, `nameAt_spec`, `close_next`, `natFromText_law`, `stringFromText_law`, `arrayFromText_law`) relate them to the
indexer `go`; `parseBytes_of_text` then gives the document. A reader built here obeys a `TextLaw` against the decoder that reads
the same members in the same order. What is new: `natAt` and `intAt` are `natFromText` and `intFromText` restricted to digits
(the same value, by `natWord_spec`); `rawNameFrom` is `nameFrom` for a `plainName`; and `line` on a part of a larger text needs
that a reader that ends at `e` has looked at no byte from `e` on (as a reader of an object, which ends with its `}`, has not),
so that it reads the part as it reads a copy of it.
-/
module

public import JsonLib.Internal.FromFields

@[expose] public section

-- Not part of the interface, so the names need no docstring.
set_option linter.missingDocs false

namespace JsonLib.Internal.Cursor

/-- The options and texts for which the cursor is tried: no limits, nothing refused that it does not check, no byte order mark
to skip, positions in a `USize`. -/
def fits (o : ReadOptions) (a : ByteArray) : Bool :=
  o.limits == {} && o.loneSurrogates != .reject && o.repeatedNames != .reject && !o.skipBom && decide (a.size < USize.size)

/-! ## Structure -/

/-- After `i` a `{`: the position after it; 0 if not. -/
@[inline] def openObj (a : @& ByteArray) (i : USize) : USize :=
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x7B then j + 1 else 0
  else 0

/-- Every byte of `s` stands for itself in a string (`isPlain`: ASCII, and no control character, `"` or `\`): the text
`"s"` is a string without escapes, and it is `s`; `plainEnd` runs over it to the quote. -/
def plainName (s : @& String) : Bool := s.toUTF8.data.all isPlain

/-- After the quote at `q`, the bytes of `s`, a quote, and a colon: the position after the colon; 0 if not. For a `plainName`
this is `nameFrom`, with no call of `stringEnd`: the quote ends the string, and the bytes between are those of `s`, valid
UTF-8 without escapes. -/
@[inline] def rawNameFrom (a : @& ByteArray) (q : USize) (s : @& String) : USize :=
  let k := q + 1 + s.utf8ByteSize.toUSize
  if h : q < k ∧ k < a.usize then
    if a.uget k (lt_size h.2) = 0x22 ∧ equalFrom a (q + 1) s 0 then
      let c := skipWs a (k + 1)
      if hc : c < a.usize then
        if a.uget c (lt_size hc) = 0x3A then c + 1 else 0
      else 0
    else 0
  else 0

/-- The next member has the name `s`, without escapes: the position of its value; 0 if not. After the `{` if `first`, else
after a value, so that a `,` comes first. A `plainName` is compared byte for byte (`rawNameFrom`); any other name as
`nameAt` compares it. -/
@[inline] def key (a : @& ByteArray) (cur : USize) (first : Bool) (s : @& String) : USize :=
  if plainName s then
    let j := skipWs a cur
    if h : j < a.usize then
      if first || a.uget j (lt_size h) == 0x2C then
        let q := if first then j else skipWs a (j + 1)
        if hq : q < a.usize then
          if a.uget q (lt_size hq) = 0x22 then rawNameFrom a q s else 0
        else 0
      else 0
    else 0
  else nameAt a cur first s

/-- The object ends after `cur`: the position after the `}`; 0 if not. -/
@[inline] def closeObj (a : @& ByteArray) (cur : USize) : USize := closeAt a cur

/-- The name of a member, without escapes: its bytes from `start` to before `stop`, and the position of its value, 0 if there
is no such name. -/
structure Name where
  start : USize
  stop : USize
  value : USize

/-- No name. -/
@[inline] def Name.none : Name := ⟨0, 0, 0⟩

/-- The name is `s`. -/
@[inline] def Name.is (a : @& ByteArray) (n : Name) (s : @& String) : Bool :=
  (n.stop - n.start).toNat == s.utf8ByteSize && equalFrom a n.start s 0

/-- The first byte of the name, 0 if it is empty. -/
@[inline] def Name.head (a : @& ByteArray) (n : Name) : UInt8 :=
  if n.start < n.stop then a.get! n.start.toNat else 0

/-- The length of the name in bytes. -/
@[inline] def Name.length (n : Name) : USize := n.stop - n.start

/-- The name of the next member, without escapes, after the `{` if `first`, else after a value (a `,` first); `Name.none` if
there is none. -/
@[inline] def keyAt (a : @& ByteArray) (cur : USize) (first : Bool) : Name :=
  let j := skipWs a cur
  if h : j < a.usize then
    if first || a.uget j (lt_size h) == 0x2C then
      let i := if first then j else j + 1
      let q := skipWs a i
      if hq : q < a.usize then
        if a.uget q (lt_size hq) = 0x22 then
          let v := stringEnd a (q + 1) false
          let e := (v / 2).toUSize
          if i < e ∧ v % 2 = 0 then
            let c := skipWs a e
            if hc : c < a.usize then
              if a.uget c (lt_size hc) = 0x3A then ⟨q + 1, e - 1, c + 1⟩ else .none
            else .none
          else .none
        else .none
      else .none
    else .none
  else .none

/-- The rest of a line, from `e` to `stop`, is white space, and `e` is not after `stop`. -/
@[inline] def ends (a : @& ByteArray) (e stop : USize) : Bool := e ≤ stop && stop ≤ skipWs a e

/-! ## Values -/

/-- The digits from `j`, where `b`, the byte at `j`, is a digit: the end of the integer; 0 if it has a fraction or an
exponent. A leading 0 ends the integer; the byte after it is then not a `,`, `]` or `}`, and the caller gives up. -/
@[inline] def plainEnd? (a : @& ByteArray) (j : USize) (b : UInt8) : USize :=
  let d := if b = 0x30 then j + 1 else digitsEnd a (j + 1)
  if h : d < a.usize then
    let c := a.uget d (lt_size h)
    if c = 0x2E ∨ c = 0x65 ∨ c = 0x45 then 0 else d
  else d

/-- A natural number written as digits, without a sign, fraction or exponent, as `Doc.Node.nat?` reads it. -/
@[inline] def natAt : TextReader Nat := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    if isDigit b then
      let e := plainEnd? a j b
      if i < e then natWord o a j e else .fail
    else .fail
  else .fail

/-- An integer written as digits after an optional `-`, without a fraction or exponent, as `Doc.Node.int?` reads it. -/
@[inline] def intAt : TextReader Int := fun o a i =>
  let j := skipWs a i
  if h : j < a.usize then
    let b := a.uget j (lt_size h)
    let k := if b = 0x2D then j + 1 else j
    if h' : k < a.usize then
      let c := a.uget k (lt_size h')
      if isDigit c then
        let e := plainEnd? a k c
        if i < e then intWord o a j e else .fail
      else .fail
    else .fail
  else .fail

/-- After the quote at `j`, the bytes of `s` and a quote: the position after it; 0 if not. For a `plainName` this is the
string `s` without escapes. -/
@[inline] def rawStringFrom (a : @& ByteArray) (j : USize) (s : @& String) : USize :=
  let k := j + 1 + s.utf8ByteSize.toUSize
  if h : j < k ∧ k < a.usize then
    if a.uget k (lt_size h.2) = 0x22 ∧ equalFrom a (j + 1) s 0 then k + 1 else 0
  else 0

/-- After `i` the string `s`, without escapes: the position after it; 0 if not. A `plainName` is compared byte for byte. -/
@[inline] def stringIs (a : @& ByteArray) (i : USize) (s : @& String) : USize :=
  let j := skipWs a i
  if h : j < a.usize then
    if a.uget j (lt_size h) = 0x22 then
      if plainName s then rawStringFrom a j s
      else
        let v := stringEnd a (j + 1) false
        let e := (v / 2).toUSize
        if i < e ∧ textIs a j v s then e else 0
    else 0
  else 0

/-- The byte after white space from `i`; 0 at the end of the text. -/
@[inline] def peek (a : @& ByteArray) (i : USize) : UInt8 :=
  let j := skipWs a i
  if h : j < a.usize then a.uget j (lt_size h) else 0

/-- An array of natural numbers (`natAt`), as a list. -/
@[inline] def natsAt : TextReader (List Nat) := (arrayFromText natAt).map Array.toList

/-- An array whose elements `f` reads, as a list. -/
@[inline] def listAt {α : Type} (f : TextReader α) : TextReader (List α) := (arrayFromText f).map Array.toList

/-- After `i` any value, of at most 1,023 arrays and objects inside each other: the position after it; 0 if there is none. -/
@[inline] def skipAt (a : @& ByteArray) (i : USize) : USize := skipFrom a (2 * a.size + 2) 1023 .value i

/-! ## Composition -/

/-- After `i` a `{`; then `k` at the position after it. -/
@[inline] def obj {β : Type} (a : @& ByteArray) (i : USize) (k : USize → TextResult β) : TextResult β :=
  let p := openObj a i
  if p = 0 then .fail else k p

/-- The member `s` next (after the `{` if `first`), with its value read by `r`; then `k` with the value and the position
after it. -/
@[inline] def field {α β : Type} (r : TextReader α) (o : ReadOptions) (a : @& ByteArray) (cur : USize) (first : Bool)
    (s : @& String) (k : α → USize → TextResult β) : TextResult β :=
  let p := key a cur first s
  if p = 0 then .fail
  else match r o a p with
    | .ok x e => k x e
    | .fail => .fail

/-- `field` for a member that may be absent: `k` with `none`, `cur` and `first` if the next member is not `s`; otherwise with
its value, the position after it, and `false`. -/
@[inline] def optField {α β : Type} (r : TextReader α) (o : ReadOptions) (a : @& ByteArray) (cur : USize) (first : Bool)
    (s : @& String) (k : Option α → USize → Bool → TextResult β) : TextResult β :=
  let p := key a cur first s
  if p = 0 then k none cur first
  else match r o a p with
    | .ok x e => k (some x) e false
    | .fail => .fail

/-- The object ends after `cur`, with the result `x`. -/
@[inline] def close {β : Type} (a : @& ByteArray) (cur : USize) (x : β) : TextResult β :=
  let e := closeObj a cur
  if e = 0 then .fail else .ok x e

/-- The reader `r` on the line from `start` to `stop`: its value if it reads one value there, followed only by white space.
`stop` is the position of the newline, or the end of the text. -/
@[inline] def line {α : Type} (r : TextReader α) (o : ReadOptions) (a : @& ByteArray) (start stop : USize) : Option α :=
  match r o a start with
  | .ok x e => if ends a e stop then some x else none
  | .fail => none

end JsonLib.Internal.Cursor
