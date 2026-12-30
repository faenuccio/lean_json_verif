/-
# JSON Pointer (RFC 6901)

A pointer such as `/servers/2/port` names a value in a document: each reference token, between the signs `/`, is the name of a
member in an object and the index of an element in an array. Whether `2` is a name or an index depends on the value it is
applied to, so a pointer is a list of strings, not a path (`Array PathSegment`). In a token, `~0` stands for `~` and `~1` for
`/`.

`Pointer.parse?` reads a pointer, `toString` writes one, and `Pointer.ofPath` turns a path into a pointer, so that the place of
an error can be given to programs that expect pointers (`DecodeError.pointer`). A pointer in a URI fragment (`#/a/b`, RFC 6901,
section 6) is not read: the fragment has to be decoded first. `Json.atPointer?` and `Doc.Node.atPointer?` find
what a pointer points to. That parsing and writing are inverse, and that a pointer made from a path finds what `find?` finds, is
proved in `JsonLibVerif/Pointer.lean`. That they agree with the specification of RFC 6901 (`json_spec/JsonSpec/Spec/Rfc6901.lean`)
is proved in `JsonLibVerif/PointerSpec.lean`, with two deviations: under `keepFirst` or `keepLast` a repeated name finds the
member that is kept, where the RFC says that evaluation fails (`keepAll` gives an error); and under
`loneSurrogates := .replace` a name with a lone surrogate, read as U+FFFD, can be found by a pointer that by the RFC matches
nothing.
-/
module

public import JsonLib.Edit
public import JsonLib.Doc
public import JsonLib.FromJson

@[expose] public section

namespace JsonLib

/-- A JSON Pointer (RFC 6901): its reference tokens, with `~0` and `~1` decoded. No token is the empty pointer, which points to
the whole document. -/
structure Pointer where
  /-- the reference tokens, from the root -/
  tokens : Array String
  deriving DecidableEq, Repr, Inhabited

namespace Internal

set_option linter.missingDocs false

/-- A token as it is written: `~` as `~0`, `/` as `~1`. -/
def escapeToken : List Char → List Char
  | [] => []
  | c :: cs => if c = '~' then '~' :: '0' :: escapeToken cs else if c = '/' then '~' :: '1' :: escapeToken cs else c :: escapeToken cs

/-- A token as it is meant; `none` if a `~` is followed by neither `0` nor `1`. -/
def unescapeToken : List Char → Option (List Char)
  | [] => some []
  | [c] => if c = '~' then none else some [c]
  | c :: c' :: cs =>
    if c = '~' then
      if c' = '0' then (unescapeToken cs).map ('~' :: ·)
      else if c' = '1' then (unescapeToken cs).map ('/' :: ·)
      else none
    else (unescapeToken (c' :: cs)).map (c :: ·)

/-- The parts between the signs `/`; there is always one. -/
def splitTokens : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '/' then [] :: splitTokens cs
    else match splitTokens cs with
      | [] => [[c]]
      | t :: ts => (c :: t) :: ts

/-- The characters of a pointer: `/` and the escaped token, for each token. -/
def pointerChars (tokens : List String) : List Char :=
  tokens.flatMap fun t => '/' :: escapeToken t.toList

/-- The value of decimal digits. The two halves are converted apart, so that the time grows little more than linearly with
the number of digits; one digit after the other, it would grow with its square, and a pointer comes from anybody. -/
def digitsValue (l : List Char) : Nat :=
  if l.length ≤ 64 then Nat.ofDigitChars 10 l 0
  else
    let k := l.length / 2
    digitsValue (l.take k) * 10 ^ (l.length - k) + digitsValue (l.drop k)
termination_by l.length
decreasing_by all_goals simp only [List.length_take, List.length_drop]; omega

/-- The index that a token stands for in an array: its digits, without a `0` in front (only `0` itself may begin with it).
`-`, which RFC 6901 gives for the element after the last, and anything else is `none`. -/
def pointerIndex? (t : String) : Option Nat :=
  if isNumeral t then some (digitsValue t.toList) else none

end Internal

open Internal

namespace Pointer

/-- The empty pointer, which points to the whole document; its text is empty. -/
def root : Pointer := ⟨#[]⟩

/-- The text of the pointer, such as `/a~1b/0`. -/
instance : ToString Pointer := ⟨fun p => String.ofList (pointerChars p.tokens.toList)⟩

/-- The pointer of a text; `none` if it does not begin with `/` (the empty text is the empty pointer), or a `~` in it is followed
by neither `0` nor `1`. -/
def parse? (s : String) : Option Pointer :=
  match s.toList with
  | [] => some ⟨#[]⟩
  | c :: cs =>
    if c = '/' then ((splitTokens cs).mapM unescapeToken).map fun ts => ⟨(ts.map String.ofList).toArray⟩
    else none

/-- The pointer to the place that a path leads to: a name is its token, an index its digits. -/
def ofPath (path : Array PathSegment) : Pointer :=
  ⟨path.map fun
    | .name k => k
    | .index i => toString i⟩

end Pointer

/-- The place of the error as a JSON Pointer, such as `/servers/2/port`. -/
def DecodeError.pointer (e : DecodeError) : Pointer := .ofPath e.path

/-- One token in a tree: an index in an array, a name in an object, and nothing in anything else. -/
def Internal.treeStep (j : Json) (t : String) : Option Json :=
  match j with
  | .arr _ => (pointerIndex? t).bind j.at?
  | .obj .. => j.get? t
  | _ => none

namespace Json

/-- What the pointer points to; `none` if there is nothing. -/
def atPointer? (j : Json) (p : Pointer) : Option Json :=
  p.tokens.foldl (fun j? t => j?.bind (treeStep · t)) (some j)

end Json

/-- One token in a document: an index in an array, a name in an object (an error only for a repeated name under `keepAll`),
and nothing in anything else. -/
def Internal.nodeStep {d : Doc} (n : d.Node) (t : String) : Except d.Error (Option d.Node) :=
  if n.code = kArray then
    match pointerIndex? t with
    | some i => n.at? i
    | none => .ok none
  else if n.code = kObject then n.get? t
  else .ok none

namespace Doc.Node

variable {d : Doc}

/-- What the pointer points to; `none` if there is nothing. It is an error only where a name is repeated under the option
`keepAll`, where RFC 6901 says that evaluation fails; under `keepFirst` and `keepLast` the member that is kept is found. With
`loneSurrogates := .replace` names are compared after the replacement by U+FFFD, not as code points as the RFC says. From the
root, `d.root.atPointer? p`, the pointer is followed from the whole document. -/
def atPointer? (n : d.Node) (p : Pointer) : Except d.Error (Option d.Node) :=
  p.tokens.foldlM (init := some n) fun
    | none, _ => .ok none
    | some m, t => nodeStep m t

end Doc.Node

end JsonLib
