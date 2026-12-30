/-
A server around `JsonLib` and the reference checker `JsonSpec.evaluateBytes`, for the Python tests in `tests/`.

One request per line on the standard input, one reply per line on the standard output. Texts are in hexadecimal, so that
any bytes pass through. The commands, with the options `O` (see `options`) and places `C` where a text is cut (`1,5,5`):

  read O <hex> C        what the text gives: as a document, from its pieces, from a stream, as a tree;
                        separated by `|`
  write O <hex> L A     the tree of the text as it is written with the layout `L` (`-` or a width) and `A` (1: ASCII only), as it is
                        written canonically, and 1 if the tests of `writeAll` hold
  array O T E M <hex> C one array read element by element (`T`: `-` for the text, or the name of a member in hexadecimal; `E` and
                        `M`: `maxElementBytes` and `maxOtherBytes`, or `-`): `ArrayReader.read` of the whole text, of its pieces,
                        `foldArray` on a stream, a reference that reads the whole text with `Doc.parseBytes`, and `same`, `-` or
                        what differs when `foldArray` stops after the first element (it gives the first element of the whole
                        text where that is accepted, and the same in pieces, on the shortest prefix where it stops, which ends
                        at the last byte of the element or the byte after a number, and on that prefix followed by a byte that
                        is not JSON; `-`: it stops on no prefix); separated by `|`
  lines O <hex> C       JSON Lines: the results of `LineReader.read`, those of `Doc.foldLines` line by line and in
                     blocks, and those of `Doc.foldLinesOfFile`
  equal O <hex> <hex>   1 or 0: whether two trees are equal, and whether their hashes are
  float <bits>          the number that is made of a float, and the bits of the float that this number gives
  check <hex> P         the value of the text under a policy, by `JsonSpec.evaluateBytes`, or `-`

How documents, trees and errors are shown is described at `showNode`, `showTree` and `showError`; `tests/model.py` computes
the same strings without this library.
-/
import JsonLib
import JsonSpec.Checker.Bytes

open JsonLib

/-! ## Hexadecimal -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '?'

def pushHex (out : String) (b : UInt8) : String := (out.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))

def hexBytes (b : ByteArray) : String := b.foldl pushHex ""

def hex (s : String) : String := hexBytes s.toUTF8

def hexUnit (u : UInt16) : String := pushHex (pushHex "" (u.toNat / 256).toUInt8) (u.toNat % 256).toUInt8

def digit? (b : UInt8) : Option UInt8 :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30) else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x57) else none

partial def unhex (s : ByteArray) (i : Nat := 0) (out : ByteArray := .empty) : Option ByteArray :=
  if i + 1 < s.size then do unhex s (i + 2) (out.push ((← digit? (s.get! i)) * 16 + (← digit? (s.get! (i + 1)))))
  else if i = s.size then some out else none

/-! ## What is shown -/

/-- Kind, then offset, line and column. -/
def showParseError (e : ParseError) : String :=
  let kind := match e.kind with
    | .unexpected x found => s!"X{x.ctorIdx}:{match found with | some b => pushHex "" b | none => "-"}"
    | .controlCharacter b => s!"C{pushHex "" b}"
    | .invalidUtf8 => "U"
    | .overLimit l n => s!"L{l.ctorIdx}:{n}"
    | .repeatedName s => s!"R{hex s}"
    | .loneSurrogate u => s!"S{hexUnit u}"
  s!"E{kind}@{e.pos.offset}:{e.pos.line}:{e.pos.column}"

/-- The number, then: `F` the bits of the nearest float, and what it is as UInt8, Int8, UInt64 and Int64. -/
def showNumber (x : JsonNumber) : String :=
  let opt {α : Type} [ToString α] : Option α → String | some a => toString a | none => "r"
  s!"n{if x.neg then "-" else ""}{x.coeff}e{x.exp};F{x.toFloat.toBits};{opt x.toUInt8?};{opt x.toInt8?};{opt x.toUInt64?};\
    {opt x.toInt64?}"

inductive Part (α : Type) where
  | node (n : α)
  | text (s : String)

/-- `d`: what stands at a node, with its position. A number also as `Int` and `Nat`, unless there is no limit `maxZeros` and it has many
zeros; `r`: not of this type, `z`: too many zeros. A string by its code units, then as a `String`, if it is one. Before the value
of a member stands its name, and the offset of what `get?` gives for this name, `-` for an error. Only for short texts: the position
of each node and `get?`. This is a loop, so that depth needs no stack. -/
partial def showNode (d : Doc) (short : Bool) (todo : List (Part d.Node)) (out : String) : String :=
  match todo with
  | [] => out
  | .text s :: todo => showNode d short todo (out ++ s)
  | .node n :: todo =>
    let out := if short then let p := n.position; out ++ s!" {p.offset}:{p.line}:{p.column}" else out.push ' '
    let string (n : d.Node) : String :=
      let units := match n.units? with | .ok us => us.foldl (fun s u => s ++ hexUnit u) "s" | .error _ => "?"
      units ++ match n.str? with | .ok s => "=" ++ hex s | .error ⟨_, k⟩ => if k = .loneSurrogate then "!" else "?"
    match n.kind with
    | .null => showNode d short todo (out ++ if n.isNull then "z" else "?")
    | .bool => showNode d short todo (out ++ match n.bool? with | .ok true => "t" | .ok false => "f" | .error _ => "?")
    | .string => showNode d short todo (out ++ string n)
    | .number =>
      let conv (r : Except d.Error String) : String := match r with
        | .ok s => s | .error ⟨_, .outOfRange _⟩ => "r" | .error ⟨_, .tooManyZeros _⟩ => "z" | .error _ => "?"
      let s := match n.num? with
        | .error _ => "?"
        | .ok x => showNumber x ++
          if d.options.maxZeros.isNone && 400 < x.exp then "" else s!";{conv (n.int?.map toString)};{conv (n.nat?.map toString)}"
      showNode d short todo (out ++ s)
    | .array => match n.elems? with
      | .ok ns => showNode d short (ns.foldr (.node · :: ·) (.text "]" :: todo)) (out ++ "[")
      | .error _ => out ++ "?"
    | .object => match n.allMembers? with
      | .ok ms =>
        let get (k : d.Node) : String := match k.str? with
          | .error _ => ""
          | .ok s => match n.get? s with
            | .ok (some v) => s!":{v.position.offset}" | .ok none => ":?" | .error ⟨_, .repeatedName _⟩ => ":-" | .error _ => ":!"
        let name (k : d.Node) : String :=
          if short then let p := k.position; s!" {p.offset}:{p.line}:{p.column}{string k}{get k}" else " " ++ string k
        showNode d short (ms.foldr (fun (k, v) r => .text (name k) :: .node v :: r) (.text "}" :: todo)) (out ++ "{")
      | .error _ => out ++ "?"

def showDoc (short : Bool) : Except ParseError Doc → String
  | .ok d => showNode d short [.node d.root] ""
  | .error e => showParseError e

/-- As `showNode`, without positions; the members in their order. -/
partial def showJson (todo : List (Part Json)) (out : String) : String :=
  match todo with
  | [] => out
  | .text s :: todo => showJson todo (out ++ s)
  | .node j :: todo =>
    let out := out.push ' '
    match j with
    | .null => showJson todo (out ++ "z")
    | .bool b => showJson todo (out ++ if b then "t" else "f")
    | .number neg c x _ => showJson todo (out ++ s!"n{if neg then "-" else ""}{c}e{x}")
    | .str s => showJson todo (out ++ "s" ++ hex s)
    | .arr es => showJson (es.foldr (.node · :: ·) (.text "]" :: todo)) (out ++ "[")
    | .obj .. => showJson (j.members.foldr (fun (k, v) r => .text (" s" ++ hex k) :: .node v :: r) (.text "}" :: todo)) (out ++ "{")

def showTree : Except ParseError Json → String
  | .ok j => showJson [.node j] ""
  | .error e => showParseError e

/-- As `showJson`. -/
partial def showValue (todo : List (Part JsonSpec.Value)) (out : String) : String :=
  match todo with
  | [] => out
  | .text s :: todo => showValue todo (out ++ s)
  | .node v :: todo =>
    let out := out.push ' '
    match v with
    | .null => showValue todo (out ++ "z")
    | .bool b => showValue todo (out ++ if b then "t" else "f")
    | .number x => showValue todo (out ++ s!"n{x.coefficient}e{x.exponent}")
    | .string s => showValue todo (out ++ "s" ++ hex (String.ofList s))
    | .array es => showValue (es.foldr (.node · :: ·) (.text "]" :: todo)) (out ++ "[")
    | .object ms =>
      showValue (ms.foldr (fun (k, v) r => .text (" s" ++ hex (String.ofList k)) :: .node v :: r) (.text "}" :: todo)) (out ++ "{")

def showPath (path : Array PathSegment) : String :=
  path.foldl (init := "P") fun s p => s ++ match p with | .name k => s!".{hex k}" | .index i => s!"/{i}"

/-! ## Streams -/

/-- A stream that gives the pieces one after the other, and what is written to it. An empty piece would be its end. -/
def streamOf (pieces : List ByteArray) : IO (IO.FS.Stream × IO.Ref String) := do
  let left ← IO.mkRef (pieces.filter (!·.isEmpty))
  let written ← IO.mkRef ""
  return ({ flush := return, getLine := return "", write := fun _ => return, isTty := return false,
            putStr := fun s => written.modify (· ++ s),
            read := fun n => do match ← left.get with
              | [] => return .empty
              | p :: ps =>
                let n := min n.toNat p.size
                left.set (if n = p.size then ps else p.extract n p.size :: ps)
                return p.extract 0 n }, written)

/-! ## One array, element by element -/

def showStream : Except StreamError (Array Json × Array (String × Json)) → String
  | .ok (xs, os) => showJson [.node (.arr xs)] "" ++ ";" ++ os.foldl (fun s (k, v) => s ++ " s" ++ hex k ++ showJson [.node v] "") ""
  | .error e => s!"E {repr e}".replace "\n" " "

def showStop : Except StreamError (StreamEnd (Array Json)) → String
  | .ok (.stopped ys n) => s!"S{n}" ++ showStream (.ok (ys, #[]))
  | .ok (.complete ys n os) => s!"C{n}" ++ showStream (.ok (ys, os))
  | .error e => showStream (.error e)

/-- `foldArray` with a callback that stops after the first element. -/
def stopRaw (pieces : List ByteArray) (o : StreamOptions) : IO (Except StreamError (StreamEnd (Array Json))) := do
  let (stream, _) ← streamOf pieces
  foldArray Json stream (fun xs x => return .done (xs.push x)) #[] o (blockSize := 7)

def stopAfterFirst (pieces : List ByteArray) (o : StreamOptions) : IO String :=
  return showStop (← stopRaw pieces o)

/-- Whether the first `n` bytes of `a` end at the end of the first element of the array that is open at depth `level`: they end
outside strings, just `level` arrays and objects are open, and there is no comma at that depth since the array was opened. -/
def firstElementEnds (a : ByteArray) (level n : Nat) : Bool := Id.run do
  let mut depth := 0
  let mut str := false
  let mut esc := false
  let mut comma := false
  for i in [0:min n a.size] do
    let b := a[i]!
    if str then
      if esc then esc := false
      else if b == 0x5C then esc := true
      else if b == 0x22 then str := false
    else if b == 0x22 then str := true
    else if b == 0x5B || b == 0x7B then
      depth := depth + 1
      if depth == level then comma := false
    else if b == 0x5D || b == 0x7D then depth := depth - 1
    else if b == 0x2C && depth == level then comma := true
  return !str && depth == level && !comma

/-- Whether the first `p` bytes of `a`, where `foldArray` stopped with `r`, end where the contract says: at the last byte of the
first element, or, for a number, at the byte after it. The element's last byte must also end the first element of the array, which
is open at depth `level` (`firstElementEnds`): a closing bracket after an element that is an array, as in `[[1]]`, does not pass
for its last byte, nor does the end of a later element. -/
def endsRight (a : ByteArray) (level p : Nat) (r : Except StreamError (StreamEnd (Array Json))) : Bool :=
  let digit (i : Nat) := match a[i]? with | some b => 0x30 ≤ b && b ≤ 0x39 | none => false
  match r with
  | .ok (.stopped ys _) => match ys[0]? with
    | some x =>
      let last (b : UInt8) := 1 ≤ p && a[p - 1]? == some b && firstElementEnds a level p
      match x with
      | .number .. => 2 ≤ p && digit (p - 2) && !digit (p - 1) && firstElementEnds a level (p - 1)
      | .str _ => last 0x22
      | .arr _ => last 0x5D
      | .obj .. => last 0x7D
      | .bool _ => last 0x65
      | .null => last 0x6C
    | none => false
  | _ => false

/-- The length of the shortest prefix of `a`, between `lo` and `hi`, on which `foldArray` stops, given that it stops on the one
of length `hi`. Stopping reads a prefix only, so it stops on every longer prefix too. -/
def shortestStop (a : ByteArray) (o : StreamOptions) (lo hi : Nat) : IO Nat := do
  if lo < hi then
    let mid := (lo + hi) / 2
    if (← stopAfterFirst [a.extract 0 mid] o).startsWith "S" then shortestStop a o lo mid else shortestStop a o (mid + 1) hi
  else return hi
termination_by hi - lo

/-- What the whole text says: the elements of the array, and the other members as `repeatedNames` keeps them. Only
whether it refuses is compared, not which refusal it gives. A copy of `JsonLib.ExampleArrayStream.reference`; change both
together. -/
def reference (a : ByteArray) (o : StreamOptions) : Except StreamError (Array Json × Array (String × Json)) :=
  match Doc.parseBytes a o.read with
  | .error e => match e.kind, o.target with
    | .repeatedName n, .member t => if n == t then .error (.repeatedMember t e.pos) else .error (.parse e)
    | _, _ => .error (.parse e)
  | .ok d =>
    let toJ (n : d.Node) : Except StreamError Json :=
      match FromJson.read (α := Json) n with
      | .ok j => .ok j
      | .error e => .error (.decode e.locate)
    let elemsOf (n : d.Node) : Except StreamError (Array Json) :=
      match n.elems? with
      | .ok ns => ns.mapM toJ
      | .error _ => .error (.notArray n.position)
    let r := d.root
    match o.target with
    | .root => if r.kind ≠ .array then .error (.notArray r.position) else (elemsOf r).map (·, #[])
    | .member t =>
      if r.kind ≠ .object then .error (.notObject r.position) else
      match r.allMembers? with
      | .error _ => .error (.notObject r.position)
      | .ok ms => do
        let hits := ms.filter fun (k, _) => k.isString t
        if h : 1 < hits.size then throw (.repeatedMember t hits[1].1.position)
        let some (_, v) := hits[0]? | throw (.missingMember t)
        if v.kind ≠ .array then throw (.notArray v.position)
        let xs ← elemsOf v
        let mut others := #[]
        for (k, v) in ms do
          if !(k.isString t) then
            let name ← match k.str? with
              | .ok n => pure n
              | .error e => throw (.decode e.locate)
            others := others.push (name, ← toJ v)
        let keep (i : Nat) : Bool := match o.read.repeatedNames with
          | .keepFirst => !(others.extract 0 i).any (·.1 == others[i]!.1)
          | .keepLast => !(others.extract (i + 1) others.size).any (·.1 == others[i]!.1)
          | _ => true
        return (xs, (List.range others.size).toArray.filterMap fun i => if keep i then some others[i]! else none)

/-! ## Requests -/

/-- `repeatedNames,loneSurrogates,maxBytes,maxDepth,maxDigits,maxStringLength,skipBom,maxZeros`: for the first two the place of the
constructor, for limits a number or `-`. -/
def options (s : String) : Option ReadOptions := do
  let [r, l, b, d, g, t, m, z] := s.splitOn "," | none
  let limit (s : String) : Option Nat := if s == "-" then none else s.toNat?
  return { repeatedNames := ← [.reject, .keepFirst, .keepLast, .keepAll][← r.toNat?]?
           loneSurrogates := ← [.onAccess, .reject, .replace][← l.toNat?]?
           limits := { maxBytes := limit b, maxDepth := limit d, maxDigits := limit g, maxStringLength := limit t }
           skipBom := m == "1", maxZeros := limit z }

def cut (a : ByteArray) (places : String) : List ByteArray :=
  let ps := (places.splitOn ",").filterMap String.toNat?
  (List.zip (0 :: ps) (ps ++ [a.size])).map fun (i, j) => a.extract i j

/-- The trees that are read back are equal, and the other ways to write give the same text. -/
def writeAll (j : Json) (r : ReadOptions) (o : WriteOptions) : IO Bool := do
  let text := j.write o
  let (stream, written) ← streamOf []
  j.writeTo stream o
  let again := Json.parse text { r with limits := {} }
  return (← written.get) == text && j.writeBytes o == text.toUTF8 && j.appendTo "x" == "x" ++ j.write &&
    (match again with | .ok j' => j' == j && hash j' == hash j && showTree again == showTree (.ok j) | .error _ => false)

def respond (line : String) : IO (Option String) := do
  match line.splitOn " " with
  | ["read", o, a, c] =>
    let some o := options o | return none
    let some a := unhex a.toUTF8 | return none
    let pieces := cut a c
    let short := a.size ≤ 2000
    let (stream, _) ← streamOf pieces
    return some ("|".intercalate [showDoc short (Doc.parseBytes a o), showDoc short (Reader.read pieces o),
      showDoc short (← Doc.parseStream stream o), showTree (Json.parseBytes a o)])
  | ["write", o, a, l, s] =>
    let some o := options o | return none
    let some a := unhex a.toUTF8 | return none
    let .ok j := Json.parseBytes a o | return some "-"
    let w : WriteOptions := { layout := match l.toNat? with | some n => .indent n | none => .compact, asciiOnly := s == "1" }
    let canonical := match j.writeCanonical with | .ok s => hex s | .error e => showPath e.path
    return some s!"{hex (j.write w)}|{canonical}|{if ← writeAll j o w then 1 else 0}"
  | ["array", o, t, e, m, a, c] =>
    let some o := options o | return none
    let some a := unhex a.toUTF8 | return none
    let target ← if t == "-" then pure ArrayAt.root else
      match unhex t.toUTF8 >>= fun b => String.fromUTF8? b with
      | some n => pure (ArrayAt.member n)
      | none => return none
    let so : StreamOptions := { target, read := o }
    let so := match e.toNat? with | some n => { so with maxElementBytes := n } | none => so
    let so := match m.toNat? with | some n => { so with maxOtherBytes := n } | none => so
    let pieces := cut a c
    let (stream, _) ← streamOf pieces
    let folded := match ← foldArray Json stream (fun xs x => return .yield (xs.push x)) #[] so (blockSize := 7) with
      | .ok (.complete xs n os) => if n == xs.size then showStream (.ok (xs, os)) else s!"count {n} for {xs.size} elements"
      | .ok (.stopped xs n) => s!"stopped after {n} of {xs.size}"
      | .error err => showStream (.error err)
    let whole := ArrayReader.read Json [a] so
    let full ← stopAfterFirst pieces so
    let stop ← do
      let oneRaw ← stopRaw [a] so
      let one := showStop oneRaw
      let justOne := match oneRaw with | .ok (.stopped ys 1) => ys.size == 1 | _ => false
      let first := match whole with
        | .ok (xs, _) => if h : xs.size = 0 then none else some ("S1" ++ showStream (.ok (#[xs[0]], #[])))
        | .error _ => none
      if !one.startsWith "S" then
        pure (if first.isSome then s!"did not stop: {one}" else if full.startsWith "S" then s!"stopped in pieces: {full}" else "-")
      else
        let p ← shortestStop a so 0 a.size
        let raw ← stopRaw [a.extract 0 p] so
        let short := showStop raw
        let junk ← stopAfterFirst [a.extract 0 p |>.push 0xff] so
        let level := match target with | .root => 1 | .member _ => 2
        pure <| if first.any (· != one) then s!"stopped with {one}"
          else if !justOne then s!"stopped after more than one element: {one}"
          else if full != one then s!"in pieces: {full} against {one}"
          else if short != one then s!"on the first {p} bytes: {short} against {one}"
          else if !endsRight a level p raw then s!"the first {p} bytes, where it stops, do not end at the first element"
          else if junk != one then s!"on the first {p} bytes and a byte that is not JSON: {junk} against {one}"
          else "same"
    return some ("|".intercalate [showStream whole, showStream (ArrayReader.read Json pieces so), folded,
      showStream (reference a so), stop])
  | ["lines", o, a, c] =>
    let some o := options o | return none
    let some a := unhex a.toUTF8 | return none
    let pieces := cut a c
    let one (out : String) (k : Nat) (r : Except ParseError Doc) : String := out ++ s!"/{k}{showDoc true r}"
    let folded (blocks : Bool) : IO String := do
      let (stream, _) ← streamOf pieces
      Doc.foldLines stream (fun out k r => return one out k r) "" o blocks
    let ofFile : IO String := IO.FS.withTempFile fun h path => do
      h.write a
      h.flush
      Doc.foldLinesOfFile path (fun out k r => return one out k r) "" o
    return some s!"{(LineReader.read pieces o).foldl (fun out (k, r) => one out k r) ""}|{← folded false}|{← folded true}|{← ofFile}"
  | ["equal", o, a, b] =>
    let some o := options o | return none
    let some a := unhex a.toUTF8 | return none
    let some b := unhex b.toUTF8 | return none
    let .ok a := Json.parseBytes a o | return some "-"
    let .ok b := Json.parseBytes b o | return some "-"
    return some s!"{if a == b then 1 else 0}{if hash a == hash b then 1 else 0}"
  | ["float", bits] =>
    let some n := bits.toNat? | return none
    let some x := JsonNumber.ofFloat? (Float.ofBits n.toUInt64) | return some "-"
    return some s!"n{if x.neg then "-" else ""}{x.coeff}e{x.exp};{x.toFloat.toBits}"
  | ["check", a, p] =>
    let some a := unhex a.toUTF8 | return none
    let [r, l] := p.splitOn "," | return none
    let some r := r.toNat?.bind ([JsonSpec.RepeatedNames.reject, .keepFirst, .keepLast][·]?) | return none
    let some v := JsonSpec.evaluateBytes ⟨if l == "2" then .replace else .reject, r⟩ a.data.toList | return some "-"
    return some (showValue [.node v] "")
  | _ => return none

partial def serve (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn ((← respond line.trimAsciiEnd.copy).getD "protocol")
  stdout.flush
  serve stdin stdout

/-- For a try by hand: what the library and the checker of the specification say to the text in a file. -/
def tryFile (path : System.FilePath) : IO Unit := do
  let a ← IO.FS.readBinFile path
  IO.println <| match Json.parseBytes a with
    | .ok j => s!"library: accepted\n{j}"
    | .error e => s!"library: refused, {e}"
  IO.println <| match JsonSpec.evaluateBytes ⟨.reject, .keepLast⟩ a.data.toList with
    | some v => s!"checker: accepted\n{showValue [.node v] ""}"
    | none => "checker: refused"

/-- With the name of a file, see `tryFile`. With the argument `lines` the standard input is JSON Lines, not requests: one reply for each line, at once. -/
def main (args : List String) : IO Unit := do
  let stdout ← IO.getStdout
  if args = ["lines"] then
    Doc.foldLines (← IO.getStdin) (init := ()) fun _ n r => do
      stdout.putStrLn s!"{n}{showDoc true r}"
      stdout.flush
  else if let [file] := args then tryFile file
  else serve (← IO.getStdin) stdout
