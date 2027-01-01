/-
# Examples: one array, element by element

`ArrayReader` against a reference that reads the whole text with `Doc.parseBytes`: cut in every place, and byte by byte, a text
gives the elements, the other members and the error of the whole text.
-/
module

public import JsonLib
public meta import JsonLib

public meta section

namespace JsonLib.ExampleArrayStream

/-- What the whole text says: the elements of the array, and the other members as `repeatedNames` keeps them. -/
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

/-- Cut in every place, into two pieces with an empty one between, and byte by byte, the text gives what the reference gives. -/
def agrees (a : ByteArray) (o : StreamOptions := {}) : Bool :=
  let want := reference a o
  let same (ps : List ByteArray) : Bool := match ArrayReader.read Json ps o, want with
    | .ok (x, y), .ok (x', y') => x == x' && y == y'
    | .error e, .error e' => e == e'
    | _, _ => false
  same ((List.range a.size).map fun i => a.extract i (i + 1)) &&
  (List.range (a.size + 1)).all fun i => same [a.extract 0 i, .empty, a.extract i a.size]

/-- Cut in every place, and byte by byte, the text gives what it gives as a whole, also where a limit refuses it. -/
def cutsAgree (s : String) (o : StreamOptions) : Bool :=
  let a := s.toUTF8
  let show_ (x : Except StreamError (Array Json × Array (String × Json))) : String := match x with
    | .ok (xs, os) => s!"{xs} {os}" | .error e => s!"{repr e}"
  let whole := show_ (ArrayReader.read Json [a] o)
  show_ (ArrayReader.read Json ((List.range a.size).map fun i => a.extract i (i + 1)) o) == whole &&
  (List.range (a.size + 1)).all fun i => show_ (ArrayReader.read Json [a.extract 0 i, a.extract i a.size] o) == whole

def bom : ByteArray := ⟨#[0xEF, 0xBB, 0xBF]⟩

def arrays : List ByteArray := [
  "[1, -2.5e3, \"\\ud83d\\ude00 é€😀\", {\"a\": [true, null]}, [[]], \"\\\"]\"]".toUTF8, " \n[ ]\r\n".toUTF8, "[12]".toUTF8,
  "[1 , 2 ,3]".toUTF8, "".toUTF8, "  ".toUTF8, "[1,\n 2,\n x]".toUTF8, "[1, 2".toUTF8, "[1] 2".toUTF8, "[1,]".toUTF8,
  "[\"a\x01\"]".toUTF8, "[tru]".toUTF8, "[1x]".toUTF8, "[{\"a\" 1}]".toUTF8, "[[1}]".toUTF8, "[{\"a\":1]]".toUTF8,
  "{\"a\": [1]}".toUTF8, "7".toUTF8, ⟨#[0x5B, 0x22, 0xC3, 0x22, 0x5D]⟩, "[\"\\ud800\"]".toUTF8, "[01]".toUTF8,
  bom ++ "[1]".toUTF8, ⟨#[0xEF, 0xBB]⟩, bom ++ "[1, x]".toUTF8, " ".toUTF8 ++ bom ++ "[1]".toUTF8, "[[[[1]]], {\"a\": {\"b\": []}}]".toUTF8,
  "[{\"a\": 1, \"a\": 2}]".toUTF8, "[\"é€😀\",\n {\"a\":\n  [1, \"x\"]}]".toUTF8]

def wrappers : List ByteArray := [
  "{\"type\": \"FeatureCollection\", \"features\": [{\"id\": 1}, {\"id\": 2}], \"name\": \"x\"}".toUTF8,
  "{\"features\": [], \"meta\": {\"a\": [1, {\"b\": \"}\"}]}}".toUTF8, "{\"features\": [1]}".toUTF8,
  "{\"a\": 1, \"a\": 2, \"features\": [3], \"a\": 4}".toUTF8,
  "{\"features\": [1], \"feat\\u0075res\": [2]}".toUTF8, "{\"features\": [1], \"features\": 2}".toUTF8,
  "{\"type\": 1}".toUTF8, "{}".toUTF8, "{\"features\": {}}".toUTF8, "{\"features\": 12}".toUTF8, "[1]".toUTF8,
  "{\"features\": [1], \"x\": tru}".toUTF8, "{\"features\": [1] \"x\": 1}".toUTF8, "{\"features\": [1]".toUTF8,
  "{\"features\": [1]} x".toUTF8, "{\"x\" 1, \"features\": []}".toUTF8, "{\"x\": 1,}".toUTF8, "{\"\\uZZ\": 1}".toUTF8,
  "{\"x\": [1}, \"features\": []}".toUTF8, bom ++ "{\"features\": [1]}".toUTF8, "{\"\\ud800\": 1, \"features\": []}".toUTF8,
  "{\"features\": [1], \"x\": {\"a\": 1, \"a\": 2}}".toUTF8]

#guard arrays.all (agrees ·)
#guard arrays.all (agrees · { read := { skipBom := true } })
#guard arrays.all (agrees · { read := { repeatedNames := .reject, loneSurrogates := .reject, limits := { maxDepth := some 3 } } })
#guard [RepeatedNames.reject, .keepFirst, .keepLast, .keepAll].all fun p => arrays.all (agrees · { read := { repeatedNames := p } })
-- Where the whole text is a JSON array: a limit before a later error of syntax or shape is reported first, by the reader only.
#guard (List.range 6).all fun d => (arrays.filter fun a => (reference a { read := { skipBom := true } }).isOk).all
  (agrees · { read := { skipBom := true, limits := { maxDepth := some d } } })
-- A byte order mark does not count toward `maxBytes`, however the text is cut.
#guard (List.range 12).all fun n => (arrays.filter fun a => (reference a { read := { skipBom := true } }).isOk).all
  (agrees · { read := { skipBom := true, limits := { maxBytes := some n } } })
#guard wrappers.all (agrees · { target := .member "features" })
#guard wrappers.all (agrees · { target := .member "features", read := { skipBom := true } })
#guard [RepeatedNames.reject, .keepFirst, .keepLast, .keepAll].all fun p => [LoneSurrogates.reject, .onAccess].all fun l =>
  wrappers.all (agrees · { target := .member "features", read := { repeatedNames := p, loneSurrogates := l } })
-- Where the whole text is JSON: a limit before a later error of syntax is reported first, by the reader only.
#guard (List.range 5).all fun d =>
  (wrappers.filter fun w => (reference w { target := .member "features" }).isOk).all (agrees · { target := .member "features", read := { limits := { maxDepth := some d } } })

/-! ## The other members, and typed elements -/

def readNat (s : String) (o : StreamOptions := {}) := ArrayReader.read Nat [s.toUTF8] o

def others (s : String) (o : StreamOptions) : Option (Array (String × Json)) := (ArrayReader.read Json [s.toUTF8] o).toOption.map (·.2)

def fails {α : Type} (x : Except StreamError α) (e : StreamError) : Bool := match x with | .error e' => e' == e | .ok _ => false

def repeated : String := "{\"a\": 1, \"a\": 2, \"features\": [3], \"a\": 4}"

#guard others repeated { target := .member "features", read := { repeatedNames := .keepFirst } } == some #[("a", (1 : Json))]
#guard others repeated { target := .member "features", read := { repeatedNames := .keepLast } } == some #[("a", (4 : Json))]
-- by default a repeated name is refused
#guard others repeated { target := .member "features" } == none
#guard others repeated { target := .member "features", read := { repeatedNames := .keepAll } } == some #[("a", 1), ("a", 2), ("a", 4)]
#guard ((readNat "[1, 2, 30]").toOption.map (·.1)) == some #[1, 2, 30]

-- A decoding error has the path from the root of the text, and its place in the whole text.
#guard match readNat "{\"features\": [1,\n -2]}" { target := .member "features" } with
  | .error (.decode e) => e.path = #[.name "features", .index 1] && e.pos == some ⟨18, 2, 2⟩
  | _ => false

def nested (s : String) : Except StreamError (Array (Array Nat) × Array (String × Json)) := ArrayReader.read (Array Nat) [s.toUTF8] {}

-- On the first line of the element its column is moved; on a later line it stays.
#guard match nested "[[1], [\"é\", -3]]" with
  | .error (.decode e) => e.path = #[.index 1, .index 0] && e.pos == some ⟨7, 1, 8⟩
  | _ => false
#guard match nested "[[1],\n [2,\n   -3]]" with
  | .error (.decode e) => e.path = #[.index 1, .index 1] && e.pos == some ⟨14, 3, 4⟩
  | _ => false

/-! ## Limits -/

#guard fails (readNat "[1, 22, 333]" { maxElementBytes := 2 }) (.elementTooLarge 2 ⟨8, 1, 9⟩ 2)
#guard (readNat "[1, 22]" { maxElementBytes := 2 }).isOk
#guard fails (ArrayReader.read Nat ["{\"ab\": 1, \"features\": []}".toUTF8] { target := .member "features", maxOtherBytes := 4 })
  (.otherTooLarge ⟨7, 1, 8⟩ 4)
#guard (ArrayReader.read Nat ["{\"ab\": 1, \"features\": []}".toUTF8] { target := .member "features", maxOtherBytes := 5 }).isOk
#guard fails (readNat "[1, 2, 3]" { read := { limits := { maxBytes := some 5 } } }) (.parse ⟨⟨5, 1, 6⟩, .overLimit .bytes 5⟩)

-- Neither hypothesis on the elements in `stream_agree_root` can be left out: `Doc.parseBytes` accepts these texts, and the
-- reader refuses them, for an element beyond `maxElementBytes` and for an element that its instance does not decode.
#guard (Doc.parse "[1, 22, 333]").isOk &&
  fails (readNat "[1, 22, 333]" { maxElementBytes := 2 }) (.elementTooLarge 2 ⟨8, 1, 9⟩ 2)
#guard (Doc.parse "[1, \"a\"]").isOk && match readNat "[1, \"a\"]" with
  | .error (.decode e) => e.kind = .wrongType "number" .string && e.path = #[.index 1] && e.pos == some ⟨4, 1, 5⟩
  | _ => false

def limited : List String := ["{\"ab\": 1,\n \"features\": [1, 22, 333], \"c\u00e9\": [4]}", "{\"f\u00e9atures\": [1]}",
  "{\"abcdefgh\": 1}", "{\"x\": \"\u00e9\u00e9\u00e9\", \"features\": []}", "{\"\u00e9\n\u00e9\u00e9\": 1, \"features\": []}"]

#guard (List.range 24).all fun n => [0, 1, 2, 3].all fun k => limited.all fun s =>
  cutsAgree s { target := .member "features", maxOtherBytes := n, maxElementBytes := k }
#guard (List.range 24).all fun n => limited.all fun s =>
  cutsAgree s { target := .member "f\u00e9atures", maxOtherBytes := n, read := { limits := { maxBytes := some (n + 10) } } }

-- The limit is counted once for each name, however it is cut.
#guard cutsAgree "{\"\\qaaaaaaaaa\":1,\"x\":[]}" { target := .member "x", maxOtherBytes := 4 }
-- A repeated name stands at its start, before the first byte beyond the limit.
#guard fails (ArrayReader.read Nat ["{\"a\": 1, \"a\": 2, \"f\": []}".toUTF8]
    { target := .member "f", maxOtherBytes := 5, read := { repeatedNames := .reject } }) (.parse ⟨⟨9, 1, 10⟩, .repeatedName "a"⟩)
-- A name longer than the limit and the room for the name of the target is refused at the first byte beyond the limit.
#guard fails (ArrayReader.read Nat ["{\"abcdefghij\": 1, \"abcdefghij\": 2, \"f\": []}".toUTF8]
    { target := .member "f", maxOtherBytes := 15, read := { repeatedNames := .reject } }) (.otherTooLarge ⟨20, 1, 21⟩ 15)
#guard fails (ArrayReader.read Nat ["{\"abcdefghij\": 1, \"abcdefghij\": 2, \"f\": []}".toUTF8]
    { target := .member "f", maxOtherBytes := 20, read := { repeatedNames := .reject } }) (.parse ⟨⟨18, 1, 19⟩, .repeatedName "abcdefghij"⟩)

/-! ## Errors in the order of the text -/

-- A missing member is found where the object ends, before a later error of syntax.
#guard fails (readNat "{\"a\": 1} x" { target := .member "features" }) (.missingMember "features")
#guard fails (readNat "{} x" { target := .member "features" }) (.missingMember "features")
-- A number at the end of the text is not read: the text is refused there.
#guard fails (ArrayReader.read String ["[1".toUTF8]) (.parse ⟨⟨2, 1, 3⟩, .unexpected .commaOrBracket none⟩)

/-! ## Stopping, and files -/

def firstTwo (s : String) : Except StreamError (StreamEnd (Array Nat)) :=
  Id.run (ArrayReader.foldPieces (m := Id) (fun (xs : Array Nat) x => pure (if xs.size = 1 then .done (xs.push x) else .yield (xs.push x)))
    (.start {}) #[] [s.toUTF8])

#guard match firstTwo "[1, 2, x" with | .ok (.stopped xs 2) => xs = #[1, 2] | _ => false
#guard match firstTwo "[1]" with | .ok (.complete xs 1 _) => xs = #[1] | _ => false

/-- Stop after `k` elements, with the text in the given pieces. -/
def stopAfter (k : Nat) (ps : List ByteArray) : String :=
  match Id.run (ArrayReader.foldPieces (m := Id)
      (fun (xs : Array Nat) x => pure (if xs.size + 1 = k then .done (xs.push x) else .yield (xs.push x))) (.start {}) #[] ps) with
  | .ok (.stopped xs n) => s!"stopped {xs} {n}"
  | .ok (.complete xs n _) => s!"complete {xs} {n}"
  | .error e => s!"{repr e}"

-- However the text is cut, the reader stops at the same element, also where a number ends in the next piece, and reads nothing
-- after it: the error after it is not found. Stopping at the last element of a complete text is still `stopped`.
#guard let a := "[1, 22, 333, x".toUTF8
  (List.range (a.size + 1)).all fun i => stopAfter 2 [a.extract 0 i, a.extract i a.size] == "stopped #[1, 22] 2"
#guard stopAfter 1 ["[1]".toUTF8] == "stopped #[1] 1" && stopAfter 1 ["[1".toUTF8, "]".toUTF8] == "stopped #[1] 1"

/-- Stop after the first element, a tree, with the text in the given pieces. -/
def stopFirst (ps : List ByteArray) (o : StreamOptions := {}) : String :=
  match Id.run (ArrayReader.foldPieces (m := Id) (fun (xs : Array Json) x => pure (.done (xs.push x))) (.start o) #[] ps) with
  | .ok (.stopped xs n) => s!"stopped {xs} {n}"
  | .ok (.complete xs n _) => s!"complete {xs} {n}"
  | .error e => s!"{repr e}"

-- A literal ends at its last byte, unlike a number: the reader stops after it without the byte that follows, however the text is
-- cut, also as the first element of a member.
#guard [("[true", "true"), ("[false", "false"), ("[null", "null"), ("[truex", "true"), ("[nullx", "null")].all
  fun (s, x) => let a := s.toUTF8
    (List.range (a.size + 1)).all fun i => stopFirst [a.extract 0 i, a.extract i a.size] == s!"stopped #[{x}] 1"
#guard let a := "{\"features\": [null".toUTF8
  (List.range (a.size + 1)).all fun i =>
    stopFirst [a.extract 0 i, a.extract i a.size] { target := .member "features" } == "stopped #[null] 1"
-- A literal as long as the size limit fits it; the byte after it is a syntax error, not a value that is too large.
#guard match ArrayReader.read Json ["[truex]".toUTF8] { maxElementBytes := 4 } with
  | .error (.parse ⟨⟨5, 1, 6⟩, .unexpected .commaOrBracket (some 0x78)⟩) => true | _ => false
#guard match ArrayReader.read Json ["{\"a\": truex, \"features\": []}".toUTF8] { target := .member "features", maxOtherBytes := 7 } with
  | .error (.parse ⟨⟨10, 1, 11⟩, .unexpected .commaOrBrace (some 0x78)⟩) => true | _ => false
-- Read to the end, a literal, whole, cut short or followed by other bytes, gives what the whole text gives.
#guard ["[truex]", "[tru]", "[nul", "[falsee, 1]", "[tru e]", "[nulll]", "[trUe]", "[t]", "[true,false,null]", "[n\"]"].all
  (agrees ·.toUTF8)
#guard ["{\"a\": truex, \"features\": []}", "{\"features\": [], \"a\": nul}", "{\"a\": false, \"features\": [true]}"].all
  (agrees ·.toUTF8 { target := .member "features" })

#guard_msgs in #eval show IO Unit from do
  let path : System.FilePath := ".lake/example-array-stream.json"
  IO.FS.writeFile path "{\"type\": \"FeatureCollection\", \"features\": [1, 2, 3]}"
  let r ← foldArrayOfFile Nat path (fun s x => pure (.yield (s + x))) 0 { target := .member "features" } (blockSize := 4)
  IO.FS.removeFile path
  match r with
  | .ok (.complete 6 3 others) => if others == #[("type", .str "FeatureCollection")] then pure () else throw (.userError "others")
  | _ => throw (.userError "foldArrayOfFile")

end JsonLib.ExampleArrayStream
