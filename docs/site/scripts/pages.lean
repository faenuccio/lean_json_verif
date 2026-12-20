/-
# Leave the names marked `@[json_internal]` out of the API reference

A step of `docs/site/build.sh` (`lake exe pages`, a `lean_exe` of this package):

    pages hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE

Such names are public only because public definitions, derived code or proofs need them (`json_lib/scripts/api_dump.lean
--marked` lists them). doc-gen4 cannot leave names out, so its pages are changed: the entry of each marked name goes from the
page of its module (the declaration, a field or constructor, its line in the list of names; of the constructor of a structure
only the `id`), links to it from the pages of `JsonLib`, `JsonLibVerif` and `JsonSpec` become their text, and the name goes
from `declarations/declaration-data.bmp`, which the search reads. That file is written as Python's `json.dumps` wrote it:
compact, every non-ASCII character as `\uXXXX`. A name that the page of the guarantees links to stays, and is printed.

It fails if the page of the guarantees links to no name in the API reference, if no marked name is in the search data, if one
has no entry that can be removed, or if a removed name is still found afterwards.

Pages are handled as bytes, as everything looked for is ASCII.
-/
import Lean.Data.Json
open Lean

abbrev B := ByteArray
def bytes (s : String) : B := s.toUTF8
def str (b : B) (s e : Nat) : String := String.fromUTF8! (b.extract s e)
def byte (c : Char) : UInt8 := c.toNat.toUInt8

def standsAt (t n : B) (i : Nat) : Bool := Id.run do
  if i + n.size > t.size then return false
  for k in [0:n.size] do
    if t[i + k]! != n[k]! then return false
  return true

/-- The first place at or after `start` where `needle` stands. -/
def findFrom (t needle : B) (start : Nat) : Option Nat := Id.run do
  let mut i := start
  while i + needle.size <= t.size do
    if t[i]! == needle[0]! && standsAt t needle i then return some i
    i := i + 1
  return none

/-- The last place where `needle` stands, wholly before `bound`. -/
def rfindBefore (t needle : B) (bound : Nat) : Option Nat := Id.run do
  let mut i := bound
  while i >= needle.size do
    i := i - 1
    if standsAt t needle (i + 1 - needle.size) then return some (i + 1 - needle.size)
  return none

/-- The text with the parts `(start, end, replacement)` replaced; they are in order and apart. -/
def splice (t : B) (edits : Array (Nat × Nat × B)) : B := Id.run do
  let mut out := ByteArray.empty
  let mut last := 0
  for (s, e, r) in edits do
    out := out ++ t.extract last s ++ r
    last := max last e
  return out ++ t.extract last t.size

def fail {α : Type} (message : String) : IO α := do IO.eprintln message; IO.Process.exit 1

def htmlEscape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;" |>.replace "'" "&#x27;"
def htmlUnescape (s : String) : String :=
  s.replace "&lt;" "<" |>.replace "&gt;" ">" |>.replace "&quot;" "\"" |>.replace "&#x27;" "'" |>.replace "&#39;" "'"
    |>.replace "&apos;" "'" |>.replace "&amp;" "&"

def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList
def dedup (l : List String) : List String := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ## The search data, read where it stands: `{"declarations":{"NAME":{"docLink":"LINK","kind":"..."},...},...}` -/

def skipString (t : B) (i : Nat) : Nat := Id.run do
  let mut j := i + 1
  while j < t.size && t[j]! != byte '"' do j := if t[j]! == byte '\\' then j + 2 else j + 1
  return j + 1

/-- Name, to where its entry begins and ends, and its link. -/
def declarations (t : B) : IO (Std.HashMap String (Nat × Nat × String)) := do
  let some p := findFrom t (bytes "\"declarations\":{") 0 | fail "no declarations in the search data"
  let mut out := {}
  let mut i := p + 16
  while t[i]? == some (byte '"') do
    let ke := skipString t i
    let link := bytes ":{\"docLink\":\""
    unless standsAt t link ke do fail s!"the search data has an entry that is not as expected: {str t i ke}"
    let le := skipString t (ke + link.size - 1)
    let mut j := ke + 1
    while j < t.size && t[j]! != byte '}' do j := if t[j]! == byte '"' then skipString t j else j + 1
    out := out.insert (str t (i + 1) (ke - 1)) (i, j + 1, str t (ke + link.size) (le - 1))
    i := j + 1
    if t[i]? == some (byte ',') then i := i + 1
  return out

/-- `json.dumps` of Python writes every non-ASCII character as `\uXXXX` (two for those beyond U+FFFF). -/
def asciiOnly (t : B) : B := Id.run do
  let hex (n : Nat) := ByteArray.mk <| (Nat.toDigits 16 n |>.toArray.map byte).toList.toArray
  let u (n : Nat) := bytes "\\u" ++ (ByteArray.mk (Array.replicate (4 - (Nat.toDigits 16 n).length) (byte '0'))) ++ hex n
  let mut out := ByteArray.empty
  let mut i := 0
  while i < t.size do
    let b := t[i]!
    let len := if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4
    if b < 0x80 && b != 0x7f then out := out.push b; i := i + 1
    else
      let cp := (List.range (len - 1)).foldl (fun n k => n * 64 + (t[i + 1 + k]! &&& 0x3F).toNat) (if len == 1 then b.toNat else (b.toNat &&& (0xFF >>> (len + 1))))
      out := out ++ (if cp < 0x10000 then u cp else u (0xD800 + (cp - 0x10000) / 1024) ++ u (0xDC00 + (cp - 0x10000) % 1024))
      i := i + len
  return out

/-! ## `hide-internal` -/

/-- The tag `<name ...>` or `</name>` at `p`: whether it closes, its name, and its end. A name is lower-case letters that no
letter, digit or `_` follows. -/
def tagAt (t : B) (p : Nat) : Option (Bool × String × Nat) := do
  guard (t[p]? == some (byte '<'))
  let closing := t[p + 1]? == some (byte '/')
  let s := if closing then p + 2 else p + 1
  let mut e := s
  while e < t.size && byte 'a' <= t[e]! && t[e]! <= byte 'z' do e := e + 1
  guard (e > s && !(t[e]?.any fun b => b == byte '_' || (byte '0' <= b && b <= byte '9') || (byte 'A' <= b && b <= byte 'Z')))
  pure (closing, str t s e, (← findFrom t (bytes ">") e) + 1)

/-- The end of the element whose start tag begins at `start`, counting the tags of its name. -/
def elementAt (t : B) (start : Nat) : IO Nat := do
  let some (_, name, _) := tagAt t start | fail "hide_internal: the element does not begin with a tag"
  let mut depth : Int := 0
  let mut p := start
  while true do
    let some q := findFrom t (bytes "<") p | fail s!"hide_internal: an element <{name}> at {start} is not closed"
    match tagAt t q with
    | some (closing, n, e) =>
      if n == name then
        depth := depth + (if closing then -1 else 1)
        if depth == 0 then return e
      p := e
    | none => p := q + 1
  return start

/-- The names that stand after `id="` or `#` and before the next `"`, found in `names`: the first. -/
def stillThere (t : B) (names : Std.HashSet String) : Option String := Id.run do
  for i in [0:t.size] do
    let idMark := standsAt t (bytes "id=\"") i
    if idMark || t[i]! == byte '#' then
      let s := if idMark then i + 4 else i + 1
      if let some e := findFrom t (bytes "\"") s then
        if names.contains (str t s e) then return some (str t i (e + 1))
  return none

/-- The links `<a href="PAGE#NAME">TEXT</a>` to one of `names`, each as its text; the new page and the number of links. -/
def unlink (t : B) (names : Std.HashSet String) : B × Nat := Id.run do
  let mut edits := #[]
  let mut p := 0
  while let some i := findFrom t (bytes "<a href=\"") p do
    p := i + 1
    let mut j := i + 9
    while j < t.size && t[j]! != byte '"' && t[j]! != byte '#' do j := j + 1
    if t[j]? != some (byte '#') then continue
    let some e := findFrom t (bytes "\"") (j + 1) | continue
    if !names.contains (str t (j + 1) e) || t[e + 1]? != some (byte '>') then continue
    let some c := findFrom t (bytes "</a>") (e + 2) | continue
    edits := edits.push (i, c + 4, t.extract (e + 2) c)
    p := c + 4
  return (splice t edits, edits.size)

partial def htmlBelow (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  if !(← dir.pathExists) then return out
  for e in (← dir.readDir) do
    if (← e.path.isDir) then out := out ++ (← htmlBelow e.path)
    else if e.path.extension == some "html" then out := out.push e.path
  return out

/-- The names after `#` in the links `../api/PAGE#NAME` of a page, each link ending at `"` or `&quot;`. -/
def apiLinks (t : B) : List String := Id.run do
  let mut out := []
  let mut p := 0
  while let some i := findFrom t (bytes "../api/") p do
    let mut j := i + 7
    while j < t.size && t[j]! != byte '"' && !standsAt t (bytes "&quot;") j do j := j + 1
    if let some k := findFrom (t.extract i j) (bytes "#") 0 then out := htmlUnescape (str t (i + k + 1) j) :: out
    p := j
  return out

def hideInternal (markedFile api guarantees : String) : IO UInt32 := do
  let failH {α : Type} (message : String) : IO α := fail s!"hide_internal: {message}"
  let apiDir := System.FilePath.mk api
  let marked := dedup (((← IO.FS.readFile markedFile).splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
  if marked.isEmpty then failH "no marked names were given"
  let dataPath := apiDir / "declarations" / "declaration-data.bmp"
  let data ← IO.FS.readBinFile dataPath
  let decls ← declarations data
  -- The names that the page of the guarantees links to: each `../api/PAGE#NAME`, in an `href` or in the list of links of a
  -- name that has several (`data-verso-links`, where `"` is written `&quot;`).
  let page ← IO.FS.readBinFile (System.FilePath.mk guarantees)
  let linked : Std.HashSet String := Std.HashSet.ofList (apiLinks page)
  if linked.isEmpty then failH s!"{guarantees} links to no name in the API reference"
  let present := marked.filter decls.contains
  let kept := sorted (present.filter linked.contains)
  let removed := sorted (present.filter (!linked.contains ·))
  if removed.isEmpty then failH s!"none of the {marked.length} marked names is in the search data"
  -- By page, in the order of the first name on it.
  let mut byPage : Array (String × List String) := #[]
  for name in removed do
    let pg := ((decls[name]!.2.2.dropPrefix? "./").map (·.toString) |>.getD decls[name]!.2.2).splitOn "#" |>.head!
    match byPage.findIdx? (·.1 == pg) with
    | some k => byPage := byPage.modify k fun (a, l) => (a, l ++ [name])
    | none => byPage := byPage.push (pg, [name])
  for (pg, ns) in byPage do
    let mut text ← IO.FS.readBinFile (apiDir / pg)
    for name in ns do
      let anchor := htmlEscape name
      let some i := findFrom text (bytes s!"id=\"{anchor}\"") 0 | failH s!"{name}: no element with its id in {pg}"
      let start := (rfindBefore text (bytes "<") i).getD 0
      if standsAt text (bytes "<ul class=\"structure_fields\"") start then
        -- The constructor of a structure is the `id` of its list of fields; only the `id` goes.
        text := splice text #[(i, i + 5 + anchor.utf8ByteSize, .empty)]
      else text := splice text #[(start, ← elementAt text start, .empty)]
      -- Its line in the list of names of the module, if it has one there.
      if let some i := findFrom text (bytes s!"href=\"#{anchor}\"") 0 then
        let some start := rfindBefore text (bytes "<div class=\"nav_link\">") i
          | failH s!"{name}: a link to it in {pg} that is not in the list of names"
        text := splice text #[(start, ← elementAt text start, .empty)]
    IO.FS.writeBinFile (apiDir / pg) text
  -- The pages of `JsonLib`, `JsonLibVerif` and `JsonSpec`.
  let mut pages : Array System.FilePath := #[]
  for e in (← apiDir.readDir) do
    if (e.fileName.startsWith "JsonLib" || e.fileName.startsWith "JsonSpec") && e.fileName.endsWith ".html" then pages := pages.push e.path
  for d in ["JsonLib", "JsonLibVerif", "JsonSpec"] do pages := pages ++ (← htmlBelow (apiDir / d))
  let escaped : Std.HashSet String := Std.HashSet.ofList (removed.map htmlEscape)
  let mut unlinked := 0
  for path in pages do
    let (text, n) := unlink (← IO.FS.readBinFile path) escaped
    if n > 0 then
      unlinked := unlinked + n
      IO.FS.writeBinFile path text
    if let some found := stillThere text escaped then
      failH s!"{(path.toString.drop (apiDir.toString.length + 1)).toString} still shows {found}"
  -- Out of the search data: each entry with its comma, the one after it or else the one before it.
  let ranges := (removed.map fun n => decls[n]!).toArray.qsort (·.1 < ·.1)
  let edits := ranges.map fun (s, e, _) =>
    if data[e]? == some (byte ',') then (s, e + 1, ByteArray.empty)
    else ((if s > 0 && data[s - 1]! == byte ',' then s - 1 else s), e, ByteArray.empty)
  IO.FS.writeBinFile dataPath (asciiOnly (splice data edits))
  IO.println s!"{apiDir}: {removed.length} marked names removed, {unlinked} links to them turned into text; kept, as the guarantees link to them: {if kept.isEmpty then "none" else ", ".intercalate kept}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["hide-internal", marked, api, guarantees] => hideInternal marked api guarantees
  | _ => throw (IO.userError
      "Usage: pages hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE")
