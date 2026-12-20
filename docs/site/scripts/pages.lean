/-
# Finish the pages of the documentation site

Two steps of `docs/site/build.sh`, as two commands of this program (`lake exe pages`, a `lean_exe` of this package):

    pages guarantees COMPARATOR.json DECLARATION-DATA GUARANTEES-DIRECTORY
    pages hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE

## `guarantees`: the page that Verso makes of `ChallengeLib.lean`

1. Every theorem there ends in `:= sorry` on purpose (`lake comparator` checks that `JsonLibVerif` proves these statements),
   and Lean warns about each. On the page both would only distract, and are removed.
2. Each name in a statement becomes a link to its entry in the API reference of doc-gen4 (`../api/`); the hover stays.
3. The name of each theorem is shown without `JsonLib.Guarantee.`. Only the text shown changes.
4. Links to the published API reference become relative, so that they also work in the artifact of a pull request, and the
   remark that the site may not be published yet is dropped.
5. Verso makes the same page twice, also as `ChallengeLib/index.html`; that one becomes a redirection to the first.

It fails if the page does not show exactly the theorems that `comparator.json` lists, with as many `:= sorry` and as many
such warnings, if any other warning or error is on the page, or if a name has no entry in the API reference: so a change in
how Verso writes the page stops the build instead of leaving `sorry` in view or names without links.

## `hide-internal`: leave the names marked `@[json_internal]` out of the API reference

Such names are public only because public definitions, derived code or proofs need them (`json_lib/scripts/api_dump.lean
--marked` lists them). doc-gen4 cannot leave names out, so its pages are changed: the entry of each marked name goes from the
page of its module (the declaration, a field or constructor, its line in the list of names; of the constructor of a structure
only the `id`), links to it from the pages of `JsonLib`, `JsonLibVerif` and `JsonSpec` become their text, and the name goes
from `declarations/declaration-data.bmp`, which the search reads. That file is written as Python's `json.dumps` wrote it:
compact, every non-ASCII character as `\uXXXX`. A name that the page of the guarantees links to stays, and is printed.

It fails if no marked name is in the search data, if one has no entry that can be removed, or if a removed name is still
found afterwards.

Pages are handled as bytes, as everything looked for is ASCII. The patterns of the page of the guarantees are small parsers
over the bytes (`lit`, `ws`, `skipWhile`, `opt`, `look`), written in the order of the HTML; none needs to backtrack.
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

/-- Python's `repr` of a list of strings. -/
def pyList (l : List String) : String :=
  let one (s : String) := if s.contains '\'' && !s.contains '"' then s!"\"{s}\"" else s!"'{s.replace "'" "\\'"}'"
  "[" ++ ", ".intercalate (l.map one) ++ "]"
def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList
def dedup (l : List String) : List String := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ## Patterns as parsers over the bytes. They do not backtrack: each is followed by what ends it. -/

abbrev P := ReaderT B (StateT Nat Option)

def lit (s : String) : P Unit := do
  let n := bytes s
  if standsAt (← read) n (← get) then modify (· + n.size) else failure
/-- The run of bytes that satisfy `p` (`[^>]*` is `skipWhile (· != byte '>')`); how long it is. -/
def skipWhile (p : UInt8 → Bool) : P Nat := do
  let t ← read
  let i ← get
  let mut j := i
  while j < t.size && p t[j]! do j := j + 1
  set j
  return j - i
def isWs (b : UInt8) : Bool := b == 32 || (9 <= b && b <= 13)
def ws : P Unit := discard (skipWhile isWs)
def digits : P Unit := do if (← skipWhile fun b => 48 <= b && b <= 57) == 0 then failure
def notQuote : P (Nat × Nat) := do
  let i ← get
  if (← skipWhile (· != byte '"')) == 0 then failure
  return (i, ← get)
def skipTo (s : String) : P Unit := do
  match findFrom (← read) (bytes s) (← get) with
  | some j => set j
  | none => failure
def opt (p : P Unit) : P Unit := p <|> pure ()
def look (p : P Unit) : P Unit := do let s ← get; p; set s

/-- Each match of `p`, which begins with `first`, from left to right and none inside another: where it begins and ends, and
what `p` returns. -/
def scan {α : Type} (p : P α) (first : String) (t : B) : Array (Nat × Nat × α) := Id.run do
  let mut out := #[]
  let mut pos := 0
  while let some i := findFrom t (bytes first) pos do
    match (p.run t).run i with
    | some (a, e) => out := out.push (i, e, a); pos := e
    | none => pos := i + 1
  return out

def constMark := "<span class=\"const token\" data-binding=\"const-"
def theoremP : P (Nat × Nat) := do
  lit "data-binding=\"kw-occ-Lean.Parser.Command.theorem-"; digits; lit "\""
  discard (skipWhile (· != byte '>')); lit ">theorem</span>"
  skipTo constMark; lit constMark
  let name ← notQuote
  lit "\""
  return name
/-- `:=`, the whitespace after it, and `sorry`. -/
def proofP : P Unit := do
  lit "<span class=\"inter-text\">"; ws
  lit "</span><span class=\"built-in delim token\" data-binding=\"kw-occ-Lean.Parser.Command.declValSimple-"; digits; lit "\""
  discard (skipWhile (· != byte '>')); lit ">:=</span><span class=\"inter-text\">"; ws
  lit "</span><span class=\"keyword token\" data-binding=\"kw-occ-Lean.Parser.Term.sorry-"; digits; lit "\""
  discard (skipWhile (· != byte '>')); lit ">sorry</span>"
/-- The warning and its hover. It wraps the name of the theorem, sometimes also the line break and the word `theorem` before
it; the line break goes too, as it would open the box with an empty line. Returns the name, with the word. -/
def warningP : P (Nat × Nat) := do
  let notGt : P Unit := discard (skipWhile (· != byte '>'))
  lit "<span class=\"has-info warning\""; notGt
  lit "><span class=\"hover-container\"><span class=\"hover-info messages\"><code class=\"verso-message warning\">"
  lit "<span class=\"text\"></span><span class=\"text\">declaration uses `</span><span class=\"highlighted\">"
  lit "<span class=\"inter-text\"></span><span class=\"unknown token\" data-binding>sorry</span><span class=\"inter-text\">"
  lit "</span></span><span class=\"text\">`</span></code></span></span>"
  opt (do lit "<span class=\"inter-text\">"; ws; lit "</span>"; look (do lit "<span class=\"keyword token\""; notGt; lit ">theorem</span>"))
  let start ← get
  opt (do lit "<span class=\"keyword token\""; notGt; lit ">theorem</span><span class=\"inter-text\"> </span>")
  lit "<span class=\"const token\""; notGt; lit ">"; discard (skipWhile (· != byte '<')); lit "</span>"
  let stop ← get
  lit "</span>"
  return (start, stop)
/-- A name in the code, with the end of its attributes, of its start tag and of its text; the name of a theorem where it is
stated carries an `id`. -/
def constP : P (Nat × Nat × Nat × Nat × Nat) := do
  lit constMark
  let (ns, ne) ← notQuote
  lit "\""; discard (skipWhile (· != byte '>'))
  let attrEnd ← get
  lit ">"
  let tagEnd ← get
  discard (skipWhile (· != byte '<'))
  let textEnd ← get
  lit "</span>"
  return (ns, ne, attrEnd, tagEnd, textEnd)
def onceP : P Unit := do lit "(once it is"; ws; lit "published)"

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

/-! ## `guarantees` -/

def guarantees (comparator declarationData directory : String) : IO UInt32 := do
  let listed := sorted ((← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile comparator))).getObjVal? "theorem_names")
    |>.map fun j => match j with | .arr a => a.toList.filterMap (·.getStr?.toOption) | _ => []))
  let docs ← declarations (← IO.FS.readBinFile declarationData)
  let pagePath := System.FilePath.mk directory / "index.html"
  let page := pagePath.toString
  let text ← IO.FS.readBinFile pagePath
  let shown := sorted ((scan theoremP "data-binding=\"kw-occ" text).toList.map fun (_, _, (s, e)) => str text s e)
  if shown != listed then
    let differing := sorted ((dedup shown).filter (!listed.contains ·) ++ (dedup listed).filter (!shown.contains ·))
    fail s!"{page}: shows {shown.length} theorems; comparator.json lists {listed.length}; differing: {pyList differing}"
  let proofs := scan proofP "<span class=\"inter-text\">" text
  let text := splice text (proofs.map fun (s, e, _) => (s, e, .empty))
  let warnings := scan warningP "<span class=\"has-info warning\"" text
  let text := splice text (warnings.map fun (s, e, (a, b)) => (s, e, text.extract a b))
  let others := ["class=\"has-info warning\"", "class=\"has-info error\"", "class=\"verso-message warning\"",
    "class=\"verso-message error\""].foldl (fun n m => n + (scan (lit m) m text).size) 0
  if proofs.size != listed.length || warnings.size != listed.length || others != 0 then
    fail s!"{page}: {proofs.size} `:= sorry` and {warnings.size} warnings about it removed for {listed.length} theorems, {others} other warnings or errors"
  -- Each name becomes a link; the name of a theorem where it is stated, shorter.
  let prefixName := "JsonLib.Guarantee."
  let mut missing := []
  let mut statements := 0
  let mut edits := #[]
  let consts := scan constP constMark text
  for (s, e, ns, ne, attrEnd, tagEnd, textEnd) in consts.map fun (s, e, (a, b, c, d, f)) => (s, e, a, b, c, d, f) do
    let name := str text ns ne
    let mut shownText := str text tagEnd textEnd
    match docs[htmlUnescape name]? with
    | none => missing := missing ++ [name]
    | some (_, _, link) =>
      if (findFrom (text.extract ne attrEnd) (bytes "id=\"") 0).isSome && name.startsWith prefixName && shownText == name then
        statements := statements + 1
        shownText := name.drop prefixName.length |>.toString
      let href := "../api/" ++ (if link.startsWith "./" then link.drop 2 |>.toString else link)
      edits := edits.push (s, e, bytes s!"{str text s tagEnd}<a class=\"api-link\" href=\"{htmlEscape href}\">{shownText}</a></span>")
  if !missing.isEmpty || consts.isEmpty || statements != listed.length then
    fail s!"{page}: {consts.size} names, {statements} of {listed.length} theorem names shortened; without an entry in the API reference: {pyList (sorted (dedup missing))}"
  -- On the site itself the link works, so the remark "(once it is published)" of the file is dropped.
  let text := bytes ((String.fromUTF8! (splice text edits)).replace "https://faenuccio.github.io/lean_json_verif/api/" "../api/")
  let text := splice text ((scan onceP "(once it is" text).map fun (s, e, _) =>
    (((List.range s).reverse.takeWhile fun k => isWs text[k]!).foldl (fun _ k => k) s, e, .empty))
  IO.FS.writeBinFile pagePath text
  -- The second copy: the address stays valid, for the search too, which links there.
  IO.FS.writeFile (System.FilePath.mk directory / "ChallengeLib" / "index.html")
    ("<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><title>Guarantees</title>\n" ++
     "<meta http-equiv=\"refresh\" content=\"0; url=../\">\n" ++
     "<script>location.replace(\"../\" + location.hash)</script></head>\n" ++
     "<body><a href=\"../\">The guarantees</a></body></html>\n")
  IO.println s!"{page}: {listed.length} statements, {consts.size} names linked to the API reference"
  return 0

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

def hideInternal (markedFile api guarantees : String) : IO UInt32 := do
  let failH {α : Type} (message : String) : IO α := fail s!"hide_internal: {message}"
  let apiDir := System.FilePath.mk api
  let marked := dedup (((← IO.FS.readFile markedFile).splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))
  if marked.isEmpty then failH "no marked names were given"
  let dataPath := apiDir / "declarations" / "declaration-data.bmp"
  let data ← IO.FS.readBinFile dataPath
  let decls ← declarations data
  -- The names that the page of the guarantees links to: `data-binding="const-NAME"[^>]*><a class="api-link"`.
  let page ← IO.FS.readBinFile (System.FilePath.mk guarantees)
  let linked : Std.HashSet String := Std.HashSet.ofList <|
    ((scan (do lit "data-binding=\"const-"; let n ← notQuote; lit "\""; discard (skipWhile (· != byte '>'))
               lit "><a class=\"api-link\""; pure n) "data-binding=\"const-" page).toList.map fun (_, _, (s, e)) => htmlUnescape (str page s e))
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
  | ["guarantees", comparator, declarationData, directory] => guarantees comparator declarationData directory
  | ["hide-internal", marked, api, guarantees] => hideInternal marked api guarantees
  | _ => throw (IO.userError
      "Usage: pages guarantees COMPARATOR.json DECLARATION-DATA GUARANTEES-DIRECTORY\n       pages hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE")
