/-
# Finish the pages of the documentation site

Two steps of `docs/site/build.sh`, as two commands of this one script. It needs Lean core only, so it runs as

    lean --run scripts/pages.lean guarantees COMPARATOR.json DECLARATION-DATA GUARANTEES-DIRECTORY
    lean --run scripts/pages.lean hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE

## `guarantees`: the page of the guarantees

Finishes the page that Verso makes of `ChallengeLib.lean`.

1. In `ChallengeLib.lean` every theorem ends in `:= sorry` on purpose: the file states the theorems, and `lake comparator`
   checks that `JsonLibVerif/Guarantees.lean` proves exactly these statements. On the page the proofs would only
   distract, and Lean's warning "declaration uses `sorry`" would underline every name. Both are removed.
2. Each name in a statement becomes a link to its entry in the API reference that doc-gen4 makes (`../api/`); the name
   of each theorem leads to its proof, in `JsonLibVerif.Guarantees`. The hover stays.
3. The name of each theorem is shown without `JsonLib.Guarantee.`, which all share. Only the text shown changes.
4. Links to the published API reference become relative, so that they also work in the artifact of a pull request, and
   the remark that the site may not be published yet is dropped.
5. Verso makes the same page twice, also as `ChallengeLib/index.html`; that one becomes a redirection to the first.

It fails if the page does not show exactly the theorems that `comparator.json` lists, with as many `:= sorry` and as
many such warnings, if any other warning or error is on the page, or if a name has no entry in the API reference. So a
change in how Verso writes the page stops the build instead of leaving `sorry` in view or the names without links.

## `hide-internal`: the names marked `@[json_internal]`

Leaves the names marked `@[json_internal]` out of the API reference that doc-gen4 makes.

Some names of `JsonLib` are public only because public definitions, derived code or the proofs need them, and cannot move
into `JsonLib.Internal`: `json_lib/JsonLib/Internal/Tag.lean` says which, and `json_lib/scripts/api_dump.lean --marked`
lists them with the names below them. doc-gen4 has no option to leave names out, so its pages are changed here:

1. The entry of each marked name is removed from the page of its module: the declaration (`<div class="decl">`), a field
   of a structure or a constructor (`<li>`), and its line in the list of the module's names. The constructor of a
   structure is the `id` of the list of its fields; only the `id` is removed.
2. A link to a removed entry, from any page of `JsonLib`, `JsonLibVerif` or `JsonSpec`, becomes its text, without the link.
3. The name is removed from `declarations/declaration-data.bmp`, which the search reads.

A marked name that the page of the guarantees links to stays, with its entry, so that no link of that page breaks: the
guarantees state what they state in these names. They are printed.

It fails if a marked name in the search data has no entry that can be removed, if a removed name is still found afterwards,
or if no name is removed: so a change in how doc-gen4 writes its pages stops the build instead of showing the names.

The pages are handled as bytes: everything that is looked for is ASCII.
-/
import Lean.Data.Json
open Lean

/-! ## Bytes -/

/-- The text between two places of some bytes. -/
def bytesStr (b : ByteArray) (s e : Nat) : String := String.fromUTF8! (b.extract s e)

/-- Whether `needle` stands in `hay` at `i`. -/
def standsAt (hay needle : ByteArray) (i : Nat) : Bool := Id.run do
  if i + needle.size > hay.size then return false
  for n in [0:needle.size] do
    if hay[i + n]! != needle[n]! then return false
  return true

/-- The first place at or after `from` where `needle` stands in `hay`. -/
def findFrom (hay needle : ByteArray) (start : Nat) : Option Nat := Id.run do
  if needle.size == 0 then return some start
  let first := needle[0]!
  let mut i := start
  while i + needle.size <= hay.size do
    if hay[i]! == first && standsAt hay needle i then return some i
    i := i + 1
  return none

/-- The last place before `bound` where `needle` stands in `hay`, wholly before `bound`. -/
def rfindBefore (hay needle : ByteArray) (bound : Nat) : Option Nat := Id.run do
  if needle.size > bound then return none
  let mut i := bound - needle.size
  repeat
    if standsAt hay needle i then return some i
    if i == 0 then break
    i := i - 1
  return none

def oneByte (b : UInt8) : ByteArray := ByteArray.mk #[b]

def bytes (s : String) : ByteArray := s.toUTF8

/-- The bytes of a part of `t`, replaced by `r`. -/
def replaceRange (t : ByteArray) (s e : Nat) (r : ByteArray := ByteArray.empty) : ByteArray :=
  t.extract 0 s ++ r ++ t.extract e t.size

def readBytes (p : System.FilePath) : IO ByteArray := IO.FS.readBinFile p

def fail (message : String) : IO α := do
  IO.eprintln message
  IO.Process.exit 1

/-- A word character, for `\b`. -/
def isWordByte (b : UInt8) : Bool :=
  (b >= 'a'.toNat.toUInt8 && b <= 'z'.toNat.toUInt8) || (b >= 'A'.toNat.toUInt8 && b <= 'Z'.toNat.toUInt8) ||
    (b >= '0'.toNat.toUInt8 && b <= '9'.toNat.toUInt8) || b == '_'.toNat.toUInt8

/-! ## HTML text and Python's way to show it -/

/-- `html.escape(s, quote=True)` of Python. -/
def htmlEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | '\'' => acc ++ "&#x27;"
    | c => acc.push c

/-- A number in hexadecimal. -/
def parseHex (l : List Char) : Option Nat :=
  if l.isEmpty || !l.all Char.isHexDigit then none
  else some (l.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0)

/-- `html.unescape` of Python, for the entities that occur in names: the five of `htmlEscape`, `&apos;`, and numbers. -/
def htmlUnescape (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '&' then
      let mut j := i + 1
      while j < cs.size && j < i + 12 && cs[j]! != ';' && cs[j]! != '&' do j := j + 1
      if j < cs.size && cs[j]! == ';' then
        let body := String.ofList (cs.extract (i + 1) j).toList
        let decoded : Option Char :=
          match body with
          | "amp" => some '&' | "lt" => some '<' | "gt" => some '>' | "quot" => some '"' | "apos" => some '\''
          | _ =>
            if body.startsWith "#x" || body.startsWith "#X" then (parseHex (body.toList.drop 2)).map Char.ofNat
            else if body.startsWith "#" then (String.ofList (body.toList.drop 1)).toNat?.map Char.ofNat
            else none
        if let some c := decoded then
          out := out.push c
          i := j + 1
          continue
    out := out.push cs[i]!
    i := i + 1
  return out

/-- Python's `repr` of a string. -/
def pyStr (s : String) : String :=
  let quote := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let body := s.foldl (init := "") fun acc c =>
    if c == quote || c == '\\' then (acc.push '\\').push c
    else if c == '\n' then acc ++ "\\n" else if c == '\t' then acc ++ "\\t" else acc.push c
  (String.singleton quote) ++ body ++ (String.singleton quote)

def pyList (l : List String) : String := "[" ++ ", ".intercalate (l.map pyStr) ++ "]"

def sortedStrings (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

def dedup (l : List String) : List String := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! ## A small matcher for regular expressions

The patterns of `guarantees` are those of the Python script that this one replaces, written out as they were. This supports
what they use: characters, `.`, `\s`, `\d`, `[...]` and `[^...]`, groups `(...)`, `(?:...)` and `(?=...)`, `|`, and `*`, `+`,
`?` and the lazy `*?`, `+?`. Repeating is of a single character, or `?` of anything. A match is the first at the place
that comes first, with the first choice of the alternatives that leads to a match: as in Python. -/

inductive Item where
  | byte (b : UInt8)
  | space
  | digit

inductive Re where
  | lit (b : UInt8)
  | any
  | cls (neg : Bool) (items : List Item)
  | seq (rs : List Re)
  | alt (rs : List Re)
  | rep (r : Re) (min : Nat) (max : Option Nat) (lazy : Bool)
  | grp (n : Nat) (r : Re)
  | look (r : Re)

abbrev Caps := Array (Option (Nat × Nat))

def Item.has (i : Item) (b : UInt8) : Bool :=
  match i with
  | .byte c => b == c
  | .space => b == 32 || (b >= 9 && b <= 13)
  | .digit => b >= 48 && b <= 57

/-- Whether a one-byte pattern matches the byte `b`. -/
def Re.one (r : Re) (b : UInt8) : Bool :=
  match r with
  | .lit c => b == c
  | .any => true
  | .cls neg items => items.any (·.has b) != neg
  | _ => false

def Re.single : Re → Bool
  | .lit _ | .any | .cls .. => true
  | _ => false

instance : Inhabited Re := ⟨.any⟩

def escapeItem (c : Char) : Item :=
  match c with
  | 's' => .space
  | 'd' => .digit
  | c => .byte c.toNat.toUInt8

/-- The items of a class, up to `]`. -/
partial def parseItems (p : Array Char) (acc : List Item) (j : Nat) : List Item × Nat :=
  match p[j]? with
  | none => (acc, j)
  | some ']' => (acc, j + 1)
  | some '\\' => parseItems p (acc ++ [escapeItem p[j + 1]!]) (j + 2)
  | some c => parseItems p (acc ++ [.byte c.toNat.toUInt8]) (j + 1)

def quantifier (p : Array Char) (atom : Re) (i : Nat) : Re × Nat :=
  let lazy := p[i + 1]? == some '?'
  let step := if lazy then 2 else 1
  match p[i]? with
  | some '*' => (.rep atom 0 none lazy, i + step)
  | some '+' => (.rep atom 1 none lazy, i + step)
  | some '?' => (.rep atom 0 (some 1) lazy, i + step)
  | _ => (atom, i)

mutual
/-- Parser of the pattern: `(pattern, position, number of groups)`. -/
partial def parseAlt (p : Array Char) (i : Nat) (ng : Nat) : Re × Nat × Nat :=
  let (first, i, ng) := parseSeq p i ng
  let rec more (acc : List Re) (i ng : Nat) : List Re × Nat × Nat :=
    if p[i]? == some '|' then
      let (r, i, ng) := parseSeq p (i + 1) ng
      more (acc ++ [r]) i ng
    else (acc, i, ng)
  let (alts, i, ng) := more [first] i ng
  ((if alts.length == 1 then first else .alt alts), i, ng)

partial def parseSeq (p : Array Char) (i : Nat) (ng : Nat) : Re × Nat × Nat :=
  let rec go (acc : List Re) (i ng : Nat) : List Re × Nat × Nat :=
    match p[i]? with
    | none | some '|' | some ')' => (acc, i, ng)
    | some _ =>
      let (atom, i, ng) := parseAtom p i ng
      let (atom, i) := quantifier p atom i
      go (acc ++ [atom]) i ng
  let (rs, i, ng) := go [] i ng
  (.seq rs, i, ng)

partial def parseAtom (p : Array Char) (i : Nat) (ng : Nat) : Re × Nat × Nat :=
  match p[i]? with
  | some '(' =>
    if p[i + 1]? == some '?' && p[i + 2]? == some ':' then
      let (r, j, ng) := parseAlt p (i + 3) ng
      (r, j + 1, ng)
    else if p[i + 1]? == some '?' && p[i + 2]? == some '=' then
      let (r, j, ng) := parseAlt p (i + 3) ng
      (.look r, j + 1, ng)
    else
      let (r, j, ng') := parseAlt p (i + 1) (ng + 1)
      (.grp (ng + 1) r, j + 1, ng')
  | some '[' =>
    let neg := p[i + 1]? == some '^'
    let (its, j) := parseItems p [] (if neg then i + 2 else i + 1)
    (.cls neg its, j, ng)
  | some '.' => (.any, i + 1, ng)
  | some '\\' =>
    match escapeItem p[i + 1]! with
    | .byte b => (.lit b, i + 2, ng)
    | it => (.cls false [it], i + 2, ng)
  | some c => (.lit c.toNat.toUInt8, i + 1, ng)
  | none => (.seq [], i, ng)
end

/-- The pattern, and its number of groups. -/
def compile (pattern : String) : Re × Nat :=
  let (r, _, ng) := parseAlt pattern.toList.toArray 0 0
  (r, ng)

/-- Matches `re` at `i`, then `k`; the first way that gets to the end. -/
partial def matchAt (re : Re) (t : ByteArray) (i : Nat) (caps : Caps) (k : Nat → Caps → Option (Nat × Caps)) :
    Option (Nat × Caps) :=
  match re with
  | .lit _ | .any | .cls .. => if i < t.size && re.one t[i]! then k (i + 1) caps else none
  | .seq rs =>
    match rs with
    | [] => k i caps
    | r :: rest => matchAt r t i caps fun j c => matchAt (.seq rest) t j c k
  | .alt rs => rs.findSome? fun r => matchAt r t i caps k
  | .grp n r => matchAt r t i caps fun j c => k j (c.set! n (some (i, j)))
  | .look r => if (matchAt r t i caps fun j c => some (j, c)).isSome then k i caps else none
  | .rep r mn mx lazy =>
    if r.single then
      -- How many times it fits, at most `mx`.
      let n := Id.run do
        let mut n := 0
        while i + n < t.size && r.one t[i + n]! && mx.all (n < ·) do n := n + 1
        return n
      if n < mn then none
      else if lazy then
        (List.range (n - mn + 1)).findSome? fun c => k (i + mn + c) caps
      else
        ((List.range (n - mn + 1)).reverse).findSome? fun c => k (i + mn + c) caps
    else
      -- `?` of anything
      if lazy then (k i caps).orElse fun _ => matchAt r t i caps k
      else (matchAt r t i caps k).orElse fun _ => k i caps

/-- A match: where it begins and ends, and its groups. -/
structure Found where
  start : Nat
  stop : Nat
  caps : Caps

def Found.group (f : Found) (t : ByteArray) (n : Nat) : String :=
  match f.caps[n]! with
  | some (s, e) => bytesStr t s e
  | none => ""

/-- The first match at or after `from`. -/
def search (re : Re × Nat) (t : ByteArray) (start : Nat) : Option Found := Id.run do
  let (r, ng) := re
  let first? : Option UInt8 :=
    match r with
    | .seq (.lit b :: _) => some b
    | _ => none
  let mut i := start
  while i <= t.size do
    if first?.all (fun b => i < t.size && t[i]! == b) then
      if let some (e, caps) := matchAt r t i (Array.replicate (ng + 1) none) (fun j c => some (j, c)) then
        return some ⟨i, e, caps⟩
    i := i + 1
  return none

/-- All matches, from left to right, none inside another. -/
def findAll (re : Re × Nat) (t : ByteArray) : Array Found := Id.run do
  let mut out := #[]
  let mut pos := 0
  repeat
    match search re t pos with
    | none => break
    | some f =>
      out := out.push f
      pos := if f.stop > f.start then f.stop else f.stop + 1
  return out

/-- The text with each match replaced by `f` of it, and the number of matches. -/
def subn (re : Re × Nat) (t : ByteArray) (f : Found → StateM (Array String) String) : ByteArray × Nat := Id.run do
  let mut out := ByteArray.empty
  let mut last := 0
  let ms := findAll re t
  for m in ms do
    out := out ++ t.extract last m.start ++ bytes (f m |>.run' #[])
    last := m.stop
  return (out ++ t.extract last t.size, ms.size)

/-! ## Reading and writing the search data as Python does -/

/-- `json.dumps(value, separators=(",", ":"))`: compact, the non-ASCII characters as `\uXXXX`. -/
def dumpString (s : String) (out : ByteArray) : ByteArray := Id.run do
  let hex (n : Nat) : String :=
    let d := Nat.toDigits 16 n
    String.ofList (List.replicate (4 - d.length) '0' ++ d)
  let mut out := out.push '"'.toNat.toUInt8
  for c in s.toList do
    let n := c.toNat
    if c == '"' then out := out ++ bytes "\\\""
    else if c == '\\' then out := out ++ bytes "\\\\"
    else if c == '\n' then out := out ++ bytes "\\n"
    else if c == '\r' then out := out ++ bytes "\\r"
    else if c == '\t' then out := out ++ bytes "\\t"
    else if n == 8 then out := out ++ bytes "\\b"
    else if n == 12 then out := out ++ bytes "\\f"
    else if n >= 32 && n < 127 then out := out.push n.toUInt8
    else if n < 0x10000 then out := out ++ bytes ("\\u" ++ hex n)
    else
      let m := n - 0x10000
      out := out ++ bytes ("\\u" ++ hex (0xD800 + m / 1024) ++ "\\u" ++ hex (0xDC00 + m % 1024))
  return out.push '"'.toNat.toUInt8

partial def dump (j : Json) (out : ByteArray) : ByteArray :=
  match j with
  | .null => out ++ bytes "null"
  | .bool b => out ++ bytes (if b then "true" else "false")
  | .num n => out ++ bytes n.toString
  | .str s => dumpString s out
  | .arr a => Id.run do
    let mut out := out.push '['.toNat.toUInt8
    let mut first := true
    for v in a do
      if !first then out := out.push ','.toNat.toUInt8
      first := false
      out := dump v out
    return out.push ']'.toNat.toUInt8
  | .obj o => Id.run do
    let mut out := out.push '{'.toNat.toUInt8
    let mut first := true
    for (k, v) in o.toList do
      if !first then out := out.push ','.toNat.toUInt8
      first := false
      out := dump v ((dumpString k out).push ':'.toNat.toUInt8)
    return out.push '}'.toNat.toUInt8

def readJson (p : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (String.fromUTF8! (← readBytes p)))

def strings (j : Json) : List String :=
  match j with
  | .arr a => a.toList.filterMap fun v => match v with | .str s => some s | _ => none
  | _ => []

def docLink (docs : Json) (name : String) : Option String :=
  match docs.getObjVal? name with
  | .ok entry => match entry.getObjVal? "docLink" with | .ok (.str s) => some s | _ => none
  | .error _ => none

def removePrefix (s p : String) : String := if s.startsWith p then s.drop p.length |>.toString else s

/-! ## `guarantees` -/

def prefixName : String := "JsonLib.Guarantee."
def siteUrl : String := "https://faenuccio.github.io/lean_json_verif/api/"

def theoremRe := compile
  r#"data-binding="kw-occ-Lean\.Parser\.Command\.theorem-\d+"[^>]*>theorem</span>.*?<span class="const token" data-binding="const-([^"]+)""#
-- `:=`, the whitespace after it, and `sorry`.
def proofRe := compile
  (r#"<span class="inter-text">\s*</span>"# ++
   r#"<span class="built-in delim token" data-binding="kw-occ-Lean\.Parser\.Command\.declValSimple-\d+"[^>]*>:=</span>"# ++
   r#"<span class="inter-text">\s*</span>"# ++
   r#"<span class="keyword token" data-binding="kw-occ-Lean\.Parser\.Term\.sorry-\d+"[^>]*>sorry</span>"#)
-- The warning and its hover. It wraps the name of the theorem, sometimes also the line break and the word `theorem`
-- before it; the line break is removed too, as it would open the box with an empty line.
def warningRe := compile
  (r#"<span class="has-info warning"[^>]*><span class="hover-container"><span class="hover-info messages">"# ++
   r#"<code class="verso-message warning"><span class="text"></span><span class="text">declaration uses `</span>"# ++
   r#"<span class="highlighted"><span class="inter-text"></span><span class="unknown token" data-binding>sorry</span>"# ++
   r#"<span class="inter-text"></span></span><span class="text">`</span></code></span></span>"# ++
   r#"(?:<span class="inter-text">\s*</span>(?=<span class="keyword token"[^>]*>theorem</span>))?"# ++
   r#"((?:<span class="keyword token"[^>]*>theorem</span><span class="inter-text"> </span>)?"# ++
   r#"<span class="const token"[^>]*>[^<]*</span>)</span>"#)
def otherRe := compile r#"class="has-info (warning|error)"|class="verso-message (warning|error)""#
-- A name in the code; the name of a theorem where it is stated carries an `id`.
def constRe := compile r#"(<span class="const token" data-binding="const-([^"]+)"([^>]*)>)([^<]*)</span>"#
def onceRe := compile r#"\s*\(once it is\s+published\)"#

def guarantees (comparator declarations directory : String) : IO UInt32 := do
  let listed := sortedStrings (strings ((← IO.ofExcept ((← readJson comparator).getObjVal? "theorem_names"))))
  let docs ← IO.ofExcept ((← readJson declarations).getObjVal? "declarations")
  let pagePath := System.FilePath.mk directory / "index.html"
  let page := pagePath.toString
  let mut text ← readBytes pagePath
  let shown := sortedStrings ((findAll theoremRe text).toList.map (·.group text 1))
  if shown != listed then
    let differing := sortedStrings ((dedup shown).filter (!listed.contains ·) ++ (dedup listed).filter (!shown.contains ·))
    fail s!"{page}: shows {shown.length} theorems; comparator.json lists {listed.length}; differing: {pyList differing}"
  let (t1, proofs) := subn proofRe text fun _ => pure ""
  let (t2, warnings) := subn warningRe t1 fun f => pure (f.group t1 1)
  text := t2
  let others := (findAll otherRe text).size
  if proofs != listed.length || warnings != listed.length || others != 0 then
    fail s!"{page}: {proofs} `:= sorry` and {warnings} warnings about it removed for {listed.length} theorems, {others} other warnings or errors"
  -- Each name becomes a link; the name of a theorem where it is stated, shorter.
  let mut missing : List String := []
  let mut statements := 0
  let mut names := 0
  let mut out := ByteArray.empty
  let mut last := 0
  for m in findAll constRe text do
    names := names + 1
    let opening := m.group text 1
    let name := m.group text 2
    let attributes := m.group text 3
    let mut shownText := m.group text 4
    out := out ++ text.extract last m.start
    last := m.stop
    match docLink docs (htmlUnescape name) with
    | none =>
      missing := missing ++ [name]
      out := out ++ text.extract m.start m.stop
    | some link =>
      if (attributes.splitOn "id=\"").length > 1 && name.startsWith prefixName && shownText == name then
        statements := statements + 1
        shownText := name.drop prefixName.length |>.toString
      let href := "../api/" ++ removePrefix link "./"
      out := out ++ bytes s!"{opening}<a class=\"api-link\" href=\"{htmlEscape href}\">{shownText}</a></span>"
  text := out ++ text.extract last text.size
  if !missing.isEmpty || names == 0 || statements != listed.length then
    fail s!"{page}: {names} names, {statements} of {listed.length} theorem names shortened; without an entry in the API reference: {pyList (sortedStrings (dedup missing))}"
  -- On the site itself the link works, so the remark "(once it is published)" of the file is dropped.
  let replaced := String.fromUTF8! text |>.replace siteUrl "../api/"
  let (finished, _) := subn onceRe (bytes replaced) fun _ => pure ""
  IO.FS.writeBinFile pagePath finished
  -- The second copy: the address stays valid, for the search too, which links there.
  IO.FS.writeFile (System.FilePath.mk directory / "ChallengeLib" / "index.html")
    ("<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><title>Guarantees</title>\n" ++
     "<meta http-equiv=\"refresh\" content=\"0; url=../\">\n" ++
     "<script>location.replace(\"../\" + location.hash)</script></head>\n" ++
     "<body><a href=\"../\">The guarantees</a></body></html>\n")
  IO.println s!"{page}: {listed.length} statements, {names} names linked to the API reference"
  return 0

/-! ## `hide-internal` -/

/-- The end of the tag `<name ...>` or `</name>` that begins at `p`: whether it closes, its name, and where it ends. A name is
lower-case letters that no letter, digit or `_` follows. -/
def tagAt (t : ByteArray) (p : Nat) : Option (Bool × String × Nat) := do
  guard (t[p]? == some '<'.toNat.toUInt8)
  let closing := t[p + 1]? == some '/'.toNat.toUInt8
  let s := if closing then p + 2 else p + 1
  let mut e := s
  while e < t.size && t[e]! >= 'a'.toNat.toUInt8 && t[e]! <= 'z'.toNat.toUInt8 do e := e + 1
  guard (e > s)
  guard (e >= t.size || !isWordByte t[e]!)
  let close ← findFrom t (bytes ">") e
  -- `[^>]*>`: nothing but the first `>`
  pure (closing, bytesStr t s e, close + 1)

/-- The end of the element whose start tag begins at `start`, counting the tags of its name. -/
def elementAt (t : ByteArray) (start : Nat) : IO Nat := do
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

/-- Remove the element whose start tag contains `marker`; the new text and the number removed, 0 or 1. The constructor of a
structure is the `id` of the list of its fields, of which only the `id` goes. -/
def removeElement (t : ByteArray) (marker : String) : IO (ByteArray × Nat) := do
  let m := bytes marker
  let some i := findFrom t m 0 | return (t, 0)
  let start := (rfindBefore t (bytes "<") i).getD 0  -- the `<` before the marker always exists
  if standsAt t (bytes "<ul class=\"structure_fields\"") start then
    return (replaceRange t i (i + m.size), 1)
  return (replaceRange t start (← elementAt t start), 1)

/-- The names that stand after `id="` or `#` and before the next `"`, found in `names`: the first, as Python's pattern
`(?:id="|#)(?:names)"` finds it. -/
def stillThere (t : ByteArray) (names : Std.HashSet String) : Option String := Id.run do
  let idMark := bytes "id=\""
  let quote := '"'.toNat.toUInt8
  for i in [0:t.size] do
    let b := t[i]!
    if b == 'i'.toNat.toUInt8 && standsAt t idMark i then
      let s := i + idMark.size
      if let some e := findFrom t (oneByte quote) s then
        if names.contains (bytesStr t s e) then return some (bytesStr t i (e + 1))
    if b == '#'.toNat.toUInt8 then
      if let some e := findFrom t (oneByte quote) (i + 1) then
        if names.contains (bytesStr t (i + 1) e) then return some (bytesStr t i (e + 1))
  return none

/-- The links `<a href="PAGE#NAME">TEXT</a>` to one of `names`, each as its text; the new page and the number of links. -/
def unlink (t : ByteArray) (names : Std.HashSet String) : ByteArray × Nat := Id.run do
  let open_ := bytes "<a href=\""
  let closeA := bytes "</a>"
  let quote := '"'.toNat.toUInt8
  let hash := '#'.toNat.toUInt8
  let mut out := ByteArray.empty
  let mut last := 0
  let mut n := 0
  let mut p := 0
  repeat
    let some i := findFrom t open_ p | break
    p := i + 1
    -- `[^"#]*#`
    let mut j := i + open_.size
    while j < t.size && t[j]! != quote && t[j]! != hash do j := j + 1
    if j >= t.size || t[j]! != hash then continue
    let some e := findFrom t (oneByte quote) (j + 1) | continue
    if !names.contains (bytesStr t (j + 1) e) || t[e + 1]? != some '>'.toNat.toUInt8 then continue
    let some c := findFrom t closeA (e + 2) | continue
    out := out ++ t.extract last i ++ t.extract (e + 2) c
    last := c + closeA.size
    n := n + 1
    p := last
  if n == 0 then return (t, 0)
  return (out ++ t.extract last t.size, n)

/-- All the files `.html` below `dir`, sorted. -/
partial def htmlBelow (dir : System.FilePath) : IO (Array System.FilePath) := do
  if !(← dir.pathExists) then return #[]
  let mut out := #[]
  for e in (← dir.readDir) do
    if (← e.path.isDir) then out := out ++ (← htmlBelow e.path)
    else if e.path.extension == some "html" then out := out.push e.path
  return out

def hideInternal (markedFile api guarantees : String) : IO UInt32 := do
  let failH {α : Type} (message : String) : IO α := fail s!"hide_internal: {message}"
  let apiDir := System.FilePath.mk api
  let marked : List String := ((← IO.FS.readFile markedFile).splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let markedSet : Std.HashSet String := Std.HashSet.ofList marked
  let dataPath := apiDir / "declarations" / "declaration-data.bmp"
  let data ← readJson dataPath
  let declarations ← IO.ofExcept (data.getObjVal? "declarations")
  if marked.isEmpty then failH "no marked names were given"
  -- The names that the page of the guarantees links to: `data-binding="const-NAME"[^>]*><a class="api-link"`.
  let page ← readBytes (System.FilePath.mk guarantees)
  let mut linked : Std.HashSet String := {}
  let mark := bytes "data-binding=\"const-"
  let mut p := 0
  repeat
    let some i := findFrom page mark p | break
    p := i + 1
    let s := i + mark.size
    let some e := findFrom page (oneByte '"'.toNat.toUInt8) s | break
    if e == s then continue
    let some g := findFrom page (bytes ">") e | break
    if standsAt page (bytes "<a class=\"api-link\"") (g + 1) then
      linked := linked.insert (htmlUnescape (bytesStr page s e))
  let isPresent (n : String) : Bool := (declarations.getObjVal? n).toOption.isSome
  let present := (dedup marked).filter isPresent
  let kept := sortedStrings (present.filter linked.contains)
  let removed := sortedStrings (present.filter (!linked.contains ·))
  if removed.isEmpty then failH s!"none of the {markedSet.size} marked names is in the search data"
  -- By page, in the order of the first name on it.
  let mut byPage : Array (String × List String) := #[]
  for name in removed do
    let some link := docLink declarations name | failH s!"{name}: no link"
    let pg := (removePrefix link "./").splitOn "#" |>.head!
    match byPage.findIdx? (·.1 == pg) with
    | some k => byPage := byPage.modify k fun (a, l) => (a, l ++ [name])
    | none => byPage := byPage.push (pg, [name])
  for (pg, ns) in byPage do
    let path := apiDir / pg
    let mut text ← readBytes path
    for name in ns do
      let anchor := htmlEscape name
      let (t', n) ← removeElement text s!"id=\"{anchor}\""
      text := t'
      if n != 1 then failH s!"{name}: no element with its id in {pg}"
      -- Its line in the list of names of the module, if it has one there.
      if let some i := findFrom text (bytes s!"href=\"#{anchor}\"") 0 then
        let some start := rfindBefore text (bytes "<div class=\"nav_link\">") i
          | failH s!"{name}: a link to it in {pg} that is not in the list of names"
        text := replaceRange text start (← elementAt text start)
    IO.FS.writeBinFile path text
  -- The pages of `JsonLib`, `JsonLibVerif` and `JsonSpec`.
  let mut pages : Array System.FilePath := #[]
  for e in (← apiDir.readDir) do
    let n := e.fileName
    if (n.startsWith "JsonLib" || n.startsWith "JsonSpec") && n.endsWith ".html" then pages := pages.push e.path
  for d in ["JsonLib", "JsonLibVerif", "JsonSpec"] do pages := pages ++ (← htmlBelow (apiDir / d))
  let escaped : Std.HashSet String := Std.HashSet.ofList (removed.map htmlEscape)
  let mut unlinked := 0
  for path in pages do
    let (text, n) := unlink (← readBytes path) escaped
    if n > 0 then
      unlinked := unlinked + n
      IO.FS.writeBinFile path text
    if let some found := stillThere text escaped then
      let rel := (path.toString.drop (apiDir.toString.length + 1)).toString
      failH s!"{rel} still shows {found}"
  -- Out of the search data.
  let mut decls := declarations
  for name in removed do
    match decls with
    | .obj o => decls := .obj (o.erase name)
    | _ => pure ()
  let data' := match data with
    | .obj o => Json.obj (o.insert "declarations" decls)
    | j => j
  IO.FS.writeBinFile dataPath (dump data' ByteArray.empty)
  IO.println s!"{apiDir}: {removed.length} marked names removed, {unlinked} links to them turned into text; kept, as the guarantees link to them: {if kept.isEmpty then "none" else ", ".intercalate kept}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["guarantees", comparator, declarations, directory] => guarantees comparator declarations directory
  | ["hide-internal", marked, api, guarantees] => hideInternal marked api guarantees
  | _ => throw (IO.userError
      "Usage: lean --run pages.lean guarantees COMPARATOR.json DECLARATION-DATA GUARANTEES-DIRECTORY\n       lean --run pages.lean hide-internal MARKED-NAMES API-DIRECTORY GUARANTEES-PAGE")
