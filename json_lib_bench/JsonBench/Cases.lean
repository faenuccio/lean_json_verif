import JsonBench.Gen

/-!
# The benchmark cases

A case is a JSON text, named so that a child process can rebuild it from its name alone
(`int-1000`, `deep-arr-32000`, …). The cases with a size parameter form doubling series, from
which the parent process estimates how the time grows with the size.
-/

namespace JsonBench

/-- A benchmark case. -/
structure Case where
  /-- The name, from which `Case.ofName?` rebuilds the case. -/
  name : String
  /-- The group, which names a section of the report. -/
  group : String
  /-- For a member of a doubling series: the series and the size parameter. -/
  series : Option (String × Nat) := none
  /-- The input text; `dataDir` is where the downloaded files are. -/
  text : (dataDir : System.FilePath) → IO String
  /-- For the deep cases: the value, built without a parser, for the printers. -/
  jsonlibValue : Option (Unit → JsonLib.Json) := none
  /-- The same value as a `Lean.Json`. -/
  coreValue : Option (Unit → Lean.Json) := none

namespace Case

/-- The downloaded files of nativejson-benchmark. -/
def files : List String := ["canada.json", "twitter.json", "citm_catalog.json"]

/-- The fixed texts with large or extreme exponents. -/
def exponentTexts : List (String × String) :=
  [ ("exp-1e4300", "1e4300"),
    ("exp-neg-1.5e+4300", "-1.5e+4300"),
    ("exp-1e4301", "1e4301"),
    ("exp-1e100000", "1e100000"),
    ("exp-1e100001", "1e100001"),
    ("exp-1e-4300", "1e-4300"),
    ("exp-1e-1000000", "1e-1000000"),
    ("exp-1e-10^18", "1e-1000000000000000000"),
    ("exp-1e-(10^4 digits)", "1e-" ++ Gen.digits 10000),
    ("exp-arr-1e4300x10000", Gen.repeatArray "1e4300" 10000),
    ("exp-arr-1e-1000000x10000", Gen.repeatArray "1e-1000000" 10000) ]

/-- The parameterised families: name prefix, group, generator. -/
def families : List (String × String × (Nat → String)) :=
  [ ("int", "numbers", Gen.integer),
    ("frac", "numbers", Gen.fraction),
    ("deep-arr", "nesting", Gen.deepArrayText),
    ("deep-obj", "nesting", Gen.deepObjectText),
    ("str-plain", "strings", Gen.plainString),
    ("str-escaped", "strings", Gen.escapedString),
    ("str-unicode", "strings", Gen.unicodeString),
    ("obj-members", "collections", Gen.manyMembers),
    ("arr-numbers", "collections", Gen.smallNumbers) ]

/-- The member of family `pfx` with size parameter `n`. -/
def ofFamily (pfx group : String) (gen : Nat → String) (n : Nat) : Case :=
  let base : Case :=
    { name := s!"{pfx}-{n}", group, series := some (pfx, n), text := fun _ => pure (gen n) }
  if pfx == "deep-arr" then
    { base with
      jsonlibValue := some fun _ => Gen.deepArrayJsonLib n
      coreValue := some fun _ => Gen.deepArrayCore n }
  else if pfx == "deep-obj" then
    { base with
      jsonlibValue := some fun _ => Gen.deepObjectJsonLib n
      coreValue := some fun _ => Gen.deepObjectCore n }
  else base

/-- Rebuild a case from its name. -/
def ofName? (name : String) : Option Case :=
  if files.contains name then
    some { name, group := "files", text := fun dir => IO.FS.readFile (dir / name) }
  else match exponentTexts.lookup name with
  | some t => some { name, group := "exponents", text := fun _ => pure t }
  | none =>
    families.findSome? fun (pfx, group, gen) =>
      match (name.dropPrefix? (pfx ++ "-")).bind (·.toNat?) with
      | some n => some (ofFamily pfx group gen n)
      | none => none

/-- `base * 2^k` for `k ≤ steps`. -/
def doubling (base steps : Nat) : List Nat :=
  (List.range (steps + 1)).map fun k => base * 2 ^ k

/-- The sizes of each family in the default run. -/
def sizes (pfx : String) : List Nat :=
  if pfx == "int" || pfx == "frac" then doubling 1000 10          -- 1000 … 1 024 000 digits
  else if pfx.startsWith "deep" then doubling 1000 10             -- depth 1000 … 1 024 000
  else if pfx.startsWith "str" then doubling 1000000 4            -- 1 … 16 million characters
  else doubling 100000 4                                          -- 100 000 … 1 600 000 elements

/-- All the cases of the default run, in report order. -/
def all : List Case :=
  (files.filterMap ofName?) ++
  (families.filter (·.2.1 == "numbers")).flatMap (fun (pfx, g, gen) =>
    (sizes pfx).map (ofFamily pfx g gen)) ++
  (exponentTexts.filterMap fun (n, _) => ofName? n) ++
  (families.filter (·.2.1 != "numbers")).flatMap (fun (pfx, g, gen) =>
    (sizes pfx).map (ofFamily pfx g gen))

end Case

end JsonBench
