/-
The public interface of the library, one line for each name, sorted by name: its kind, the name, and its type (for a theorem, its
statement). The committed result is `json_lib/api/JsonLib.api`, and CI fails if the library no longer gives it, so that a
public name does not change unnoticed. To update it after a change of the interface:

    cd json_lib && lake build && lake env lean --run scripts/api_dump.lean > api/JsonLib.api

Left out: `JsonLib.Internal` and `JsonLib.Deriving`, which are not part of the interface; the names marked
`@[json_internal]` and the names below them (`JsonLib/Internal/Tag.lean`), which are not either; private names; and what Lean
generates (recursors, `noConfusion`, `sizeOf_spec`, `injEq`, the equation lemmas, the functions of derived instances, the parsers
of rules of syntax).
With `--all`, also `JsonLib.Internal`, `JsonLib.Deriving`, the marked and the generated names, one line each with the module,
the kind, the name, `doc` or `no-doc` (whether the name has a docstring), and `marked` for a marked name.
With `--marked`, only the marked names and those below them, one on each line: `docs/site/build.sh` leaves them out of the API
reference.
-/
import Lean
open Lean

/-- What Lean generates for a declaration, recognised by the last component of its name. -/
def generatedSuffixes : List String :=
  ["sizeOf_spec", "injEq", "inj", "noConfusionType", "ctorIdx", "ctorElimType", "ctorElim", "ofNat_ctorIdx", "eq_def",
   "congr_simp"]

/-- Whether a name is one that Lean generates: by its last component, or because it lies inside an instance (the `repr`
and `decEq` of a derived instance) or is an auxiliary (`match_`, `proof_`, `eq_1`, `congr_eq_1`, `hcongr_1`, and `name__1` for the parser of a rule of syntax). -/
def generated (n : Name) : Bool :=
  let parts := n.components.map toString
  let last := parts.getLast?.getD ""
  generatedSuffixes.contains last || last.startsWith "match_" || last.startsWith "proof_" ||
    last.startsWith "eq_" || last.startsWith "congr_eq_" || last.startsWith "hcongr_" ||
    (last.splitOn "__").length > 1 ||
    (parts.dropLast.any fun p => p.startsWith "inst")

/-- A type, printed on one line. -/
def oneLine (s : String) : String :=
  let (out, _) := s.foldl (init := ("", false)) fun (acc, gap) c =>
    if c.isWhitespace then (acc, true) else ((if gap && !acc.isEmpty then acc.push ' ' else acc).push c, false)
  out

/-- The extension of the attribute `json_internal` has the name of its declaration (`registerTagAttribute`). -/
def markExtension : Name := `JsonLib.Internal.jsonInternalAttr

/-- The names marked `@[json_internal]`, read from the entries of each imported module. -/
unsafe def markedNames (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for md in env.header.moduleData do
    for (ext, entries) in md.entries do
      if ext == markExtension then
        for e in entries do s := s.insert (unsafeCast e : Name)
  return s

/-- Whether the name or a name above it is marked. -/
partial def isMarked (marks : NameSet) : Name → Bool
  | .anonymous => false
  | n => marks.contains n || isMarked marks n.getPrefix

/-- `importModules` with the environment extensions needs initializers, which only `unsafe` code may run. -/
unsafe def main (args : List String) : IO Unit := do
  let all := args.contains "--all"
  let onlyMarked := args.contains "--marked"
  let mods := match args.filter (fun a => a != "--all" && a != "--marked") with
    | [] => ["JsonLib", "JsonLib.Interop"]
    | ms => ms
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let instances := (Meta.instanceExtension.getState env).instanceNames
  let marks := markedNames env
  -- A change in how the attribute is stored would otherwise leave every name in the list unnoticed.
  if marks.isEmpty then throw (IO.userError s!"no name is marked: is {markExtension} still the extension of `json_internal`?")
  let opts : Options := ({} : Options).set `format.width (100000 : Nat)
  let ctx : Core.Context := { fileName := "<api_dump>", fileMap := default, maxHeartbeats := 0, options := opts }
  let mut out : Array (String × String) := #[]
  for (n, c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`JsonLib).isPrefixOf m do continue
    if isPrivateName n || n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || n.hasMacroScopes then continue
    if c matches .recInfo _ then continue
    let marked := isMarked marks n
    if onlyMarked then
      if marked then out := out.push (n.toString, n.toString)
      continue
    let hidden := (`JsonLib.Internal).isPrefixOf n || (`JsonLib.Deriving).isPrefixOf n
    if !all && (hidden || marked || generated n) then continue
    let kind := if instances.contains n then "instance" else match c with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
    if all then
      let doc := if (← findDocString? env n).isSome then "doc" else "no-doc"
      out := out.push (s!"{m} {n}", s!"{m} {kind} {n} {doc}" ++ (if marked then " marked" else ""))
    else
      let (fmt, _) ← (Meta.MetaM.run' (Meta.ppExpr c.type)).toIO ctx { env }
      out := out.push (n.toString, s!"{kind} {n} : {oneLine (fmt.pretty 100000)}")
  for (_, l) in out.qsort (·.1 < ·.1) do IO.println l
