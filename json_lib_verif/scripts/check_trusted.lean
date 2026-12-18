/-
# Does `ChallengeLib.lean` name every definition that a reader has to trust?

Usage, in a directory where the package is built: `lake env lean scripts/check_trusted.lean`, as `check_library.sh` does. It
reads `ChallengeLib.lean` in the current directory.

The definitions of this package that the statements `JsonLib.Guarantee.*` use, directly or through others, have to be named in
its last section, "What has to be trusted", between backquotes. The beginning of a name may be left out (`bodyStart` for
`JsonLib.Doc.bodyStart`). It is enough if a definition of the same file that is named uses it. The same holds for the functions
of the library that these definitions use. Not followed are the two definitions that rest on the index of a document, for the
reason given in that section, instances, and the types of the examples.
-/
import Lean
import JsonLibVerif

open Lean

/-- What the section explains without its definition. -/
def closed : List Name := [`JsonLib.Doc.Node.Says, `JsonLib.Doc.Node.SaysString]

run_cmd do
  let env ← getEnv
  let module (n : Name) : Name := (env.getModuleIdxFor? n).elim .anonymous fun i => env.header.moduleNames[i.toNat]!
  let ours (n : Name) := (module n).getRoot == `JsonLibVerif
  let skipped (n : Name) := Meta.isInstanceCore env n || (`JsonLib.ExampleTypes).isPrefixOf n
  let isTheorem (n : Name) := (env.find? n).any (·.isTheorem)
  let uses (n : Name) : Array Name := Id.run do
    let some c := env.find? n | return #[]
    if c.isTheorem || skipped n || closed.contains n || !ours n then return #[]
    let ctors := if let .inductInfo i := c then i.ctors.toArray else #[]
    return (c.type.getUsedConstants ++ (c.value?.elim #[] (·.getUsedConstants)) ++ ctors).filter fun m =>
      (module m).getRoot == `JsonLibVerif || (module m).getRoot == `JsonLib
  let reach (start : Array Name) (next : Name → Array Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := start
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      unless seen.contains n do
        seen := seen.insert n
        todo := todo ++ next n
    return seen
  let statements := env.constants.fold (init := #[]) fun l n c =>
    if (`JsonLib.Guarantee).isPrefixOf n && c.isTheorem && !n.isInternalDetail then l.push c else l
  if statements.isEmpty then throwError "there are no statements"
  let direct := statements.flatMap (·.type.getUsedConstants)
  let reached := reach (direct.filter ours) uses
  let text ← IO.FS.readFile "ChallengeLib.lean"
  let trusted := ((text.splitOn "/-! ## What has to be trusted").getD 1 "").splitOn "-/" |>.head!
  if trusted.isEmpty then throwError "ChallengeLib.lean: it has no section \"What has to be trusted\""
  let quoted := (trusted.splitOn "`").toArray.mapIdx (fun i s => if i % 2 == 1 then (s.splitOn " ").head!.toName else .anonymous)
  let named (n : Name) := quoted.any fun q => !q.isAnonymous && q.isSuffixOf n
  let covered := reach (reached.toArray.filter named) fun n => (uses n).filter fun m => module m == module n || !ours m && named m
  let missing := reached.toArray.filter fun n =>
    !covered.contains n && !named n && !skipped n && !isTheorem n && !n.isInternalDetail && !env.isConstructor n &&
      !isAuxRecursor env n && n.getString! != "ctorIdx" && !isNoConfusion env n && !(env.find? n matches some (.recInfo _)) &&
      -- of the library only functions
      (ours n || (!(env.isProjectionFn n) && !(env.find? n matches some (.inductInfo _))))
  unless missing.isEmpty do
    throwError "ChallengeLib.lean: its section on what has to be trusted does not name\n{"\n".intercalate (missing.map fun n => s!"  {n} ({module n})").toList}"
  logInfo m!"ChallengeLib.lean: its section on what has to be trusted names what {statements.size} statements rest on ({reached.size} definitions)"
