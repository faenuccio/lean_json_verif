/-
The names that the library declares, one sorted line each: module, kind, name, and whether it has a docstring.

    cd json_lib && lake build && lake env lean --run scripts/api_dump.lean JsonLib JsonLib.Interop

Left out: private names, the names that Lean marks as internal details, recursors, and `noConfusion`. A prototype for a check in
CI that the public names do not change unnoticed (`docs/proposals/api-stage.md`, section 5.2); it is not run there yet.
-/
import Lean
open Lean

/-- `importModules` with the environment extensions needs initializers, which only `unsafe` code may run. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (args.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let instances := (Meta.instanceExtension.getState env).instanceNames
  let mut out : Array String := #[]
  for (n, c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`JsonLib).isPrefixOf m do continue
    if isPrivateName n || n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || n.hasMacroScopes then continue
    if c matches .recInfo _ then continue
    let kind := if instances.contains n then "instance" else match c with
      | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "recursor"
    let doc := if (← findDocString? env n).isSome then "doc" else "no-doc"
    out := out.push s!"{m} {kind} {n} {doc}"
  for l in out.qsort (· < ·) do IO.println l
