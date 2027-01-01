/-
# Whether the routines in C are in

`JsonLib.Internal`: not part of the interface of the library, and it may change without notice.

Thirteen functions have a routine in C (`c/routines.c`): `slice`, `extractString`, `equalFrom` and `ofBytes`
(`JsonLib.Internal.Text`), `pushInteger`, `pushPoint` and `pushString` (`JsonLib.Internal.Write`), `scalarEnd` and `pushRun`
(`JsonLib.Internal.Runs`), `floatOf` (`JsonLib.OfFloat`), `floatAt` (`JsonLib.Internal.Digits`), and `stringEnd` and `indexText`
(`JsonLib.Internal.Index`). Next to each, the routine is `@[extern]` on
a definition that is the function itself, and a `@[csimp]` lemma, proved by `rfl` or a case split, puts it in place of the function
in the code compiled after it.
A command after `c_routine` is elaborated only when the option `JsonLib.Internal.cRoutines` is on, which the lakefile of this package
sets in the fast mode (`lake -R -K cRoutines=true build`), as it compiles and links `c/routines.c`; by default it does neither, and the
library is all in Lean. A command after `lean_routine` is elaborated only when the option is off: where a way of doing something suits
the code in Lean better than the routines (`parseFromFused`, `JsonLib.Doc`).
Elsewhere (a copy of the sources built by another lakefile, as `json_lib_verif/scripts/check_library.sh` does) the option is
off. Proofs see the definitions in Lean in both settings, and no statement depends on the setting.
-/
module

public meta import Lean.Elab.Command

public meta section

/-- On: the routines in C of the library are compiled and linked (by the lakefile of `json_lib`), and the commands after
`c_routine` put them in place of their definitions in Lean. -/
register_option JsonLib.Internal.cRoutines : Bool := {
  defValue := false
  descr := "use the routines in C of JsonLib, which its lakefile compiles and links"
}

namespace JsonLib.Internal

open Lean Elab Command

/-- `c_routine cmd`: `cmd` if the routines in C are in (`JsonLib.Internal.cRoutines`), otherwise nothing. -/
syntax (name := cRoutine) "c_routine " command : command

@[command_elab cRoutine, inherit_doc cRoutine] def elabCRoutine : CommandElab := fun stx => do
  if cRoutines.get (← getOptions) then elabCommand stx[1]

/-- `lean_routine cmd`: `cmd` if the routines in C are not in (`JsonLib.Internal.cRoutines`): a choice that suits the code in Lean
and not the routines. -/
syntax (name := leanRoutine) "lean_routine " command : command

@[command_elab leanRoutine, inherit_doc leanRoutine] def elabLeanRoutine : CommandElab := fun stx => do
  unless cRoutines.get (← getOptions) do elabCommand stx[1]

end JsonLib.Internal
