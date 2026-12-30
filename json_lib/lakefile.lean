import Lake
open Lake DSL System

/-- `lake -R -K fast=true build` (in a requirement `options = { fast = "true" }`, or in a `lakefile.lean`
``require JsonLib ... with NameMap.empty.insert `fast "true"``): the fast mode, with the routines in C of the library compiled and
linked, `c/routines.c`, in place of their definitions in Lean (see `JsonLib/Internal/CRoutine.lean`). They are trusted: reviewed
and tested against their definitions (`lake test`), not proved. By default the library is all in Lean, and nothing from `c/` is
compiled or linked. -/
def fast : Bool := get_config? fast == some "true"

/-- `-K pure=true` (in a requirement `options = { pure = "true" }`): all in Lean, the default, said explicitly. It wins over
`fast`, so that older scripts that ask for it get it. -/
def pure : Bool := get_config? pure == some "true"

/-- Whether the routines in C are in. Lake keeps the options it was last configured with until it is configured again with `-R`,
in both directions: after `lake -R -K fast=true build` a plain `lake build` still has the routines, and after a build without them
`lake -K fast=true build` still has none. `lake -R build` for all in Lean, `lake -R -K fast=true build` for the routines (see
`README.md`). -/
def cRoutines : Bool := fast && !pure

/-- `-K coverage=true`, with `fast`: the routines in C compiled to count the lines and branches that run
(`-fprofile-instr-generate -fcoverage-mapping`), and the test program linked with the runtime for that. It needs a full clang as
`LEAN_CC` (the C compiler of the Lean toolchain has no such runtime) and is for the tests only: `scripts/routines_coverage.sh`. -/
def coverage : Bool := cRoutines && get_config? coverage == some "true"

/-- The flags of the C compiler and the linker for `coverage`. -/
def instrumentFlags : Array String :=
  if coverage then #["-fprofile-instr-generate", "-fcoverage-mapping"] else #[]

/-- `-K leanlib=DIR`: the directory of the C libraries of the Lean toolchain (GMP, libuv), `$(lean --print-prefix)/lib`, which
its own C compiler adds by itself and `LEAN_CC` does not. The scripts pass it. -/
def leanLib : Option String := get_config? leanlib

/-- The flags of the linker for `coverage`: also `leanlib`. -/
def instrumentLinkFlags : Array String :=
  if coverage then instrumentFlags ++ (leanLib.map (#["-L", ·])).getD #[] else #[]

package JsonLib where
  version := v!"0.1.0"
  license := "Apache-2.0"
  licenseFiles := #["../LICENSE"]
  -- No module may need more than 2 GB of memory, the mapped files of its imports included (the largest needs 0.8 GB):
  -- beyond that `lean` stops.
  weakLeanArgs := #["-M2048"]
  testDriver := "growth"
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- The build for the coverage in a directory of its own, so that the usual build is not compiled again.
  buildDir := if coverage then ".lake/coverage" else defaultBuildDir

/-- The routines in C, compiled by the C compiler of the Lean toolchain, as Lean's own C is. -/
target routines.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "routines.c")
  -- Position-independent code off Windows, as Lake compiles Lean's own C.
  let pic := if Platform.isWindows then #[] else #["-fPIC"]
  buildLeanO (pkg.buildDir / "c" / "routines.o") src #[] (#["-O3", "-DNDEBUG"] ++ instrumentFlags ++ pic)

-- The library, after `docs/proposals/library-design.md`. This package has no dependencies.
-- `JsonLib.Interop` is compiled too, but `JsonLib` does not import it.
@[default_target]
lean_lib JsonLib where
  roots := #[`JsonLib, `JsonLib.Interop]
  -- The proofs in `json_lib_verif` see the private constructor of `Doc.Node` with `import all`.
  allowImportAll := true
  -- `JsonLib.Internal.cRoutines` puts the routines in C in place of their definitions in Lean (`c_routine`).
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`weak.JsonLib.Internal.cRoutines, cRoutines⟩]
  moreLinkObjs := if cRoutines then #[routines.o] else #[]
  -- In the fast mode, code that the interpreter runs (`#eval`, `#guard`) in a package that imports the library calls the routines
  -- in C too, so the library is loaded there compiled, with them. All in Lean, the interpreter needs nothing compiled.
  -- Not with `coverage`: `lean` could not load a library that needs the runtime of the coverage.
  precompileLibrary := cRoutines && !coverage

-- `lake test`: in the fast mode the routines in C against their definitions in Lean (`Routines.lean`); all in Lean the same checks
-- run on the definitions alone, against the second definitions written there. Then whether the time grows linearly. Its first line
-- says which mode it tests.
lean_lib Routines where
  -- So that `lake test` tests the mode that the library is built in, and says which.
  leanOptions := #[⟨`weak.JsonLib.Internal.cRoutines, cRoutines⟩]

lean_exe growth where
  root := `Growth
  moreLinkArgs := instrumentLinkFlags

-- `lake exe arithmetic`: whether numbers are read and written without the library for large integers. The linker counts
-- the calls, also those that compute the names of derived writers, see `Arithmetic.c`, which the C compiler of Lean translates while
-- it links. On Linux only.
input_file counters where
  path := "Arithmetic.c"
  text := true

lean_exe arithmetic where
  root := `Arithmetic
  moreLinkObjs := #[counters]
  moreLinkArgs := #[
    "-Wl,--wrap=lean_nat_pow,--wrap=lean_nat_big_add,--wrap=lean_nat_big_sub,--wrap=lean_nat_big_mul",
    "-Wl,--wrap=lean_nat_big_div,--wrap=lean_nat_big_mod,--wrap=lean_nat_big_shiftl,--wrap=lean_nat_big_shiftr",
    "-Wl,--wrap=lean_nat_overflow_mul,--wrap=lean_int_big_add,--wrap=lean_int_big_sub,--wrap=lean_int_big_mul",
    "-Wl,--wrap=lean_int_big_div,--wrap=lean_int_big_mod,--wrap=lean_int_big_ediv,--wrap=lean_int_big_emod",
    "-Wl,--wrap=lean_nat_log2,--wrap=lean_int_big_neg,--wrap=lean_big_int_to_nat,--wrap=lean_big_usize_to_nat",
    "-Wl,--wrap=lean_big_uint64_to_nat,--wrap=lean_big_size_t_to_int,--wrap=lean_big_int64_to_int",
    "-Wl,--wrap=lp_JsonLib_JsonLib_Internal_nameText,--wrap=lp_JsonLib_JsonLib_Internal_nextNameText",
    "-Wl,--wrap=lp_JsonLib_JsonLib_Internal_quoted"]
