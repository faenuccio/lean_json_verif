import Lake
open Lake DSL System

package JsonLib where
  version := v!"0.1.0"
  license := "Apache-2.0"
  licenseFiles := #["../LICENSE"]
  -- No module may need more than 2 GB of memory, the mapped files of its imports included (the largest needs 0.8 GB):
  -- beyond that `lean` stops.
  weakLeanArgs := #["-M2048"]
  testDriver := "growth"
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- `lake -R -K pure=true build` (or ``require JsonLib ... with NameMap.empty.insert `pure "true"``): the library without its routines
in C, all in Lean. By default they are compiled and linked: `c/routines.c`, see `JsonLib/Internal/CRoutine.lean`. Lake keeps the
setting until it is configured again with `-R`, in both directions (see `README.md`). -/
def pure : Bool := get_config? pure == some "true"

/-- The routines in C, compiled by the C compiler of the Lean toolchain, as Lean's own C is. -/
target routines.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "c" / "routines.c")
  -- Position-independent code off Windows, as Lake compiles Lean's own C.
  let pic := if Platform.isWindows then #[] else #["-fPIC"]
  buildLeanO (pkg.buildDir / "c" / "routines.o") src #[] (#["-O3", "-DNDEBUG"] ++ pic)

-- The library, after `docs/proposals/library-design.md`. This package has no dependencies.
-- `JsonLib.Interop` is compiled too, but `JsonLib` does not import it.
@[default_target]
lean_lib JsonLib where
  roots := #[`JsonLib, `JsonLib.Interop]
  -- The proofs in `json_lib_verif` see the private constructor of `Doc.Node` with `import all`.
  allowImportAll := true
  -- `JsonLib.Internal.cRoutines` puts the routines in C in place of their definitions in Lean (`c_routine`).
  leanOptions := #[⟨`linter.missingDocs, true⟩, ⟨`weak.JsonLib.Internal.cRoutines, !pure⟩]
  moreLinkObjs := if pure then #[] else #[routines.o]
  -- Code that the interpreter runs (`#eval`, `#guard`) in a package that imports the library calls the routines in C too, so the
  -- library is loaded there compiled, with them.
  precompileLibrary := !pure

-- `lake test`: the routines in C against their definitions in Lean (`Routines.lean`), then whether the time grows linearly.
lean_lib Routines where
  -- So that `lake test` says which setting it tests.
  leanOptions := #[⟨`weak.JsonLib.Internal.cRoutines, !pure⟩]

lean_exe growth where
  root := `Growth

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

-- Trial (toFloat screen), not for merging.
lean_exe tfbench where
  root := `TFBench
