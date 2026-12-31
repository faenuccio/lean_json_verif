import Lake
open Lake DSL

package JsonFuzz where
  version := v!"0.1.0"
  license := "Apache-2.0"
  licenseFiles := #["../LICENSE"]
  -- No module may need more than 2 GB of memory, the mapped files of its imports included (the largest needs 0.7 GB):
  -- beyond that `lean` stops.
  weakLeanArgs := #["-M2048"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require JsonSpec from "../json_spec"

-- `lake -R -K cRoutines=true build` enables the optional C routines in JsonLib. Use `lake -R build` for all Lean.
require JsonLib from "../json_lib" with NameMap.empty.insert `cRoutines ((get_config? cRoutines).getD "false")

-- It answers the Python tests in `tests/` with what `JsonLib` and the reference checker `JsonSpec.evaluateBytes` do.
@[default_target]
lean_exe json_server where
  root := `JsonServer
