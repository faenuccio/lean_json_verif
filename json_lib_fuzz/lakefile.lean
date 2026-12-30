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

-- The library as it is built by default, all in Lean. `lake -R -K fast=true build` passes the option on to it, so that the
-- server runs the library in its fast mode, with its routines in C (see "The routines in C" in `json_lib/README.md`). Lake keeps
-- the setting until it is configured again with `-R`: `lake -R build` for all in Lean.
require JsonLib from "../json_lib" with NameMap.empty.insert `fast ((get_config? fast).getD "false")

-- It answers the Python tests in `tests/` with what `JsonLib` and the reference checker `JsonSpec.evaluateBytes` do.
@[default_target]
lean_exe json_server where
  root := `JsonServer
