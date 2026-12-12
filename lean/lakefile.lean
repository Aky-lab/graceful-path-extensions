import Lake
open Lake DSL

package exactPath

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.30.0"

lean_lib ExactPath

@[default_target]
lean_lib ExactPathAll

