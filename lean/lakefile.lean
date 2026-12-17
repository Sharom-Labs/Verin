import Lake
open Lake DSL

package cedar

require aeneas from "../../../tools/aeneas/backends/lean"

@[default_target]
lean_lib Cedar
