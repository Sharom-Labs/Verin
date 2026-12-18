import Lake
open Lake DSL

package cedar_osr_replay

require cedar from "../lean"
require OSR from (run_io do
  return System.FilePath.mk ((← IO.getEnv "CEDAR_OSR_LEAN").getD ".lake/missing-CEDAR_OSR_LEAN"))

@[default_target]
lean_lib Cedar.OSRReplay
