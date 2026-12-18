import Lake
open Lake DSL

package verin_osr_replay

require verin from "../lean"
require OSR from (run_io do
  return System.FilePath.mk ((← IO.getEnv "VERIN_OSR_LEAN").getD ".lake/missing-VERIN_OSR_LEAN"))

@[default_target]
lean_lib VerinOSR.Replay
