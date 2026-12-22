module
public import Verin.PolylogBranch

@[expose] public section
namespace Verin.Rules
open Verin.PolylogBranch

variable {f : ℂ → ℂ} {z df order : ℂ}

theorem derivativePolylog (h : HasDerivAt f df z) (hz : f z ∈ slitOne) (hn : f z ≠ 0) :
    HasDerivAt (fun t => polylog order (f t)) (polylog (order - 1) (f z) / f z * df) z :=
  (hasDerivAt_polylog order hz hn).comp z h

theorem derivativePolylogAtZero (h : HasDerivAt f df z) (hz : f z = 0) :
    HasDerivAt (fun t => polylog order (f t)) df z := by
  have hp : HasDerivAt (polylog order) 1 (f z) := hz ▸ hasDerivAt_polylog_zero order
  simpa [Function.comp_def] using hp.comp z h

end Verin.Rules
