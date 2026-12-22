module
public import Verin.HurwitzBranch

@[expose] public section
namespace Verin.Rules
open Verin.HurwitzBranch

variable {f : ℂ → ℂ} {z df s : ℂ}

theorem derivativeRiemannZeta (h : HasDerivAt f df z) (hs : f z ≠ 1) :
    HasDerivAt (fun t => riemannZeta (f t)) (deriv riemannZeta (f z) * df) z :=
  (differentiableAt_riemannZeta hs).hasDerivAt.comp z h

theorem derivativeHurwitzZetaInShift (h : HasDerivAt f df z) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (ha : 0 < (f z).re) :
    HasDerivAt (fun t => hurwitz s (f t)) ((-s * hurwitz (s + 1) (f z)) * df) z :=
  (hasDerivAt_hurwitz h0 h1 ha).comp z h

theorem derivativeHurwitzZetaAtZeroOrder (h : HasDerivAt f df z) (_ha : 0 < (f z).re) :
    HasDerivAt (fun t => hurwitz 0 (f t)) (-df) z := by
  have hz : ∀ a : ℂ, hurwitz 0 a = 1 / 2 - a := by
    intro a
    rw [hurwitz, show hurwitzDepth 0 = 2 by norm_num [hurwitzDepth]]
    simp [hurwitzStep]
  simpa only [hz] using h.const_sub (1 / 2)

end Verin.Rules
