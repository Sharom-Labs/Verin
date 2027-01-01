module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The order of two partial derivatives. Without a condition on the function
    it matters: for `x y (x^2 - y^2) / (x^2 + y^2)`, continued by 0, the two
    orders give -1 and 1 at the origin. -/
@[expose] public section
namespace Verin.Rules
open scoped Topology

variable {𝕜 ι F : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- The derivative in the direction of coordinate `i`. -/
noncomputable def partialDerivative (i : ι) (f : (ι → 𝕜) → F) (x : ι → 𝕜) : F :=
  fderiv 𝕜 f x (Pi.single i 1)

private theorem repeatedPartial {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    (twice : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (i j : ι) :
    partialDerivative j (partialDerivative i f) x =
      fderiv 𝕜 (fderiv 𝕜 f) x (Pi.single j 1) (Pi.single i 1) := by
  have h : HasFDerivAt (fun y => fderiv 𝕜 f y (Pi.single i 1))
      ((ContinuousLinearMap.apply 𝕜 F (Pi.single i 1 : ι → 𝕜)).comp
        (fderiv 𝕜 (fderiv 𝕜 f) x)) x :=
    (ContinuousLinearMap.apply 𝕜 F (Pi.single i 1 : ι → 𝕜)).hasFDerivAt.comp x twice.hasFDerivAt
  change fderiv 𝕜 (fun y => fderiv 𝕜 f y (Pi.single i 1)) x (Pi.single j 1) = _
  rw [h.fderiv]
  rfl

/-- The order does not matter where `f` is differentiable nearby and its
    derivative is differentiable at the point. Continuity of the second
    derivative is not needed. -/
theorem mixedPartialsCommute {f : (ι → 𝕜) → F} {x : ι → 𝕜}
    (near : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y)
    (twice : DifferentiableAt 𝕜 (fderiv 𝕜 f) x) (i j : ι) :
    partialDerivative j (partialDerivative i f) x =
      partialDerivative i (partialDerivative j f) x := by
  rw [repeatedPartial twice, repeatedPartial twice]
  exact second_derivative_symmetric_of_eventually
    (near.mono fun _ h => h.hasFDerivAt) twice.hasFDerivAt _ _

end Verin.Rules
