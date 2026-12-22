module
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace Verin.Rules
open Real Filter Set
open scoped Topology

noncomputable def lambertForward (w : ℝ) := w * Real.exp w

private theorem lambertForward_deriv (w : ℝ) :
    HasDerivAt lambertForward (Real.exp w * (1 + w)) w := by
  refine ((hasDerivAt_id w).mul (Real.hasDerivAt_exp w)).congr_deriv ?_
  simp only [id_eq]
  ring

theorem lambertPrincipalBracket : StrictMonoOn lambertForward (Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro w hw
    rw [interior_Ici, mem_Ioi] at hw
    rw [(lambertForward_deriv w).deriv]
    exact mul_pos (Real.exp_pos _) (by linarith)

theorem lambertLowerBracket : StrictAntiOn lambertForward (Iic (-1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro w hw
    rw [interior_Iic, mem_Iio] at hw
    rw [(lambertForward_deriv w).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)

theorem derivativeLambertW {w : ℝ → ℝ} {z : ℝ} (hc : ContinuousAt w z) (hn : w z ≠ -1)
    (hi : ∀ᶠ u in 𝓝 z, lambertForward (w u) = u) :
    HasDerivAt w (Real.exp (-w z) / (1 + w z)) z := by
  have hne : 1 + w z ≠ 0 := by
    intro h
    apply hn
    linarith
  have h := HasDerivAt.of_local_left_inverse hc (lambertForward_deriv (w z)) (mul_ne_zero (Real.exp_ne_zero _) hne) hi
  simpa only [mul_inv, Real.exp_neg, div_eq_mul_inv] using h

end Verin.Rules
