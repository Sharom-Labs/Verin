/- Slit-plane primitive adapted from OSR-Lean, MIT; see Verin/GammaBranch.LICENSE.md. -/
module
public import Verin.GammaSegment
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

@[expose] public section
namespace Verin.Rules

open Set Topology
open Verin.GammaBranch (primitive hasDerivAt_primitive_of_segment)

/-- The analytic domain of gamma and its logarithmic derivatives. -/
def gammaRegular : Set ℂ := {z | ∀ n : ℕ, z ≠ -n}

private theorem gammaRegular_open : IsOpen gammaRegular := by
  have hc : IsClosedEmbedding (fun n : ℕ => (-(n : ℂ))) :=
    (Homeomorph.neg ℂ).isClosedEmbedding.comp
      (Complex.isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real)
  have he : gammaRegular = (range fun n : ℕ => (-(n : ℂ)))ᶜ := by
    ext z
    simp [gammaRegular, eq_comm]
  exact he ▸ hc.isClosed_range.isOpen_compl

private theorem regular_of_slit {z : ℂ} (hz : z ∈ Complex.slitPlane) : z ∈ gammaRegular := by
  intro n h
  rcases hz with h₁ | h₂
  · rw [h, Complex.neg_re, Complex.natCast_re] at h₁
    linarith [n.cast_nonneg (α := ℝ)]
  · simp [h] at h₂

private theorem gamma_analytic : DifferentiableOn ℂ Complex.Gamma gammaRegular :=
  fun z hz => (Complex.differentiableAt_Gamma z hz).differentiableWithinAt

private theorem digamma_analytic : DifferentiableOn ℂ Complex.digamma gammaRegular :=
  (gamma_analytic.deriv gammaRegular_open).div gamma_analytic fun _ h => Complex.Gamma_ne_zero h

noncomputable def logGamma (z : ℂ) : ℂ :=
  primitive (fun w => Complex.digamma (1 + w)) (z - 1)

noncomputable def polygamma (n : ℕ) : ℂ → ℂ := iteratedDeriv n Complex.digamma

theorem logGammaOne : logGamma 1 = 0 := by simp [logGamma, primitive]

private theorem logGamma_derivative {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt logGamma (Complex.digamma z) z := by
  let U := (fun w : ℂ => 1 + w) ⁻¹' Complex.slitPlane
  have hop : IsOpen U := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.digamma (1 + w)) U :=
    (digamma_analytic.mono fun _ h => regular_of_slit h).comp (by fun_prop) fun _ h => h
  have hp := hasDerivAt_primitive_of_segment hop hd (z := z - 1) (by
    intro t ht
    change 1 + (t : ℂ) * (z - 1) ∈ Complex.slitPlane
    simpa [Complex.real_smul] using
      Complex.starConvex_one_slitPlane.add_smul_sub_mem hz ht.1 ht.2)
  have hd := hp.comp z ((hasDerivAt_id z).sub_const 1)
  rw [add_sub_cancel, mul_one] at hd
  exact hd

variable {f : ℂ → ℂ} {z df : ℂ}

theorem derivativeGammaFunction (h : HasDerivAt f df z) (hz : f z ∈ gammaRegular) :
    HasDerivAt (fun t => Complex.Gamma (f t))
      (Complex.Gamma (f z) * polygamma 0 (f z) * df) z := by
  have hΓ := Complex.differentiableAt_Gamma (f z) hz
  have hne := Complex.Gamma_ne_zero hz
  refine (hΓ.hasDerivAt.comp z h).congr_deriv ?_
  rw [polygamma, iteratedDeriv_zero, Complex.digamma_def, logDeriv_apply, mul_comm (Complex.Gamma _)]
  rw [div_mul_cancel₀ _ hne]

theorem derivativeLogGamma (h : HasDerivAt f df z) (hz : f z ∈ Complex.slitPlane) :
    HasDerivAt (fun t => logGamma (f t)) (polygamma 0 (f z) * df) z := by
  simpa [polygamma, Function.comp_def] using (logGamma_derivative hz).comp z h

private theorem polygamma_analytic (n : ℕ) : DifferentiableOn ℂ (polygamma n) gammaRegular := by
  induction n with
  | zero => simpa [polygamma] using digamma_analytic
  | succ n ih => simpa [polygamma, iteratedDeriv_succ] using ih.deriv gammaRegular_open

theorem derivativePolygamma (n : ℕ) (h : HasDerivAt f df z) (hz : f z ∈ gammaRegular) :
    HasDerivAt (fun t => polygamma n (f t)) (polygamma (n + 1) (f z) * df) z := by
  have hp := (polygamma_analytic n).differentiableAt (gammaRegular_open.mem_nhds hz)
  simpa [polygamma, iteratedDeriv_succ, Function.comp_def] using hp.hasDerivAt.comp z h

end Verin.Rules
