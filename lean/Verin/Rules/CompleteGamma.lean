/- Slit-plane primitive adapted from OSR-Lean, MIT; see Verin/GammaBranch.LICENSE.md. -/
module
public import Verin.GammaSegment
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Convex.PathConnected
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

theorem gammaReflectionEnclosure (z : ℂ) (h : Complex.Gamma (1 - z) ≠ 0) :
    Complex.Gamma z = (Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * z) * Complex.Gamma (1 - z)) := by
  calc
    Complex.Gamma z = (Complex.Gamma z * Complex.Gamma (1 - z)) / Complex.Gamma (1 - z) :=
      (mul_div_cancel_right₀ _ h).symm
    _ = _ := by rw [Complex.Gamma_mul_Gamma_one_sub, div_div]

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

theorem logGammaTwo : logGamma 2 = 0 := by
  let H := (fun w : ℂ => 1 + w) ⁻¹' Complex.slitPlane
  let G := fun w : ℂ => Complex.Gamma (1 + w)
  have hH : IsOpen H := Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hG : ContinuousOn G H :=
    (gamma_analytic.mono fun _ h => regular_of_slit h).continuousOn.comp
      (by fun_prop) fun _ h => h
  let U := H ∩ G ⁻¹' Complex.slitPlane
  have hopen : IsOpen U := hG.isOpen_inter_preimage hH Complex.isOpen_slitPlane
  have hseg : segment ℝ (0 : ℂ) 1 ⊆ U := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    simp only [sub_zero, zero_add, Complex.real_smul, mul_one]
    have ht' : 0 < 1 + t := by linarith [ht.1]
    have h₁ : 1 + (t : ℂ) ∈ Complex.slitPlane := by
      exact_mod_cast Complex.ofReal_mem_slitPlane.2 ht'
    have h₂ : Complex.Gamma (1 + (t : ℂ)) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]
      exact Complex.ofReal_mem_slitPlane.2 (Real.Gamma_pos_of_pos ht')
    exact ⟨h₁, h₂⟩
  obtain ⟨N, hN, _, hc, h₀, h₁⟩ := Verin.GammaBranch.exists_convex_open_segment hopen hseg
  have hd (w) (hw : w ∈ N) : HasDerivAt (fun t => Complex.log (G t))
      (Complex.digamma (1 + w)) w := by
    have hr := regular_of_slit (hN hw).1
    have hg := ((Complex.differentiableAt_Gamma (1 + w) hr).hasDerivAt).comp w
      ((hasDerivAt_id w).const_add 1)
    have hh := (Complex.hasDerivAt_log (hN hw).2).comp w hg
    simpa [Complex.digamma_def, logDeriv_apply, G, div_eq_mul_inv, mul_comm, Function.comp_def] using hh
  have hcont : ContinuousOn (fun w => Complex.digamma (1 + w)) N :=
    (digamma_analytic.continuousOn.comp (by fun_prop) fun _ h => regular_of_slit (hN h).1)
  have heq := Verin.GammaBranch.primitive_eq_sub hc h₀ hcont hd h₁
  have htwo : Complex.Gamma (1 + 1) = 1 := by
    rw [Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, mul_one]
  simpa [logGamma, G, show (2 : ℂ) - 1 = 1 by norm_num, htwo, Complex.Gamma_one] using heq

theorem logGammaShift {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    logGamma (z + 1) = logGamma z + Complex.log z := by
  have shifted (w : ℂ) (hw : w ∈ Complex.slitPlane) : w + 1 ∈ Complex.slitPlane := by
    rcases hw with hr | hi
    · exact Or.inl (by simpa using add_pos hr Real.zero_lt_one)
    · exact Or.inr (by simpa using hi)
  have df (w : ℂ) (hw : w ∈ Complex.slitPlane) :
      HasDerivAt (fun t => logGamma (t + 1)) (Complex.digamma (w + 1)) w := by
    simpa [Function.comp_def] using (logGamma_derivative (shifted w hw)).comp w ((hasDerivAt_id w).add_const 1)
  have dg (w : ℂ) (hw : w ∈ Complex.slitPlane) :
      HasDerivAt (fun t => logGamma t + Complex.log t) (Complex.digamma (w + 1)) w := by
    rw [Complex.digamma_apply_add_one _ (regular_of_slit hw)]
    exact (logGamma_derivative hw).add (Complex.hasDerivAt_log hw)
  have eq : Set.EqOn (fun t => logGamma (t + 1)) (fun t => logGamma t + Complex.log t)
      Complex.slitPlane :=
    Complex.isOpen_slitPlane.eqOn_of_deriv_eq
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
      (fun w hw => (df w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (dg w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (df w hw).deriv.trans (dg w hw).deriv.symm)
      Complex.one_mem_slitPlane (by simpa [one_add_one_eq_two, logGammaOne] using logGammaTwo)
  exact eq hz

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

private theorem gammaRegular_shift {z : ℂ} (hz : z ∈ gammaRegular) : z + 1 ∈ gammaRegular := by
  intro n h
  apply hz (n + 1)
  push_cast
  linear_combination h

theorem gammaShiftOffPoles {z : ℂ} (hz : z ∈ gammaRegular) :
    Complex.Gamma z = Complex.Gamma (z + 1) / z := by
  have hn : z ≠ 0 := by simpa using hz 0
  rw [Complex.Gamma_add_one _ hn, mul_comm, mul_div_cancel_right₀ _ hn]

theorem polygammaShiftOffPoles (n : ℕ) {z : ℂ} (hz : z ∈ gammaRegular) :
    polygamma n (z + 1) = polygamma n z + (-1 : ℂ)^n * (n.factorial : ℂ) * z ^ (-1 - (n : ℤ)) := by
  induction n generalizing z with
  | zero => simpa [polygamma, zpow_neg_one] using Complex.digamma_apply_add_one z hz
  | succ n ih =>
    have hn : z ≠ 0 := by simpa using hz 0
    have hs := gammaRegular_shift hz
    have base : (fun w : ℂ => polygamma n (w + 1)) =ᶠ[𝓝 z]
        fun w => polygamma n w + (-1 : ℂ)^n * (n.factorial : ℂ) * w ^ (-1 - (n : ℤ)) := by
      filter_upwards [gammaRegular_open.mem_nhds hz] with w hw
      exact ih hw
    have hL : HasDerivAt (fun w : ℂ => polygamma n (w + 1)) (polygamma (n + 1) (z + 1)) z := by
      simpa using derivativePolygamma n ((hasDerivAt_id z).add_const 1) hs
    have hR := (derivativePolygamma n (hasDerivAt_id z) hz).add
      ((hasDerivAt_zpow (-1 - (n : ℤ)) z (Or.inl hn)).const_mul
        ((-1 : ℂ)^n * (n.factorial : ℂ)))
    have hR' : deriv (fun w : ℂ => polygamma n w + (-1 : ℂ)^n * (n.factorial : ℂ) *
        w ^ (-1 - (n : ℤ))) z = _ := hR.deriv
    rw [← (hL.congr_of_eventuallyEq base.symm).deriv, hR']
    push_cast
    simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_one, id_eq]
    rw [show (-1 - (n : ℤ) - 1) = (-1 - ((n : ℤ) + 1)) by omega]
    ring

end Verin.Rules
