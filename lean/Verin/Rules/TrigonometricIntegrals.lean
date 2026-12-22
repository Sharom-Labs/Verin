module
public import Verin.Rules.PathDerivatives
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The sine and hyperbolic sine integrals have removable slopes at zero.
The cosine integrals add the principal logarithm to their entire primitive. -/
@[expose] public section
namespace Verin.Rules

theorem trigSlopePrimitive {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ z ∈ Set.univ, HasDerivAt G (dslope F 0 z) z := by
  have h : Differentiable ℂ (dslope F 0) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn)
  exact h.isExactOn_univ.with_val_at 0 0

noncomputable def sineIntegral : ℂ → ℂ := (trigSlopePrimitive Complex.differentiable_sin).choose
noncomputable def hyperbolicSineIntegral : ℂ → ℂ :=
  (trigSlopePrimitive Complex.differentiable_sinh).choose

noncomputable def logPlusSlope {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + Complex.log z + (trigSlopePrimitive hF).choose z

noncomputable def cosineIntegral : ℂ → ℂ := logPlusSlope Complex.differentiable_cos
noncomputable def hyperbolicCosineIntegral : ℂ → ℂ := logPlusSlope Complex.differentiable_cosh

theorem sineIntegralZero : sineIntegral 0 = 0 :=
  (trigSlopePrimitive Complex.differentiable_sin).choose_spec.1

theorem hyperbolicSineIntegralZero : hyperbolicSineIntegral 0 = 0 :=
  (trigSlopePrimitive Complex.differentiable_sinh).choose_spec.1

private lemma slopeOrOne {F : ℂ → ℂ} (h0 : F 0 = 0) (h1 : HasDerivAt F 1 0) (z : ℂ) :
    dslope F 0 z = if z = 0 then 1 else F z / z := by
  rcases eq_or_ne z 0 with rfl | hn
  · simp [dslope_same, h1.deriv]
  · rw [dslope_of_ne _ hn, slope_def_field, sub_zero, h0, sub_zero, ite_eq_right hn]

variable {z du : ℂ} {u : ℂ → ℂ}

theorem derivativeSineIntegral (h : HasDerivAt u du z) :
    HasDerivAt (fun t => sineIntegral (u t)) ((if u z = 0 then 1 else Complex.sin (u z) / u z) * du) z := by
  have hS := (trigSlopePrimitive Complex.differentiable_sin).choose_spec.2 (u z) (Set.mem_univ (u z))
  rw [slopeOrOne Complex.sin_zero (by simpa using Complex.hasDerivAt_sin 0)] at hS
  exact hS.comp z h

theorem derivativeHyperbolicSineIntegral (h : HasDerivAt u du z) :
    HasDerivAt (fun t => hyperbolicSineIntegral (u t))
      ((if u z = 0 then 1 else Complex.sinh (u z) / u z) * du) z := by
  have hS := (trigSlopePrimitive Complex.differentiable_sinh).choose_spec.2 (u z) (Set.mem_univ (u z))
  rw [slopeOrOne Complex.sinh_zero (by simpa using Complex.hasDerivAt_sinh 0)] at hS
  exact hS.comp z h

private theorem logPlusSlopeChain {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {x : K} {v : K → ℂ} {dv : ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h1 : F 0 = 1)
    (h : HasDerivAt v dv x) (hn : v x ≠ 0)
    (hl : HasDerivAt (fun t => Complex.log (v t)) ((v x)⁻¹ * dv) x) :
    HasDerivAt (fun t => logPlusSlope hF (v t)) (F (v x) / v x * dv) x := by
  have hS := (trigSlopePrimitive hF).choose_spec.2 (v x) (Set.mem_univ (v x))
  refine ((hl.const_add (Real.eulerMascheroniConstant : ℂ)).fun_add (hS.comp x h)).congr_deriv ?_
  rw [dslope_of_ne _ hn, slope_def_field, sub_zero, h1]
  field_simp [hn]; ring

theorem derivativeCosineIntegralOffCut (h : HasDerivAt u du z) (hc : u z ∈ Complex.slitPlane) :
    HasDerivAt (fun t => cosineIntegral (u t)) (Complex.cos (u z) / u z * du) z :=
  logPlusSlopeChain Complex.differentiable_cos Complex.cos_zero h
    (Complex.slitPlane_ne_zero hc) ((Complex.hasDerivAt_log hc).comp z h)

theorem derivativeHyperbolicCosineIntegralOffCut (h : HasDerivAt u du z) (hc : u z ∈ Complex.slitPlane) :
    HasDerivAt (fun t => hyperbolicCosineIntegral (u t)) (Complex.cosh (u z) / u z * du) z :=
  logPlusSlopeChain Complex.differentiable_cosh Complex.cosh_zero h
    (Complex.slitPlane_ne_zero hc) ((Complex.hasDerivAt_log hc).comp z h)

open Filter Topology in
theorem derivativeCosineIntegralRealPath {x : ℝ} {v : ℝ → ℂ} {dv : ℂ}
    (h : HasDerivAt v dv x) (hr : ∀ᶠ t in 𝓝 x, (v t).im = 0) (hn : v x ≠ 0) :
    HasDerivAt (fun t => cosineIntegral (v t)) (Complex.cos (v x) / v x * dv) x :=
  logPlusSlopeChain Complex.differentiable_cos Complex.cos_zero h hn (derivativeLogRealPath h hr hn)

open Filter Topology in
theorem derivativeHyperbolicCosineIntegralRealPath {x : ℝ} {v : ℝ → ℂ} {dv : ℂ}
    (h : HasDerivAt v dv x) (hr : ∀ᶠ t in 𝓝 x, (v t).im = 0) (hn : v x ≠ 0) :
    HasDerivAt (fun t => hyperbolicCosineIntegral (v t)) (Complex.cosh (v x) / v x * dv) x :=
  logPlusSlopeChain Complex.differentiable_cosh Complex.cosh_zero h hn (derivativeLogRealPath h hr hn)

end Verin.Rules
