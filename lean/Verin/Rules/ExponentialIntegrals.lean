module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! The analytic branches and real principal values of Ei and li. The
normalization is the primitive of the entire, removable slope of exp,
anchored at zero. The constant is Mathlib's Euler–Mascheroni constant. -/
@[expose] public section
namespace Verin.Rules

theorem slopeHasPrimitive {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ z ∈ Set.univ, HasDerivAt G (dslope F 0 z) z := by
  have h : Differentiable ℂ (dslope F 0) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn)
  exact h.isExactOn_univ.with_val_at 0 0

noncomputable def exponentialIntegralPrimitive : ℂ → ℂ :=
  (slopeHasPrimitive Complex.differentiable_exp).choose

private theorem expSlopeDerivative (z : ℂ) :
    HasDerivAt exponentialIntegralPrimitive (dslope Complex.exp 0 z) z := by
  unfold exponentialIntegralPrimitive
  exact (slopeHasPrimitive Complex.differentiable_exp).choose_spec.2 z (Set.mem_univ z)

noncomputable def exponentialIntegral (z : ℂ) : ℂ :=
  Real.eulerMascheroniConstant + Complex.log z + exponentialIntegralPrimitive z

noncomputable def exponentialIntegralReal (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log x + (exponentialIntegralPrimitive x).re

noncomputable def logarithmicIntegral (z : ℂ) : ℂ := exponentialIntegral (Complex.log z)
noncomputable def logarithmicIntegralReal (x : ℝ) : ℝ := exponentialIntegralReal (Real.log x)

private theorem exponentialIntegralDeriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt exponentialIntegral (Complex.exp z / z) z := by
  have hn := Complex.slitPlane_ne_zero hz
  refine (((Complex.hasDerivAt_log hz).const_add
    (Real.eulerMascheroniConstant : ℂ)).fun_add (expSlopeDerivative z)).congr_deriv ?_
  rw [dslope_of_ne _ hn, slope_def_field, sub_zero, Complex.exp_zero]
  field_simp
  ring

private theorem exponentialIntegralRealDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt exponentialIntegralReal (Real.exp x / x) x := by
  have hd := expSlopeDerivative (x : ℂ)
  rw [dslope_of_ne _ (Complex.ofReal_ne_zero.2 hx), slope_def_field, sub_zero, Complex.exp_zero,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div] at hd
  refine (((Real.hasDerivAt_log hx).const_add Real.eulerMascheroniConstant).fun_add
    (by simpa only [Complex.ofReal_re] using hd.real_of_complex)).congr_deriv ?_
  field_simp
  ring

variable {f : ℂ → ℂ} {z df : ℂ} {g : ℝ → ℝ} {x dg : ℝ}

theorem derivativeExponentialIntegralOffCut (h : HasDerivAt f df z) (hz : f z ∈ Complex.slitPlane) :
    HasDerivAt (fun t => exponentialIntegral (f t)) (Complex.exp (f z) / f z * df) z :=
  (exponentialIntegralDeriv hz).comp z h

theorem derivativeExponentialIntegralRealPath (h : HasDerivAt g dg x) (hx : g x ≠ 0) :
    HasDerivAt (fun t => exponentialIntegralReal (g t)) (Real.exp (g x) / g x * dg) x :=
  (exponentialIntegralRealDeriv hx).comp x h

theorem derivativeLogarithmicIntegralOffCut (h : HasDerivAt f df z) (hz : f z ∈ Complex.slitPlane)
    (hl : Complex.log (f z) ∈ Complex.slitPlane) :
    HasDerivAt (fun t => logarithmicIntegral (f t)) ((Complex.log (f z))⁻¹ * df) z := by
  refine ((exponentialIntegralDeriv hl).comp z ((Complex.hasDerivAt_log hz).comp z h)).congr_deriv ?_
  have hn := Complex.slitPlane_ne_zero hz
  rw [Complex.exp_log hn]
  field_simp [hn, Complex.slitPlane_ne_zero hl]

theorem derivativeLogarithmicIntegralRealPath (h : HasDerivAt g dg x) (hp : 0 < g x) (h1 : g x ≠ 1) :
    HasDerivAt (fun t => logarithmicIntegralReal (g t)) ((Real.log (g x))⁻¹ * dg) x := by
  have hl := Real.log_ne_zero_of_pos_of_ne_one hp h1
  refine ((exponentialIntegralRealDeriv hl).comp x ((Real.hasDerivAt_log hp.ne').comp x h)).congr_deriv ?_
  rw [Real.exp_log hp]
  field_simp [hp.ne', hl]

end Verin.Rules
