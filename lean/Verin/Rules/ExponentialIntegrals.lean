module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

open Filter Set
open scoped Topology

private theorem logarithmicIntegralNearZero {x : ℝ} (hx : 0 < x)
    (hle : x ≤ Real.exp (-1)) : ‖∫ t : ℝ in 0..x, (Real.log t)⁻¹‖ ≤ x := by
  calc
    _ ≤ 1 * |x - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
      rw [uIoc_of_le hx.le] at ht
      have hlog : Real.log t ≤ -1 := (Real.log_le_iff_le_exp ht.1).2 (ht.2.trans hle)
      rw [Real.norm_eq_abs, abs_inv, abs_of_nonpos (by linarith : Real.log t ≤ 0)]
      exact (inv_le_one₀ (by linarith : 0 < -Real.log t)).2 (by linarith))
    _ = x := by simp [abs_of_pos hx]

/-- The positive real integral for li tends to zero at its continuous left endpoint. -/
theorem logarithmicIntegralTendstoZero : Tendsto
    (fun x : ℝ => ∫ t : ℝ in 0..x, (Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε he
  refine ⟨min ε (Real.exp (-1)), lt_min he (Real.exp_pos _), ?_⟩
  intro x hx hd
  have hp : 0 < x := hx
  rw [Real.dist_eq, sub_zero, abs_of_pos hp, lt_min_iff] at hd
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  exact (logarithmicIntegralNearZero hp hd.2.le).trans_lt hd.1

/-- The integral definition at its continuous real endpoint. -/
theorem logarithmicIntegralZero : (∫ t : ℝ in 0..0, (Real.log t)⁻¹) = 0 := by
  simp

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
