module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace Verin.Rules
open Real Filter MeasureTheory
open scoped Topology

noncomputable def jacobiRadicand (m t : ℝ) := 1 - m * Real.sin t ^ 2
noncomputable def jacobiIntegral (m a : ℝ) := ∫ t in (0 : ℝ)..a, (Real.sqrt (jacobiRadicand m t))⁻¹

private theorem jacobiRadicand_pos {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (t : ℝ) :
    0 < jacobiRadicand m t := by
  have h : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  unfold jacobiRadicand
  linarith [mul_le_mul_of_nonneg_left h hm₀]

private theorem jacobiIntegral_deriv {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (t : ℝ) :
    HasDerivAt (jacobiIntegral m) (Real.sqrt (jacobiRadicand m t))⁻¹ t := by
  have h₁ : Continuous (fun t => Real.sqrt (jacobiRadicand m t)) := by
    unfold jacobiRadicand
    fun_prop
  have h₂ : Continuous (fun t => (Real.sqrt (jacobiRadicand m t))⁻¹) :=
    h₁.inv₀ fun y => (Real.sqrt_pos.2 (jacobiRadicand_pos hm₀ hm₁ y)).ne'
  exact intervalIntegral.integral_hasDerivAt_right (h₂.intervalIntegrable _ _)
    h₂.aestronglyMeasurable.stronglyMeasurableAtFilter h₂.continuousAt

noncomputable def jacobiSn (a : ℝ → ℝ) (x : ℝ) := Real.sin (a x)
noncomputable def jacobiCn (a : ℝ → ℝ) (x : ℝ) := Real.cos (a x)
noncomputable def jacobiDn (a : ℝ → ℝ) (m x : ℝ) := Real.sqrt (jacobiRadicand m (a x))

theorem derivativeJacobiAmplitude {a : ℝ → ℝ} {m x : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (hc : ContinuousAt a x) (hi : ∀ᶠ y in 𝓝 x, jacobiIntegral m (a y) = y) :
    HasDerivAt a (jacobiDn a m x) x := by
  have hn := (Real.sqrt_pos.2 (jacobiRadicand_pos hm₀ hm₁ (a x))).ne'
  simpa only [inv_inv, jacobiDn] using HasDerivAt.of_local_left_inverse hc
    (jacobiIntegral_deriv hm₀ hm₁ (a x)) (inv_ne_zero hn) hi

theorem derivativeJacobiSn {a : ℝ → ℝ} {m x : ℝ} (h : HasDerivAt a (jacobiDn a m x) x) :
    HasDerivAt (jacobiSn a) (jacobiCn a x * jacobiDn a m x) x :=
  (Real.hasDerivAt_sin (a x)).comp x h

theorem derivativeJacobiCn {a : ℝ → ℝ} {m x : ℝ} (h : HasDerivAt a (jacobiDn a m x) x) :
    HasDerivAt (jacobiCn a) (-jacobiSn a x * jacobiDn a m x) x :=
  (Real.hasDerivAt_cos (a x)).comp x h

theorem derivativeJacobiDn {a : ℝ → ℝ} {m x : ℝ} (h : HasDerivAt a (jacobiDn a m x) x)
    (hp : 0 < jacobiRadicand m (a x)) :
    HasDerivAt (jacobiDn a m) (-m * jacobiSn a x * jacobiCn a x) x := by
  have hs := derivativeJacobiSn h
  have hr := (hasDerivAt_const x (1 : ℝ)).sub ((hs.pow 2).const_mul m)
  have hn := (Real.sqrt_pos.2 hp).ne'
  refine (hr.sqrt hp.ne').congr_deriv ?_
  change (0 - m * (2 * jacobiSn a x ^ 1 * (jacobiCn a x * jacobiDn a m x))) /
    (2 * jacobiDn a m x) = _
  simp only [pow_one]
  field_simp [show jacobiDn a m x ≠ 0 from hn]
  ring

noncomputable def jacobiSech (x : ℝ) := (Real.cosh x)⁻¹

theorem derivativeJacobiSnAtOne (x : ℝ) : HasDerivAt Real.tanh (jacobiSech x * jacobiSech x) x := by
  have he : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  have hn := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hn
  change HasDerivAt (fun y => Real.sinh y / Real.cosh y) _ x at h
  rw [he] at h
  refine h.congr_deriv ?_
  unfold jacobiSech
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

theorem derivativeJacobiSechAtOne (x : ℝ) :
    HasDerivAt jacobiSech (-Real.tanh x * jacobiSech x) x := by
  have hn := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_cosh x).inv hn).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, jacobiSech]
  field_simp

theorem derivativeJacobiAmplitudeAtOne (x : ℝ) :
    HasDerivAt (fun t => Real.arcsin (Real.tanh t)) (jacobiSech x) x := by
  have hn := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_arcsin (Real.neg_one_lt_tanh x).ne' (Real.tanh_lt_one x).ne).comp x
    (derivativeJacobiSnAtOne x)
  refine h.congr_deriv ?_
  have hs : 1 - Real.tanh x ^ 2 = (jacobiSech x) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, jacobiSech]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hpos : 0 ≤ jacobiSech x := inv_nonneg.mpr (Real.cosh_pos x).le
  rw [hs, Real.sqrt_sq hpos]
  field_simp [show jacobiSech x ≠ 0 from inv_ne_zero hn]

end Verin.Rules
