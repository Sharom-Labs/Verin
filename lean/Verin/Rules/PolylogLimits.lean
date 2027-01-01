module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Verin.PolylogBranch

/-! The integral of the polylogarithm on the whole cut plane, and its limit at
minus infinity for every real order above zero.

For `z = -r` the integrand is positive. Where `r * exp (-x)` is at least one,
which is up to `log r`, it is at least half of `x ^ (s - 1)`. So the integral
grows at least as fast as `(log r) ^ s / (2 s)`. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set Verin.PolylogBranch
open scoped Topology

/-- The integral of DLMF 25.14.5 gives `Li_s` at every point off `[1, ∞)`. -/
theorem polylogIntegral {s z : ℂ} (hs : 0 < s.re) (hz : z ∈ slitOne) :
    polylog s z = z * ((Complex.Gamma s)⁻¹ * lerchIntegral s 1 z) := by
  have h1 : 0 < (1 : ℂ).re := by rw [Complex.one_re]; exact one_pos
  refine eqOn_slitOne_of_eq_on_ball (analyticOnNhd_polylog s)
    (analyticOnNhd_id.mul (analyticOnNhd_const.mul (analyticOnNhd_lerchIntegral hs h1)))
    (fun w hw => ?_) hz
  have h := hasSum_lerch_lerchIntegral hs one_pos (Or.inl hw)
  rw [Complex.ofReal_one] at h
  refine (hasSum_polylog hw).unique ((h.mul_left w).congr_fun fun n => ?_)
  rw [pow_succ, add_comm (1 : ℂ) (n : ℂ)]
  ring

/-! ### The real integral on the negative axis -/

private noncomputable def kernel (s r x : ℝ) : ℝ :=
  x ^ (s - 1) * (r * Real.exp (-x) / (1 + r * Real.exp (-x)))

private theorem kernelIntegral (s r : ℝ) :
    ((-r : ℝ) : ℂ) * lerchIntegral (s : ℂ) 1 ((-r : ℝ) : ℂ) =
      -((∫ x in Ioi (0 : ℝ), kernel s r x : ℝ) : ℂ) := by
  unfold lerchIntegral
  rw [← MeasureTheory.integral_const_mul, ← integral_complex_ofReal,
    ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  change ((-r : ℝ) : ℂ) * ((x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(1 * (x : ℂ))) /
    (1 - ((-r : ℝ) : ℂ) * Complex.exp (-(x : ℂ)))) = -((kernel s r x : ℝ) : ℂ)
  have hp : ((x ^ (s - 1) : ℝ) : ℂ) = (x : ℂ) ^ ((s : ℂ) - 1) := by
    rw [Complex.ofReal_cpow (le_of_lt (mem_Ioi.1 hx)), Complex.ofReal_sub, Complex.ofReal_one]
  have he : ((Real.exp (-x) : ℝ) : ℂ) = Complex.exp (-(x : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [kernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_neg, hp, he, one_mul,
    show (1 : ℂ) - -(r : ℂ) * Complex.exp (-(x : ℂ)) = 1 + (r : ℂ) * Complex.exp (-(x : ℂ)) by
      ring]
  ring

private theorem negativeMem {r : ℝ} (hr : 0 ≤ r) : ((-r : ℝ) : ℂ) ∈ slitOne := by
  refine Or.inr ?_
  rw [Complex.ofReal_re]
  linarith

/-- For real orders above zero the values on the negative axis are real. -/
private theorem polylogNegative {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    polylog (s : ℂ) ((-r : ℝ) : ℂ) =
      ((-((Real.Gamma s)⁻¹ * ∫ x in Ioi (0 : ℝ), kernel s r x) : ℝ) : ℂ) := by
  have hs' : 0 < ((s : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hs
  rw [polylogIntegral hs' (negativeMem hr), mul_left_comm,
    kernelIntegral, Complex.Gamma_ofReal, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_inv, mul_neg]

theorem polylogRealIm {s z : ℝ} (hs : 0 < s) (hz : z ≤ 0) :
    (polylog (s : ℂ) (z : ℂ)).im = 0 := by
  have h := polylogNegative hs (neg_nonneg.2 hz)
  rw [neg_neg] at h
  rw [h, Complex.ofReal_im]

/-! ### The lower bound -/

private theorem kernelNonneg {s r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) : 0 ≤ kernel s r x := by
  have hq : 0 ≤ r * Real.exp (-x) := mul_nonneg hr (Real.exp_pos _).le
  exact mul_nonneg (Real.rpow_nonneg hx.le _) (div_nonneg hq (add_nonneg zero_le_one hq))

private theorem kernelIntegrable {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    IntegrableOn (kernel s r) (Ioi 0) volume := by
  have hq (x : ℝ) : 0 ≤ r * Real.exp (-x) := mul_nonneg hr (Real.exp_pos _).le
  have hc : Continuous (fun x : ℝ => r * Real.exp (-x) / (1 + r * Real.exp (-x))) :=
    Continuous.div (by fun_prop) (by fun_prop)
      fun x => (add_pos_of_pos_of_nonneg one_pos (hq x)).ne'
  have hm : AEStronglyMeasurable (kernel s r) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((Real.continuousAt_rpow_const x (s - 1) (Or.inl (ne_of_gt (mem_Ioi.1 hx)))).mul
        hc.continuousAt).continuousWithinAt) measurableSet_Ioi
  refine (Integrable.const_mul (Real.GammaIntegral_convergent hs) r).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.1 hx
  rw [Real.norm_of_nonneg (kernelNonneg hr hx0)]
  calc kernel s r x ≤ x ^ (s - 1) * (r * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left
          (div_le_self (hq x) (le_add_of_nonneg_right (hq x))) (Real.rpow_nonneg hx0.le _)
    _ = r * (Real.exp (-x) * x ^ (s - 1)) := by ring

private theorem kernelHalf {s r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hl : x ≤ Real.log r) :
    1 / 2 * x ^ (s - 1) ≤ kernel s r x := by
  have h1 : 1 ≤ r * Real.exp (-x) := by
    have h := mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le hr).1 hl)
      (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have h2 : 1 / 2 ≤ r * Real.exp (-x) / (1 + r * Real.exp (-x)) := by
    rw [div_le_div_iff₀ two_pos (by linarith)]
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le _)

private theorem kernelLowerBound {s r : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    1 / 2 * (Real.log r ^ s / s) ≤ ∫ x in Ioi (0 : ℝ), kernel s r x := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hL : 0 ≤ Real.log r := Real.log_nonneg hr
  have he : (-1 : ℝ) < s - 1 := by linarith
  have hi := kernelIntegrable hs hr0.le
  have hp : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Ioc 0 (Real.log r)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).1
      (intervalIntegral.intervalIntegrable_rpow' he)
  have hv : ∫ x in Ioc 0 (Real.log r), 1 / 2 * x ^ (s - 1) = 1 / 2 * (Real.log r ^ s / s) := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hL,
      integral_rpow (Or.inl he), sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]
  rw [← hv]
  calc ∫ x in Ioc 0 (Real.log r), 1 / 2 * x ^ (s - 1)
      ≤ ∫ x in Ioc 0 (Real.log r), kernel s r x :=
        setIntegral_mono_on (Integrable.const_mul hp (1 / 2)) (hi.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc fun x hx => kernelHalf hr0 hx.1 hx.2
    _ ≤ ∫ x in Ioi (0 : ℝ), kernel s r x := by
        refine setIntegral_mono_set hi ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact kernelNonneg hr0.le (mem_Ioi.1 hx)

/-- `Li_s(z) → -∞` as the real argument falls without bound, for every real
order above zero. -/
theorem polylogAtBot {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℝ => (polylog (s : ℂ) (z : ℂ)).re) atBot atBot := by
  have hg : 0 < (Real.Gamma s)⁻¹ := inv_pos.2 (Real.Gamma_pos_of_pos hs)
  have hl : Tendsto (fun r : ℝ => (Real.Gamma s)⁻¹ * (1 / 2 * (Real.log r ^ s / s)))
      atTop atTop :=
    ((((tendsto_rpow_atTop hs).comp Real.tendsto_log_atTop).atTop_div_const hs).const_mul_atTop
      one_half_pos).const_mul_atTop hg
  have hn : Tendsto (fun r : ℝ => -(polylog (s : ℂ) ((-r : ℝ) : ℂ)).re) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [polylogNegative hs (zero_le_one.trans hr), Complex.ofReal_re, neg_neg]
    exact mul_le_mul_of_nonneg_left (kernelLowerBound hs hr) hg.le
  refine (tendsto_neg_atTop_atBot.comp (hn.comp tendsto_neg_atBot_atTop)).congr fun z => ?_
  simp only [Function.comp_apply, neg_neg]

end Verin.Rules
