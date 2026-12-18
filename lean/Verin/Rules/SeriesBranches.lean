module
public import Verin.Rules.PathDerivatives
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

public section
namespace Verin.Rules
open Filter Topology Complex

theorem seriesPowerAsExponential {b : ℂ} (hb : b ≠ 0) (w : ℂ) :
    b ^ w = exp (w * log b) := by rw [cpow_def_of_ne_zero hb,mul_comm]

theorem seriesRealPath {u w : ℝ → ℂ} {x : ℝ} (h : ContinuousAt u x)
    (hw : ContinuousAt w x) (real : ∀ᶠ t in 𝓝 x, (u t).im = 0) (nz : u x ≠ 0) :
    ContinuousAt (fun t => log (u t)) x ∧ ContinuousAt (fun t => u t ^ w t) x := by
  have l : ContinuousAt (fun t => log (u t)) x := by
    by_cases g : u x ∈ slitPlane
    · exact h.clog g
    rw [mem_slitPlane_iff] at g; push Not at g
    have neg := lt_of_le_of_ne g.1 (fun e => nz (Complex.ext e g.2))
    exact (continuousWithinAt_log_of_re_neg_of_im_zero neg g.2).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h,real.mono fun _ e => e.ge⟩)
  refine ⟨l,(hw.mul l).cexp.congr ?_⟩
  filter_upwards [h.eventually_ne nz] with t ht using (seriesPowerAsExponential ht _).symm

theorem seriesSlitPlane {u w : ℂ → ℂ} {x : ℂ} (hu : AnalyticAt ℂ u x)
    (hw : AnalyticAt ℂ w x) (cut : u x ∈ slitPlane) :
    AnalyticAt ℂ (fun t => log (u t)) x ∧ AnalyticAt ℂ (fun t => u t ^ w t) x :=
  ⟨hu.clog cut, hu.cpow hw cut⟩

theorem seriesSplitPositive {t : ℝ} (ht : 0 < t) (v : ℝ) {W : ℂ} (hw : W ≠ 0) (p : ℂ) :
    log (↑(t^v) * W) = (v:ℂ) * log t + log W ∧
    (↑(t^v) * W)^p = (t:ℂ)^((v:ℂ)*p) * W^p := by
  have hp := Real.rpow_pos_of_pos ht v
  have e := log_ofReal_mul hp hw
  rw [Real.log_rpow ht,ofReal_mul,ofReal_log ht.le] at e
  refine ⟨e,?_⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hp.ne') hw),e,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'),cpow_def_of_ne_zero hw,← exp_add]
  congr 1; ring

/-- Compare zW(z) to its value on the real projection of z. Strict
rather than pointwise differentiation controls even tangential approaches. -/
private theorem side {W : ℂ → ℂ} (h : AnalyticAt ℂ W 0)
    (real : ∀ᶠ t : ℝ in 𝓝 0, (W t).im = 0) (pos : 0 < (W 0).re) :
    ∀ᶠ z in 𝓝 (0:ℂ), (0 ≤ (z*W z).im ↔ 0 ≤ z.im) := by
  let f := fun z => z * W z
  have d : HasStrictDerivAt f (W 0) 0 := by
    have a : AnalyticAt ℂ f 0 := analyticAt_id.mul h
    have v : deriv f 0 = W 0 := by
      simpa [f,Pi.mul_def] using ((hasDerivAt_id' (0:ℂ)).mul h.differentiableAt.hasDerivAt).deriv
    exact v ▸ a.hasStrictDerivAt
  have re : Tendsto Complex.re (𝓝 0) (𝓝 0) := continuous_re.continuousAt
  have t : Tendsto (fun z : ℂ => (z,(z.re:ℂ))) (𝓝 0) (𝓝 (0,0)) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)).prodMk_nhds (continuous_ofReal.continuousAt.tendsto.comp re)
  filter_upwards [t.eventually (d.hasStrictFDerivAt.isLittleO.def (half_pos pos)),re.eventually real] with z he r
  have rn : ‖z - (z.re:ℂ)‖ = |z.im| := by
    rw [show z - (z.re:ℂ) = z.im * I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
    simp [Real.norm_eq_abs]
  have k := (abs_im_le_norm _).trans he
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,sub_im,mul_im,
    sub_re,ofReal_re,ofReal_im,sub_self,zero_mul,zero_add,sub_zero,f,r,mul_zero,add_zero,rn] at k
  rw [mul_im]
  rcases le_or_gt 0 z.im with hz|hz
  · rw [abs_of_nonneg hz,abs_le] at k
    exact iff_of_true (by nlinarith [mul_nonneg hz pos.le]) hz
  · rw [abs_of_neg hz,abs_le] at k
    exact iff_of_false (by nlinarith [mul_neg_of_neg_of_pos hz pos]) (not_le.mpr hz)

theorem seriesSplitNearPositiveAxis {W : ℂ → ℂ} (h : AnalyticAt ℂ W 0)
    (real : ∀ᶠ t : ℝ in 𝓝 0, (W t).im = 0) (pos : 0 < (W 0).re) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), log (z*W z) = log z + log (W z) ∧
      ∀ p : ℂ, (z*W z)^p = z^p * W z^p := by
  have near := (continuous_re.continuousAt.comp h.continuousAt).eventually (lt_mem_nhds pos)
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds,
    (side h real pos).filter_mono nhdsWithin_le_nhds] with z hz hp hs
  change z ≠ 0 at hz
  change 0 < (W z).re at hp
  have nz : W z ≠ 0 := fun e => by simp [e] at hp
  have b := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have e : log (z*W z) = log z + log (W z) := by
    apply log_mul hz nz
    constructor
    · by_contra! bad
      have n := arg_neg_iff.mp (show z.arg < 0 by linarith [Real.pi_pos])
      have a := arg_neg_iff.mpr (lt_of_not_ge (mt hs.mp (not_le.mpr n)))
      linarith [arg_mul_of_le_neg_pi bad,neg_pi_lt_arg z,Real.pi_pos]
    · by_contra! bad
      have n := arg_nonneg_iff.mp (show 0 ≤ z.arg by linarith [Real.pi_pos])
      have a := arg_nonneg_iff.mpr (hs.mpr n)
      linarith [arg_mul_of_pi_lt bad,arg_le_pi z,Real.pi_pos]
  refine ⟨e,fun p => ?_⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero hz nz),e,add_mul,exp_add,
    cpow_def_of_ne_zero hz,cpow_def_of_ne_zero nz]
