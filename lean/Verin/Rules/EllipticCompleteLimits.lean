module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Verin.Rules.EllipticCompleteContinuation

/-! The complete first kind grows without bound as its real parameter rises to
one. The proof gives the lower bound `-log √(1 - m)`, which is the right
order of growth. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set
open scoped Topology

private theorem reversedRadicand {m t d : ℝ} (hm : m < 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs : d ^ 2 = 1 - m) :
    0 < 1 - m * Real.sin (Real.pi / 2 - t) ^ 2 ∧
      1 - m * Real.sin (Real.pi / 2 - t) ^ 2 ≤ (t + d) ^ 2 := by
  rw [Real.sin_pi_div_two_sub]
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : Real.cos t ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.sin t)]
  have h0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have h3 : Real.sin t ^ 2 ≤ t ^ 2 := Real.sin_sq_le_sq
  constructor
  · rcases h0.eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]
      exact one_pos
    · have hp := mul_pos (sub_pos.2 hm) h
      have hq : m * Real.cos t ^ 2 = Real.cos t ^ 2 - (1 - m) * Real.cos t ^ 2 := by ring
      linarith
  · have hp : (1 - m) * Real.cos t ^ 2 ≤ (1 - m) * 1 :=
      mul_le_mul_of_nonneg_left h2 (sub_pos.2 hm).le
    have hc : 0 ≤ 2 * (t * d) := mul_nonneg zero_le_two (mul_nonneg ht hd)
    have he : (t + d) ^ 2 = t ^ 2 + 2 * (t * d) + d ^ 2 := by ring
    have hq : m * Real.cos t ^ 2 = Real.cos t ^ 2 - (1 - m) * Real.cos t ^ 2 := by ring
    linarith

/-- `K(m) ≥ -log √(1 - m)` for every real parameter below one. -/
theorem completeFirstLowerBound {m : ℝ} (hm : m < 1) :
    -Real.log (Real.sqrt (1 - m)) ≤ ellipticFirstReal (Real.pi / 2) m := by
  set d := Real.sqrt (1 - m) with hdef
  have hd : 0 < d := Real.sqrt_pos.2 (sub_pos.2 hm)
  have hs : d ^ 2 = 1 - m := Real.sq_sqrt (sub_pos.2 hm).le
  have hpi := Real.pi_div_two_pos
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun t => (Real.sqrt (1 - m * Real.sin t ^ 2))⁻¹) (Real.pi / 2)
  rw [sub_self, sub_zero] at hr
  have hl : ∫ t in (0 : ℝ)..Real.pi / 2, (t + d)⁻¹ = Real.log ((Real.pi / 2 + d) / d) := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi / 2)
      (fun t : ℝ => t⁻¹) d
    rw [zero_add] at h
    exact h.trans (integral_inv_of_pos hd (add_pos hpi hd))
  have hc : Continuous (fun t : ℝ => 1 - m * Real.sin (Real.pi / 2 - t) ^ 2) := by fun_prop
  have hi1 : IntervalIntegrable (fun t : ℝ => (t + d)⁻¹) volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le hpi.le] at ht
    exact (add_pos_of_nonneg_of_pos ht.1 hd).ne'
  have hi2 : IntervalIntegrable
      (fun t : ℝ => (Real.sqrt (1 - m * Real.sin (Real.pi / 2 - t) ^ 2))⁻¹)
      volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp hc).continuousOn fun t ht => ?_
    rw [uIcc_of_le hpi.le] at ht
    exact (Real.sqrt_pos.2 (reversedRadicand hm ht.1 hd.le hs).1).ne'
  have hle := intervalIntegral.integral_mono_on hpi.le hi1 hi2 fun t ht => by
    obtain ⟨h0, h1⟩ := reversedRadicand hm ht.1 hd.le hs
    have hn : 0 ≤ t + d := add_nonneg ht.1 hd.le
    have hb : Real.sqrt (1 - m * Real.sin (Real.pi / 2 - t) ^ 2) ≤ t + d := by
      rw [← Real.sqrt_sq hn]
      exact Real.sqrt_le_sqrt h1
    exact inv_anti₀ (Real.sqrt_pos.2 h0) hb
  have hlog : -Real.log d ≤ Real.log ((Real.pi / 2 + d) / d) := by
    rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 hd) ?_
    rw [inv_eq_one_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith [Real.two_le_pi]
  calc -Real.log d ≤ Real.log ((Real.pi / 2 + d) / d) := hlog
    _ = ∫ t in (0 : ℝ)..Real.pi / 2, (t + d)⁻¹ := hl.symm
    _ ≤ ∫ t in (0 : ℝ)..Real.pi / 2,
        (Real.sqrt (1 - m * Real.sin (Real.pi / 2 - t) ^ 2))⁻¹ := hle
    _ = ellipticFirstReal (Real.pi / 2) m := hr

/-- `K(m) → ∞` as the real parameter rises to one. -/
theorem completeFirstAtOne :
    Tendsto (fun m : ℝ => ellipticFirstReal (Real.pi / 2) m) (𝓝[<] 1) atTop := by
  have hc : Tendsto (fun m : ℝ => Real.sqrt (1 - m)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun m : ℝ => Real.sqrt (1 - m)) := by fun_prop
      have ht := h.tendsto 1
      simp only [sub_self, Real.sqrt_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      exact Real.sqrt_pos.2 (sub_pos.2 (mem_Iio.1 hm))
  have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hc)
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [self_mem_nhdsWithin] with m hm
  exact completeFirstLowerBound (mem_Iio.1 hm)

end Verin.Rules
