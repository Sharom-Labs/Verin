module
public import Mathlib.Analysis.Analytic.Uniqueness
public import Verin.Rules.EllipticCompleteIntegral
public import Verin.Rules.EllipticValues

/-! Derivatives, conjugation, real values, and the change `m ↦ m / (m - 1)`
of the complete elliptic integrals on their whole principal domain. -/
@[expose] public section
namespace Verin.Rules
open Complex Filter MeasureTheory Set
open Verin.EllipticCentral (root)
open Verin.EllipticCompleteIntegral
open scoped ComplexConjugate Interval Topology

private theorem domainNeOne {m : ℂ} (hm : m ∈ domain) : (1 : ℂ) - m ≠ 0 :=
  slitPlane_ne_zero hm

private theorem halfMem : (2⁻¹ : ℂ) ∈ domain := by
  refine ballSubsetDomain ?_
  rw [norm_inv, Complex.norm_ofNat]
  norm_num

/-- Near one half, the integrals are the series. -/
private theorem nearHalf : ∀ᶠ m : ℂ in 𝓝 2⁻¹, ‖m‖ < 1 ∧ m ≠ 0 := by
  have h1 : ‖(2⁻¹ : ℂ)‖ < 1 := by
    rw [norm_inv, Complex.norm_ofNat]
    norm_num
  exact (continuous_norm.continuousAt.eventually_lt_const h1).and
    (isOpen_ne.mem_nhds (by norm_num : (2⁻¹ : ℂ) ≠ 0))

private theorem eventuallySeries {m : ℂ} (hm : ‖m‖ < 1) :
    first =ᶠ[𝓝 m] EllipticCompleteSeries.K ∧ second =ᶠ[𝓝 m] EllipticCompleteSeries.E := by
  have hn : ∀ᶠ w : ℂ in 𝓝 m, ‖w‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt_const hm
  exact ⟨hn.mono fun w hw => firstEqSeries hw, hn.mono fun w hw => secondEqSeries hw⟩

private theorem firstEquation : EqOn
    (fun m => 2 * m * (1 - m) * deriv first m)
    (fun m => second m - (1 - m) * first m) domain := by
  have hf := differentiableFirst.analyticOnNhd isOpenDomain
  have hs := differentiableSecond.analyticOnNhd isOpenDomain
  have hi : AnalyticOnNhd ℂ (fun m : ℂ => m) domain := analyticOnNhd_id
  have hc (c : ℂ) : AnalyticOnNhd ℂ (fun _ : ℂ => c) domain := analyticOnNhd_const
  have hl : AnalyticOnNhd ℂ (fun m => 2 * m * (1 - m) * deriv first m) domain :=
    (((hc 2).mul hi).mul ((hc 1).sub hi)).mul hf.deriv
  have hr : AnalyticOnNhd ℂ (fun m => second m - (1 - m) * first m) domain :=
    hs.sub (((hc 1).sub hi).mul hf)
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnectedDomain halfMem ?_
  filter_upwards [nearHalf] with m hm
  have hd := (hasDerivAtCompleteEllipticFirst hm.1 hm.2).congr_of_eventuallyEq
    (eventuallySeries hm.1).1
  have h1 := domainNeOne (ballSubsetDomain hm.1)
  have h0 := hm.2
  change 2 * m * (1 - m) * deriv first m = second m - (1 - m) * first m
  rw [hd.deriv, firstEqSeries hm.1, secondEqSeries hm.1]
  exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1)

private theorem secondEquation : EqOn
    (fun m => 2 * m * deriv second m) (fun m => second m - first m) domain := by
  have hf := differentiableFirst.analyticOnNhd isOpenDomain
  have hs := differentiableSecond.analyticOnNhd isOpenDomain
  have hi : AnalyticOnNhd ℂ (fun m : ℂ => m) domain := analyticOnNhd_id
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => (2 : ℂ)) domain := analyticOnNhd_const
  have hl : AnalyticOnNhd ℂ (fun m => 2 * m * deriv second m) domain := (hc.mul hi).mul hs.deriv
  have hr : AnalyticOnNhd ℂ (fun m => second m - first m) domain := hs.sub hf
  refine hl.eqOn_of_preconnected_of_eventuallyEq hr isPreconnectedDomain halfMem ?_
  filter_upwards [nearHalf] with m hm
  have hd := (hasDerivAtCompleteEllipticSecond hm.1 hm.2).congr_of_eventuallyEq
    (eventuallySeries hm.1).2
  change 2 * m * deriv second m = second m - first m
  rw [hd.deriv, firstEqSeries hm.1, secondEqSeries hm.1]
  exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hm.2)

/-- The derivative of the complete first kind at every parameter off
`[1, ∞)` except zero, where the quotient is undefined. -/
theorem hasDerivAtCompleteFirst {m : ℂ} (hm : m ∈ domain) (h0 : m ≠ 0) :
    HasDerivAt first ((second m - (1 - m) * first m) / (2 * m * (1 - m))) m := by
  have hd := (differentiableFirst.differentiableAt (isOpenDomain.mem_nhds hm)).hasDerivAt
  refine hd.congr_deriv ((eq_div_iff ?_).2 ?_)
  · exact mul_ne_zero (mul_ne_zero two_ne_zero h0) (domainNeOne hm)
  · rw [mul_comm]
    exact firstEquation hm

/-- The derivative of the complete second kind at every parameter off
`[1, ∞)` except zero, where the quotient is undefined. -/
theorem hasDerivAtCompleteSecond {m : ℂ} (hm : m ∈ domain) (h0 : m ≠ 0) :
    HasDerivAt second ((second m - first m) / (2 * m)) m := by
  have hd := (differentiableSecond.differentiableAt (isOpenDomain.mem_nhds hm)).hasDerivAt
  refine hd.congr_deriv ((eq_div_iff ?_).2 ?_)
  · exact mul_ne_zero two_ne_zero h0
  · rw [mul_comm]
    exact secondEquation hm

theorem hasDerivAtCompleteFirstZero : HasDerivAt first ((Real.pi : ℂ) / 8) 0 :=
  hasDerivAtCompleteEllipticFirstZero.congr_of_eventuallyEq
    (eventuallySeries (m := 0) (by rw [norm_zero]; exact one_pos)).1

theorem hasDerivAtCompleteSecondZero : HasDerivAt second (-(Real.pi : ℂ) / 8) 0 :=
  hasDerivAtCompleteEllipticSecondZero.congr_of_eventuallyEq
    (eventuallySeries (m := 0) (by rw [norm_zero]; exact one_pos)).2

theorem completeFirstZero : first 0 = (Real.pi : ℂ) / 2 := by
  rw [firstEqSeries (m := 0) (by rw [norm_zero]; exact one_pos),
    completeEllipticFirstAtParameterZero]

theorem completeSecondZero : second 0 = (Real.pi : ℂ) / 2 := by
  rw [secondEqSeries (m := 0) (by rw [norm_zero]; exact one_pos),
    completeEllipticSecondAtParameterZero]

/-! ### Conjugation -/

private theorem rootConjugate {z : ℂ} (hz : z ∈ slitPlane) : root (conj z) = conj (root z) := by
  have h := conj_cpow z (2⁻¹ : ℂ) (slitPlane_arg_ne_pi hz)
  have hc : conj (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [hc] at h
  exact h

private theorem baseMember {m : ℂ} (hm : m ∈ domain) (t : ℝ) :
    1 - m * (sineSquare t : ℂ) ∈ slitPlane := by
  have h := starConvexDomain.smul_mem hm (sq_nonneg (Real.sin t)) (Real.sin_sq_le_one t)
  rw [real_smul, mul_comm] at h
  exact h

private theorem baseConjugate (m : ℂ) (t : ℝ) :
    1 - conj m * (sineSquare t : ℂ) = conj (1 - m * (sineSquare t : ℂ)) := by
  rw [map_sub, map_mul, map_one, conj_ofReal]

theorem completeFirstConjugate {m : ℂ} (hm : m ∈ domain) : first (conj m) = conj (first m) := by
  unfold first
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change (root (1 - conj m * (sineSquare t : ℂ)))⁻¹ =
    conj ((root (1 - m * (sineSquare t : ℂ)))⁻¹)
  rw [baseConjugate, rootConjugate (baseMember hm t), map_inv₀]

theorem completeSecondConjugate {m : ℂ} (hm : m ∈ domain) :
    second (conj m) = conj (second m) := by
  unfold second
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change root (1 - conj m * (sineSquare t : ℂ)) = conj (root (1 - m * (sineSquare t : ℂ)))
  rw [baseConjugate, rootConjugate (baseMember hm t)]

theorem completeThirdConjugate {n m : ℂ} (_hn : n ∈ domain) (hm : m ∈ domain) :
    third (conj n) (conj m) = conj (third n m) := by
  unfold third
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change ((1 - conj n * (sineSquare t : ℂ)) * root (1 - conj m * (sineSquare t : ℂ)))⁻¹ =
    conj (((1 - n * (sineSquare t : ℂ)) * root (1 - m * (sineSquare t : ℂ)))⁻¹)
  rw [baseConjugate, baseConjugate, rootConjugate (baseMember hm t), map_inv₀, map_mul]

/-! ### Real parameters -/

private theorem rootReal {u : ℝ} (hu : 0 ≤ u) : root (u : ℂ) = (Real.sqrt u : ℂ) := by
  rw [root, ← ofReal_ofNat (n := 2), ← ofReal_inv, ← ofReal_cpow hu, Real.sqrt_eq_rpow]
  norm_num

private theorem baseNonneg {m : ℝ} (hm : m ≤ 1) (t : ℝ) : 0 ≤ 1 - m * Real.sin t ^ 2 := by
  have h0 := sq_nonneg (Real.sin t)
  have h1 := Real.sin_sq_le_one t
  nlinarith [mul_nonneg (sub_nonneg.2 hm) h0]

private theorem baseCast (m t : ℝ) :
    1 - (m : ℂ) * (sineSquare t : ℂ) = ((1 - m * Real.sin t ^ 2 : ℝ) : ℂ) := by
  unfold sineSquare
  push_cast
  rfl

/-- At parameter one both integrals diverge and would agree only as junk
values, so the bound is strict. -/
theorem completeFirstReal {m : ℝ} (hm : m < 1) :
    first (m : ℂ) = (ellipticFirstReal (Real.pi / 2) m : ℂ) := by
  unfold first ellipticFirstReal
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [baseCast, rootReal (baseNonneg hm.le t), ofReal_inv]

theorem completeSecondReal {m : ℝ} (hm : m ≤ 1) :
    second (m : ℂ) = (ellipticSecondReal (Real.pi / 2) m : ℂ) := by
  unfold second ellipticSecondReal
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [baseCast, rootReal (baseNonneg hm t)]

/-- The second kind has the value one at the branch point itself. -/
theorem completeSecondOne : second 1 = 1 := by
  have h := completeSecondReal (m := 1) le_rfl
  have he : ellipticSecondReal (Real.pi / 2) 1 = 1 := by
    unfold ellipticSecondReal
    have hc : ∫ t in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - 1 * Real.sin t ^ 2) =
        ∫ t in (0 : ℝ)..Real.pi / 2, Real.cos t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le Real.pi_div_two_pos.le] at ht
      have hp : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_div_two_pos], ht.2⟩
      change Real.sqrt (1 - 1 * Real.sin t ^ 2) = Real.cos t
      rw [one_mul, ← Real.cos_sq', Real.sqrt_sq hp]
    rw [hc, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  rw [he, ofReal_one] at h
  exact h

/-- Reversing the quarter period moves a real parameter below one to
`m / (m - 1)`, which lies below one again and has absolute value below one
for negative `m`. -/
private theorem reversedBase {m : ℝ} (hm : m < 1) (t : ℝ) :
    1 - m * Real.sin (Real.pi / 2 - t) ^ 2 =
      (1 - m) * (1 - m / (m - 1) * Real.sin t ^ 2) := by
  have h : m - 1 ≠ 0 := (sub_neg.2 hm).ne
  have hq : (1 - m) * (m / (m - 1)) = -m := by
    field_simp
    ring
  rw [Real.sin_pi_div_two_sub, Real.cos_sq']
  linear_combination (Real.sin t ^ 2) * hq

theorem completeFirstRealReversed {m : ℝ} (hm : m < 1) :
    ellipticFirstReal (Real.pi / 2) m =
      (Real.sqrt (1 - m))⁻¹ * ellipticFirstReal (Real.pi / 2) (m / (m - 1)) := by
  unfold ellipticFirstReal
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun t => (Real.sqrt (1 - m * Real.sin t ^ 2))⁻¹) (Real.pi / 2)
  rw [sub_self, sub_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change (Real.sqrt (1 - m * Real.sin (Real.pi / 2 - t) ^ 2))⁻¹ =
    (Real.sqrt (1 - m))⁻¹ * (Real.sqrt (1 - m / (m - 1) * Real.sin t ^ 2))⁻¹
  rw [reversedBase hm, Real.sqrt_mul (sub_nonneg.2 hm.le), mul_inv]

theorem completeSecondRealReversed {m : ℝ} (hm : m < 1) :
    ellipticSecondReal (Real.pi / 2) m =
      Real.sqrt (1 - m) * ellipticSecondReal (Real.pi / 2) (m / (m - 1)) := by
  unfold ellipticSecondReal
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
    (fun t => Real.sqrt (1 - m * Real.sin t ^ 2)) (Real.pi / 2)
  rw [sub_self, sub_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change Real.sqrt (1 - m * Real.sin (Real.pi / 2 - t) ^ 2) =
    Real.sqrt (1 - m) * Real.sqrt (1 - m / (m - 1) * Real.sin t ^ 2)
  rw [reversedBase hm, Real.sqrt_mul (sub_nonneg.2 hm.le)]

end Verin.Rules
