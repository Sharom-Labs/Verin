module
public import Verin.Rules.Limits
public import Verin.Rules.LimitLeading
public import Verin.Rules.LimitOscillation

public section
namespace Verin.MustFail
open Verin.Rules Filter Topology Asymptotics

/-- A discontinuous phase can skip all intermediate values, even on ℝ. -/
theorem limitSkippingPeriods : ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧
    Tendsto (Real.sin ∘ u) atTop (𝓝 0) ∧ Tendsto (Real.cos ∘ u) atTop (𝓝 1) := by
  let u := fun x : ℝ => ⌊x⌋₊ • (2 * Real.pi)
  refine ⟨u, ?_, ?_, ?_⟩
  · simp only [u,nsmul_eq_mul]
    exact (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop).atTop_mul_const
      (by positivity)
  · refine tendsto_const_nhds.congr (fun x => ?_)
    simpa [Function.comp_def,u] using (Real.sin_periodic.nsmul ⌊x⌋₊ 0).symm
  · refine tendsto_const_nhds.congr (fun x => ?_)
    simp [u]

/-- Agreement along both real rays misses the lower lip of the log cut. -/
theorem limitLogBelow : ¬ Tendsto Complex.log (𝓝[≠] (-1:ℂ)) (𝓝 (Complex.log (-1))) := by
  let u := fun t : ℝ => (-1:ℂ) - t * Complex.I
  have h : Tendsto u (𝓝[>] 0) (𝓝 (-1)) := by
    have cont : Continuous u := by unfold u; fun_prop
    simpa [u] using limitContinuousWithin (a := 0) (s := Set.Ioi 0) cont.continuousAt
  have down : ∀ᶠ t in 𝓝[>] 0, (u t).im < 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [u] using (show 0 < t from ht)
  have near : Tendsto u (𝓝[>] 0) (𝓝[≠] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
    filter_upwards [down] with t ht
    exact fun e => by simp [show u t = -1 from e] at ht
  intro bad
  have low := ((limitCut h (tendsto_const_nhds (x := (1:ℂ))) (by simp) (by simp)).2.2 down).1
  have eq := congrArg Complex.im (tendsto_nhds_unique (bad.comp near) low)
  simp [Complex.log_neg_one] at eq
  linarith [Real.pi_pos]

/-- Big O of the same order permits the entire reported constant to cancel. -/
theorem limitBigOInsufficient :
    (fun _ : ℝ => (0:ℝ) - 1) =O[𝓝[>] 0] (fun _ => (1:ℝ)) ∧
    ¬ Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · simpa using (isBigO_refl (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0)).neg_left
  · exact fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- Neither a single side nor a meeting of unequal sides is a limit. -/
theorem limitJump : ¬ ∃ L, Tendsto (fun x : ℝ => if x < 0 then (0:ℝ) else 1) (𝓝[≠] 0) (𝓝 L) := by
  apply limitDifferentSides _ _ zero_ne_one
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (ite_eq_left (show x < 0 from hx)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (ite_eq_right (not_lt.mpr (le_of_lt hx))).symm

/-- Negating log ω without negating the exponent changes the answer. -/
theorem gruntzWrongSign : Real.exp 0 ≠ Real.exp (0 - 1 * 1) * Real.exp (-1) ^ (1:ℝ) := by
  rw [Real.rpow_one, ← Real.exp_add, Real.exp_injective.ne_iff]; norm_num

/-- A formally negative exponent is not a pole when its coefficient vanishes. -/
theorem limitZeroCoefficient :
    (fun t : ℝ => 0 - 0 * t⁻¹) =o[𝓝[>] 0] (fun t => t⁻¹) ∧
    ¬ Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) atTop ∧
    ¬ Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) atBot := by
  refine ⟨?_,not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds,
    not_tendsto_atBot_of_tendsto_nhds tendsto_const_nhds⟩
  simp

/-- Substitution without the denominator guard would use Lean's 0/0. -/
theorem limitUnguardedDivision :
    ¬ Tendsto (fun x : ℝ => x / x) (𝓝[≠] 0) (𝓝 ((0:ℝ) / 0)) := by
  intro h
  have eq : (1:ℝ) = 0 / 0 := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (div_self (show x ≠ 0 from hx)).symm)
  norm_num at eq

/-- A remainder without a logarithm does not absorb a term with one of the
    same power, so `t² log t + O(t²)` is not `O(t²)`. -/
theorem seriesLogNotAbsorbed :
    ¬ (fun t : ℝ => t ^ 2 * Real.log t) =O[𝓝[>] 0] (fun t => t ^ 2) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨t, ⟨bound, low⟩, pos⟩ := ((hc.and (Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-c)))).and self_mem_nhdsWithin).exists
  have square : 0 < t ^ 2 := pow_pos (show 0 < t from pos) 2
  rw [norm_mul, mul_comm ‖t ^ 2‖, Real.norm_of_nonneg square.le, Real.norm_eq_abs] at bound
  have small := le_of_mul_le_mul_right bound square
  have large := neg_le_abs (Real.log t)
  linarith
