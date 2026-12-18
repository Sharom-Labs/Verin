module
public import Verin.Rules.SeriesValuation

public section
namespace Verin.MustFail
open Filter Topology Asymptotics

/-- An unknown O(t) term becomes a constant after a simple pole. -/
theorem seriesPoleLoss : ¬ (fun t : ℝ => t⁻¹ * t) =O[𝓝[>] 0] (fun t => t) := by
  intro h
  have i : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have eq : (0:ℝ) = 1 := tendsto_nhds_unique_of_eventuallyEq (h.trans_tendsto i)
    tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin] with t ht using inv_mul_cancel₀ (ne_of_gt ht))
  exact zero_ne_one eq

/-- Matching all smaller powers does not permit dropping the logarithm
at the boundary of the remainder. -/
theorem seriesLogLoss : ¬ (fun t : ℝ => t * Real.log t) =O[𝓝[>] 0] (fun t => t) := by
  intro h
  obtain ⟨c,hc⟩ := isBigO_iff.mp h
  obtain ⟨x,⟨hx,he⟩,small⟩ := ((eventually_mem_nhdsWithin.and hc).and
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-c)))).exists
  have pos : 0 < x := hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pos, mul_comm c] at he
  linarith [(le_of_mul_le_mul_left he pos),neg_le_abs (Real.log x)]

/-- A symbolic jet valid for every fixed parameter does not allow a
parameter to depend on the local coordinate without a uniform bound. -/
theorem seriesVaryingParameter :
    (∀ a : ℝ, Tendsto (fun t => a * t) (𝓝[>] 0) (𝓝 0)) ∧
    ¬ Tendsto (fun t : ℝ => t⁻¹ * t) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro a
    have i : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using i.const_mul a
  · intro h
    exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin] with t ht using inv_mul_cancel₀ (ne_of_gt ht)))
