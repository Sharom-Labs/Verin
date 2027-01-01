module
public import Verin.Rules.GruntzTerms
public import Verin.Rules.LimitSides
public import Verin.Rules.LimitEquivalents

/-! Statements about leading terms, equivalents, and composition that are
false without the hypotheses of the rules. -/
public section
namespace Verin.MustFail
open Verin.Rules Filter Topology Asymptotics

/-- A positive exponent does not give the limit zero if the coefficient is
not slow: `1 = ω⁻¹·ω`. -/
theorem limitFastCoefficient : ∃ f c : ℝ → ℂ,
    GeneralizedTerm (𝓝[>] (0:ℝ)) (fun t => t) f c 1 ∧ ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun _ => 1, fun t => ((t⁻¹ : ℝ) : ℂ), ⟨1, one_pos, fun _ => 0, ?_, ?_⟩, fun h => ?_⟩
  · exact isBigO_zero _ _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have pos : 0 < t := ht
    change (1:ℂ) = ((t⁻¹ : ℝ) : ℂ) * ((t ^ (1:ℝ) : ℝ) : ℂ) * (1 + 0)
    rw [Real.rpow_one, ← Complex.ofReal_mul, inv_mul_cancel₀ pos.ne', Complex.ofReal_one,
      add_zero, mul_one]
  · exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- `x + 1 ~ x`, but their exponentials have the ratio `e`. -/
theorem limitEquivalentExponential : ((fun x : ℝ => x + 1) ~[atTop] fun x => x) ∧
    ¬ ((fun x : ℝ => Real.exp (x + 1)) ~[atTop] fun x => Real.exp x) := by
  constructor
  · refine IsLittleO.isEquivalent ?_
    have one : (fun _ : ℝ => (1:ℝ)) =o[atTop] fun x : ℝ => x :=
      (isLittleO_one_left_iff ℝ).mpr (tendsto_norm_atTop_atTop.comp tendsto_id)
    refine one.congr_left fun x => ?_
    simp only [Pi.sub_apply, add_sub_cancel_left]
  · intro h
    obtain ⟨φ, hφ, e⟩ := h.exists_eq_mul
    have t : Tendsto φ atTop (𝓝 (Real.exp 1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [e] with x hx
      rw [Pi.mul_apply, Real.exp_add, mul_comm] at hx
      exact mul_right_cancel₀ (Real.exp_pos x).ne' hx
    have same := tendsto_nhds_unique hφ t
    exact (Real.one_lt_exp_iff.mpr one_pos).ne same

/-- `log` of equivalents near one: `1 + t ~ 1`, and `log (1 + t)` is not
equivalent to `log 1 = 0`. -/
theorem limitEquivalentLogNearOne : ((fun t : ℝ => 1 + t) ~[𝓝[>] 0] fun _ => 1) ∧
    ¬ ((fun t : ℝ => Real.log (1 + t)) ~[𝓝[>] 0] fun _ => Real.log 1) := by
  constructor
  · refine isEquivalent_const_iff_tendsto one_ne_zero |>.mpr ?_
    have t : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 (1 + 0)) :=
      (continuous_const_add 1).tendsto 0
    rw [add_zero] at t
    exact t.mono_left nhdsWithin_le_nhds
  · intro h
    rw [Real.log_one] at h
    have zero : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.log (1 + t) = 0 :=
      isEquivalent_zero_iff_eventually_zero.mp h
    have positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, value, pos⟩ := (zero.and positive).exists
    exact (Real.log_pos (lt_add_of_pos_right 1 pos)).ne' value

/-- Composition with an inner function that takes its limit: the outer one
has the limit 0 at 0 but the value 1 there. -/
theorem limitCompositionTouches : ∃ f g : ℝ → ℝ, Tendsto g (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ ¬ Tendsto (f ∘ g) (𝓝[≠] 0) (𝓝 0) := by
  classical
  refine ⟨fun t => if t = 0 then 1 else 0, fun _ => 0, tendsto_const_nhds, ?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (ite_eq_right ht).symm
  · have one : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
      h.congr fun _ => ite_eq_left rfl
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds one)
end Verin.MustFail
