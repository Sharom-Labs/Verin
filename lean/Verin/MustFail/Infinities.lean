module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Values Verin must not give infinite operations: `∞ - ∞`, `0·∞`, `1^∞`,
    and `sin ∞` have no value (no limit), so construction raises
    `Undefined` instead of the tempting `0`, `0`, `1`, or Mathlib's junk
    values (`⊤ + ⊥ = ⊥`, `0 * ⊤ = 0` in `EReal`). -/
public section
namespace Verin.MustFail
open Filter Topology

/-- `∞ - ∞` has no value: `(t + 1) - t → 1` and `t - t → 0` while both
    arguments tend to `∞`, so no value makes subtraction continuous there
    (in particular not `0`, nor Mathlib's junk `⊤ + ⊥ = ⊥`). -/
theorem infinityMinusInfinity :
    ¬ ∃ v : ℝ, Tendsto (fun p : ℝ × ℝ => p.1 - p.2) (atTop ×ˢ atTop) (𝓝 v) := by
  rintro ⟨v, h⟩
  have one := h.comp ((tendsto_atTop_add_const_right _ 1 tendsto_id).prodMk tendsto_id)
  have zero := h.comp (tendsto_id.prodMk tendsto_id)
  have e1 : v = 1 := tendsto_nhds_unique one (by simp [Function.comp_def])
  have e0 : v = 0 := tendsto_nhds_unique zero (by simp [Function.comp_def])
  linarith

/-- `0·∞` has no value: `(1/t)·t → 1` and `(2/t)·t → 2` (so not `0`, which
    is Mathlib's junk `0 * ⊤`). -/
theorem zeroTimesInfinity :
    ¬ ∃ v : ℝ, Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (𝓝 0 ×ˢ atTop) (𝓝 v) := by
  rintro ⟨v, h⟩
  have limit (c : ℝ) : v = c := by
    have small : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_nhds_unique (h.comp (small.prodMk tendsto_id)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [ht.ne']
  have := (limit 1).symm.trans (limit 2)
  norm_num at this

/-- `1^∞` has no value: `1^t = 1` but `(exp (1/t))^t = e` while the base
    tends to 1 and the exponent to `∞`. -/
theorem oneToInfinity :
    ¬ ∃ v : ℝ, Tendsto (fun p : ℝ × ℝ => p.1 ^ p.2) (𝓝 1 ×ˢ atTop) (𝓝 v) := by
  rintro ⟨v, h⟩
  have base : Tendsto (fun t : ℝ => Real.exp (1 / t)) atTop (𝓝 1) := by
    have k := (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0))
    rw [Real.exp_zero] at k
    exact k
  have e : v = Real.exp 1 := by
    refine tendsto_nhds_unique (h.comp (base.prodMk tendsto_id)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply]
    rw [← Real.exp_mul]
    simp [ht.ne']
  have o : v = 1 := tendsto_nhds_unique (h.comp (tendsto_const_nhds.prodMk tendsto_id))
    (by simp [Function.comp_def])
  have := e.symm.trans o
  simp at this

/-- `sin ∞` has no value: `sin (2πn) = 0` and `sin (π/2 + 2πn) = 1`. -/
theorem sineAtInfinity : ¬ ∃ v : ℝ, Tendsto Real.sin atTop (𝓝 v) := by
  rintro ⟨v, h⟩
  have grow : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have zero : v = 0 := by
    refine tendsto_nhds_unique (h.comp grow) ?_
    simp [Function.comp_def, Real.sin_periodic.nat_mul_eq]
  have one : v = 1 := by
    refine tendsto_nhds_unique (h.comp (tendsto_atTop_add_const_left _ (Real.pi / 2) grow)) ?_
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [Function.comp_apply, Real.sin_periodic.nat_mul n (Real.pi / 2), Real.sin_pi_div_two]
  linarith

end Verin.MustFail
