module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Elementary functions at `±∞`: each value Cedar gives at an infinite
    argument is the function's limit along the reals (`exp ∞ = ∞`,
    `exp (-∞) = 0`, `arctan (±∞) = ±π/2`, ...). Functions without a limit
    there raise `Undefined` (`Cedar.MustFail.sineAtInfinity`). -/
public section
namespace Cedar.Rules
open Filter Topology

theorem expInfinity : Tendsto Real.exp atTop atTop := Real.tendsto_exp_atTop

theorem expNegativeInfinity : Tendsto Real.exp atBot (𝓝 0) := Real.tendsto_exp_atBot

theorem logInfinity : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop

theorem arctanInfinity : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
  Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

theorem arctanNegativeInfinity : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
  Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds

theorem sinhInfinity : Tendsto Real.sinh atTop atTop := by
  have h : Tendsto (fun x => Real.exp x + -Real.exp (-x)) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_add
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
  refine (h.atTop_div_const (r := 2) (by norm_num)).congr (fun x => ?_)
  rw [Real.sinh_eq, sub_eq_add_neg]

theorem coshInfinity : Tendsto Real.cosh atTop atTop := by
  have h : Tendsto (fun x => Real.exp x + Real.exp (-x)) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  refine (h.atTop_div_const (r := 2) (by norm_num)).congr (fun x => ?_)
  rw [Real.cosh_eq]

theorem sinhNegativeInfinity : Tendsto Real.sinh atBot atBot := by
  have h := tendsto_neg_atTop_atBot.comp (sinhInfinity.comp tendsto_neg_atBot_atTop)
  refine h.congr (fun x => ?_)
  simp [Real.sinh_neg]

theorem coshNegativeInfinity : Tendsto Real.cosh atBot atTop := by
  refine (coshInfinity.comp tendsto_neg_atBot_atTop).congr (fun x => ?_)
  simp [Real.cosh_neg]

theorem tanhInfinity : Tendsto Real.tanh atTop (𝓝 1) := by
  have small : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have h : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub small).div (tendsto_const_nhds.add small) (by norm_num)
  have h' : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 1) := by simpa using h
  refine h'.congr (fun x => ?_)
  rw [Real.tanh_eq]
  have e : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]; ring_nf
  have hx := Real.exp_pos x
  rw [e]
  field_simp

theorem tanhNegativeInfinity : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tanhInfinity.comp tendsto_neg_atBot_atTop).neg
  refine h.congr (fun x => ?_)
  simp [Real.tanh_neg]

/-- `|∞| = |-∞| = |complex_infinity| = ∞`: the magnitude tends to infinity
    along the reals in both directions and at the point at infinity. -/
theorem magnitudeInfinity :
    Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atTop atTop ∧
      Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atBot atTop ∧
      Tendsto (‖·‖) (Bornology.cobounded ℂ) atTop := by
  refine ⟨?_, ?_, tendsto_norm_cobounded_atTop⟩
  · simpa [Complex.norm_real] using tendsto_abs_atTop_atTop
  · simpa [Complex.norm_real] using tendsto_abs_atBot_atTop

end Cedar.Rules
