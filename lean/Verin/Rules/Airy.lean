module
public import Verin.Rules.BesselSeries

@[expose] public section
namespace Verin.Rules
open Complex

/-- The ordinary 0F1 series, at the positive parameters used for Airy. -/
noncomputable def airySeries (a z : ℂ) := Gamma a * regularized01 a z

private theorem airySeries_deriv (a z : ℂ) (ha : a ≠ 0) :
    HasDerivAt (airySeries a) (airySeries (a + 1) z / a) z := by
  refine ((derivativeRegularized01 a z).const_mul (Gamma a)).congr_deriv ?_
  unfold airySeries
  rw [Gamma_add_one a ha]
  field_simp

noncomputable def phase (z : ℂ) := z ^ 3 / 9

private theorem phase_deriv (x : ℂ) : HasDerivAt phase (x ^ 2 / 3) x := by
  have h := (hasDerivAt_pow 3 x).div_const 9
  have h' : (fun t : ℂ => t ^ 3 / 9) = phase := rfl
  rw [h'] at h
  convert h using 1
  norm_num
  ring

noncomputable def scale (a : ℂ) := ((3 : ℂ) ^ a * Gamma a)⁻¹

noncomputable def u (x : ℂ) := scale (2 / 3) * airySeries (2 / 3) (phase x)
noncomputable def v (x : ℂ) := scale (1 / 3) * (x * airySeries (4 / 3) (phase x))
noncomputable def du (x : ℂ) := scale (2 / 3) * (x ^ 2 / 2 * airySeries (5 / 3) (phase x))
noncomputable def dv (x : ℂ) := scale (1 / 3) *
  (airySeries (4 / 3) (phase x) + x ^ 3 / 4 * airySeries (7 / 3) (phase x))

private theorem u_deriv (x : ℂ) : HasDerivAt u (du x) x := by
  have h := (airySeries_deriv (2 / 3) (phase x) (by norm_num)).comp x (phase_deriv x)
  refine (h.const_mul _).congr_deriv ?_
  unfold du
  rw [show (2 / 3 : ℂ) + 1 = 5 / 3 by norm_num]
  ring

private theorem v_deriv (x : ℂ) : HasDerivAt v (dv x) x := by
  have h := (airySeries_deriv (4 / 3) (phase x) (by norm_num)).comp x (phase_deriv x)
  refine (((hasDerivAt_id x).mul h).const_mul _).congr_deriv ?_
  unfold dv
  rw [show (4 / 3 : ℂ) + 1 = 7 / 3 by norm_num]
  simp only [id_eq, Function.comp_apply, one_mul]
  ring

noncomputable def airyAi (x : ℂ) := u x - v x
noncomputable def airyBi (x : ℂ) := (3 : ℂ) ^ (1 / 2 : ℂ) * (u x + v x)

theorem derivativeAiryAi (x : ℂ) : HasDerivAt airyAi (du x - dv x) x :=
  (u_deriv x).sub (v_deriv x)

theorem derivativeAiryBi (x : ℂ) :
    HasDerivAt airyBi ((3 : ℂ) ^ (1 / 2 : ℂ) * (du x + dv x)) x :=
  ((u_deriv x).add (v_deriv x)).const_mul _

end Verin.Rules
