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
  unfold airySeries regularized01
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

private theorem airySeriesAtZero {a : ℂ} (h : 0 < a.re) : airySeries a 0 = 1 := by
  simp [airySeries, regularizedHGFunCoeff, Gamma_ne_zero_of_re_pos h]

private theorem airySeriesContiguous {a z : ℂ} (ha : a ≠ 0) (ha' : a + 1 ≠ 0) :
    airySeries a z = airySeries (a + 1) z + z * airySeries (a + 2) z / (a * (a + 1)) := by
  unfold airySeries regularized01
  rw [regularizedHGFun_zero_singleton_eq_mul_add_mul a z,
    show a + 2 = a + 1 + 1 by ring, Gamma_add_one (a + 1) ha', Gamma_add_one a ha]
  field_simp

theorem airyAiZero : airyAi 0 = scale (2 / 3) := by
  have hp : 0 < (2 / 3 : ℂ).re := by norm_num [div_re]
  simp [airyAi, u, v, phase, airySeriesAtZero hp]

theorem airyBiZero : airyBi 0 = (3 : ℂ) ^ (1 / 2 : ℂ) * scale (2 / 3) := by
  have hp : 0 < (2 / 3 : ℂ).re := by norm_num [div_re]
  simp [airyBi, u, v, phase, airySeriesAtZero hp]

private theorem du_deriv (x : ℂ) : HasDerivAt du (x * u x) x := by
  have h := (airySeries_deriv (5 / 3) (phase x) (by norm_num)).comp x (phase_deriv x)
  have h' := (((hasDerivAt_pow 2 x).div_const 2).mul h).const_mul (scale (2 / 3))
  refine h'.congr_deriv ?_
  unfold u
  rw [airySeriesContiguous (a := 2 / 3) (by norm_num) (by norm_num)]
  simp only [show (5 / 3 : ℂ) + 1 = 8 / 3 by norm_num,
    show (2 / 3 : ℂ) + 1 = 5 / 3 by norm_num,
    show (2 / 3 : ℂ) + 2 = 8 / 3 by norm_num, Function.comp_apply, phase]
  ring

private theorem dv_deriv (x : ℂ) : HasDerivAt dv (x * v x) x := by
  have h := (airySeries_deriv (4 / 3) (phase x) (by norm_num)).comp x (phase_deriv x)
  have h' := (airySeries_deriv (7 / 3) (phase x) (by norm_num)).comp x (phase_deriv x)
  refine (h.add (((hasDerivAt_pow 3 x).div_const 4).mul h') |>.const_mul (scale (1 / 3))).congr_deriv ?_
  unfold v
  rw [airySeriesContiguous (a := 4 / 3) (by norm_num) (by norm_num)]
  simp only [show (4 / 3 : ℂ) + 1 = 7 / 3 by norm_num,
    show (7 / 3 : ℂ) + 1 = 10 / 3 by norm_num,
    show (4 / 3 : ℂ) + 2 = 10 / 3 by norm_num, Function.comp_apply, phase]
  ring

/-- This differential equation gives the recurrence for each Taylor jet. -/
theorem airyAiDifferentialEquation (x : ℂ) :
    HasDerivAt (deriv airyAi) (x * airyAi x) x := by
  have h : deriv airyAi = fun t => du t - dv t := funext (fun t => (derivativeAiryAi t).deriv)
  rw [h]
  convert (du_deriv x).sub (dv_deriv x) using 1
  simp [airyAi, mul_sub]

theorem airyBiDifferentialEquation (x : ℂ) :
    HasDerivAt (deriv airyBi) (x * airyBi x) x := by
  have h : deriv airyBi = fun t => (3 : ℂ) ^ (1 / 2 : ℂ) * (du t + dv t) :=
    funext (fun t => (derivativeAiryBi t).deriv)
  rw [h]
  refine (((du_deriv x).add (dv_deriv x)).const_mul _).congr_deriv ?_
  unfold airyBi
  ring

end Verin.Rules
