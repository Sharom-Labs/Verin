module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex
public import Verin.Rules.FresnelLimits
public import Verin.Rules.IncompleteGamma

/-! The incomplete gamma functions: the step in the shape on the whole branch
domain, conjugation, and the error function as the value at shape one half. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set
open Verin.GammaBranch
open scoped ComplexConjugate Topology

/-! ### The step in the shape -/

/-- `Γ(a + 1, z) = a Γ(a, z) + z ^ a e ^ (-z)` off the cut, and on the whole
plane at positive integer shapes. -/
theorem gammaUpperShift {a z : ℂ} (h : z ∈ GammaDomain a) :
    gammaUpper z (a + 1) = a * gammaUpper z a + z ^ a * Complex.exp (-z) :=
  complexIncompleteGamma_add_one h

/-- `γ(a + 1, z) = a γ(a, z) - z ^ a e ^ (-z)`. At shape zero and
at negative integers the lower function has a pole, so they are excluded. -/
theorem gammaLowerShift {a z : ℂ} (ha : ∀ k : ℕ, a ≠ -k) (h : z ∈ GammaDomain a) :
    gammaLower z (a + 1) = a * gammaLower z a - z ^ a * Complex.exp (-z) := by
  rw [gammaLower, gammaLower, gammaUpperShift h, Complex.Gamma_add_one a (by simpa using ha 0)]
  ring

/-! ### Conjugation -/

private theorem integrandConjugate (a : ℂ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    gammaIntegrand (conj a) (conj w) = conj (gammaIntegrand a w) := by
  have h := Complex.conj_cpow w (conj (a - 1)) (Complex.slitPlane_arg_ne_pi hw)
  rw [Complex.conj_conj, map_sub, map_one] at h
  rw [gammaIntegrand, gammaIntegrand, h, ← map_neg (starRingEnd ℂ) w, Complex.exp_conj, map_mul]

private theorem tailConjugate (a : ℂ) : gammaTail (conj a) = conj (gammaTail a) := by
  rw [gammaTail, gammaTail, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hp : (t : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.2 (zero_lt_one.trans (mem_Ioi.1 ht))
  have h := integrandConjugate a hp
  rw [Complex.conj_ofReal] at h
  exact h

/-- Conjugation off the cut, for every shape. -/
theorem gammaUpperConjugate (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    gammaUpper (conj z) (conj a) = conj (gammaUpper z a) := by
  have hp : primitive (fun w => gammaIntegrand (conj a) (1 + w)) (conj z - 1) =
      conj (primitive (fun w => gammaIntegrand a (1 + w)) (z - 1)) := by
    unfold primitive
    rw [map_mul, map_sub, map_one, ← intervalIntegral.intervalIntegral_conj]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hm := Complex.starConvex_one_slitPlane.add_smul_sub_mem hz ht.1 ht.2
    rw [Complex.real_smul] at hm
    have h := integrandConjugate a hm
    rw [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal] at h
    exact h
  rw [gammaUpper, gammaUpper, complexIncompleteGamma, complexIncompleteGamma, hp, tailConjugate,
    map_sub]

/-- The same for the lower function, where its shape is no pole. -/
theorem gammaLowerConjugate {a z : ℂ} (_ha : ∀ k : ℕ, a ≠ -k) (hz : z ∈ Complex.slitPlane) :
    gammaLower (conj z) (conj a) = conj (gammaLower z a) := by
  rw [gammaLower, gammaLower, gammaUpperConjugate a hz, Complex.Gamma_conj, map_sub]

/-! ### Shape one half -/

private theorem squareSlit {z : ℂ} (h : 0 < z.re) : z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · left
    rw [pow_two, Complex.mul_re, hi, mul_zero, sub_zero]
    exact mul_pos h h
  · right
    rw [pow_two, Complex.mul_im]
    intro hc
    have hh : z.re * z.im = 0 := by linarith [mul_comm z.im z.re]
    exact (mul_ne_zero h.ne' hi) hh

private theorem nonzeroOfRe {z : ℂ} (h : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ h

private theorem squareRoot {z : ℂ} (h : 0 < z.re) : (z ^ 2) ^ ((1 / 2 : ℂ) - 1) = z⁻¹ := by
  have hz := nonzeroOfRe h
  rw [Complex.cpow_sub _ _ (pow_ne_zero 2 hz), Complex.cpow_one, one_div,
    Complex.sq_cpow_two_inv h, pow_two, div_mul_cancel_left₀ hz]

private theorem scaleSquareRoot : (Real.sqrt Real.pi : ℂ) * errorScale = 2 := by
  have h : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [errorScale, mul_div_cancel₀ _ h]

private noncomputable def halfDifference (w : ℂ) : ℂ :=
  gammaUpper (w ^ 2) (1 / 2) - (Real.sqrt Real.pi : ℂ) * complementaryErrorFunction w

private theorem hasDerivAtHalfDifference {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt halfDifference 0 w := by
  have hp : HasDerivAt (fun t : ℂ => t ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
  have h1 : HasDerivAt (fun t : ℂ => gammaUpper (t ^ 2) (1 / 2))
      (-((w ^ 2) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(w ^ 2))) * (2 * w)) w :=
    derivativeGammaUpper hp (Or.inl (squareSlit hw))
  have h2 := (hasDerivAtComplementaryErrorFunction w).const_mul (Real.sqrt Real.pi : ℂ)
  refine (h1.fun_sub h2).congr_deriv ?_
  have hz := nonzeroOfRe hw
  have hi : w⁻¹ * w = 1 := inv_mul_cancel₀ hz
  rw [squareRoot hw]
  linear_combination (-2 * Complex.exp (-(w ^ 2))) * hi +
    Complex.exp (-(w ^ 2)) * scaleSquareRoot

private theorem halfDifferenceAtTop :
    Tendsto (fun x : ℝ => halfDifference (x : ℂ)) atTop (𝓝 0) := by
  have h1 := (gammaUpperAtTop (1 / 2)).comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have h2 := (errorFunctionComplexAtTop.const_sub 1).const_mul (Real.sqrt Real.pi : ℂ)
  have h := h1.sub h2
  rw [sub_self, mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  change gammaUpper ((x ^ 2 : ℝ) : ℂ) (1 / 2) -
    (Real.sqrt Real.pi : ℂ) * (1 - errorFunction (x : ℂ)) = halfDifference (x : ℂ)
  rw [halfDifference, complementaryErrorFunction, Complex.ofReal_pow]

/-- `Γ(1/2, z²) = √π erfc z` in the right half-plane. In the left half-plane
`z²` is the same number for `-z`, and the right side becomes `√π erfc (-z)`. -/
theorem gammaUpperHalf {z : ℂ} (hz : 0 < z.re) :
    gammaUpper (z ^ 2) (1 / 2) = (Real.sqrt Real.pi : ℂ) * complementaryErrorFunction z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {w : ℂ | 0 < w.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have heq (x : ℝ) (hx : 0 < x) : halfDifference (x : ℂ) = halfDifference z :=
    ho.is_const_of_deriv_eq_zero hc
      (fun w hw => (hasDerivAtHalfDifference hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hasDerivAtHalfDifference hw).deriv)
      (show 0 < (x : ℂ).re by rw [Complex.ofReal_re]; exact hx) hz
  have hl : Tendsto (fun x : ℝ => halfDifference (x : ℂ)) atTop (𝓝 (halfDifference z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (heq x hx).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique hl halfDifferenceAtTop)

/-- `γ(1/2, z²) = √π erf z` in the right half-plane. -/
theorem gammaLowerHalf {z : ℂ} (hz : 0 < z.re) :
    gammaLower (z ^ 2) (1 / 2) = (Real.sqrt Real.pi : ℂ) * errorFunction z := by
  have hg : Complex.Gamma (1 / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [gammaLower, gammaUpperHalf hz, hg, complementaryErrorFunction]
  ring

end Verin.Rules
