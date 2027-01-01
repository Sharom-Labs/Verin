module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Verin.Rules.Airy
public import Verin.Rules.BesselSymmetries

/-! The derivatives of the Airy functions at zero, their conjugation symmetry,
and their Wronskian. -/
@[expose] public section
namespace Verin.Rules
open Complex
open scoped ComplexConjugate Real

private theorem seriesAtOrigin {a : ℂ} (h : 0 < a.re) : airySeries a (phase 0) = 1 := by
  simp [airySeries, phase, regularizedHGFunCoeff, Gamma_ne_zero_of_re_pos h]

private theorem duZero : du 0 = 0 := by
  simp [du]

private theorem dvZero : dv 0 = scale (1 / 3) := by
  have hp : 0 < (4 / 3 : ℂ).re := by norm_num [div_re]
  simp [dv, seriesAtOrigin hp]

/-- `Ai'(0) = -1 / (3 ^ (1/3) Γ(1/3))`. -/
theorem airyAiDerivativeZero : HasDerivAt airyAi (-scale (1 / 3)) 0 := by
  have h := derivativeAiryAi 0
  rw [duZero, dvZero, zero_sub] at h
  exact h

/-- `Bi'(0) = 3 ^ (1/2) / (3 ^ (1/3) Γ(1/3))`. -/
theorem airyBiDerivativeZero :
    HasDerivAt airyBi ((3 : ℂ) ^ (1 / 2 : ℂ) * scale (1 / 3)) 0 := by
  have h := derivativeAiryBi 0
  rw [duZero, dvZero, zero_add] at h
  exact h

/-! ### Conjugation -/

private theorem threeNotNegative : (3 : ℂ).arg ≠ Real.pi :=
  slitPlane_arg_ne_pi (Or.inl (by norm_num : (0 : ℝ) < (3 : ℂ).re))

private theorem threePower {a : ℂ} (ha : conj a = a) : conj ((3 : ℂ) ^ a) = (3 : ℂ) ^ a := by
  have h := conj_cpow 3 a threeNotNegative
  rw [ha, map_ofNat] at h
  exact h.symm

private theorem scaleConjugate {a : ℂ} (ha : conj a = a) : conj (scale a) = scale a := by
  rw [scale, map_inv₀, map_mul, threePower ha, ← Gamma_conj, ha]

private theorem airySeriesConjugate {a : ℂ} (ha : conj a = a) (z : ℂ) :
    airySeries a (conj z) = conj (airySeries a z) := by
  have h := regularized01Conjugate a z
  rw [ha] at h
  rw [airySeries, airySeries, h, map_mul, ← Gamma_conj, ha]

private theorem phaseConjugate (z : ℂ) : phase (conj z) = conj (phase z) := by
  rw [phase, phase, map_div₀, map_pow, map_ofNat]

private theorem thirdsReal : conj (1 / 3 : ℂ) = 1 / 3 ∧ conj (2 / 3 : ℂ) = 2 / 3 ∧
    conj (4 / 3 : ℂ) = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_div₀, map_one, map_ofNat]
  · rw [map_div₀, map_ofNat, map_ofNat]
  · rw [map_div₀, map_ofNat, map_ofNat]

private theorem uConjugate (z : ℂ) : u (conj z) = conj (u z) := by
  rw [u, u, phaseConjugate, airySeriesConjugate thirdsReal.2.1, map_mul,
    scaleConjugate thirdsReal.2.1]

private theorem vConjugate (z : ℂ) : v (conj z) = conj (v z) := by
  rw [v, v, phaseConjugate, airySeriesConjugate thirdsReal.2.2, map_mul, map_mul,
    scaleConjugate thirdsReal.1]

/-- The Airy functions are entire and real on the real axis. -/
theorem airyAiConjugate (z : ℂ) : airyAi (conj z) = conj (airyAi z) := by
  rw [airyAi, airyAi, uConjugate, vConjugate, map_sub]

theorem airyBiConjugate (z : ℂ) : airyBi (conj z) = conj (airyBi z) := by
  have hh : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [airyBi, airyBi, uConjugate, vConjugate, map_mul, map_add, threePower hh]

/-! ### Wronskian -/

private noncomputable def wronskian (x : ℂ) : ℂ :=
  airyAi x * deriv airyBi x - deriv airyAi x * airyBi x

private theorem hasDerivAtWronskian (x : ℂ) : HasDerivAt wronskian 0 x := by
  have ha := (derivativeAiryAi x).differentiableAt.hasDerivAt
  have hb := (derivativeAiryBi x).differentiableAt.hasDerivAt
  have h := (ha.fun_mul (airyBiDifferentialEquation x)).fun_sub
    ((airyAiDifferentialEquation x).fun_mul hb)
  refine h.congr_deriv ?_
  ring

private theorem rootThree : (3 : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]
  push_cast
  rfl

private theorem rootThreeSquare :
    ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), ofReal_ofNat]

private theorem rootThreeNe : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'

private theorem gammaThirds : Gamma (1 / 3) * Gamma (2 / 3) =
    (π : ℂ) / (((Real.sqrt 3 : ℝ) : ℂ) / 2) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 3)
  have hs : sin ((π : ℂ) * (1 / 3)) = ((Real.sqrt 3 : ℝ) : ℂ) / 2 := by
    rw [show (π : ℂ) * (1 / 3) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
      Real.sin_pi_div_three, ofReal_div, ofReal_ofNat]
  rw [show (1 : ℂ) - 1 / 3 = 2 / 3 by norm_num, hs] at h
  exact h

private theorem scaleProduct : scale (2 / 3) * scale (1 / 3) =
    (2 * ((Real.sqrt 3 : ℝ) : ℂ) * π)⁻¹ := by
  have hp : (3 : ℂ) ^ (2 / 3 : ℂ) * (3 : ℂ) ^ (1 / 3 : ℂ) = 3 := by
    rw [← cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0), show (2 / 3 : ℂ) + 1 / 3 = 1 by norm_num,
      cpow_one]
  have hq := rootThreeNe
  have he : (3 : ℂ) * ((π : ℂ) / (((Real.sqrt 3 : ℝ) : ℂ) / 2)) =
      2 * ((Real.sqrt 3 : ℝ) : ℂ) * π := by
    rw [← mul_div_assoc, div_eq_iff (div_ne_zero hq two_ne_zero)]
    linear_combination (-(π : ℂ)) * rootThreeSquare
  rw [scale, scale, ← mul_inv, ← he, ← gammaThirds]
  congr 1
  linear_combination (Gamma (1 / 3) * Gamma (2 / 3)) * hp

/-- `Ai Bi' - Ai' Bi = 1 / π` at every point of the plane. -/
theorem airyWronskian (x : ℂ) :
    airyAi x * deriv airyBi x - deriv airyAi x * airyBi x = (π : ℂ)⁻¹ := by
  have hc : wronskian x = wronskian 0 :=
    is_const_of_deriv_eq_zero (fun z => (hasDerivAtWronskian z).differentiableAt)
      (fun z => (hasDerivAtWronskian z).deriv) x 0
  have h0 : wronskian 0 = 2 * ((Real.sqrt 3 : ℝ) : ℂ) * (scale (2 / 3) * scale (1 / 3)) := by
    rw [wronskian, airyAiDerivativeZero.deriv, airyBiDerivativeZero.deriv, airyAiZero, airyBiZero,
      rootThree]
    ring
  have hn : (2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero rootThreeNe
  change wronskian x = _
  rw [hc, h0, scaleProduct, mul_inv (2 * ((Real.sqrt 3 : ℝ) : ℂ)) (π : ℂ), ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul]

end Verin.Rules
