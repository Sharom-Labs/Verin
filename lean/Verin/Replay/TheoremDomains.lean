module

import Mathlib.Tactic.NormNum
import Verin.Rules.AppellValues
import Verin.Rules.BesselSymmetries
import Verin.Rules.EllipticCompleteContinuation
import Verin.Rules.GammaConnections
import Verin.Rules.GruntzComparison
import Verin.Rules.HypergeometricDomain
import Verin.Rules.PiecewiseBoundary

/-! Points where the hypotheses of the theorems about special functions,
limits, and piecewise values hold, so none of these theorems is empty. -/
open Verin.Rules Filter Topology Asymptotics

private theorem oneNoPole (k : ℕ) : (1 : ℂ) ≠ -k := fun h => by
  have real := congrArg Complex.re h
  rw [Complex.one_re, Complex.neg_re, Complex.natCast_re] at real
  have nonnegative : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

private theorem halfOrder : Complex.sin ((Real.pi : ℂ) * (1 / 2)) ≠ 0 := by
  rw [mul_one_div, Complex.sin_pi_div_two]
  exact one_ne_zero

example := besselSecondRecurrence halfOrder (one_ne_zero : (1 : ℂ) ≠ 0)
example := modifiedBesselSecondReflection halfOrder (one_ne_zero : (1 : ℂ) ≠ 0)
example := appellSecondVariableZero 1 1 1 oneNoPole (x := 1 / 2) (by norm_num)
example := gammaLowerShift oneNoPole (Or.inl Complex.one_mem_slitPlane)
example := Verin.EllipticCompleteIntegral.zeroMemDomain

/-- A hypergeometric series is defined at zero. -/
example : SeriesAt [1] [1] 0 :=
  ⟨fun c hc k => by rw [List.mem_singleton.mp hc]; exact oneNoPole k,
    (hasSum_single 0 fun n hn => by rw [zero_pow hn, mul_zero]).summable⟩

/-- `exp(-x)` has the exponent 1 in the scale `exp(-x)`, so its limit is 0. -/
example : Tendsto (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) atTop (𝓝 0) := by
  refine (limitGruntz (c := fun _ => 1) (e := 1) tendsto_neg_atTop_atBot
    (Eventually.of_forall fun _ => one_ne_zero) ?_ ⟨1, one_pos, ?_⟩).2.1 one_pos
  · simp only [norm_one, Real.log_one, zero_div]
    exact tendsto_const_nhds
  · refine (isBigO_zero _ _).congr_left fun x => ?_
    rw [Real.rpow_one, one_mul, sub_self]

/-- `Piecewise((0, x = 0), otherwise=x)` has the derivative 1 at 0. -/
example : HasDerivAt (fun x : ℝ => if x = 0 then 0 else x) 1 0 := by
  refine derivativePiecewiseAgree {()} (u := fun _ x => x) (Eventually.of_forall fun t => ?_)
    (fun _ _ => (ite_eq_left rfl).symm) fun _ _ => hasDerivAt_id' 0
  by_cases h : t = 0
  · exact Or.inl h
  · exact Or.inr ⟨(), Finset.mem_singleton_self _, ite_eq_right h⟩
