module
public import Verin.GammaBranch
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Both incomplete gamma functions use the same principal power. A
positive integral shape removes the cut; a varying shape is not covered
by the argument derivative. -/
@[expose] public section
namespace Verin.Rules
open Verin.GammaBranch

noncomputable def gammaUpper (z a : ℂ) : ℂ := complexIncompleteGamma a z
noncomputable def gammaLower (z a : ℂ) : ℂ := Complex.Gamma a - gammaUpper z a

open MeasureTheory Set in
/-- The complete integral at zero is the integral up to one plus the upper tail. -/
theorem gammaUpperAtZero {a : ℂ} (ha : 0 < a.re) :
    Complex.Gamma a = (∫ t : ℝ in Set.Ioc 0 1, gammaIntegrand a t) + gammaTail a := by
  have eq : (fun t : ℝ => (↑(Real.exp (-t)) : ℂ) * (t : ℂ) ^ (a - 1)) =
      fun t : ℝ => gammaIntegrand a t := by
    funext t
    rw [gammaIntegrand, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have hi := Complex.GammaIntegral_convergent ha
  rw [eq] at hi
  rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral, eq, gammaTail,
    ← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))]

variable {f : ℂ → ℂ} {z df a : ℂ}

theorem derivativeGammaUpper (h : HasDerivAt f df z) (hz : f z ∈ GammaDomain a) :
    HasDerivAt (fun t => gammaUpper (f t) a)
      (-(f z ^ (a - 1) * Complex.exp (-f z)) * df) z :=
  (hasDerivAt_complexIncompleteGamma hz).comp z h

theorem derivativeGammaLower (h : HasDerivAt f df z) (hz : f z ∈ GammaDomain a)
    (_ha : ∀ k : ℕ, a ≠ -k) :
    HasDerivAt (fun t => gammaLower (f t) a)
      ((f z ^ (a - 1) * Complex.exp (-f z)) * df) z := by
  simpa only [gammaLower, neg_mul, neg_neg] using
    (derivativeGammaUpper h hz).const_sub (Complex.Gamma a)

end Verin.Rules
