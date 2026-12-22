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

theorem gammaLowerComplement (z a : ℂ) : gammaLower z a = Complex.Gamma a - gammaUpper z a := rfl

/-- The normalized upper branch agrees with the complete gamma integral at zero. -/
theorem gammaUpperZero {a : ℂ} (ha : 0 < a.re) : gammaUpper 0 a = Complex.Gamma a := by
  have h : (fun t : ℝ => gammaIntegrand a (1 + (t : ℂ) * (0 - 1))) =
      fun t : ℝ => gammaIntegrand a ((1 - t : ℝ) : ℂ) := by
    funext t
    congr 1
    push_cast
    ring
  rw [gammaUpper, complexIncompleteGamma, primitive, h,
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t : ℝ => gammaIntegrand a (t : ℂ)) 1, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, zero_sub, neg_one_mul, sub_neg_eq_add,
    gammaUpperAtZero ha, add_comm]

/-- The corresponding lower endpoint is zero, not an assigned pole value. -/
theorem gammaLowerZero {a : ℂ} (ha : 0 < a.re) : gammaLower 0 a = 0 := by
  rw [gammaLower, gammaUpperZero ha, sub_self]

theorem gammaUpperOne (z : ℂ) : gammaUpper z 1 = Complex.exp (-z) := by
  have hd (w : ℂ) : HasDerivAt (fun t : ℂ => Complex.exp (-t)) (-Complex.exp (-w)) w := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
  have hg (w : ℂ) : HasDerivAt (fun t : ℂ => gammaUpper t 1) (-Complex.exp (-w)) w := by
    have hw : w ∈ GammaDomain 1 := Or.inr ⟨0, by simp⟩
    simpa [gammaUpper] using hasDerivAt_complexIncompleteGamma hw
  have eq := isOpen_univ.eqOn_of_deriv_eq (s := Set.univ)
    isPreconnected_univ (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hg w).deriv.trans (hd w).deriv.symm) (x := (0 : ℂ)) (Set.mem_univ 0)
    (by rw [gammaUpperZero (by simp), Complex.Gamma_one, neg_zero, Complex.exp_zero])
  exact eq (Set.mem_univ z)

/-- At every positive integer shape the upper branch can be reduced to the
preceding positive integer, including on the real axis and at zero. -/
theorem gammaUpperNaturalShift (n : ℕ) (z : ℂ) :
    gammaUpper z ((n : ℂ) + 1 + 1) = ((n : ℂ) + 1) * gammaUpper z ((n : ℂ) + 1) +
      z ^ (n + 1) * Complex.exp (-z) := by
  have hz : z ∈ GammaDomain ((n : ℂ) + 1) := Or.inr ⟨n, rfl⟩
  simpa only [gammaUpper, ← Nat.cast_succ, Complex.cpow_natCast] using
    complexIncompleteGamma_add_one hz

open Filter MeasureTheory Set Topology in
/-- The upper value on the positive ray tends to zero on the real tail.
The integrand is absolutely integrable there for every fixed complex shape. -/
theorem gammaUpperAtTop (a : ℂ) : Tendsto (fun x : ℝ => gammaUpper (x : ℂ) a) atTop (𝓝 0) := by
  rw [← sub_self (gammaTail a)]
  refine (Tendsto.const_sub (gammaTail a)
    (intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_gammaIntegrand a) tendsto_id)).congr ?_
  intro x
  have h : (fun t : ℝ => gammaIntegrand a (1 + (t : ℂ) * ((x : ℂ) - 1))) =
      fun t : ℝ => gammaIntegrand a ((t * (x - 1) + 1 : ℝ) : ℂ) := by
    funext t
    congr 1
    push_cast
    ring
  rw [gammaUpper, complexIncompleteGamma, primitive, h,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.real_smul,
    intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t : ℝ => gammaIntegrand a ((t + 1 : ℝ) : ℂ)) (x - 1),
    intervalIntegral.integral_comp_add_right (fun t : ℝ => gammaIntegrand a (t : ℂ)) 1]
  simp

open Filter Topology in
theorem gammaLowerAtTop (a : ℂ) (_ha : ∀ n : ℕ, a ≠ -n) :
    Tendsto (fun x : ℝ => gammaLower (x : ℂ) a) atTop (𝓝 (Complex.Gamma a)) := by
  simpa [gammaLower] using (gammaUpperAtTop a).const_sub (Complex.Gamma a)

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
