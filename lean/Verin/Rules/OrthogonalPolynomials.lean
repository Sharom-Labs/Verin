module
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
namespace Verin.Rules
open Polynomial

-- These are the two adjacent states of the Chebyshev construction loop.
theorem chebyshevFirstStep (n : ℤ) :
    Chebyshev.T ℚ (n + 2) = 2 * X * Chebyshev.T ℚ (n + 1) - Chebyshev.T ℚ n :=
  Chebyshev.T_add_two ℚ n

theorem chebyshevSecondStep (n : ℤ) :
    Chebyshev.U ℚ (n + 2) = 2 * X * Chebyshev.U ℚ (n + 1) - Chebyshev.U ℚ n :=
  Chebyshev.U_add_two ℚ n

theorem chebyshevFirstAtOne (n : ℤ) : (Chebyshev.T ℚ n).eval 1 = 1 :=
  Chebyshev.T_eval_one ℚ n

theorem chebyshevFirstAtNegOne (n : ℤ) : (Chebyshev.T ℚ n).eval (-1) = n.negOnePow :=
  Chebyshev.T_eval_neg_one ℚ n

theorem chebyshevSecondAtOne (n : ℤ) : (Chebyshev.U ℚ n).eval 1 = n + 1 :=
  Chebyshev.U_eval_one ℚ n

theorem chebyshevSecondAtNegOne (n : ℤ) :
    (Chebyshev.U ℚ n).eval (-1) = n.negOnePow * (n + 1) :=
  Chebyshev.U_eval_neg_one ℚ n

-- The derivative and recurrence are proved together, using the defining
-- relation He_(n+1) = X He_n - He_n'.
theorem hermiteProbabilistsDerivative (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1 : Polynomial ℤ) * hermite n := by
  induction n with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih]
    simp only [derivative_mul, derivative_add, derivative_natCast, derivative_one, add_zero,
      zero_mul, zero_add]
    have h := hermite_succ n
    push_cast at *
    linear_combination - (n + 1 : Polynomial ℤ) * h

theorem hermiteProbabilistsStep (n : ℕ) :
    hermite (n + 2) = X * hermite (n + 1) - (n + 1 : Polynomial ℤ) * hermite n := by
  rw [show n + 2 = (n + 1) + 1 by omega, hermite_succ, hermiteProbabilistsDerivative]

noncomputable def hermitePhysicists (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 ^ n * aeval (Real.sqrt 2 * x) ((hermite n).map (Int.castRingHom ℝ))

theorem hermitePhysicistsStep (n : ℕ) (x : ℝ) :
    hermitePhysicists (n + 2) x =
      2 * x * hermitePhysicists (n + 1) x - 2 * (n + 1) * hermitePhysicists n x := by
  unfold hermitePhysicists
  rw [hermiteProbabilistsStep n]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add,
    Polynomial.map_natCast, Polynomial.map_one, map_sub, map_mul, aeval_X, map_add,
    map_natCast, map_one, pow_succ]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (norm := ring) (Real.sqrt 2 ^ n *
    (Real.sqrt 2 * x * aeval (Real.sqrt 2 * x) ((hermite (n + 1)).map (Int.castRingHom ℝ)) -
      (↑n + 1) * aeval (Real.sqrt 2 * x) ((hermite n).map (Int.castRingHom ℝ)))) * h

theorem bernoulliPolynomialDerivative (n : ℕ) :
    derivative (Polynomial.bernoulli (n + 1)) = (n + 1 : Polynomial ℚ) * Polynomial.bernoulli n :=
  Polynomial.derivative_bernoulli_add_one n

-- Laguerre and Jacobi use generalized binomial coefficients. Dividing
-- only by the positive index keeps the recurrence valid at every shape.
noncomputable def orthogonalChoose (a : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (a - (j : ℚ))) / (k.factorial : ℚ)

theorem orthogonalChooseStep (a : ℚ) (k : ℕ) :
    orthogonalChoose a (k + 1) = orthogonalChoose a k * (a - k) / (k + 1) := by
  rw [orthogonalChoose, orthogonalChoose, Finset.prod_range_succ, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h' : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp

-- Gegenbauer uses the rising factorial of the independent shape parameter.
noncomputable def gegenbauerRising (a : ℚ) (k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, (a + (j : ℚ))

theorem gegenbauerRisingStep (a : ℚ) (k : ℕ) :
    gegenbauerRising a (k + 1) = gegenbauerRising a k * (a + k) := by
  rw [gegenbauerRising, gegenbauerRising, Finset.prod_range_succ]

-- A divided-power term differentiates by exact cancellation of its factorial.
-- The coefficient can be any parameter expression independent of X.
theorem orthogonalPolynomialTermDerivative (a : ℚ) (k : ℕ) :
    derivative (C a * X ^ (k + 1) : ℚ[X]) = C (a * (k + 1)) * X ^ k := by
  simp [derivative_mul, C_mul, C_add, mul_assoc]

-- The associated Legendre factor differentiates the Legendre powers before
-- multiplying them by the branch-sensitive power of 1-x².
theorem associatedLegendrePowerDerivative (n m : ℕ) :
    derivative^[m] (X ^ n : ℚ[X]) = C (n.descFactorial m : ℚ) * X ^ (n - m) :=
  iterate_derivative_X_pow_eq_C_mul n m

-- On the polar interval, the principal square root introduces no sign flip.
theorem sphericalHarmonicPolarFactor {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) :
    Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi h₀ h₁)]

end Verin.Rules
