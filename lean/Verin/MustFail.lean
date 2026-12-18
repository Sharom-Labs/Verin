module

public import Verin.Rules.Assumptions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith

/-! Counterexamples to tempting rewrites. The pole cases compare partial
    evaluations, not Mathlib's values outside the Verin domain. -/
public section
namespace Verin.MustFail
open Verin.Rules
open Real (pi)
open Complex (I exp)

theorem winding :
    (exp 1 ^ (2 * (pi : ℂ) * I)) ^ (1/2 : ℂ) ≠
      exp 1 ^ (2 * (pi : ℂ) * I * (1/2 : ℂ)) := by
  have h : Complex.log (exp 1) = 1 := Complex.log_exp (by simp [Real.pi_pos])
    (by simpa using Real.pi_pos.le)
  have e : 2 * (pi : ℂ) * I * (1/2 : ℂ) = pi * I := by ring
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero 1), h, one_mul,
    Complex.exp_two_pi_mul_I, baseOne, e, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero 1),
    h, one_mul, Complex.exp_pi_mul_I]
  norm_num

theorem noUnrestrictedTower : ¬ ∀ x a b : ℂ, (x ^ a) ^ b = x ^ (a * b) :=
  fun h => winding (h _ _ _)

theorem squareRootProduct :
    ((-1 : ℂ) * (-1)) ^ (1/2 : ℂ) ≠ (-1 : ℂ) ^ (1/2 : ℂ) * (-1 : ℂ) ^ (1/2 : ℂ) := by
  rw [mergePowers _ _ _ (by norm_num), show (1/2 : ℂ) + 1/2 = 1 by norm_num,
    exponentOne, neg_mul_neg, one_mul, baseOne]
  norm_num

theorem realIsInsufficient : ((-1 : ℂ) ^ (2 : ℕ)) ^ (1/2 : ℂ) ≠ -1 := by norm_num

/-- Even at the base -1, exponents of a tower do not multiply:
    `((-1)^2)^(1/2) = 1` but `(-1)^1 = -1`. -/
theorem minusOneTower : ¬ ∀ a b : ℂ, ((-1 : ℂ) ^ a) ^ b = (-1 : ℂ) ^ (a * b) := by
  intro h
  have bad := h 2 (1/2)
  rw [show (2 : ℂ) * (1/2) = 1 by norm_num, exponentOne, Complex.cpow_two] at bad
  exact realIsInsufficient bad

theorem notRealCubeRoot : (-8 : ℂ) ^ (1/3 : ℂ) ≠ -2 := by
  have arg : Complex.arg (-8) = pi := by
    simpa using Complex.arg_ofReal_of_neg (x := -8) (by norm_num)
  have angle : (Complex.log (-8) * (1/3 : ℂ)).im = pi / 3 := by
    rw [Complex.mul_im, Complex.log_im, arg]
    norm_num [div_eq_mul_inv]
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-8 : ℂ) ≠ 0)]
  intro h
  have e := congrArg Complex.re h
  rw [Complex.exp_re, angle, Real.cos_pi_div_three] at e
  norm_num at e
  linarith [Real.exp_pos ((Complex.log (-8)).re * (1/3))]

theorem lostPole :
    ¬ (PowerDefined 0 (-1) ∧ PowerDefined 0 2 ↔ PowerDefined 0 (-1 + 2)) := by
  norm_num [PowerDefined]

theorem doubleInverse :
    ¬ (PowerDefined 0 (-1) ∧ PowerDefined ((0 : ℂ) ^ (-1 : ℂ)) (-1) ↔
      PowerDefined 0 ((-1) * (-1))) := by
  norm_num [PowerDefined]

example := winding
example := noUnrestrictedTower
example := squareRootProduct
example := realIsInsufficient
example := notRealCubeRoot
example := lostPole
example := doubleInverse

open scoped ComplexOrder

theorem complexSquare : ¬ ∀ x : ℂ, 0 ≤ x ^ (2 : ℕ) := by
  intro h
  have bad := h I
  norm_num [Complex.I_sq, Complex.le_def] at bad

/-- Antisymmetry gives equality, NOT reality: take `I` on both sides. -/
theorem mutualComparisonNotReal : ¬ ∀ x y : ℂ, x ≤ y → y ≤ x → x.im = 0 := by
  intro h
  simpa using h I I le_rfl le_rfl

theorem equalityNeedsGuard : ¬ ∀ x y : ℂ, (x = y → 0 < x) → 0 < y → 0 < x := by
  intro h
  exact (lt_irrefl (0 : ℂ)) (h 0 1 (by simp) (by norm_num [Complex.lt_def]))

theorem circularDischarge : ¬ ∀ p q : Prop, (p → q) → (q → p) → ((p ∧ q) ↔ True) := by
  intro h
  exact ((h False False id id).mpr trivial).1

theorem reciprocalNeedsDomain : ¬ ∀ x : ℂ, PowerDefined x (-1) ∧ x ^ (-1 : ℂ) ≠ 0 := by
  intro h
  have bad := (h 0).1
  norm_num [PowerDefined] at bad

theorem closedEndpointNotStrict : ¬ ∀ x : ℂ, x ∈ intervalSet 0 1 false true → 0 < x := by
  intro h
  exact lt_irrefl _ (h 0 (by norm_num [intervalSet, Complex.lt_def]))

theorem notEveryNaturalPositive : ¬ ∀ n : ℕ, (0 : ℂ) < n := by
  intro h
  simpa using h 0

theorem signedInfinityNotComplex : ¬ extendedReals ⊆ extendedComplexes := by
  intro h
  have bad := h (show ScalarValue.positiveInfinity ∈ extendedReals from .inr (.inl rfl))
  simp [extendedComplexes] at bad

example := complexSquare
example := mutualComparisonNotReal
example := equalityNeedsGuard
example := circularDischarge
example := reciprocalNeedsDomain
example := closedEndpointNotStrict
example := notEveryNaturalPositive
example := signedInfinityNotComplex
example := minusOneTower

end Verin.MustFail
