module

public import Cedar.Rules.Facts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith

/-! Counterexamples to tempting rewrites. The last two compare partial
    evaluations, not Mathlib's values outside the Cedar domain. -/
public section
namespace Cedar.MustFail
open Cedar.Rules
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

end Cedar.MustFail
