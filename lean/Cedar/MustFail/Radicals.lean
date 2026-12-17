module

public import Cedar.Rules.Elementary
public import Cedar.Rules.Radicals

/-! Counterexamples to tempting rewrites of radicals: every canonical-form
    step needs positive real bases and the positive root. -/
public section
namespace Cedar.MustFail
open Cedar.Rules
open Complex (I)

private theorem iNotNegated : I ≠ -I := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

private theorem rootTwoNonzero : (2 : ℂ) ^ (1/2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  norm_num

/-- A square comes out of a square root as its positive root, not as the
    base: `((-1)^2 · 2)^(1/2) = √2`, not `-√2`. -/
theorem squareOutOfRoot : ¬ ∀ a b : ℂ, (a ^ 2 * b) ^ (1/2 : ℂ) = a * b ^ (1/2 : ℂ) := by
  intro h
  have bad := h (-1) 2
  rw [show (-1 : ℂ) ^ 2 * 2 = 2 by norm_num] at bad
  exact rootTwoNonzero (by linear_combination bad / 2)

/-- Under an even root of a negative number the square does not come out
    with its sign either: `((-1)^2 · (-1))^(1/2) = I`, but `-1 · I = -I`. -/
theorem negativeRadicandFactor :
    ((-1 : ℂ) ^ 2 * (-1)) ^ (1/2 : ℂ) ≠ (-1) * (-1 : ℂ) ^ (1/2 : ℂ) := by
  rw [show (-1 : ℂ) ^ 2 * (-1) = -1 by norm_num, imaginaryUnit, neg_one_mul]
  exact iNotNegated

/-- Rescaling a perfect-power base needs a positive root: `((-1)^2)^(1/4) = 1`,
    but `(-1)^(1/2) = I`. -/
theorem rescaleNeedsPositiveBase :
    ((-1 : ℂ) ^ (2 : ℂ)) ^ (1/4 : ℂ) ≠ (-1 : ℂ) ^ ((2 : ℂ) * (1/4)) := by
  rw [show (-1 : ℂ) ^ (2 : ℂ) = 1 by norm_num [Complex.cpow_two], baseOne,
    show (2 : ℂ) * (1/4) = 1/2 by norm_num, imaginaryUnit]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- Moving a denominator into the exponent needs a positive base:
    `((-1)⁻¹)^(1/2) = I`, but `(-1)^(-1/2) = 1/I = -I`. -/
theorem inverseNeedsPositiveBase :
    ((-1 : ℂ)⁻¹) ^ (1/2 : ℂ) ≠ (-1 : ℂ) ^ (-(1/2) : ℂ) := by
  rw [show (-1 : ℂ)⁻¹ = -1 by norm_num, Complex.cpow_neg, imaginaryUnit, Complex.inv_I]
  exact iNotNegated

/-- Radicals with a common exponent merge only over positive bases:
    `(-1)^(1/2) · (-4)^(1/2)` is `I · 2I = -2`, but `4^(1/2) = 2`. -/
theorem mergeNeedsPositiveBases :
    (-1 : ℂ) ^ (1/2 : ℂ) * (-4 : ℂ) ^ (1/2 : ℂ) ≠ ((-1) * (-4) : ℂ) ^ (1/2 : ℂ) := by
  have four : (-4 : ℂ) = -((4 : ℝ) : ℂ) := by push_cast; ring
  have root : ((4 : ℝ) : ℂ) ^ (1/2 : ℂ) = 2 := by
    have := rationalRoot 4 2 1 2 (by decide) (by norm_num) (by norm_num)
    push_cast at this
    simpa using this
  rw [four, negativeBase 4 (by norm_num), root, imaginaryUnit,
    show (-1 : ℂ) * -((4 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) by push_cast; ring, root]
  intro h
  have := congrArg Complex.re h
  norm_num [Complex.I_mul_I] at this

example := squareOutOfRoot
example := negativeRadicandFactor
example := rescaleNeedsPositiveBase
example := inverseNeedsPositiveBase
example := mergeNeedsPositiveBases

end Cedar.MustFail
