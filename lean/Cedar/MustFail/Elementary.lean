module

public import Cedar.Rules.Elementary

/-! Counterexamples to tempting rewrites of elementary functions. -/
public section
namespace Cedar.MustFail
open Cedar.Rules
open Real (pi)
open Complex (exp log I)

/-- `log (x y) = log x + log y` fails even for nonzero `x, y`: at
    `x = y = -1` the left side is `log 1 = 0`, the right `2πi`. -/
theorem logProduct : ¬ ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → log (x * y) = log x + log y := by
  intro h
  have bad := h (-1) (-1) (by norm_num) (by norm_num)
  rw [show (-1 : ℂ) * -1 = 1 by norm_num, Complex.log_one, Complex.log_neg_one] at bad
  have := congrArg Complex.im bad
  simp at this
  linarith [Real.pi_pos]

/-- `log (exp z) = z` fails outside `-π < Im z ≤ π`: at `z = 2πi`. -/
theorem logExpUnrestricted : ¬ ∀ z : ℂ, log (exp z) = z := by
  intro h
  have bad := h (2 * pi * I)
  rw [Complex.exp_two_pi_mul_I, Complex.log_one] at bad
  have := congrArg Complex.im bad
  simp [Real.pi_ne_zero] at this

/-- `log (x ^ 2) = 2 log x` fails at `x = -1`. -/
theorem logSquare : ¬ ∀ x : ℂ, x ≠ 0 → log (x ^ 2) = 2 * log x := by
  intro h
  have bad := h (-1) (by norm_num)
  rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, Complex.log_one, Complex.log_neg_one] at bad
  have := congrArg Complex.im bad
  simp [Real.pi_ne_zero] at this

/-- Without the guard `x ≠ 0`, `exp (log x) = x` is false in Mathlib's
    totalization (`log 0 = 0`, so `exp (log 0) = 1`). -/
theorem expLogUnguarded : ¬ ∀ x : ℂ, exp (log x) = x := by
  intro h
  have bad := h 0
  rw [Complex.log_zero, Complex.exp_zero] at bad
  exact one_ne_zero bad

/-- `log` is not total: no function `f : ℂ → ℂ` gives its values, so it
    must not carry the `total` property, and dropping `log x` (from
    `log x ^ 0` or `0 * log x`) needs `x ≠ 0`; `applicationDomain` does not
    apply to it. -/
theorem logNotTotal : ¬ ∃ f : ℂ → ℂ, ∀ x, logValue x = some (f x) := by
  rintro ⟨f, hf⟩
  exact (logDomain 0).mp (by simp [hf 0]) rfl

/-- Mathlib's `tan (π/2) = 0` is junk: Cedar's `tan` is undefined there. -/
theorem tanPoleNotZero : tanValue ((1/2 : ℚ) * pi) ≠ some 0 := by
  rw [tanPole]; simp

/-- The real-argument facts need a real argument: `exp (πi) = -1` is
    negative, and `sin i` is not real. -/
theorem expNotAlwaysPositive : ¬ ∀ z : ℂ, ∃ r : ℝ, exp z = r ∧ 0 < r := by
  intro h
  obtain ⟨r, hr, pos⟩ := h (pi * I)
  rw [Complex.exp_pi_mul_I] at hr
  have := congrArg Complex.re hr
  simp at this
  linarith

theorem sinNotAlwaysReal : ¬ ∀ z : ℂ, (Complex.sin z).im = 0 := by
  intro h
  have value : (Complex.sin I).im = Real.sinh 1 := by
    rw [show I = ((1 : ℝ) : ℂ) * I by simp, Complex.sin_mul_I, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.sinh_ofReal_re]
    simp
  have positive : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have := Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)
    linarith
  exact positive.ne' (value ▸ h I)

/-- `log` of a negative real is not real: the positivity hypothesis of
    `logReal` cannot be weakened to "real". -/
theorem logNegativeNotReal : (log (-1)).im ≠ 0 := by
  rw [Complex.log_neg_one]; simp [Real.pi_ne_zero]

/-- Powers of -1 have period 2, not 1: reducing `(-1)^(3/2)` modulo 1
    would give `I`, but it is `-I`. -/
theorem minusOnePeriodNotOne : (-1 : ℂ) ^ ((1/2 : ℂ) + 1) ≠ (-1 : ℂ) ^ (1/2 : ℂ) := by
  have shift := oddShiftMinusOne 1 (by decide) (1/2)
  rw [Int.cast_one] at shift
  rw [add_comm, shift, imaginaryUnit]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- `I * I = -1`, the value behind the sign counterexamples below. -/
private theorem halfPowersOfMinusOne : (-1 : ℂ) ^ (1/2 : ℂ) * (-1 : ℂ) ^ (1/2 : ℂ) = -1 := by
  rw [imaginaryUnit, Complex.I_mul_I]

/-- Splitting off the sign does not negate: `(-1)^(1/2) = I`, not `-1`. -/
theorem negativeBaseNotNegated :
    ¬ ∀ (y : ℝ), 0 < y → ∀ a : ℂ, (-(y : ℂ)) ^ a = -((y : ℂ) ^ a) := by
  intro h
  have bad := h 1 one_pos (1/2)
  rw [Complex.ofReal_one, baseOne, imaginaryUnit] at bad
  have := congrArg Complex.im bad
  norm_num at this

/-- `negativeBase` needs `y ≥ 0`: at `y = -1` the left side is `1^(1/2) = 1`. -/
theorem negativeBaseNeedsSign :
    ¬ ∀ (y : ℝ) (a : ℂ), (-(y : ℂ)) ^ a = (y : ℂ) ^ a * (-1 : ℂ) ^ a := by
  intro h
  have bad := h (-1) (1/2)
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, baseOne,
    halfPowersOfMinusOne] at bad
  norm_num at bad

/-- Powers do not distribute over a product of two negative reals. -/
theorem negativeProductSplit :
    ¬ ∀ (x y : ℝ), x < 0 → y < 0 → ∀ a : ℂ, ((x : ℂ) * y) ^ a = (x : ℂ) ^ a * (y : ℂ) ^ a := by
  intro h
  have bad := h (-1) (-1) (by norm_num) (by norm_num) (1/2)
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_mul_neg, one_mul, baseOne,
    halfPowersOfMinusOne] at bad
  norm_num at bad

/-- The reduced tower needs `f > -1`: `((-1)^(-1))^(1/2) = I` but
    `(-1)^(-1/2) = -I`. -/
theorem minusOneTowerLowerEndpoint :
    ((-1 : ℂ) ^ (-1 : ℂ)) ^ (1/2 : ℂ) ≠ (-1 : ℂ) ^ ((-1 : ℂ) * (1/2)) := by
  have shift := oddShiftMinusOne (-1) (by decide) (1/2)
  rw [show ((-1 : ℤ) : ℂ) + 1/2 = (-1 : ℂ) * (1/2) by norm_num] at shift
  rw [shift, Complex.cpow_neg_one, inv_neg, inv_one, imaginaryUnit]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- `log ((-1)^f) = fπi` needs `f ≤ 1`: the imaginary part of `log` is at
    most `π`, so it fails at `f = 3/2`. -/
theorem logMinusOnePowerOutside :
    Complex.log ((-1 : ℂ) ^ ((3/2 : ℝ) : ℂ)) ≠ (3/2 : ℝ) * pi * I := by
  intro h
  have bound := Complex.log_im_le_pi ((-1 : ℂ) ^ ((3/2 : ℝ) : ℂ))
  rw [h] at bound
  simp at bound
  nlinarith [Real.pi_pos]

example := logProduct
example := minusOnePeriodNotOne
example := logExpUnrestricted
example := logSquare
example := expLogUnguarded
example := logNotTotal
example := tanPoleNotZero
example := expNotAlwaysPositive
example := sinNotAlwaysReal
example := logNegativeNotReal
example := negativeBaseNotNegated
example := negativeBaseNeedsSign
example := negativeProductSplit
example := minusOneTowerLowerEndpoint
example := logMinusOnePowerOutside

end Cedar.MustFail
