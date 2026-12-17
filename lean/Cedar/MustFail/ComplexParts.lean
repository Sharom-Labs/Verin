module

public import Cedar.Rules.ComplexParts

/-! Counterexamples to tempting rewrites of the complex-component functions:
    each is a rule construction must never apply. -/
public section
namespace Cedar.MustFail
open Cedar.Rules
open Complex (exp log I)
open ComplexConjugate

/-- `|x| = x` needs a nonnegative real: it fails at `x = -1`. -/
theorem absNotIdentity : ¬ ∀ x : ℂ, absValue x = x := by
  intro h
  have bad := h (-1)
  simp [absValue] at bad
  norm_num at bad

/-- The magnitude is not additive: `|1 + (-1)| ≠ |1| + |-1|`. -/
theorem absNotAdditive : ¬ ∀ x y : ℂ, absValue (x + y) = absValue x + absValue y := by
  intro h
  have bad := h 1 (-1)
  simp [absValue] at bad
  norm_num at bad

/-- `|x|² = x²` holds only for reals: at `x = ⅈ` the sides are `1` and `-1`. -/
theorem absSquareNotSquare : ¬ ∀ x : ℂ, absValue x ^ 2 = x ^ 2 := by
  intro h
  have bad := h I
  simp [absValue] at bad
  norm_num at bad

/-- `|x^w| = |x|^w` needs a real exponent: at `x = -1`, `w = ⅈ` the left side
    is `e^(-π)`, the right side `1`. -/
theorem absComplexPower : ¬ ∀ x w : ℂ, absValue (x ^ w) = absValue x ^ w := by
  intro h
  have bad := h (-1) I
  rw [absValue, absValue, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    norm_neg, norm_one, Complex.ofReal_one, Complex.one_cpow, Complex.norm_exp] at bad
  have : ((Real.pi : ℂ) * I * I).re = -Real.pi := by simp
  rw [this] at bad
  have one : Real.exp (-Real.pi) = 1 := by exact_mod_cast bad
  rw [Real.exp_eq_one_iff] at one
  linarith [Real.pi_pos]

/-- `conjugate` is not the identity off the reals: `conjugate ⅈ = -ⅈ`. -/
theorem conjugateNotIdentity : ¬ ∀ x : ℂ, conj x = x := by
  intro h
  have bad := congrArg Complex.im (h I)
  simp at bad
  norm_num at bad

/-- `conjugate (log x) = log (conjugate x)` fails on the cut: at `x = -1`
    the sides are `-πⅈ` and `πⅈ`. -/
theorem conjugateLogOnCut : ¬ ∀ x : ℂ, conj (log x) = log (conj x) := by
  intro h
  have bad := h (-1)
  rw [map_neg, map_one, Complex.log_neg_one] at bad
  have := congrArg Complex.im bad
  simp at this
  linarith [Real.pi_pos]

/-- `(-1)^(1/2) = ⅈ` (as `Cedar.Rules.imaginaryUnit`, restated here so this
    file needs only the complex-component rules). -/
theorem minusOneHalf : (-1 : ℂ) ^ (1 / 2 : ℂ) = I := by
  have half : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [← half, minusOneRealPower, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- `conjugate (x^(1/2)) = (conjugate x)^(1/2)` fails on the cut: at
    `x = -1` the sides are `-ⅈ` and `ⅈ`. -/
theorem conjugatePowerOnCut :
    ¬ ∀ x : ℂ, conj (x ^ (1 / 2 : ℂ)) = (conj x) ^ (1 / 2 : ℂ) := by
  intro h
  have bad := h (-1)
  rw [map_neg, map_one, minusOneHalf, Complex.conj_I] at bad
  have := congrArg Complex.im bad
  simp at this
  norm_num at this

/-- `real_part (x y) = real_part x · real_part y` fails at `x = y = ⅈ`. -/
theorem realPartNotMultiplicative :
    ¬ ∀ x y : ℂ, realPartValue (x * y) = realPartValue x * realPartValue y := by
  intro h
  have bad := h I I
  simp [realPartValue] at bad

/-- `phase (x y) = phase x + phase y` fails at `x = y = -1`: `0 ≠ 2π`. -/
theorem phaseNotAdditive :
    ¬ ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → (x * y).arg = x.arg + y.arg := by
  intro h
  have bad := h (-1) (-1) (by norm_num) (by norm_num)
  rw [show (-1 : ℂ) * -1 = 1 by norm_num, Complex.arg_one, Complex.arg_neg_one] at bad
  linarith [Real.pi_pos]

/-- `sign` is not additive: `sign (1 + (-1)) ≠ sign 1 + sign (-1)` fails
    trivially, but so does it on a sum of nonzero terms, `sign(1 + 1) = 1`. -/
theorem signNotAdditive :
    ¬ ∀ x y : ℂ, signValue (x + y) = signValue x + signValue y := by
  intro h
  have bad := h 1 1
  have one : signValue 1 = 1 := by simpa using signPositive 1 one_pos
  have two : signValue 2 = 1 := by simpa using signPositive 2 two_pos
  rw [show (1 : ℂ) + 1 = 2 by norm_num, one, two] at bad
  norm_num at bad

/-- Mathlib's `arg 0 = 0` is a junk value; Cedar's `phase 0` is undefined,
    so `phase` cannot be read as Mathlib's total `arg`. -/
theorem phaseNotTotal : phaseValue 0 ≠ some ((0 : ℂ).arg : ℂ) := by
  simp [phaseValue]

end Cedar.MustFail
