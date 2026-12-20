module

public import Verin.Rules.InverseTrigonometric
public import Verin.Rules.Hyperbolic

/-! Counterexamples to tempting rewrites of the inverse trigonometric and
    hyperbolic functions: an inverse after its function is the identity only
    on the principal strip, and the textbook formulas that look equivalent to
    Verin's definitions differ on a cut. -/
public section
namespace Verin.MustFail
open Verin.Rules
open Real (pi)
open Complex (exp log sin cos sinh cosh I)

/-- `arcsin (sin z) = z` fails at `z = π`. -/
theorem arcsinSinUnrestricted : ¬ ∀ z : ℂ, arcsin (sin z) = z := by
  intro h
  have bad := h pi
  rw [Complex.sin_pi, arcsinZero] at bad
  exact Real.pi_ne_zero (by exact_mod_cast bad.symm)

/-- `arccos (cos z) = z` fails at `z = 2π`. -/
theorem arccosCosUnrestricted : ¬ ∀ z : ℂ, arccos (cos z) = z := by
  intro h
  have bad := h (2 * pi)
  have one := arccosCos 0 le_rfl Real.pi_pos.le
  rw [Complex.cos_two_pi] at bad
  simp only [Complex.ofReal_zero, Complex.cos_zero] at one
  rw [one] at bad
  have := congrArg Complex.re bad
  simp [Real.pi_ne_zero] at this

/-- `arctan (tan z) = z` fails at `z = π`. -/
theorem arctanTanUnrestricted :
    ¬ ∀ z t : ℂ, tanValue z = some t → arctanValue t = some z := by
  intro h
  have ht : tanValue pi = some 0 := by
    rw [tanAt _ (by rw [Complex.cos_pi]; norm_num), Complex.sin_pi, zero_div]
  have bad := h pi 0 ht
  rw [arctanZero, Option.some.injEq] at bad
  exact Real.pi_ne_zero (by exact_mod_cast bad.symm)

/-- `arsinh (sinh z) = z` fails at `z = πi`. -/
theorem arsinhSinhUnrestricted : ¬ ∀ z : ℂ, arsinh (sinh z) = z := by
  intro h
  have bad := h (pi * I)
  rw [Complex.sinh_mul_I, Complex.sin_pi, zero_mul, arsinhZero] at bad
  have := congrArg Complex.im bad
  simp at this
  exact Real.pi_ne_zero this.symm

/-- `arcosh (cosh z) = z` fails at `z = 2πi`. -/
theorem arcoshCoshUnrestricted : ¬ ∀ z : ℂ, arcosh (cosh z) = z := by
  intro h
  have bad := h (2 * pi * I)
  have one := arcoshCos 0 le_rfl Real.pi_pos.le
  simp only [Complex.ofReal_zero, Complex.cos_zero, zero_mul] at one
  rw [Complex.cosh_mul_I, Complex.cos_two_pi, one] at bad
  have := congrArg Complex.im bad
  simp [Real.pi_ne_zero] at this

/-- `artanh (tanh z) = z` fails at `z = πi`. -/
theorem artanhTanhUnrestricted :
    ¬ ∀ z t : ℂ, tanhValue z = some t → artanhValue t = some z := by
  intro h
  have ht : tanhValue (pi * I) = some 0 := by
    rw [tanhAt _ (by rw [Complex.cosh_mul_I, Complex.cos_pi]; norm_num), Complex.sinh_mul_I,
      Complex.sin_pi, zero_mul, zero_div]
  have bad := h (pi * I) 0 ht
  rw [artanhZero, Option.some.injEq] at bad
  have := congrArg Complex.im bad
  simp at this
  exact Real.pi_ne_zero this.symm

/-- `arctanXY x y = arctan (y / x)` needs `x > 0`: at `(-1, 0)` the left side
    is `π`, the right `0`. -/
theorem arctanXYAsArctan :
    ¬ ∀ x y : ℝ, x ≠ 0 → arctanXYValue x y = arctanValue ((y / x : ℝ) : ℂ) := by
  intro h
  have bad := h (-1) 0 (by norm_num)
  simp [arctanXYValue, ArctanXYDefined, arctanZero, Complex.arg_neg_one, Real.pi_ne_zero] at bad

/-- `arcosh z = log(z + √(z² - 1))` fails at `z = -2`: Verin's (Kahan's)
    form gives `log(-2 - √3)`, the square form `log(-2 + √3)`. -/
theorem arcoshSquareForm :
    ¬ ∀ z : ℂ, arcosh z = log (z + (z ^ 2 - 1) ^ (1/2 : ℂ)) := by
  intro h
  have bad := h (-2)
  have e1 : ((-2 : ℂ) + 1) ^ (1/2 : ℂ) = I := by norm_num; exact imaginaryUnit
  have e2 : ((-2 : ℂ) - 1) ^ (1/2 : ℂ) = I * ((√3 : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) - 1 = ((-(3 : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact squareRootNegativeReal 3 (by norm_num)
  have e3 : ((-2 : ℂ) ^ 2 - 1) ^ (1/2 : ℂ) = ((√3 : ℝ) : ℂ) := by
    rw [show (-2 : ℂ) ^ 2 - 1 = ((3 : ℝ) : ℂ) by push_cast; ring]
    exact squareRootReal 3 (by norm_num)
  unfold arcosh at bad
  rw [e1, e2, e3] at bad
  set s : ℂ := ((√3 : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = 3 := by
    rw [hs]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : -2 + I * (I * s) ≠ 0 := by
    intro h0
    have hs' : s = -2 := by linear_combination (-1 : ℂ) * h0 + s * Complex.I_sq
    rw [hs'] at hs2; norm_num at hs2
  have h2 : -2 + s ≠ 0 := by
    intro h0
    have hs' : s = 2 := by linear_combination h0
    rw [hs'] at hs2; norm_num at hs2
  have e := congrArg exp bad
  rw [Complex.exp_log h1, Complex.exp_log h2] at e
  have hs0 : s = 0 := by linear_combination (-1/2 : ℂ) * e + (s / 2) * Complex.I_sq
  rw [hs0] at hs2; norm_num at hs2

/-- `arcsin x` is real only on `[-1, 1]`: `arcsin 2 = π/2 - i log(2 + √3)`. -/
theorem arcsinNotAlwaysReal : ¬ ∀ x : ℝ, (arcsin x).im = 0 := by
  intro h
  have bad := h 2
  have hr : (0 : ℝ) < 2 + √3 := by positivity
  have e : I * ((2 : ℝ) : ℂ) + (1 - ((2 : ℝ) : ℂ) ^ 2) ^ (1/2 : ℂ) = ((2 + √3 : ℝ) : ℂ) * I := by
    rw [show 1 - ((2 : ℝ) : ℂ) ^ 2 = ((-(3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      squareRootNegativeReal 3 (by norm_num)]
    push_cast
    ring
  unfold arcsin at bad
  rw [e, Complex.log_ofReal_mul hr Complex.I_ne_zero, Complex.log_I] at bad
  simp at bad
  rcases bad with b | b | b <;> linarith [Real.sqrt_nonneg 3]

/-- The factor `i` is required in the rotated sine, even at πi/2. -/
theorem sinhImaginaryNotSine : sinh ((pi / 2 : ℂ) * I) ≠ sin (pi / 2) := by
  have hs : sin (pi / 2 : ℂ) = 1 := by
    simpa [div_eq_mul_inv, mul_comm] using sinPiDivTwo
  rw [sinhImaginary, hs, mul_one]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- The hyperbolic cosine's imaginary period is not πi. -/
theorem coshImaginaryNotPiPeriodic : cosh (pi * I) ≠ cosh (0 * I) := by
  rw [coshImaginary, coshImaginary, Complex.cos_pi, Complex.cos_zero]
  norm_num

/-- Mathlib's `tanh (πi/2) = 0` is junk: Verin's `tanh` is undefined there. -/
theorem tanhPoleNotZero : tanhValue ((pi / 2 : ℂ) * I) ≠ some 0 := by
  simp [tanhValue, TanhDefined, Complex.cosh_mul_I, Complex.cos_pi_div_two]

/-- Why Verin does not take Mathlib's `Complex.arctan` (one `log` of the
    quotient): it is not odd on the lower cut, at `-2i`. -/
theorem mathlibArctanNotOdd : Complex.arctan (-(2 * I)) ≠ -Complex.arctan (2 * I) := by
  intro h
  have e1 : (1 + -(2 * I) * I) / (1 - -(2 * I) * I) = ((-3 : ℝ) : ℂ) := by
    simp only [neg_mul, mul_assoc, Complex.I_mul_I]
    push_cast
    norm_num
  have e2 : (1 + 2 * I * I) / (1 - 2 * I * I) = ((-(1/3) : ℝ) : ℂ) := by
    simp only [mul_assoc, Complex.I_mul_I]
    push_cast
    norm_num
  have re := congrArg Complex.re h
  unfold Complex.arctan at re
  rw [e1, e2, Complex.neg_re, Complex.mul_re, Complex.mul_re, Complex.log_im, Complex.log_im,
    Complex.arg_ofReal_of_neg (by norm_num), Complex.arg_ofReal_of_neg (by norm_num)] at re
  simp at re
  linarith [Real.pi_pos]

end Verin.MustFail
