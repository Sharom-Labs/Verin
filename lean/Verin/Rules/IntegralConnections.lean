module
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Verin.Rules.EntirePrimitives

/-! Connections between the exponential, logarithmic, sine, and cosine
integrals, with the branch of the logarithm accounted for.

Each function is Euler's constant plus the principal logarithm plus an entire
primitive, so a connection is an identity of entire functions together with a
statement about `log`. The entire identities hold everywhere. What a
connection needs as a condition is exactly what its logarithms need.

On the cut, `exponentialIntegral`, `cosineIntegral`, and
`hyperbolicCosineIntegral` are defined with Mathlib's `log`, which is
continuous from above there: for negative `x` they are the upper boundary
values. For the last two that is the value the contract prescribes. For Ei
the contract prescribes the real principal value, which is
`exponentialIntegralReal`; the two differ by `π * I`, and
`exponentialIntegralOnCut` says so. -/
@[expose] public section
namespace Verin.Rules
open scoped ComplexConjugate

/-! ### Identities of the entire parts -/

theorem exponentialIntegralPrimitiveHyperbolic (z : ℂ) :
    hyperbolicCosineIntegralPrimitive z + hyperbolicSineIntegral z =
      exponentialIntegralPrimitive z := by
  refine entirePrimitiveUnique (fun w => (hasDerivAtHyperbolicCosineIntegralPrimitive w).fun_add
      (hasDerivAtHyperbolicSineIntegral w))
    (fun w => (hasDerivAtExponentialIntegralPrimitive w).congr_deriv ?_)
    (by rw [hyperbolicCosineIntegralPrimitiveZero, hyperbolicSineIntegralZero,
      exponentialIntegralPrimitiveZero, add_zero]) z
  rw [expSlope, coshSlope, sinhSlope]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · simp only [hw, ↓reduceIte]
    rw [← Complex.cosh_add_sinh, ← add_div]
    congr 1
    ring

theorem exponentialIntegralPrimitiveReflection (z : ℂ) :
    hyperbolicCosineIntegralPrimitive z - hyperbolicSineIntegral z =
      exponentialIntegralPrimitive (-z) := by
  rw [← exponentialIntegralPrimitiveHyperbolic, hyperbolicCosineIntegralPrimitiveEven,
    hyperbolicSineIntegralOdd, sub_eq_add_neg]

private theorem hasDerivAtPrimitiveMulI (z : ℂ) :
    HasDerivAt (fun t => exponentialIntegralPrimitive (Complex.I * t))
      (dslope Complex.exp 0 (Complex.I * z) * Complex.I) z := by
  have hi : HasDerivAt (fun t : ℂ => Complex.I * t) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  exact (hasDerivAtExponentialIntegralPrimitive (Complex.I * z)).comp z hi

/-- Euler's formula for the integrals: an identity of entire functions. -/
theorem exponentialIntegralPrimitiveTimesI (z : ℂ) :
    cosineIntegralPrimitive z + Complex.I * sineIntegral z =
      exponentialIntegralPrimitive (Complex.I * z) := by
  refine entirePrimitiveUnique (fun w => (hasDerivAtCosineIntegralPrimitive w).fun_add
      ((hasDerivAtSineIntegral w).const_mul Complex.I))
    (fun w => (hasDerivAtPrimitiveMulI w).congr_deriv ?_)
    (by simp only [cosineIntegralPrimitiveZero, sineIntegralZero, mul_zero,
      exponentialIntegralPrimitiveZero, add_zero]) z
  rw [expSlope, cosSlope, sinSlope]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hi : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    simp only [hi, hw, ↓reduceIte]
    rw [mul_comm Complex.I w, Complex.exp_mul_I, div_mul_eq_mul_div,
      mul_div_mul_right _ _ Complex.I_ne_zero]
    ring

theorem exponentialIntegralPrimitiveTimesNegI (z : ℂ) :
    cosineIntegralPrimitive z - Complex.I * sineIntegral z =
      exponentialIntegralPrimitive (-(Complex.I * z)) := by
  have h := exponentialIntegralPrimitiveTimesI (-z)
  rw [cosineIntegralPrimitiveEven, sineIntegralOdd, mul_neg, mul_neg, ← sub_eq_add_neg] at h
  exact h

/-! ### Connections on the principal branch -/

/-- `Chi z + Shi z = Ei z`. Both logarithms are the same one, so the only
condition is that the two sides are defined, which excludes zero. -/
theorem exponentialIntegralHyperbolic {z : ℂ} (_hz : z ≠ 0) :
    hyperbolicCosineIntegral z + hyperbolicSineIntegral z = exponentialIntegral z := by
  rw [hyperbolicCosineIntegralSplit, exponentialIntegral,
    ← exponentialIntegralPrimitiveHyperbolic]
  ring

/-- A quarter turn adds `π/2` to the argument while it stays principal. -/
theorem logTimesI {z : ℂ} (hz : z ≠ 0) (h : z.arg ≤ Real.pi / 2) :
    Complex.log (Complex.I * z) = Complex.log z + Real.pi / 2 * Complex.I := by
  rw [(Complex.log_mul_eq_add_log_iff Complex.I_ne_zero hz).2, Complex.log_I]
  · ring
  · rw [Complex.arg_I]
    have hp := Real.pi_pos
    have hl := Complex.neg_pi_lt_arg z
    constructor <;> linarith

private theorem logTimesNegI {z : ℂ} (hz : z ≠ 0) (h : -(Real.pi / 2) < z.arg) :
    Complex.log (-(Complex.I * z)) = Complex.log z - Real.pi / 2 * Complex.I := by
  rw [← neg_mul, (Complex.log_mul_eq_add_log_iff (neg_ne_zero.2 Complex.I_ne_zero) hz).2,
    Complex.log_neg_I]
  · ring
  · rw [Complex.arg_neg_I]
    have hp := Real.pi_pos
    have hl := Complex.arg_le_pi z
    constructor <;> linarith

/-- `Ei (i z) = Ci z + i Si z + i π/2` where the turn does not carry `z`
across the cut. The condition on the argument cannot be dropped: past it the
logarithm jumps by `2 π i`. -/
theorem exponentialIntegralTimesI {z : ℂ} (hz : z ≠ 0) (h : z.arg ≤ Real.pi / 2) :
    exponentialIntegral (Complex.I * z) =
      cosineIntegral z + Complex.I * sineIntegral z + Real.pi / 2 * Complex.I := by
  rw [exponentialIntegral, logTimesI hz h, cosineIntegralSplit,
    ← exponentialIntegralPrimitiveTimesI]
  ring

theorem exponentialIntegralTimesNegI {z : ℂ} (hz : z ≠ 0) (h : -(Real.pi / 2) < z.arg) :
    exponentialIntegral (-(Complex.I * z)) =
      cosineIntegral z - Complex.I * sineIntegral z - Real.pi / 2 * Complex.I := by
  rw [exponentialIntegral, logTimesNegI hz h, cosineIntegralSplit,
    ← exponentialIntegralPrimitiveTimesNegI]
  ring

/-- The cosine integral as the mean of two exponential integrals, on the
right half-plane with the upper part of its boundary. -/
theorem cosineIntegralExponential {z : ℂ} (hz : z ≠ 0) (hl : -(Real.pi / 2) < z.arg)
    (hu : z.arg ≤ Real.pi / 2) : cosineIntegral z =
      (exponentialIntegral (Complex.I * z) + exponentialIntegral (-(Complex.I * z))) / 2 := by
  rw [exponentialIntegralTimesI hz hu, exponentialIntegralTimesNegI hz hl]
  ring

/-! ### Conjugation off the cut -/

theorem exponentialIntegralConjugate {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    exponentialIntegral (conj z) = conj (exponentialIntegral z) := by
  rw [exponentialIntegral, exponentialIntegral,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz), exponentialIntegralPrimitiveConjugate,
    map_add, map_add, Complex.conj_ofReal]

theorem cosineIntegralConjugate {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    cosineIntegral (conj z) = conj (cosineIntegral z) := by
  rw [cosineIntegralSplit, cosineIntegralSplit,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz), cosineIntegralPrimitiveConjugate,
    map_add, map_add, Complex.conj_ofReal]

theorem hyperbolicCosineIntegralConjugate {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    hyperbolicCosineIntegral (conj z) = conj (hyperbolicCosineIntegral z) := by
  rw [hyperbolicCosineIntegralSplit, hyperbolicCosineIntegralSplit,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz),
    hyperbolicCosineIntegralPrimitiveConjugate, map_add, map_add, Complex.conj_ofReal]

/-- The logarithmic integral is symmetric off its whole cut: `z` has to
avoid the cut of the inner logarithm, and its logarithm that of Ei. -/
theorem logarithmicIntegralConjugate {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hl : Complex.log z ∈ Complex.slitPlane) :
    logarithmicIntegral (conj z) = conj (logarithmicIntegral z) := by
  rw [logarithmicIntegral, logarithmicIntegral,
    Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz), exponentialIntegralConjugate hl]

/-! ### Values on the real axis -/

private theorem exponentialIntegralPrimitiveReal (x : ℝ) :
    ((exponentialIntegralPrimitive (x : ℂ)).re : ℂ) = exponentialIntegralPrimitive (x : ℂ) :=
  realOfConjugate exponentialIntegralPrimitiveConjugate x

/-- On the positive ray the complex and the real function agree. -/
theorem exponentialIntegralOnPositive {x : ℝ} (hx : 0 < x) :
    exponentialIntegral (x : ℂ) = (exponentialIntegralReal x : ℂ) := by
  rw [exponentialIntegral, exponentialIntegralReal, Complex.ofReal_add, Complex.ofReal_add,
    Complex.ofReal_log hx.le, exponentialIntegralPrimitiveReal]

private theorem logOnCut {x : ℝ} (hx : x < 0) :
    Complex.log (x : ℂ) = (Real.log x : ℂ) + Real.pi * Complex.I := by
  have hp : 0 < -x := neg_pos.2 hx
  have h := Complex.log_ofReal_mul hp (by norm_num : (-1 : ℂ) ≠ 0)
  rw [mul_neg_one, Complex.ofReal_neg, neg_neg, Complex.log_neg_one, Real.log_neg_eq_log] at h
  exact h

/-- On the cut the complex expression is the upper boundary value, the real
principal value plus `π * I`. Verin's value at a negative real argument is
the real one. -/
theorem exponentialIntegralOnCut {x : ℝ} (hx : x < 0) :
    exponentialIntegral (x : ℂ) = (exponentialIntegralReal x : ℂ) + Real.pi * Complex.I := by
  rw [exponentialIntegral, exponentialIntegralReal, Complex.ofReal_add, Complex.ofReal_add,
    logOnCut hx, exponentialIntegralPrimitiveReal]
  ring

/-- The boundary value prescribed for Ci on the negative ray. -/
theorem cosineIntegralNegative {x : ℝ} (hx : 0 < x) :
    cosineIntegral (-(x : ℂ)) = cosineIntegral (x : ℂ) + Real.pi * Complex.I := by
  have h := logOnCut (neg_lt_zero.2 hx)
  rw [Complex.ofReal_neg, Real.log_neg_eq_log, Complex.ofReal_log hx.le] at h
  rw [cosineIntegralSplit, cosineIntegralSplit, h, cosineIntegralPrimitiveEven]
  ring

/-- The boundary value prescribed for Chi on the negative ray. -/
theorem hyperbolicCosineIntegralNegative {x : ℝ} (hx : 0 < x) :
    hyperbolicCosineIntegral (-(x : ℂ)) =
      hyperbolicCosineIntegral (x : ℂ) + Real.pi * Complex.I := by
  have h := logOnCut (neg_lt_zero.2 hx)
  rw [Complex.ofReal_neg, Real.log_neg_eq_log, Complex.ofReal_log hx.le] at h
  rw [hyperbolicCosineIntegralSplit, hyperbolicCosineIntegralSplit, h,
    hyperbolicCosineIntegralPrimitiveEven]
  ring

/-- `Shi x` is half the difference of the two real exponential integrals. -/
theorem hyperbolicSineIntegralReal {x : ℝ} (_hx : x ≠ 0) : hyperbolicSineIntegral (x : ℂ) =
    (((exponentialIntegralReal x - exponentialIntegralReal (-x)) / 2 : ℝ) : ℂ) := by
  have hm := exponentialIntegralPrimitiveReal (-x)
  rw [Complex.ofReal_neg] at hm
  have h1 := exponentialIntegralPrimitiveHyperbolic (x : ℂ)
  have h2 := exponentialIntegralPrimitiveReflection (x : ℂ)
  rw [exponentialIntegralReal, exponentialIntegralReal, Real.log_neg_eq_log]
  push_cast
  rw [exponentialIntegralPrimitiveReal, hm]
  linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2

/-- `Chi x` is half the sum of the two real exponential integrals. -/
theorem hyperbolicCosineIntegralReal {x : ℝ} (hx : 0 < x) : hyperbolicCosineIntegral (x : ℂ) =
    (((exponentialIntegralReal x + exponentialIntegralReal (-x)) / 2 : ℝ) : ℂ) := by
  have hm := exponentialIntegralPrimitiveReal (-x)
  rw [Complex.ofReal_neg] at hm
  have h1 := exponentialIntegralPrimitiveHyperbolic (x : ℂ)
  have h2 := exponentialIntegralPrimitiveReflection (x : ℂ)
  have hl := Complex.ofReal_log hx.le
  rw [exponentialIntegralReal, exponentialIntegralReal, Real.log_neg_eq_log,
    hyperbolicCosineIntegralSplit]
  push_cast
  rw [exponentialIntegralPrimitiveReal, hm]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 - hl

/-- Above one the complex and the real logarithmic integral agree. -/
theorem logarithmicIntegralOnReal {x : ℝ} (hx : 1 < x) :
    logarithmicIntegral (x : ℂ) = (logarithmicIntegralReal x : ℂ) := by
  rw [logarithmicIntegral, logarithmicIntegralReal,
    ← Complex.ofReal_log (zero_lt_one.trans hx).le,
    exponentialIntegralOnPositive (Real.log_pos hx)]

/-- Between zero and one the complex expression is again the upper boundary
value; Verin's value there is the real one. -/
theorem logarithmicIntegralOnCut {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    logarithmicIntegral (x : ℂ) = (logarithmicIntegralReal x : ℂ) + Real.pi * Complex.I := by
  rw [logarithmicIntegral, logarithmicIntegralReal, ← Complex.ofReal_log h0.le,
    exponentialIntegralOnCut (Real.log_neg h0 h1)]

end Verin.Rules
