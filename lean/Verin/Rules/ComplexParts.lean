module

public import Verin.Rules.InverseTrigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The complex-component functions. Verin's `abs z` is `‖z‖` (as a complex
    number), `conjugate z` is `starRingEnd ℂ z`, `real_part z` and
    `imaginary_part z` are `z.re` and `z.im` (as complex numbers), `sign z`
    is `z / ‖z‖` with `sign 0 = 0`, and `phase z` is `Complex.arg z`,
    undefined at zero (Mathlib's `arg 0 = 0` is a junk value; `none` denotes
    an undefined term, as in `Domains`). Each theorem is one construction
    rule of `crates/elementary-functions/src/complex_parts`. -/
public section
namespace Verin.Rules
open Complex (exp sin cos I)
open ComplexConjugate

@[expose] noncomputable def absValue (z : ℂ) : ℂ := (‖z‖ : ℂ)

@[expose] noncomputable def signValue (z : ℂ) : ℂ := by
  classical
  exact if z = 0 then 0 else z / (‖z‖ : ℂ)

@[expose] noncomputable def phaseValue (z : ℂ) : Option ℂ := by
  classical
  exact if z = 0 then none else some (z.arg : ℂ)

@[expose] def realPartValue (z : ℂ) : ℂ := (z.re : ℂ)

@[expose] def imaginaryPartValue (z : ℂ) : ℂ := (z.im : ℂ)

/- abs -/

theorem absNonnegative (x : ℝ) (h : 0 ≤ x) : absValue (x : ℂ) = x := by
  simp [absValue, Complex.norm_real, abs_of_nonneg h]

theorem absNonpositive (x : ℝ) (h : x ≤ 0) : absValue (x : ℂ) = -(x : ℂ) := by
  simp [absValue, Complex.norm_real, abs_of_nonpos h]

theorem absGaussian (a b : ℝ) :
    absValue ((a : ℂ) + (b : ℂ) * I) = (((a ^ 2 + b ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) := by
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hnorm : ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    exact Complex.norm_add_mul_I a b
  rw [absValue, hnorm, Real.sqrt_eq_rpow, Complex.ofReal_cpow hnonneg]
  norm_num

theorem absMultiply (z w : ℂ) : absValue (z * w) = absValue z * absValue w := by
  simp [absValue]

theorem absRealPower (z : ℂ) (w : ℝ) :
    absValue (z ^ (w : ℂ)) = absValue z ^ (w : ℂ) := by
  rw [absValue, absValue, Complex.norm_cpow_real, Complex.ofReal_cpow (norm_nonneg z)]

theorem absExp (z : ℂ) : absValue (exp z) = exp (realPartValue z) := by
  rw [absValue, realPartValue, Complex.norm_exp, Complex.ofReal_exp]

theorem absConjugate (z : ℂ) : absValue (conj z) = absValue z := by
  simp [absValue]

theorem absSignNonzero (z : ℂ) (hz : z ≠ 0) : absValue (signValue z) = 1 := by
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp [absValue, signValue, hz, h]

theorem absTimesSign (z : ℂ) : absValue z * signValue z = z := by
  by_cases hz : z = 0
  · simp [hz, signValue]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [absValue, signValue, ite_eq_right hz, mul_comm]
    exact div_mul_cancel₀ z hn

theorem absTimesSignSum (z w : ℂ) :
    absValue z * (w + signValue z) = z + absValue z * w := by
  rw [mul_add, absTimesSign, add_comm]

theorem absNegate (z : ℂ) : absValue (-z) = absValue z := by
  simp [absValue]

/- conjugate -/

theorem conjugateReal (x : ℝ) : conj (x : ℂ) = x := Complex.conj_ofReal x

theorem conjugateGaussian (a b : ℝ) :
    conj ((a : ℂ) + (b : ℂ) * I) = (a : ℂ) + ((-b : ℝ) : ℂ) * I := by
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem conjugateAdd (z w : ℂ) : conj (z + w) = conj z + conj w := map_add _ z w

theorem conjugateMultiply (z w : ℂ) : conj (z * w) = conj z * conj w := map_mul _ z w

theorem conjugateIntegerPower (z : ℂ) (n : ℤ) :
    conj (z ^ ((n : ℤ) : ℂ)) = conj z ^ ((n : ℤ) : ℂ) := by
  rw [Complex.cpow_intCast, Complex.cpow_intCast, map_zpow₀]

/-- A real power of -1 lies on the unit circle at angle `π x`. -/
theorem minusOneRealPower (x : ℝ) :
    (-1 : ℂ) ^ (x : ℂ) = exp (((Real.pi * x : ℝ) : ℂ) * I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  push_cast
  ring_nf

theorem conjugateMinusOnePower (f : ℝ) :
    conj ((-1 : ℂ) ^ (f : ℂ)) = (-1 : ℂ) ^ ((-f : ℝ) : ℂ) := by
  rw [minusOneRealPower, minusOneRealPower, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem conjugateExp (z : ℂ) : conj (exp z) = exp (conj z) := (Complex.exp_conj z).symm

theorem conjugateSin (z : ℂ) : conj (sin z) = sin (conj z) := (Complex.sin_conj z).symm

theorem conjugateCos (z : ℂ) : conj (cos z) = cos (conj z) := (Complex.cos_conj z).symm

/-- The phase of `a + bⅈ` (real `a`, `b`, `b ≠ 0`) is `arctanXY(a, b)`. -/
theorem phaseGaussian (a b : ℝ) (hb : b ≠ 0) :
    phaseValue ((a : ℂ) + (b : ℂ) * I) = arctanXYValue (a : ℂ) (b : ℂ) := by
  have hz : ((a : ℂ) + (b : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hb this
  have hd : ArctanXYDefined (a : ℂ) (b : ℂ) :=
    ⟨by simp, by simp, Or.inr (by exact_mod_cast hb)⟩
  simp [phaseValue, hz, arctanXYValue, hd]

/-- `tan` as `sin / cos`, defined where `cos z ≠ 0`; conjugation keeps that
    domain (`cos (conj z) = conj (cos z)`). -/
theorem conjugateTan (z : ℂ) :
    conj (sin z / cos z) = sin (conj z) / cos (conj z) ∧
      (cos (conj z) ≠ 0 ↔ cos z ≠ 0) := by
  refine ⟨by rw [map_div₀, conjugateSin, conjugateCos], ?_⟩
  rw [Complex.cos_conj, ne_eq, ne_eq, map_eq_zero]

theorem conjugateInvolutive (z : ℂ) : conj (conj z) = z := Complex.conj_conj z

/- real_part and imaginary_part -/

theorem realPartReal (x : ℝ) : realPartValue (x : ℂ) = x := by simp [realPartValue]

theorem imaginaryPartReal (x : ℝ) : imaginaryPartValue (x : ℂ) = 0 := by
  simp [imaginaryPartValue]

theorem realPartGaussian (a b : ℝ) : realPartValue ((a : ℂ) + (b : ℂ) * I) = a := by
  simp [realPartValue]

theorem imaginaryPartGaussian (a b : ℝ) :
    imaginaryPartValue ((a : ℂ) + (b : ℂ) * I) = b := by
  simp [imaginaryPartValue]

theorem realPartAdd (z w : ℂ) :
    realPartValue (z + w) = realPartValue z + realPartValue w := by
  simp [realPartValue]

theorem imaginaryPartAdd (z w : ℂ) :
    imaginaryPartValue (z + w) = imaginaryPartValue z + imaginaryPartValue w := by
  simp [imaginaryPartValue]

theorem realPartRealFactor (c : ℝ) (z : ℂ) :
    realPartValue ((c : ℂ) * z) = (c : ℂ) * realPartValue z := by
  simp [realPartValue]

theorem imaginaryPartRealFactor (c : ℝ) (z : ℂ) :
    imaginaryPartValue ((c : ℂ) * z) = (c : ℂ) * imaginaryPartValue z := by
  simp [imaginaryPartValue]

theorem realPartImaginaryFactor (z : ℂ) :
    realPartValue (I * z) = -imaginaryPartValue z := by
  simp [realPartValue, imaginaryPartValue]

theorem imaginaryPartImaginaryFactor (z : ℂ) :
    imaginaryPartValue (I * z) = realPartValue z := by
  simp [realPartValue, imaginaryPartValue]

theorem realPartConjugate (z : ℂ) : realPartValue (conj z) = realPartValue z := by
  simp [realPartValue]

theorem imaginaryPartConjugate (z : ℂ) :
    imaginaryPartValue (conj z) = -imaginaryPartValue z := by
  simp [imaginaryPartValue]

/- sign -/

theorem signZero : signValue 0 = 0 := by simp [signValue]

theorem signPositive (x : ℝ) (h : 0 < x) : signValue (x : ℂ) = 1 := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [signValue, hx, ite_false, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  exact div_self hx

theorem signNegative (x : ℝ) (h : x < 0) : signValue (x : ℂ) = -1 := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne
  simp only [signValue, hx, ite_false, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
  push_cast
  rw [div_neg, div_self hx]

theorem signGaussian (a b : ℝ) :
    signValue ((a : ℂ) + (b : ℂ) * I) =
      ((a : ℂ) + (b : ℂ) * I) * (((a ^ 2 + b ^ 2 : ℝ)) : ℂ) ^ (-1 / 2 : ℂ) := by
  classical
  have hnonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hnorm : ‖(a : ℂ) + (b : ℂ) * I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    exact Complex.norm_add_mul_I a b
  have hpow : (((a ^ 2 + b ^ 2 : ℝ)) : ℂ) ^ (-1 / 2 : ℂ) =
      (((Real.sqrt (a ^ 2 + b ^ 2))⁻¹ : ℝ) : ℂ) := by
    have half : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [half, ← Complex.ofReal_cpow hnonneg]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnonneg]
    norm_num
  by_cases hz : (a : ℂ) + (b : ℂ) * I = 0
  · simp [signValue, hz]
  · simp only [signValue, hz, ite_false, hnorm, hpow]
    push_cast
    rw [div_eq_mul_inv]

theorem signMultiply (z w : ℂ) : signValue (z * w) = signValue z * signValue w := by
  classical
  by_cases hz : z = 0
  · simp [signValue, hz]
  by_cases hw : w = 0
  · simp [signValue, hw]
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  simp only [signValue, hz, hw, hzw, ite_false, norm_mul]
  push_cast
  field_simp

theorem signMinusOnePower (f : ℝ) :
    signValue ((-1 : ℂ) ^ (f : ℂ)) = (-1 : ℂ) ^ (f : ℂ) := by
  have hnorm : ‖(-1 : ℂ) ^ (f : ℂ)‖ = 1 := by
    rw [Complex.norm_cpow_real]; simp
  have hne : (-1 : ℂ) ^ (f : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  simp [signValue, hne, hnorm]

theorem signIdempotent (z : ℂ) : signValue (signValue z) = signValue z := by
  classical
  by_cases hz : z = 0
  · simp [signValue, hz]
  have hone : ‖signValue z‖ = 1 := by
    have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp [signValue, hz, h]
  have hne : signValue z ≠ 0 := by
    intro h; rw [h, norm_zero] at hone; exact zero_ne_one hone
  rw [signValue]
  simp [hne, hone]

theorem signNegate (z : ℂ) : signValue (-z) = -signValue z := by
  classical
  by_cases hz : z = 0
  · simp [signValue, hz]
  have hneg : -z ≠ 0 := neg_ne_zero.mpr hz
  simp only [signValue, hz, hneg, ite_false, norm_neg]
  ring

/- phase -/

theorem phaseDomain (z : ℂ) : (phaseValue z).isSome ↔ z ≠ 0 := by
  classical
  by_cases h : z = 0 <;> simp [phaseValue, h]

theorem rejectPhaseZero : phaseValue 0 = none := by simp [phaseValue]

theorem phasePositive (x : ℝ) (h : 0 < x) : phaseValue (x : ℂ) = some 0 := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp [phaseValue, hx, Complex.arg_ofReal_of_nonneg h.le]

theorem phaseNegative (x : ℝ) (h : x < 0) : phaseValue (x : ℂ) = some (Real.pi : ℂ) := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne
  simp [phaseValue, hx, Complex.arg_ofReal_of_neg h]

theorem phaseMinusOnePower (c f : ℝ) (hc : 0 < c) (hf : -1 < f ∧ f ≤ 1) :
    phaseValue ((c : ℂ) * (-1 : ℂ) ^ (f : ℂ)) = some ((f * Real.pi : ℝ) : ℂ) := by
  have hne : (-1 : ℂ) ^ (f : ℂ) ≠ 0 := by
    rw [minusOneRealPower]; exact Complex.exp_ne_zero _
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hprod : (c : ℂ) * (-1 : ℂ) ^ (f : ℂ) ≠ 0 := mul_ne_zero hcne hne
  have harg : ((-1 : ℂ) ^ (f : ℂ)).arg = f * Real.pi := by
    rw [minusOneRealPower, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
    · ring
    · constructor <;> nlinarith [Real.pi_pos, hf.1, hf.2]
  simp [phaseValue, hprod, Complex.arg_real_mul _ hc, harg]

theorem phaseNegatedMinusOnePower (c f : ℝ) (hc : c < 0) (hf : 0 < f ∧ f ≤ 2) :
    phaseValue ((c : ℂ) * (-1 : ℂ) ^ (f : ℂ)) = some (((f - 1) * Real.pi : ℝ) : ℂ) := by
  have key : (c : ℂ) * (-1 : ℂ) ^ (f : ℂ) =
      ((-c : ℝ) : ℂ) * (-1 : ℂ) ^ ((f - 1 : ℝ) : ℂ) := by
    rw [minusOneRealPower, minusOneRealPower]
    have shift : ((Real.pi * (f - 1) : ℝ) : ℂ) * I =
        ((Real.pi * f : ℝ) : ℂ) * I - (Real.pi : ℂ) * I := by
      push_cast; ring
    rw [shift, Complex.exp_sub, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [key]
  exact phaseMinusOnePower (-c) (f - 1) (by linarith) ⟨by linarith, by linarith⟩

theorem phasePositiveFactor (c : ℝ) (hc : 0 < c) (z : ℂ) :
    phaseValue ((c : ℂ) * z) = phaseValue z := by
  classical
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  by_cases hz : z = 0
  · simp [phaseValue, hz]
  simp [phaseValue, hz, hcne, Complex.arg_real_mul _ hc]

/- Facts -/

theorem absNonnegativeFact (z : ℂ) : 0 ≤ ‖z‖ := norm_nonneg z

theorem absNonzero (z : ℂ) : ‖z‖ ≠ 0 ↔ z ≠ 0 := norm_ne_zero_iff

theorem conjugateNonzero (z : ℂ) : conj z ≠ 0 ↔ z ≠ 0 := by simp

theorem realPartIsReal (z : ℂ) : (realPartValue z).im = 0 := by simp [realPartValue]

theorem imaginaryPartIsReal (z : ℂ) : (imaginaryPartValue z).im = 0 := by
  simp [imaginaryPartValue]

theorem phaseIsReal (z : ℂ) (v : ℂ) (h : phaseValue z = some v) : v.im = 0 := by
  classical
  by_cases hz : z = 0
  · simp [phaseValue, hz] at h
  · simp only [phaseValue, hz, ite_false, Option.some.injEq] at h
    rw [← h]; simp

theorem signRealInteger (x : ℝ) :
    signValue (x : ℂ) = 0 ∨ signValue (x : ℂ) = 1 ∨ signValue (x : ℂ) = -1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr (Or.inr (signNegative x h))
  · subst h; exact Or.inl (by simpa using signZero)
  · exact Or.inr (Or.inl (signPositive x h))

theorem signRealSign (x : ℝ) :
    (0 < x → signValue (x : ℂ) = 1) ∧ (x < 0 → signValue (x : ℂ) = -1) :=
  ⟨signPositive x, signNegative x⟩

theorem signNonzero (z : ℂ) (hz : z ≠ 0) : signValue z ≠ 0 := by
  intro h
  have := absSignNonzero z hz
  rw [h, absValue, norm_zero] at this
  simp at this

end Verin.Rules
