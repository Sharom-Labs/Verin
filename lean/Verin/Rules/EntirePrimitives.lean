module
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Verin.Rules.ErrorFunctions
public import Verin.Rules.ExponentialIntegrals
public import Verin.Rules.FresnelIntegrals
public import Verin.Rules.TrigonometricIntegrals

/-! An entire primitive is fixed by its derivative and its value at zero.
Oddness, conjugation, and the rotations by a quarter turn of the integrals
defined in this way are instances of that one fact. Nothing here is a
statement about a branch: the functions with a logarithm are treated in
`Verin.Rules.IntegralConnections`. -/
@[expose] public section
namespace Verin.Rules
open scoped ComplexConjugate

/-! ### The general facts -/

/-- Two primitives of the same function that agree at zero are equal. -/
theorem entirePrimitiveUnique {F G f : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (f z) z)
    (hG : ∀ z, HasDerivAt G (f z) z) (h0 : F 0 = G 0) (z : ℂ) : F z = G z :=
  (isOpen_univ.eqOn_of_deriv_eq (s := Set.univ) isPreconnected_univ
    (fun w _ => (hF w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hG w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hF w).deriv.trans (hG w).deriv.symm)
    (x := 0) (Set.mem_univ _) h0) (Set.mem_univ z)

/-- The primitive of an even function that vanishes at zero is odd. -/
theorem entirePrimitiveOdd {F f : ℂ → ℂ} (h0 : F 0 = 0) (hF : ∀ z, HasDerivAt F (f z) z)
    (even : ∀ z, f (-z) = f z) (z : ℂ) : F (-z) = -F z := by
  have hn (w : ℂ) : HasDerivAt (fun t => -F (-t)) (f w) w := by
    have h := ((hF (-w)).comp w (hasDerivAt_neg w)).fun_neg
    refine h.congr_deriv ?_
    rw [even]
    ring
  have h : -F (-z) = F z := entirePrimitiveUnique hn hF (by simp [h0]) z
  rw [← h, neg_neg]

/-- The primitive of an odd function is even, whatever its value at zero. -/
theorem entirePrimitiveEven {F f : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (f z) z)
    (odd : ∀ z, f (-z) = -f z) (z : ℂ) : F (-z) = F z := by
  have hn (w : ℂ) : HasDerivAt (fun t => F (-t)) (f w) w := by
    have h := (hF (-w)).comp w (hasDerivAt_neg w)
    refine h.congr_deriv ?_
    rw [odd]
    ring
  exact entirePrimitiveUnique hn hF (by simp) z

/-- A primitive inherits symmetry under conjugation from its derivative when
its value at zero is real. -/
theorem entirePrimitiveConjugate {F f : ℂ → ℂ} (h0 : conj (F 0) = F 0)
    (hF : ∀ z, HasDerivAt F (f z) z) (real : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    F (conj z) = conj (F z) := by
  have hc (w : ℂ) : HasDerivAt (fun t => conj (F (conj t))) (f w) w :=
    (hasDerivAt_conj_conj_iff (f := F)).2 ((hF (conj w)).congr_deriv (real w))
  have h : conj (F (conj z)) = F z :=
    entirePrimitiveUnique hc hF (by simpa only [map_zero] using h0) z
  rw [← h, Complex.conj_conj]

/-- A function symmetric under conjugation has real values at real points. -/
theorem realOfConjugate {F : ℂ → ℂ} (h : ∀ z, F (conj z) = conj (F z)) (x : ℝ) :
    ((F (x : ℂ)).re : ℂ) = F (x : ℂ) := by
  have hx := h (x : ℂ)
  rw [Complex.conj_ofReal] at hx
  exact Complex.conj_eq_iff_re.1 hx.symm

/-- The difference quotient at zero with its removable value written out. -/
theorem slopeAtZero {F : ℂ → ℂ} {d : ℂ} (h : HasDerivAt F d 0) (z : ℂ) :
    dslope F 0 z = if z = 0 then d else (F z - F 0) / z := by
  rcases eq_or_ne z 0 with rfl | hn
  · simp [dslope_same, h.deriv]
  · rw [dslope_of_ne _ hn, slope_def_field, sub_zero]
    simp [hn]

theorem slopeConjugate {F : ℂ → ℂ} {d : ℂ} (h : HasDerivAt F d 0) (hd : conj d = d)
    (real : ∀ z, F (conj z) = conj (F z)) (z : ℂ) :
    dslope F 0 (conj z) = conj (dslope F 0 z) := by
  rw [slopeAtZero h, slopeAtZero h]
  have h0 : conj (F 0) = F 0 := by
    have h := real 0
    rw [map_zero] at h
    exact h.symm
  rcases eq_or_ne z 0 with rfl | hn
  · simp [hd]
  · have hc : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hn
    simp only [hc, hn, ↓reduceIte, map_div₀, map_sub, real, h0]

/-! ### The functions and their derivatives at every point -/

/-- The entire part of `cosineIntegral`, the primitive of `(cos z - 1)/z`. -/
noncomputable def cosineIntegralPrimitive : ℂ → ℂ :=
  (trigSlopePrimitive Complex.differentiable_cos).choose

/-- The entire part of `hyperbolicCosineIntegral`, the primitive of `(cosh z - 1)/z`. -/
noncomputable def hyperbolicCosineIntegralPrimitive : ℂ → ℂ :=
  (trigSlopePrimitive Complex.differentiable_cosh).choose

theorem cosineIntegralSplit (z : ℂ) : cosineIntegral z =
    Real.eulerMascheroniConstant + Complex.log z + cosineIntegralPrimitive z := rfl

theorem hyperbolicCosineIntegralSplit (z : ℂ) : hyperbolicCosineIntegral z =
    Real.eulerMascheroniConstant + Complex.log z + hyperbolicCosineIntegralPrimitive z := rfl

theorem exponentialIntegralPrimitiveZero : exponentialIntegralPrimitive 0 = 0 :=
  (slopeHasPrimitive Complex.differentiable_exp).choose_spec.1

theorem cosineIntegralPrimitiveZero : cosineIntegralPrimitive 0 = 0 :=
  (trigSlopePrimitive Complex.differentiable_cos).choose_spec.1

theorem hyperbolicCosineIntegralPrimitiveZero : hyperbolicCosineIntegralPrimitive 0 = 0 :=
  (trigSlopePrimitive Complex.differentiable_cosh).choose_spec.1

theorem hasDerivAtExponentialIntegralPrimitive (z : ℂ) :
    HasDerivAt exponentialIntegralPrimitive (dslope Complex.exp 0 z) z :=
  (slopeHasPrimitive Complex.differentiable_exp).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtSineIntegral (z : ℂ) : HasDerivAt sineIntegral (dslope Complex.sin 0 z) z :=
  (trigSlopePrimitive Complex.differentiable_sin).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtHyperbolicSineIntegral (z : ℂ) :
    HasDerivAt hyperbolicSineIntegral (dslope Complex.sinh 0 z) z :=
  (trigSlopePrimitive Complex.differentiable_sinh).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtCosineIntegralPrimitive (z : ℂ) :
    HasDerivAt cosineIntegralPrimitive (dslope Complex.cos 0 z) z :=
  (trigSlopePrimitive Complex.differentiable_cos).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtHyperbolicCosineIntegralPrimitive (z : ℂ) :
    HasDerivAt hyperbolicCosineIntegralPrimitive (dslope Complex.cosh 0 z) z :=
  (trigSlopePrimitive Complex.differentiable_cosh).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtFresnelSine (z : ℂ) :
    HasDerivAt fresnelSine (Complex.sin (fresnelPhase z)) z :=
  (fresnelPrimitive _ Complex.differentiable_sin).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtFresnelCosine (z : ℂ) :
    HasDerivAt fresnelCosine (Complex.cos (fresnelPhase z)) z :=
  (fresnelPrimitive _ Complex.differentiable_cos).choose_spec.2 z (Set.mem_univ z)

/-! The removable slopes in closed form. -/

theorem expSlope (z : ℂ) :
    dslope Complex.exp 0 z = if z = 0 then 1 else (Complex.exp z - 1) / z := by
  have h : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  rw [slopeAtZero h, Complex.exp_zero]

theorem sinSlope (z : ℂ) :
    dslope Complex.sin 0 z = if z = 0 then 1 else Complex.sin z / z := by
  have h : HasDerivAt Complex.sin 1 0 := by simpa using Complex.hasDerivAt_sin 0
  rw [slopeAtZero h, Complex.sin_zero, sub_zero]

theorem sinhSlope (z : ℂ) :
    dslope Complex.sinh 0 z = if z = 0 then 1 else Complex.sinh z / z := by
  have h : HasDerivAt Complex.sinh 1 0 := by simpa using Complex.hasDerivAt_sinh 0
  rw [slopeAtZero h, Complex.sinh_zero, sub_zero]

theorem cosSlope (z : ℂ) :
    dslope Complex.cos 0 z = if z = 0 then 0 else (Complex.cos z - 1) / z := by
  have h : HasDerivAt Complex.cos 0 0 := by simpa using Complex.hasDerivAt_cos 0
  rw [slopeAtZero h, Complex.cos_zero]

theorem coshSlope (z : ℂ) :
    dslope Complex.cosh 0 z = if z = 0 then 0 else (Complex.cosh z - 1) / z := by
  have h : HasDerivAt Complex.cosh 0 0 := by simpa using Complex.hasDerivAt_cosh 0
  rw [slopeAtZero h, Complex.cosh_zero]

/-! ### Parity -/

theorem sineIntegralOdd (z : ℂ) : sineIntegral (-z) = -sineIntegral z :=
  entirePrimitiveOdd sineIntegralZero hasDerivAtSineIntegral
    (fun w => by simp only [sinSlope, neg_eq_zero, Complex.sin_neg, neg_div_neg_eq]) z

theorem hyperbolicSineIntegralOdd (z : ℂ) :
    hyperbolicSineIntegral (-z) = -hyperbolicSineIntegral z :=
  entirePrimitiveOdd hyperbolicSineIntegralZero hasDerivAtHyperbolicSineIntegral
    (fun w => by simp only [sinhSlope, neg_eq_zero, Complex.sinh_neg, neg_div_neg_eq]) z

theorem cosineIntegralPrimitiveEven (z : ℂ) :
    cosineIntegralPrimitive (-z) = cosineIntegralPrimitive z :=
  entirePrimitiveEven hasDerivAtCosineIntegralPrimitive (fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [cosSlope, hw, Complex.cos_neg, div_neg]) z

theorem hyperbolicCosineIntegralPrimitiveEven (z : ℂ) :
    hyperbolicCosineIntegralPrimitive (-z) = hyperbolicCosineIntegralPrimitive z :=
  entirePrimitiveEven hasDerivAtHyperbolicCosineIntegralPrimitive (fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [coshSlope, hw, Complex.cosh_neg, div_neg]) z

private theorem fresnelPhaseNeg (z : ℂ) : fresnelPhase (-z) = fresnelPhase z := by
  simp only [fresnelPhase, neg_sq]

theorem fresnelSineOdd (z : ℂ) : fresnelSine (-z) = -fresnelSine z :=
  entirePrimitiveOdd fresnelSineZero hasDerivAtFresnelSine
    (fun w => by rw [fresnelPhaseNeg]) z

theorem fresnelCosineOdd (z : ℂ) : fresnelCosine (-z) = -fresnelCosine z :=
  entirePrimitiveOdd fresnelCosineZero hasDerivAtFresnelCosine
    (fun w => by rw [fresnelPhaseNeg]) z

/-! ### Conjugation -/

private theorem errorScaleConj : conj errorScale = errorScale := by
  rw [errorScale, map_div₀, Complex.conj_ofReal, map_ofNat]

theorem errorFunctionConjugate (z : ℂ) : errorFunction (conj z) = conj (errorFunction z) :=
  entirePrimitiveConjugate (by rw [errorFunctionZero, map_zero]) hasDerivAtErrorFunction
    (fun w => by
      rw [map_mul, errorScaleConj, ← Complex.exp_conj, map_neg, map_pow]) z

theorem complementaryErrorFunctionConjugate (z : ℂ) :
    complementaryErrorFunction (conj z) = conj (complementaryErrorFunction z) := by
  rw [complementaryErrorFunction, complementaryErrorFunction, errorFunctionConjugate,
    map_sub, map_one]

theorem imaginaryErrorFunctionConjugate (z : ℂ) :
    imaginaryErrorFunction (conj z) = conj (imaginaryErrorFunction z) :=
  entirePrimitiveConjugate (by rw [imaginaryErrorFunctionZero, map_zero])
    hasDerivAtImaginaryErrorFunction
    (fun w => by rw [map_mul, errorScaleConj, ← Complex.exp_conj, map_pow]) z

theorem exponentialIntegralPrimitiveConjugate (z : ℂ) :
    exponentialIntegralPrimitive (conj z) = conj (exponentialIntegralPrimitive z) :=
  entirePrimitiveConjugate (by rw [exponentialIntegralPrimitiveZero, map_zero])
    hasDerivAtExponentialIntegralPrimitive
    (slopeConjugate (d := 1) (by simpa using Complex.hasDerivAt_exp 0) (map_one _)
      Complex.exp_conj) z

theorem sineIntegralConjugate (z : ℂ) : sineIntegral (conj z) = conj (sineIntegral z) :=
  entirePrimitiveConjugate (by rw [sineIntegralZero, map_zero]) hasDerivAtSineIntegral
    (slopeConjugate (d := 1) (by simpa using Complex.hasDerivAt_sin 0) (map_one _)
      Complex.sin_conj) z

theorem hyperbolicSineIntegralConjugate (z : ℂ) :
    hyperbolicSineIntegral (conj z) = conj (hyperbolicSineIntegral z) :=
  entirePrimitiveConjugate (by rw [hyperbolicSineIntegralZero, map_zero])
    hasDerivAtHyperbolicSineIntegral
    (slopeConjugate (d := 1) (by simpa using Complex.hasDerivAt_sinh 0) (map_one _)
      Complex.sinh_conj) z

theorem cosineIntegralPrimitiveConjugate (z : ℂ) :
    cosineIntegralPrimitive (conj z) = conj (cosineIntegralPrimitive z) :=
  entirePrimitiveConjugate (by rw [cosineIntegralPrimitiveZero, map_zero])
    hasDerivAtCosineIntegralPrimitive
    (slopeConjugate (d := 0) (by simpa using Complex.hasDerivAt_cos 0) (map_zero _)
      Complex.cos_conj) z

theorem hyperbolicCosineIntegralPrimitiveConjugate (z : ℂ) :
    hyperbolicCosineIntegralPrimitive (conj z) = conj (hyperbolicCosineIntegralPrimitive z) :=
  entirePrimitiveConjugate (by rw [hyperbolicCosineIntegralPrimitiveZero, map_zero])
    hasDerivAtHyperbolicCosineIntegralPrimitive
    (slopeConjugate (d := 0) (by simpa using Complex.hasDerivAt_cosh 0) (map_zero _)
      Complex.cosh_conj) z

private theorem fresnelPhaseConj (z : ℂ) : fresnelPhase (conj z) = conj (fresnelPhase z) := by
  rw [fresnelPhase, fresnelPhase, map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]

theorem fresnelSineConjugate (z : ℂ) : fresnelSine (conj z) = conj (fresnelSine z) :=
  entirePrimitiveConjugate (by rw [fresnelSineZero, map_zero]) hasDerivAtFresnelSine
    (fun w => by rw [fresnelPhaseConj, Complex.sin_conj]) z

theorem fresnelCosineConjugate (z : ℂ) : fresnelCosine (conj z) = conj (fresnelCosine z) :=
  entirePrimitiveConjugate (by rw [fresnelCosineZero, map_zero]) hasDerivAtFresnelCosine
    (fun w => by rw [fresnelPhaseConj, Complex.cos_conj]) z

/-! ### Rotation by a quarter turn -/

private theorem hasDerivAtMulI {F f : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (f z) z) (z : ℂ) :
    HasDerivAt (fun t => F (Complex.I * t)) (f (Complex.I * z) * Complex.I) z := by
  have hi : HasDerivAt (fun t : ℂ => Complex.I * t) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  exact (hF (Complex.I * z)).comp z hi

theorem sineIntegralImaginaryArgument (z : ℂ) :
    sineIntegral (Complex.I * z) = Complex.I * hyperbolicSineIntegral z := by
  refine entirePrimitiveUnique (hasDerivAtMulI hasDerivAtSineIntegral)
    (fun w => ((hasDerivAtHyperbolicSineIntegral w).const_mul Complex.I).congr_deriv ?_)
    (by rw [mul_zero, sineIntegralZero, hyperbolicSineIntegralZero, mul_zero]) z
  rw [sinSlope, sinhSlope]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hi : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    simp only [hi, hw, ↓reduceIte]
    rw [mul_comm Complex.I w, Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero]
    ring

theorem hyperbolicSineIntegralImaginaryArgument (z : ℂ) :
    hyperbolicSineIntegral (Complex.I * z) = Complex.I * sineIntegral z := by
  refine entirePrimitiveUnique (hasDerivAtMulI hasDerivAtHyperbolicSineIntegral)
    (fun w => ((hasDerivAtSineIntegral w).const_mul Complex.I).congr_deriv ?_)
    (by rw [mul_zero, sineIntegralZero, hyperbolicSineIntegralZero, mul_zero]) z
  rw [sinSlope, sinhSlope]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hi : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    simp only [hi, hw, ↓reduceIte]
    rw [mul_comm Complex.I w, Complex.sinh_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero]
    ring

private theorem fresnelPhaseMulI (z : ℂ) : fresnelPhase (Complex.I * z) = -fresnelPhase z := by
  rw [fresnelPhase, fresnelPhase, mul_pow, Complex.I_sq]
  ring

/-- The turn changes the sign of the phase, so the sine integral picks up
the sign that the cosine integral does not. -/
theorem fresnelSineImaginaryArgument (z : ℂ) :
    fresnelSine (Complex.I * z) = -(Complex.I * fresnelSine z) := by
  refine entirePrimitiveUnique (hasDerivAtMulI hasDerivAtFresnelSine)
    (fun w => ((hasDerivAtFresnelSine w).const_mul Complex.I).fun_neg.congr_deriv ?_)
    (by simp [fresnelSineZero]) z
  rw [fresnelPhaseMulI, Complex.sin_neg]
  ring

theorem fresnelCosineImaginaryArgument (z : ℂ) :
    fresnelCosine (Complex.I * z) = Complex.I * fresnelCosine z := by
  refine entirePrimitiveUnique (hasDerivAtMulI hasDerivAtFresnelCosine)
    (fun w => ((hasDerivAtFresnelCosine w).const_mul Complex.I).congr_deriv ?_)
    (by simp [fresnelCosineZero]) z
  rw [fresnelPhaseMulI, Complex.cos_neg]
  ring

/-! ### The Fresnel integrals as one error function -/

/-- `C(z) + i S(z)` is an error function at a point turned by an eighth of
a circle. Both sides are entire, so there is no branch to choose. -/
theorem fresnelErrorFunction (z : ℂ) :
    fresnelCosine z + Complex.I * fresnelSine z =
      (1 + Complex.I) / 2 *
        errorFunction ((Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I) * z) := by
  have hp : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hl (w : ℂ) : HasDerivAt (fun t : ℂ => (Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I) * t)
      ((Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I)) w := by
    simpa using (hasDerivAt_id w).const_mul ((Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I))
  have hr (w : ℂ) := ((hasDerivAtErrorFunction
    ((Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I) * w)).comp w (hl w)).const_mul
      ((1 + Complex.I) / 2)
  refine entirePrimitiveUnique (fun w => (hasDerivAtFresnelCosine w).fun_add
    ((hasDerivAtFresnelSine w).const_mul Complex.I)) (fun w => (hr w).congr_deriv ?_)
    (by simp [fresnelCosineZero, fresnelSineZero, errorFunctionZero]) z
  have he : -((Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I) * w) ^ 2 =
      fresnelPhase w * Complex.I := by
    have h2 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      linear_combination Complex.I_sq
    rw [mul_pow, mul_pow, div_pow, hs, h2, fresnelPhase]
    ring
  rw [he, Complex.exp_mul_I, errorScale]
  have hh : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    linear_combination -Complex.I_sq
  calc
    _ = (1 + Complex.I) * (1 - Complex.I) / 2 *
        ((Real.sqrt Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ)) *
        (Complex.cos (fresnelPhase w) + Complex.sin (fresnelPhase w) * Complex.I) := by ring
    _ = _ := by
      rw [hh, div_self hp]
      ring

end Verin.Rules
