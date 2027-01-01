module
public import Mathlib.Topology.Algebra.Order.Field
public import Verin.Rules.IntegralLimits

/-! The Fresnel integrals at real infinity.

Both are the error function along the diagonal `arg z = -π/4`, where the
Gaussian has modulus one and no absolute estimate applies. The vertical
segment from that diagonal to the real axis is short in the weight of the
Gaussian, so the limit on the axis is also the limit on the diagonal. -/
@[expose] public section
namespace Verin.Rules
open Filter Set
open scoped Topology

/-- The error function at a real point is real, so its real limit is its limit. -/
theorem errorFunctionComplexAtTop :
    Tendsto (fun x : ℝ => errorFunction (x : ℂ)) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto 1).comp errorFunctionAtTop
  rw [Complex.ofReal_one] at h
  exact h.congr fun x => realOfConjugate errorFunctionConjugate x

/-- The vertical segment from `X - i X` up to `X`. -/
private noncomputable def rise (X : ℝ) (s : ℂ) : ℂ := (X : ℂ) * (1 - Complex.I * (1 - s))

private theorem riseRe (X s : ℝ) : (rise X (s : ℂ)).re = X := by
  rw [rise, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.I_mul_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, neg_zero, sub_zero, mul_one]

private theorem riseIm (X s : ℝ) : (rise X (s : ℂ)).im = -(X * (1 - s)) := by
  rw [rise, Complex.im_ofReal_mul, Complex.sub_im, Complex.one_im, Complex.I_mul_im,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, zero_sub, mul_neg]

private theorem hasDerivAtRise (X : ℝ) (s : ℂ) :
    HasDerivAt (rise X) ((X : ℂ) * Complex.I) s := by
  have h : HasDerivAt (rise X) ((X : ℂ) * -(Complex.I * -1)) s :=
    ((((hasDerivAt_id s).const_sub 1).const_mul Complex.I).const_sub 1).const_mul (X : ℂ)
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAtAlongRise (X : ℝ) (s : ℂ) :
    HasDerivAt (fun t : ℂ => errorFunction (rise X t))
      (errorScale * Complex.exp (-(rise X s ^ 2)) * ((X : ℂ) * Complex.I)) s :=
  (hasDerivAtErrorFunction (rise X s)).comp s (hasDerivAtRise X s)

private theorem riseBound {X : ℝ} (hX : 0 < X) :
    ‖errorFunction (X : ℂ) - errorFunction ((X : ℂ) * (1 - Complex.I))‖ ≤
      ‖errorScale‖ / X := by
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖errorScale * Complex.exp (-(rise X (s : ℂ) ^ 2)) * ((X : ℂ) * Complex.I)‖ ≤
        ‖errorScale‖ * X * Real.exp (-(X ^ 2 * s)) := by
    have hr : (-(rise X (s : ℂ) ^ 2)).re = -(X * X - X * (1 - s) * (X * (1 - s))) := by
      rw [pow_two, Complex.neg_re, Complex.mul_re, riseRe, riseIm, neg_mul_neg]
    have he : Real.exp (-(X * X - X * (1 - s) * (X * (1 - s)))) ≤ Real.exp (-(X ^ 2 * s)) := by
      refine Real.exp_le_exp.2 ?_
      have hq : 0 ≤ X ^ 2 * (s * (1 - s)) :=
        mul_nonneg (sq_nonneg X) (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
      linarith [show -(X ^ 2 * s) - -(X * X - X * (1 - s) * (X * (1 - s))) =
        X ^ 2 * (s * (1 - s)) by ring]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hr, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg hX.le, mul_right_comm]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) hX.le)
  have h : ‖errorFunction (rise X ((1 : ℝ) : ℂ)) - errorFunction (rise X ((0 : ℝ) : ℂ))‖ ≤
      ‖errorScale‖ * X / X ^ 2 :=
    decayingPathBound (φ := fun t : ℝ => errorFunction (rise X (t : ℂ)))
      (mul_nonneg (norm_nonneg _) hX.le) (pow_pos hX 2)
      (fun s _ => (hasDerivAtAlongRise X (s : ℂ)).comp_ofReal) hb
  have e1 : rise X ((1 : ℝ) : ℂ) = X := by
    rw [rise, Complex.ofReal_one]
    ring
  have e0 : rise X ((0 : ℝ) : ℂ) = (X : ℂ) * (1 - Complex.I) := by
    rw [rise, Complex.ofReal_zero]
    ring
  rw [e1, e0, pow_two, mul_div_mul_right _ _ hX.ne'] at h
  exact h

/-- The error function tends to one along the lower diagonal too. This is the
edge of the sector in which it does. -/
theorem errorFunctionDiagonalAtTop :
    Tendsto (fun X : ℝ => errorFunction ((X : ℂ) * (1 - Complex.I))) atTop (𝓝 1) := by
  have hD : Tendsto (fun X : ℝ => errorFunction (X : ℂ) -
      errorFunction ((X : ℂ) * (1 - Complex.I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop ‖errorScale‖)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact riseBound hX
  have h := errorFunctionComplexAtTop.sub hD
  rw [sub_zero] at h
  exact h.congr fun X => sub_sub_cancel _ _

private theorem fresnelTail :
    Tendsto (fun x : ℝ => fresnelCosine (x : ℂ) + Complex.I * fresnelSine (x : ℂ)) atTop
      (𝓝 (((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))) := by
  have hc : 0 < Real.sqrt Real.pi / 2 := div_pos (Real.sqrt_pos.2 Real.pi_pos) two_pos
  have hs : Tendsto (fun x : ℝ => Real.sqrt Real.pi / 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h := (errorFunctionDiagonalAtTop.comp hs).const_mul ((1 + Complex.I) / 2)
  have he : (1 + Complex.I) / 2 * 1 = ((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he] at h
  refine h.congr fun x => ?_
  have hx : ((Real.sqrt Real.pi / 2 * x : ℝ) : ℂ) * (1 - Complex.I) =
      (Real.sqrt Real.pi : ℂ) / 2 * (1 - Complex.I) * x := by
    push_cast
    ring
  change (1 + Complex.I) / 2 *
    errorFunction (((Real.sqrt Real.pi / 2 * x : ℝ) : ℂ) * (1 - Complex.I)) = _
  rw [hx, fresnelErrorFunction]

private theorem fresnelSineIm (x : ℝ) : (fresnelSine (x : ℂ)).im = 0 := by
  have h := fresnelSineConjugate (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

private theorem fresnelCosineIm (x : ℝ) : (fresnelCosine (x : ℂ)).im = 0 := by
  have h := fresnelCosineConjugate (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

theorem fresnelCosineAtTop :
    Tendsto (fun x : ℝ => (fresnelCosine (x : ℂ)).re) atTop (𝓝 (1 / 2)) := by
  have h := (Complex.continuous_re.tendsto _).comp fresnelTail
  rw [Complex.add_re, Complex.I_mul_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    add_zero] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, Complex.add_re, Complex.I_mul_re, fresnelSineIm, neg_zero, add_zero]

theorem fresnelSineAtTop :
    Tendsto (fun x : ℝ => (fresnelSine (x : ℂ)).re) atTop (𝓝 (1 / 2)) := by
  have h := (Complex.continuous_im.tendsto _).comp fresnelTail
  rw [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_add] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, Complex.add_im, Complex.I_mul_im, fresnelCosineIm, zero_add]

theorem fresnelCosineAtBot :
    Tendsto (fun x : ℝ => (fresnelCosine (x : ℂ)).re) atBot (𝓝 (-(1 / 2))) := by
  refine (fresnelCosineAtTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  simp [fresnelCosineOdd]

theorem fresnelSineAtBot :
    Tendsto (fun x : ℝ => (fresnelSine (x : ℂ)).re) atBot (𝓝 (-(1 / 2))) := by
  refine (fresnelSineAtTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  simp [fresnelSineOdd]

end Verin.Rules
