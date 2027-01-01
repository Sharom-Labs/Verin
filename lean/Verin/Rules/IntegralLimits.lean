module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Topology.Algebra.Order.Field
public import Verin.Rules.IncompleteGamma
public import Verin.Rules.IntegralConnections

/-! The real tails of the exponential, sine, cosine, and logarithmic
integrals.

Everything rests on one limit, `Ei (-x) → 0`. It is where the additive
constant of the definitions is checked: the entire primitive is anchored at
zero, and Euler's constant enters through the derivative of the gamma
function at one. From there a straight path from the positive imaginary ray
to the negative real ray, on which the exponential decays, gives the tails of
Si and Ci together. Dirichlet's integral is thus obtained as an ordinary
limit, not as an Abel value. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set
open scoped Topology

/-! ### Euler's constant and the negative tail of Ei -/

private theorem logExpIntegral : (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t)) =
    -Real.eulerMascheroniConstant := by
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]

/-- A nonzero Bochner integral is the integral of an integrable function. -/
private theorem logExpIntegrable :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) volume := by
  refine Integrable.of_integral_ne_zero (f := fun t : ℝ => Real.log t * Real.exp (-t)) ?_
  change (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t)) ≠ 0
  rw [logExpIntegral]
  have h := Real.one_half_lt_eulerMascheroniConstant
  exact neg_ne_zero.2 (by linarith : (0 : ℝ) < Real.eulerMascheroniConstant).ne'

private noncomputable def reflectedSlope (x : ℝ) : ℝ :=
  (dslope Complex.exp 0 ((-x : ℝ) : ℂ)).re

private theorem reflectedSlopeMul (x : ℝ) : x * reflectedSlope x = 1 - Real.exp (-x) := by
  have h := congrArg Complex.re (sub_smul_dslope Complex.exp 0 ((-x : ℝ) : ℂ))
  rw [sub_zero, smul_eq_mul, Complex.exp_zero, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.exp_ofReal_re, Complex.one_re] at h
  rw [reflectedSlope]
  linarith

private theorem continuousExpSlope : Continuous (dslope Complex.exp 0) :=
  (differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2
    Complex.differentiable_exp.differentiableOn)).continuous

/-- The regularized tail: its derivative is `log x * exp (-x)`, and it is
continuous at zero, where the two logarithmic terms cancel. -/
private noncomputable def logTail (x : ℝ) : ℝ :=
  (exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re + x * Real.log x * reflectedSlope x

private theorem logTailEq (x : ℝ) : logTail x =
    (exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re + Real.log x * (1 - Real.exp (-x)) := by
  rw [logTail, ← reflectedSlopeMul]
  ring

private theorem logTailZero : logTail 0 = 0 := by
  rw [logTail, neg_zero, Complex.ofReal_zero, exponentialIntegralPrimitiveZero, Complex.zero_re,
    zero_mul, zero_mul, add_zero]

private theorem continuousLogTail : Continuous logTail := by
  have hP : Continuous exponentialIntegralPrimitive :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAtExponentialIntegralPrimitive z).continuousAt
  have hn : Continuous (fun x : ℝ => ((-x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_neg
  have h1 : Continuous (fun x : ℝ => (exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re) :=
    Complex.continuous_re.comp (hP.comp hn)
  have h2 : Continuous reflectedSlope :=
    Complex.continuous_re.comp (continuousExpSlope.comp hn)
  exact h1.add (Real.continuous_mul_log.mul h2)

private theorem hasDerivAtLogTail {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTail (Real.log x * Real.exp (-x)) x := by
  have he : logTail = fun y : ℝ =>
      (exponentialIntegralPrimitive ((-y : ℝ) : ℂ)).re + Real.log y * (1 - Real.exp (-y)) :=
    funext logTailEq
  have h1 : HasDerivAt (fun y : ℝ => (exponentialIntegralPrimitive ((-y : ℝ) : ℂ)).re)
      (reflectedSlope x * -1) x :=
    ((hasDerivAtExponentialIntegralPrimitive ((-x : ℝ) : ℂ)).real_of_complex).comp x
      (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x :=
    ((hasDerivAt_neg x).exp.const_sub 1).congr_deriv (by ring)
  rw [he]
  refine (h1.fun_add ((Real.hasDerivAt_log hx.ne').fun_mul h2)).congr_deriv ?_
  rw [← reflectedSlopeMul, inv_mul_cancel_left₀ hx.ne']
  ring

private theorem logTailAtTop : Tendsto logTail atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [← logExpIntegral]
  refine (intervalIntegral_tendsto_integral_Ioi 0 logExpIntegrable tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hi : IntervalIntegrable (fun t : ℝ => Real.log t * Real.exp (-t)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
      (logExpIntegrable.mono_set Ioc_subset_Ioi_self)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    continuousLogTail.continuousOn (fun t ht => hasDerivAtLogTail ht.1) hi
  rw [logTailZero, sub_zero] at h
  exact h

private theorem logMulExpNegAtTop :
    Tendsto (fun x : ℝ => Real.log x * Real.exp (-x)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.log_nonneg hx) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (Real.exp_pos _).le

private theorem exponentialIntegralRealReflectedAtTop :
    Tendsto (fun x : ℝ => exponentialIntegralReal (-x)) atTop (𝓝 0) := by
  have h := (logTailAtTop.const_add Real.eulerMascheroniConstant).add logMulExpNegAtTop
  rw [add_neg_cancel, add_zero] at h
  refine h.congr fun x => ?_
  rw [exponentialIntegralReal, Real.log_neg_eq_log, logTailEq]
  ring

/-- The principal value vanishes at minus infinity. -/
theorem exponentialIntegralAtBot : Tendsto exponentialIntegralReal atBot (𝓝 0) := by
  refine (exponentialIntegralRealReflectedAtTop.comp tendsto_neg_atBot_atTop).congr fun x => ?_
  simp only [Function.comp_apply, neg_neg]

/-! ### Growth on the positive ray -/

private theorem primitiveGrowth {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (exponentialIntegralPrimitive (x : ℂ)).re := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (exponentialIntegralPrimitive (s : ℂ)).re - s)
      ((dslope Complex.exp 0 (t : ℂ)).re - 1) t :=
    (hasDerivAtExponentialIntegralPrimitive (t : ℂ)).real_of_complex.fun_sub (hasDerivAt_id t)
  have hm : MonotoneOn (fun s : ℝ => (exponentialIntegralPrimitive (s : ℂ)).re - s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici, mem_Ioi] at ht
    have hs : (dslope Complex.exp 0 (t : ℂ)).re = (Real.exp t - 1) / t := by
      rw [expSlope, ite_eq_right (Complex.ofReal_ne_zero.2 ht.ne'), ← Complex.ofReal_exp,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [(hd t).deriv, hs, sub_nonneg, le_div_iff₀ ht, one_mul]
    linarith [Real.add_one_le_exp t]
  have h := hm (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 hx) hx
  simp only [Complex.ofReal_zero, exponentialIntegralPrimitiveZero, Complex.zero_re,
    sub_zero] at h
  linarith

private theorem exponentialIntegralLowerBound {x : ℝ} (hx : 1 ≤ x) :
    x ≤ exponentialIntegralReal x := by
  have h1 := primitiveGrowth (zero_le_one.trans hx)
  have h2 := Real.log_nonneg hx
  have h3 := Real.one_half_lt_eulerMascheroniConstant
  rw [exponentialIntegralReal]
  linarith

theorem exponentialIntegralAtTop : Tendsto exponentialIntegralReal atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact exponentialIntegralLowerBound hx

theorem logarithmicIntegralAtTop : Tendsto logarithmicIntegralReal atTop atTop :=
  exponentialIntegralAtTop.comp Real.tendsto_log_atTop

private theorem hyperbolicTailBound : ∀ᶠ x : ℝ in atTop,
    1 / 4 * x ≤ (exponentialIntegralReal x - exponentialIntegralReal (-x)) / 2 ∧
    1 / 4 * x ≤ (exponentialIntegralReal x + exponentialIntegralReal (-x)) / 2 := by
  have h := exponentialIntegralRealReflectedAtTop.eventually
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx h2
  have hl := exponentialIntegralLowerBound (by linarith : 1 ≤ x)
  constructor <;> linarith [hx.1, hx.2]

private theorem quarterAtTop : Tendsto (fun x : ℝ => 1 / 4 * x) atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)

theorem hyperbolicSineIntegralAtTop :
    Tendsto (fun x : ℝ => (hyperbolicSineIntegral (x : ℂ)).re) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ quarterAtTop
  filter_upwards [hyperbolicTailBound, eventually_gt_atTop 0] with x hx h0
  rw [hyperbolicSineIntegralReal h0.ne', Complex.ofReal_re]
  exact hx.1

theorem hyperbolicSineIntegralAtBot :
    Tendsto (fun x : ℝ => (hyperbolicSineIntegral (x : ℂ)).re) atBot atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    (hyperbolicSineIntegralAtTop.comp tendsto_neg_atBot_atTop)).congr fun x => ?_
  simp [hyperbolicSineIntegralOdd]

theorem hyperbolicCosineIntegralAtTop :
    Tendsto (fun x : ℝ => (hyperbolicCosineIntegral (x : ℂ)).re) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ quarterAtTop
  filter_upwards [hyperbolicTailBound, eventually_gt_atTop (0 : ℝ)] with x hx h0
  rw [hyperbolicCosineIntegralReal h0, Complex.ofReal_re]
  exact hx.2

/-! ### The path from the imaginary to the negative real ray -/

/-- A path whose speed is at most `c * exp (-(x * s))` has length at most `c / x`. -/
theorem decayingPathBound {φ φ' : ℝ → ℂ} {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ' s‖ ≤ c * Real.exp (-(x * s))) : ‖φ 1 - φ 0‖ ≤ c / x := by
  have hB (s : ℝ) : HasDerivAt (fun t : ℝ => c / x * (1 - Real.exp (-(x * t))))
      (c * Real.exp (-(x * s))) s := by
    have h1 : HasDerivAt (fun t : ℝ => -(x * t)) (-(x * 1)) s :=
      ((hasDerivAt_id s).const_mul x).fun_neg
    refine ((h1.exp.const_sub 1).const_mul (c / x)).congr_deriv ?_
    rw [show c / x * -(Real.exp (-(x * s)) * -(x * 1)) = c * Real.exp (-(x * s)) * (x / x) by ring,
      div_self hx.ne', mul_one]
  have h0 : ‖φ 0 - φ 0‖ ≤ c / x * (1 - Real.exp (-(x * 0))) := by simp
  have h : ‖φ 1 - φ 0‖ ≤ c / x * (1 - Real.exp (-(x * 1))) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => φ s - φ 0) (f' := φ')
      (a := 0) (b := 1)
      (B := fun t : ℝ => c / x * (1 - Real.exp (-(x * t))))
      (B' := fun t : ℝ => c * Real.exp (-(x * t)))
      (fun s hs => ((hd s hs).sub_const (φ 0)).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (Ico_subset_Icc_self hs)).sub_const (φ 0)).hasDerivWithinAt)
      h0 hB (fun s hs => hb s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 zero_le_one)
  have hle : c / x * (1 - Real.exp (-(x * 1))) ≤ c / x * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(x * 1))]) (div_nonneg hc hx.le)
  exact (h.trans hle).trans_eq (mul_one _)

/-- The segment from `x` to `i x`. Multiplied by `i` it is the one from
`i x` to `-x`, but it stays off the cut of the logarithm up to its end. -/
private noncomputable def turn (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) * ((1 - s) + Complex.I * s)

private theorem turnRe (x s : ℝ) : (turn x (s : ℂ)).re = x * (1 - s) := by
  rw [turn, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]

private theorem turnIm (x s : ℝ) : (turn x (s : ℂ)).im = x * s := by
  rw [turn, Complex.im_ofReal_mul, Complex.add_im, Complex.sub_im, Complex.one_im,
    Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, sub_zero, zero_add]

private theorem turnSlit {x s : ℝ} (hx : 0 < x) (hs : s ≤ 1) :
    turn x (s : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, turnRe, turnIm]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl (mul_pos hx (sub_pos.2 h))
  · right
    rw [h, mul_one]
    exact hx.ne'

private noncomputable def turnSpeed (x : ℝ) : ℂ := (x : ℂ) * (-1 + Complex.I * 1)

private theorem hasDerivAtTurn (x : ℝ) (s : ℂ) : HasDerivAt (turn x) (turnSpeed x) s :=
  (((hasDerivAt_id s).const_sub 1).fun_add
    ((hasDerivAt_id s).const_mul Complex.I)).const_mul (x : ℂ)

private theorem hasDerivAtAlongTurn (x : ℝ) {s : ℂ} (hm : turn x s ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ => exponentialIntegralPrimitive (Complex.I * turn x t) +
        Complex.log (turn x t))
      (Complex.exp (Complex.I * turn x s) * turnSpeed x / turn x s) s := by
  have hn := Complex.slitPlane_ne_zero hm
  have h1 : HasDerivAt (fun t : ℂ => exponentialIntegralPrimitive (Complex.I * turn x t))
      (dslope Complex.exp 0 (Complex.I * turn x s) * (Complex.I * turnSpeed x)) s :=
    (hasDerivAtExponentialIntegralPrimitive (Complex.I * turn x s)).comp s
      ((hasDerivAtTurn x s).const_mul Complex.I)
  refine (h1.fun_add ((hasDerivAtTurn x s).clog hm)).congr_deriv ?_
  rw [expSlope, ite_eq_right (mul_ne_zero Complex.I_ne_zero hn), div_mul_eq_mul_div,
    mul_left_comm _ Complex.I (turnSpeed x), mul_div_mul_left _ _ Complex.I_ne_zero]
  ring

private theorem turnBound {x : ℝ} (hx : 0 < x) :
    ‖(exponentialIntegralPrimitive (-(x : ℂ)) + (Complex.log x + Real.pi / 2 * Complex.I)) -
      (exponentialIntegralPrimitive (Complex.I * x) + Complex.log x)‖ ≤ 4 / x := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt
      (fun t : ℝ => exponentialIntegralPrimitive (Complex.I * turn x (t : ℂ)) +
        Complex.log (turn x (t : ℂ)))
      (Complex.exp (Complex.I * turn x (s : ℂ)) * turnSpeed x / turn x (s : ℂ)) s :=
    (hasDerivAtAlongTurn x (turnSlit hx hs.2)).comp_ofReal
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖Complex.exp (Complex.I * turn x (s : ℂ)) * turnSpeed x / turn x (s : ℂ)‖ ≤
        4 * Real.exp (-(x * s)) := by
    have hw : 0 < ‖turn x (s : ℂ)‖ :=
      norm_pos_iff.2 (Complex.slitPlane_ne_zero (turnSlit hx hs.2))
    have hlow : x ≤ 2 * ‖turn x (s : ℂ)‖ := by
      have hr := Complex.abs_re_le_norm (turn x (s : ℂ))
      have hi := Complex.abs_im_le_norm (turn x (s : ℂ))
      rw [turnRe] at hr
      rw [turnIm] at hi
      have hr' := (le_abs_self _).trans hr
      have hi' := (le_abs_self _).trans hi
      linarith
    have hup : ‖turnSpeed x‖ ≤ 2 * x := by
      have h : ‖(-1 : ℂ) + Complex.I * 1‖ ≤ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_one, mul_one, Complex.norm_I]
        norm_num
      rw [turnSpeed, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, mul_comm x]
      exact mul_le_mul_of_nonneg_right h hx.le
    have he : ‖Complex.exp (Complex.I * turn x (s : ℂ))‖ = Real.exp (-(x * s)) := by
      rw [Complex.norm_exp, Complex.I_mul_re, turnIm]
    have hp := Real.exp_pos (-(x * s))
    rw [norm_div, norm_mul, he, div_le_iff₀ hw]
    calc Real.exp (-(x * s)) * ‖turnSpeed x‖ ≤ Real.exp (-(x * s)) * (4 * ‖turn x (s : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hp.le
      _ = 4 * Real.exp (-(x * s)) * ‖turn x (s : ℂ)‖ := by ring
  have h : ‖(exponentialIntegralPrimitive (Complex.I * turn x ((1 : ℝ) : ℂ)) +
        Complex.log (turn x ((1 : ℝ) : ℂ))) -
      (exponentialIntegralPrimitive (Complex.I * turn x ((0 : ℝ) : ℂ)) +
        Complex.log (turn x ((0 : ℝ) : ℂ)))‖ ≤ 4 / x :=
    decayingPathBound (φ := fun t : ℝ => exponentialIntegralPrimitive
      (Complex.I * turn x (t : ℂ)) + Complex.log (turn x (t : ℂ))) (by norm_num) hx hd hb
  have e1 : turn x ((1 : ℝ) : ℂ) = Complex.I * x := by
    rw [turn, Complex.ofReal_one]
    ring
  have e0 : turn x ((0 : ℝ) : ℂ) = x := by
    rw [turn, Complex.ofReal_zero]
    ring
  have hi : Complex.I * (Complex.I * (x : ℂ)) = -(x : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hl : Complex.log (Complex.I * x) = Complex.log x + Real.pi / 2 * Complex.I :=
    logTimesI (Complex.ofReal_ne_zero.2 hx.ne')
      (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_div_two_pos.le)
  rw [e1, e0, hi, hl] at h
  exact h

/-! ### Dirichlet's integral -/

/-- Both oscillatory tails at once: `Ci x + i Si x → i π/2`. -/
private theorem oscillatoryTail :
    Tendsto (fun x : ℝ => cosineIntegral (x : ℂ) + Complex.I * sineIntegral (x : ℂ)) atTop
      (𝓝 (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
  let A (x : ℝ) : ℂ := (exponentialIntegralReal (-x) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  let F (x : ℝ) : ℂ := cosineIntegral (x : ℂ) + Complex.I * sineIntegral (x : ℂ)
  have hA : Tendsto A atTop (𝓝 (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    have h := ((Complex.continuous_ofReal.tendsto 0).comp
      exponentialIntegralRealReflectedAtTop).add_const (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
    rw [Complex.ofReal_zero, zero_add] at h
    exact h
  have hD : Tendsto (fun x : ℝ => A x - F x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (4 : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hr : ((exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re : ℂ) =
        exponentialIntegralPrimitive ((-x : ℝ) : ℂ) :=
      realOfConjugate exponentialIntegralPrimitiveConjugate (-x)
    have h : A x - F x =
        (exponentialIntegralPrimitive (-(x : ℂ)) +
          (Complex.log x + Real.pi / 2 * Complex.I)) -
        (exponentialIntegralPrimitive (Complex.I * x) + Complex.log x) := by
      change ((exponentialIntegralReal (-x) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I -
        (cosineIntegral (x : ℂ) + Complex.I * sineIntegral (x : ℂ)) = _
      rw [exponentialIntegralReal, Real.log_neg_eq_log, Complex.ofReal_add, Complex.ofReal_add,
        hr, Complex.ofReal_log hx.le, cosineIntegralSplit, ← exponentialIntegralPrimitiveTimesI,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h]
    exact turnBound hx
  have h := hA.sub hD
  rw [sub_zero] at h
  exact h.congr fun x => sub_sub_cancel (A x) (F x)

private theorem cosineIntegralIm {x : ℝ} (hx : 0 < x) : (cosineIntegral (x : ℂ)).im = 0 := by
  have h := cosineIntegralConjugate (Complex.ofReal_mem_slitPlane.2 hx)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

private theorem sineIntegralIm (x : ℝ) : (sineIntegral (x : ℂ)).im = 0 := by
  have h := sineIntegralConjugate (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- Dirichlet's integral. -/
theorem sineIntegralAtTop :
    Tendsto (fun x : ℝ => (sineIntegral (x : ℂ)).re) atTop (𝓝 (Real.pi / 2)) := by
  have h := (Complex.continuous_im.tendsto _).comp oscillatoryTail
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Function.comp_apply, Complex.add_im, cosineIntegralIm hx, zero_add, Complex.I_mul_im]

theorem sineIntegralAtBot :
    Tendsto (fun x : ℝ => (sineIntegral (x : ℂ)).re) atBot (𝓝 (-(Real.pi / 2))) := by
  refine (sineIntegralAtTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  simp [sineIntegralOdd]

/-- The value on the positive ray is real, so this is the limit of the value. -/
theorem cosineIntegralAtTop :
    Tendsto (fun x : ℝ => cosineIntegral (x : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp oscillatoryTail)
  rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, Complex.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  refine Complex.ext ?_ ?_
  · rw [Function.comp_apply, Function.comp_apply, Complex.ofReal_re, Complex.add_re,
      Complex.I_mul_re, sineIntegralIm, neg_zero, add_zero]
  · rw [Function.comp_apply, Complex.ofReal_im, cosineIntegralIm hx]

/-- On the negative ray the upper boundary value keeps its `π * I`. -/
theorem cosineIntegralAtBot :
    Tendsto (fun x : ℝ => cosineIntegral (x : ℂ)) atBot (𝓝 (Real.pi * Complex.I)) := by
  have h := (cosineIntegralAtTop.comp tendsto_neg_atBot_atTop).add_const
    ((Real.pi : ℂ) * Complex.I)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  have hn := cosineIntegralNegative (neg_pos.2 hx)
  rw [Complex.ofReal_neg, neg_neg] at hn
  rw [Function.comp_apply, Complex.ofReal_neg]
  exact hn.symm

/-! ### The upper incomplete gamma function of shape zero -/

/-- `Γ(0, z) = -(γ + Log z + P(-z))` on the whole slit plane, with `P` the
entire part of Ei. The two sides have the same derivative; that the constant
is right is the limit along the positive ray. -/
theorem gammaUpperShapeZero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    gammaUpper z 0 = -((Real.eulerMascheroniConstant : ℂ) + Complex.log z +
      exponentialIntegralPrimitive (-z)) := by
  let F (w : ℂ) : ℂ := gammaUpper w 0 +
    ((Real.eulerMascheroniConstant : ℂ) + Complex.log w + exponentialIntegralPrimitive (-w))
  have hd (w : ℂ) (hw : w ∈ Complex.slitPlane) : HasDerivAt F 0 w := by
    have hn := Complex.slitPlane_ne_zero hw
    have h1 : HasDerivAt (fun t => gammaUpper t 0) (-(w ^ ((0 : ℂ) - 1) * Complex.exp (-w)) * 1) w :=
      derivativeGammaUpper (hasDerivAt_id w) (Or.inl hw)
    have h2 := (hasDerivAtExponentialIntegralPrimitive (-w)).comp w (hasDerivAt_neg w)
    have h3 := (Complex.hasDerivAt_log hw).const_add (Real.eulerMascheroniConstant : ℂ)
    refine (h1.fun_add (h3.fun_add h2)).congr_deriv ?_
    rw [expSlope, ite_eq_right (neg_ne_zero.2 hn), zero_sub, Complex.cpow_neg_one, div_neg]
    ring
  have hc : IsPreconnected Complex.slitPlane :=
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
  obtain ⟨a, ha⟩ := Complex.isOpen_slitPlane.exists_is_const_of_deriv_eq_zero hc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv)
  have ht : Tendsto (fun x : ℝ => F (x : ℂ)) atTop (𝓝 0) := by
    have h := (gammaUpperAtTop 0).add ((Complex.continuous_ofReal.tendsto 0).comp
      exponentialIntegralRealReflectedAtTop)
    rw [Complex.ofReal_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hr : ((exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re : ℂ) =
        exponentialIntegralPrimitive ((-x : ℝ) : ℂ) :=
      realOfConjugate exponentialIntegralPrimitiveConjugate (-x)
    change gammaUpper (x : ℂ) 0 + ((exponentialIntegralReal (-x) : ℝ) : ℂ) =
      gammaUpper (x : ℂ) 0 + ((Real.eulerMascheroniConstant : ℂ) + Complex.log x +
        exponentialIntegralPrimitive (-(x : ℂ)))
    rw [exponentialIntegralReal, Real.log_neg_eq_log, Complex.ofReal_add, Complex.ofReal_add,
      hr, Complex.ofReal_log hx.le, Complex.ofReal_neg]
  have h0 : a = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (ha _ (Complex.ofReal_mem_slitPlane.2 hx)).symm
  have h : F z = 0 := (ha z hz).trans h0
  exact eq_neg_of_add_eq_zero_left h

/-- `Ei (-x) = -Γ(0, x)` for positive `x`, the formula used on the negative ray. -/
theorem exponentialIntegralNegative {x : ℝ} (hx : 0 < x) :
    (exponentialIntegralReal (-x) : ℂ) = -gammaUpper (x : ℂ) 0 := by
  have hr : ((exponentialIntegralPrimitive ((-x : ℝ) : ℂ)).re : ℂ) =
      exponentialIntegralPrimitive ((-x : ℝ) : ℂ) :=
    realOfConjugate exponentialIntegralPrimitiveConjugate (-x)
  rw [gammaUpperShapeZero (Complex.ofReal_mem_slitPlane.2 hx), neg_neg, exponentialIntegralReal,
    Real.log_neg_eq_log, Complex.ofReal_add, Complex.ofReal_add, hr, Complex.ofReal_log hx.le,
    Complex.ofReal_neg]

end Verin.Rules
