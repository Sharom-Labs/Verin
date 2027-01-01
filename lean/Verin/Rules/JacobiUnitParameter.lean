module
public import Mathlib.Analysis.Calculus.MeanValue
public import Verin.Rules.JacobiElliptic

/-! The Jacobi functions at parameter one: `am(x | 1) = arcsin (tanh x)`, with
`sn = tanh` and `cn = dn = sech`.

At this parameter the integrand has poles at `±π/2`, so the amplitude stays
strictly between them and the three functions have limits at infinity instead
of oscillating. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set
open scoped Topology

noncomputable def jacobiAmplitudeAtOne (x : ℝ) : ℝ := Real.arcsin (Real.tanh x)

/-- The amplitude stays inside the open strip where the integrand is finite. -/
theorem jacobiAmplitudeAtOneMem (x : ℝ) :
    jacobiAmplitudeAtOne x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arcsin.2 (Real.neg_one_lt_tanh x),
    Real.arcsin_lt_pi_div_two.2 (Real.tanh_lt_one x)⟩

theorem jacobiSnAtOne (x : ℝ) : jacobiSn jacobiAmplitudeAtOne x = Real.tanh x :=
  Real.sin_arcsin (Real.neg_one_lt_tanh x).le (Real.tanh_lt_one x).le

private theorem sechPositive (x : ℝ) : 0 < jacobiSech x := inv_pos.2 (Real.cosh_pos x)

private theorem oneSubTanhSquare (x : ℝ) : 1 - Real.tanh x ^ 2 = jacobiSech x ^ 2 := by
  have hn := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, jacobiSech, inv_pow, div_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Real.cosh_sq_sub_sinh_sq x

theorem jacobiCnAtOne (x : ℝ) : jacobiCn jacobiAmplitudeAtOne x = jacobiSech x := by
  unfold jacobiCn jacobiAmplitudeAtOne
  rw [Real.cos_arcsin, oneSubTanhSquare, Real.sqrt_sq (sechPositive x).le]

theorem jacobiDnAtOne (x : ℝ) : jacobiDn jacobiAmplitudeAtOne 1 x = jacobiSech x := by
  have hs : Real.sin (jacobiAmplitudeAtOne x) = Real.tanh x := jacobiSnAtOne x
  rw [jacobiDn, jacobiRadicand, hs, one_mul, oneSubTanhSquare, Real.sqrt_sq (sechPositive x).le]

/-! ### It inverts the elliptic integral -/

private theorem integralDerivativeAtOne {a : ℝ}
    (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (jacobiIntegral 1) (Real.sqrt (jacobiRadicand 1 a))⁻¹ a := by
  have hc : ContinuousOn (fun t => (Real.sqrt (jacobiRadicand 1 t))⁻¹)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    have hr : Continuous (fun t => Real.sqrt (jacobiRadicand 1 t)) := by
      unfold jacobiRadicand
      fun_prop
    refine hr.continuousOn.inv₀ fun t ht => ?_
    have hp : 0 < jacobiRadicand 1 t := by
      rw [jacobiRadicand, one_mul, ← Real.cos_sq']
      exact pow_pos (Real.cos_pos_of_mem_Ioo ht) 2
    exact (Real.sqrt_pos.2 hp).ne'
  have h0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨neg_lt_zero.2 Real.pi_div_two_pos, Real.pi_div_two_pos⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (ordConnected_Ioo.uIcc_subset h0 ha)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo a ha) (hc.continuousAt (isOpen_Ioo.mem_nhds ha))

/-- `F(am(x | 1) | 1) = x` for every real `x`. -/
theorem jacobiIntegralAmplitudeAtOne (x : ℝ) : jacobiIntegral 1 (jacobiAmplitudeAtOne x) = x := by
  have hd (t : ℝ) : HasDerivAt (fun y => jacobiIntegral 1 (jacobiAmplitudeAtOne y) - y) 0 t := by
    have hr : Real.sqrt (jacobiRadicand 1 (jacobiAmplitudeAtOne t)) = jacobiSech t :=
      jacobiDnAtOne t
    have h1 := (integralDerivativeAtOne (jacobiAmplitudeAtOneMem t)).comp t
      (derivativeJacobiAmplitudeAtOne t)
    refine (h1.fun_sub (hasDerivAt_id t)).congr_deriv ?_
    rw [hr, inv_mul_cancel₀ (sechPositive t).ne', sub_self]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
  have h0 : jacobiIntegral 1 (jacobiAmplitudeAtOne 0) - 0 = 0 := by
    rw [jacobiAmplitudeAtOne, Real.tanh_zero, Real.arcsin_zero, sub_zero]
    exact intervalIntegral.integral_same
  exact sub_eq_zero.1 (h.trans h0)

/-! ### Limits -/

theorem jacobiSechAtTop : Tendsto jacobiSech atTop (𝓝 0) := by
  have h : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  exact tendsto_inv_atTop_zero.comp h

/-- `sn(x | 1) = tanh x → 1`. -/
theorem jacobiSnAtOneAtTop : Tendsto (jacobiSn jacobiAmplitudeAtOne) atTop (𝓝 1) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.mul jacobiSechAtTop
  have h := he.const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  have hn := (Real.cosh_pos x).ne'
  rw [jacobiSnAtOne, Real.tanh_eq_sinh_div_cosh, jacobiSech, ← Real.cosh_sub_sinh, sub_mul,
    mul_inv_cancel₀ hn, sub_sub_cancel, div_eq_mul_inv]

theorem jacobiCnAtOneAtTop : Tendsto (jacobiCn jacobiAmplitudeAtOne) atTop (𝓝 0) :=
  jacobiSechAtTop.congr fun x => (jacobiCnAtOne x).symm

theorem jacobiDnAtOneAtTop : Tendsto (jacobiDn jacobiAmplitudeAtOne 1) atTop (𝓝 0) :=
  jacobiSechAtTop.congr fun x => (jacobiDnAtOne x).symm

/-- `am(x | 1) → π/2`. -/
theorem jacobiAmplitudeAtOneAtTop : Tendsto jacobiAmplitudeAtOne atTop (𝓝 (Real.pi / 2)) := by
  have h := (Real.continuous_arcsin.tendsto 1).comp jacobiSnAtOneAtTop
  rw [Real.arcsin_one] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, jacobiSnAtOne, jacobiAmplitudeAtOne]

/-- The amplitude is odd, which gives every limit at minus infinity. -/
theorem jacobiAmplitudeAtOneOdd (x : ℝ) :
    jacobiAmplitudeAtOne (-x) = -jacobiAmplitudeAtOne x := by
  rw [jacobiAmplitudeAtOne, jacobiAmplitudeAtOne, Real.tanh_neg, Real.arcsin_neg]

theorem jacobiAmplitudeAtOneAtBot :
    Tendsto jacobiAmplitudeAtOne atBot (𝓝 (-(Real.pi / 2))) := by
  refine (jacobiAmplitudeAtOneAtTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  rw [Function.comp_apply, jacobiAmplitudeAtOneOdd, neg_neg]

private theorem sechAtBot : Tendsto jacobiSech atBot (𝓝 0) := by
  refine (jacobiSechAtTop.comp tendsto_neg_atBot_atTop).congr fun x => ?_
  rw [Function.comp_apply, jacobiSech, jacobiSech, Real.cosh_neg]

/-- `sn(x | 1) = tanh x → -1` at minus infinity. -/
theorem jacobiSnAtOneAtBot : Tendsto (jacobiSn jacobiAmplitudeAtOne) atBot (𝓝 (-1)) := by
  refine (jacobiSnAtOneAtTop.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
  rw [Function.comp_apply, jacobiSnAtOne, jacobiSnAtOne, Real.tanh_neg, neg_neg]

theorem jacobiCnAtOneAtBot : Tendsto (jacobiCn jacobiAmplitudeAtOne) atBot (𝓝 0) :=
  sechAtBot.congr fun x => (jacobiCnAtOne x).symm

theorem jacobiDnAtOneAtBot : Tendsto (jacobiDn jacobiAmplitudeAtOne 1) atBot (𝓝 0) :=
  sechAtBot.congr fun x => (jacobiDnAtOne x).symm

end Verin.Rules
