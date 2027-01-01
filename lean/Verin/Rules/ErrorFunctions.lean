module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The normalization of an entire primitive fixes its additive constant.
The definitions are independent of the implementation's Taylor sums. -/
@[expose] public section
namespace Verin.Rules

noncomputable def errorScale : ℂ := 2 / (Real.sqrt Real.pi : ℂ)

theorem gaussianHasPrimitive (s : ℂ) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ ∀ z ∈ Set.univ,
      HasDerivAt g (errorScale * Complex.exp (s * z ^ 2)) z := by
  have hc : Differentiable ℂ (fun _ : ℂ => errorScale) := differentiable_const _
  have hs : Differentiable ℂ (fun _ : ℂ => s) := differentiable_const _
  have h : Differentiable ℂ (fun z : ℂ => errorScale * Complex.exp (s * z ^ 2)) :=
    hc.mul (Complex.differentiable_exp.comp (hs.mul (differentiable_id.pow 2)))
  exact h.isExactOn_univ.with_val_at 0 0

noncomputable def errorFunction : ℂ → ℂ := (gaussianHasPrimitive (-1)).choose
noncomputable def complementaryErrorFunction (z : ℂ) : ℂ := 1 - errorFunction z
noncomputable def imaginaryErrorFunction : ℂ → ℂ := (gaussianHasPrimitive 1).choose

theorem errorFunctionZero : errorFunction 0 = 0 := (gaussianHasPrimitive (-1)).choose_spec.1

theorem complementaryErrorFunctionZero : complementaryErrorFunction 0 = 1 := by
  simp [complementaryErrorFunction, errorFunctionZero]

theorem imaginaryErrorFunctionZero : imaginaryErrorFunction 0 = 0 :=
  (gaussianHasPrimitive 1).choose_spec.1

theorem hasDerivAtErrorFunction (z : ℂ) :
    HasDerivAt errorFunction (errorScale * Complex.exp (-(z ^ 2))) z := by
  unfold errorFunction
  simpa only [neg_one_mul] using (gaussianHasPrimitive (-1)).choose_spec.2 z (Set.mem_univ z)

theorem hasDerivAtComplementaryErrorFunction (z : ℂ) :
    HasDerivAt complementaryErrorFunction (-errorScale * Complex.exp (-(z ^ 2))) z := by
  unfold complementaryErrorFunction
  rw [neg_mul]
  exact (hasDerivAtErrorFunction z).const_sub (1 : ℂ)

theorem hasDerivAtImaginaryErrorFunction (z : ℂ) :
    HasDerivAt imaginaryErrorFunction (errorScale * Complex.exp (z ^ 2)) z := by
  unfold imaginaryErrorFunction
  simpa only [one_mul] using (gaussianHasPrimitive 1).choose_spec.2 z (Set.mem_univ z)

private theorem gaussian_odd {g : ℂ → ℂ} {s : ℂ} (h0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (errorScale * Complex.exp (s * x ^ 2)) x) (x : ℂ) :
    g (-x) = -g x := by
  have hn (w : ℂ) : HasDerivAt (fun w => g (-w))
      (-(errorScale * Complex.exp (s * w ^ 2))) w := by
    simpa [Function.comp_def] using (hd (-w)).comp w (hasDerivAt_neg w)
  exact (isOpen_univ.eqOn_of_deriv_eq (s := Set.univ) isPreconnected_univ
    (fun w _ => (hn w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hd w).neg.differentiableAt.differentiableWithinAt)
    (fun w _ => (hn w).deriv.trans (hd w).neg.deriv.symm)
    (x := 0) (Set.mem_univ _) (by simp [h0])) (Set.mem_univ x)

theorem errorFunctionOdd (z : ℂ) : errorFunction (-z) = -errorFunction z :=
  gaussian_odd (s := -1) errorFunctionZero
    (fun w => by simpa only [neg_one_mul] using hasDerivAtErrorFunction w) z

theorem imaginaryErrorFunctionOdd (z : ℂ) : imaginaryErrorFunction (-z) = -imaginaryErrorFunction z :=
  gaussian_odd (s := 1) imaginaryErrorFunctionZero
    (fun w => by simpa only [one_mul] using hasDerivAtImaginaryErrorFunction w) z

theorem complementaryErrorFunctionReflection (z : ℂ) :
    complementaryErrorFunction (-z) = 2 - complementaryErrorFunction z := by
  simp [complementaryErrorFunction, errorFunctionOdd]
  ring

/-- Rotate the entire primitive, not a branch of a square root. -/
theorem errorFunctionImaginaryArgument (z : ℂ) :
    errorFunction (Complex.I * z) = Complex.I * imaginaryErrorFunction z := by
  have hs (x : ℂ) : -(Complex.I * x) ^ 2 = x ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg]
  have hd (x : ℂ) : HasDerivAt (fun x => errorFunction (Complex.I * x))
      ((errorScale * Complex.exp (x ^ 2)) * Complex.I) x := by
    simpa [Function.comp_def, hs] using (hasDerivAtErrorFunction (Complex.I * x)).comp x
      ((hasDerivAt_id x).const_mul Complex.I)
  have hg (x : ℂ) : HasDerivAt (fun x => Complex.I * imaginaryErrorFunction x)
      ((errorScale * Complex.exp (x ^ 2)) * Complex.I) x := by
    simpa [mul_comm] using (hasDerivAtImaginaryErrorFunction x).const_mul Complex.I
  exact (isOpen_univ.eqOn_of_deriv_eq (s := Set.univ) isPreconnected_univ
    (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
    (fun w _ => (hd w).deriv.trans (hg w).deriv.symm) (x := 0) (Set.mem_univ _)
    (by simp [errorFunctionZero, imaginaryErrorFunctionZero])) (Set.mem_univ z)

theorem imaginaryErrorFunctionImaginaryArgument (z : ℂ) :
    imaginaryErrorFunction (Complex.I * z) = Complex.I * errorFunction z := by
  have h := errorFunctionImaginaryArgument (Complex.I * z)
  rw [← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul, errorFunctionOdd] at h
  calc
    _ = -(Complex.I * (Complex.I * imaginaryErrorFunction (Complex.I * z))) := by
      rw [← mul_assoc, ← pow_two, Complex.I_sq, neg_one_mul, neg_neg]
    _ = _ := by rw [← h, mul_neg, neg_neg]

/-- On the real line the derivative is real, so the imaginary part keeps its
    value at 0. -/
private theorem gaussianPrimitiveReal {g : ℂ → ℂ} {s : ℝ} (h0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (errorScale * Complex.exp ((s : ℂ) * x ^ 2)) x) (x : ℝ) :
    ∃ r : ℝ, g (x : ℂ) = r := by
  have h (w : ℝ) : HasDerivAt (fun y : ℝ => (g (y : ℂ)).im) 0 w := by
    have scale : errorScale = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [errorScale, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h' := hd (w : ℂ)
    rw [scale, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul] at h'
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt w h'.comp_ofReal).congr_deriv
      (Complex.ofReal_im (2 / Real.sqrt Real.pi * Real.exp (s * w ^ 2)))
  have c : (g (x : ℂ)).im = (g ((0 : ℝ) : ℂ)).im :=
    is_const_of_deriv_eq_zero (fun w => (h w).differentiableAt) (fun w => (h w).deriv) x 0
  rw [Complex.ofReal_zero, h0, Complex.zero_im] at c
  exact ⟨(g x).re, Complex.ext rfl (c.trans (Complex.ofReal_im _).symm)⟩

theorem errorFunctionReal (x : ℝ) : ∃ r : ℝ, errorFunction x = r :=
  gaussianPrimitiveReal (s := -1) errorFunctionZero
    (fun w => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using
      hasDerivAtErrorFunction w) x

theorem complementaryErrorFunctionReal (x : ℝ) :
    ∃ r : ℝ, complementaryErrorFunction x = r := by
  obtain ⟨r, h⟩ := errorFunctionReal x
  exact ⟨1 - r, by rw [complementaryErrorFunction, h, Complex.ofReal_sub, Complex.ofReal_one]⟩

theorem imaginaryErrorFunctionReal (x : ℝ) : ∃ r : ℝ, imaginaryErrorFunction x = r :=
  gaussianPrimitiveReal (s := 1) imaginaryErrorFunctionZero
    (fun w => by simpa only [Complex.ofReal_one, one_mul] using
      hasDerivAtImaginaryErrorFunction w) x

open MeasureTheory Set Filter
open scoped Topology

private theorem gaussian_integral_real {g : ℂ → ℂ} {s : ℝ} (h0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (errorScale * Complex.exp ((s : ℂ) * x ^ 2)) x) (x : ℝ) :
    (g (x : ℂ)).re = (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (s * t ^ 2) := by
  have h (w : ℝ) : HasDerivAt (fun y : ℝ => (g (y : ℂ)).re)
      ((2 / Real.sqrt Real.pi) * Real.exp (s * w ^ 2)) w := by
    have scale : errorScale = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [errorScale, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h' := hd (w : ℂ)
    rw [scale, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul] at h'
    exact h'.real_of_complex
  have hc : Continuous (fun w : ℝ => (2 / Real.sqrt Real.pi) * Real.exp (s * w ^ 2)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => h w)
      (hc.intervalIntegrable (0 : ℝ) x)
  rw [intervalIntegral.integral_const_mul, Complex.ofReal_zero, h0, Complex.zero_re, sub_zero] at he
  exact he.symm

theorem errorFunctionAtTop : Tendsto (fun x : ℝ => (errorFunction (x : ℂ)).re) atTop (𝓝 1) := by
  have hx (x : ℝ) := gaussian_integral_real (s := -1) errorFunctionZero
    (fun w => by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using hasDerivAtErrorFunction w) x
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul (2 / Real.sqrt Real.pi)
  rw [integral_gaussian_Ioi] at ht
  have hn : (2 / Real.sqrt Real.pi) * (√(Real.pi / 1) / 2) = 1 := by
    rw [div_one]; field_simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]
  rw [hn] at ht
  exact ht.congr fun x => by simpa [neg_one_mul] using (hx x).symm

theorem complementaryErrorFunctionAtTop :
    Tendsto (fun x : ℝ => (complementaryErrorFunction (x : ℂ)).re) atTop (𝓝 0) := by
  simpa [complementaryErrorFunction, Complex.sub_re] using errorFunctionAtTop.const_sub 1

theorem imaginaryErrorFunctionAtTop : Tendsto (fun x : ℝ => (imaginaryErrorFunction (x : ℂ)).re) atTop atTop := by
  have hx (x : ℝ) := gaussian_integral_real (s := 1) imaginaryErrorFunctionZero
    (fun w => by simpa only [Complex.ofReal_one, one_mul] using hasDerivAtImaginaryErrorFunction w) x
  let c := (2 : ℝ) / Real.sqrt Real.pi
  have hc : 0 < c := div_pos (by norm_num) (Real.sqrt_pos.2 Real.pi_pos)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x h
  have hi : Continuous (fun t : ℝ => Real.exp ((1 : ℝ) * t ^ 2)) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) h (continuous_const.intervalIntegrable 0 x)
    (hi.intervalIntegrable 0 x) (fun t _ => Real.one_le_exp (by positivity : 0 ≤ (1 : ℝ) * t ^ 2))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hm
  rw [hx]
  exact mul_le_mul_of_nonneg_left hm hc.le

theorem errorFunctionAtBot : Tendsto (fun x : ℝ => (errorFunction (x : ℂ)).re) atBot (𝓝 (-1)) := by
  refine (errorFunctionAtTop.comp tendsto_neg_atBot_atTop).neg.congr ?_
  intro x
  simp [errorFunctionOdd]

theorem complementaryErrorFunctionAtBot :
    Tendsto (fun x : ℝ => (complementaryErrorFunction (x : ℂ)).re) atBot (𝓝 2) := by
  have ht := errorFunctionAtBot.const_sub (1 : ℝ)
  norm_num at ht
  simpa [complementaryErrorFunction, Complex.sub_re] using ht

theorem imaginaryErrorFunctionAtBot : Tendsto (fun x : ℝ => (imaginaryErrorFunction (x : ℂ)).re) atBot atBot := by
  refine (tendsto_neg_atTop_atBot.comp (imaginaryErrorFunctionAtTop.comp tendsto_neg_atBot_atTop)).congr ?_
  intro x
  simp [imaginaryErrorFunctionOdd]

variable {f : ℂ → ℂ} {z df : ℂ}

theorem derivativeErrorFunction (h : HasDerivAt f df z) :
    HasDerivAt (fun x => errorFunction (f x)) (errorScale * Complex.exp (-(f z ^ 2)) * df) z :=
  (hasDerivAtErrorFunction (f z)).comp z h

theorem derivativeComplementaryErrorFunction (h : HasDerivAt f df z) :
    HasDerivAt (fun x => complementaryErrorFunction (f x))
      (-errorScale * Complex.exp (-(f z ^ 2)) * df) z :=
  (hasDerivAtComplementaryErrorFunction (f z)).comp z h

theorem derivativeImaginaryErrorFunction (h : HasDerivAt f df z) :
    HasDerivAt (fun x => imaginaryErrorFunction (f x)) (errorScale * Complex.exp (f z ^ 2) * df) z :=
  (hasDerivAtImaginaryErrorFunction (f z)).comp z h

end Verin.Rules
