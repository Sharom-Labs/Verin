module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
