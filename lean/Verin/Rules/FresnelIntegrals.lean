module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The DLMF Fresnel normalization puts π/2 inside the phase. The entire
primitive is anchored at zero; the real axis is not a branch cut. -/
@[expose] public section
namespace Verin.Rules

noncomputable def fresnelPhase (z : ℂ) : ℂ := (Real.pi : ℂ) * z ^ 2 / 2

theorem fresnelPrimitive (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ ∀ z ∈ Set.univ, HasDerivAt G (F (fresnelPhase z)) z := by
  have hp : Differentiable ℂ fresnelPhase := by unfold fresnelPhase; fun_prop
  exact (hF.comp hp).isExactOn_univ.with_val_at 0 0

noncomputable def fresnelSine : ℂ → ℂ := (fresnelPrimitive _ Complex.differentiable_sin).choose
noncomputable def fresnelCosine : ℂ → ℂ := (fresnelPrimitive _ Complex.differentiable_cos).choose

theorem fresnelSineZero : fresnelSine 0 = 0 :=
  (fresnelPrimitive _ Complex.differentiable_sin).choose_spec.1

theorem fresnelCosineZero : fresnelCosine 0 = 0 :=
  (fresnelPrimitive _ Complex.differentiable_cos).choose_spec.1

variable {u : ℂ → ℂ} {z du : ℂ}

theorem derivativeFresnelSine (h : HasDerivAt u du z) :
    HasDerivAt (fun t => fresnelSine (u t)) (Complex.sin (fresnelPhase (u z)) * du) z :=
  ((fresnelPrimitive _ Complex.differentiable_sin).choose_spec.2 (u z) (Set.mem_univ (u z))).comp z h

theorem derivativeFresnelCosine (h : HasDerivAt u du z) :
    HasDerivAt (fun t => fresnelCosine (u t)) (Complex.cos (fresnelPhase (u z)) * du) z :=
  ((fresnelPrimitive _ Complex.differentiable_cos).choose_spec.2 (u z) (Set.mem_univ (u z))).comp z h

end Verin.Rules
