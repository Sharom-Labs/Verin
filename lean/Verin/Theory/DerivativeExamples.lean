module
public import Verin.Rules.CutDerivatives
public import Verin.Rules.FunctionDerivatives
public import Verin.Rules.PiecewiseDerivatives

public section
namespace Verin.Theory
open Verin.Rules Filter Topology
open Complex (I)

/-- Moving the second coordinate alone at unit speed. -/
theorem secondCoordinate (z : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => (z + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1) 1 0 := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 1 z
  simpa only [derivativeOf,h.fderiv,ContinuousLinearMap.proj_apply,Pi.single_eq_same]
    using derivativeCoordinate h.differentiableAt 1

/-- Both partials contribute: the product applied to (t,t²) at two. -/
theorem productApplication : HasDerivAt (fun t : ℝ => t * t^2) 12 2 := by
  let u := fun (t : ℝ) (i : Fin 2) => if i = 0 then t else t^2
  let v := fun i : Fin 2 => if i = 0 then (1:ℝ) else 4
  have d := (hasFDerivAt_apply (𝕜 := ℝ) 0 (u 2)).mul (hasFDerivAt_apply 1 (u 2))
  have path : ∀ i, HasDerivAt (fun t => u t i) (v i) 2 := by
    intro i; by_cases e : i = 0
    · simpa [u,v,e] using hasDerivAt_id' (2:ℝ)
    · simpa [u,v,e,Pi.pow_apply,show (2:ℝ)*2 = 4 by norm_num] using (hasDerivAt_id' (2:ℝ)).fun_pow 2
  have h := derivativeApplication d.differentiableAt path
  simp only [Fin.sum_univ_two,derivativeOf,d.fderiv] at h
  norm_num [u,v,Pi.single_apply] at h
  exact h

/-- Sorting the inner positions of a third derivative of x²y. -/
theorem permuteProduct (z : Fin 2 → ℂ) :
    let f := fun w : Fin 2 → ℂ => w 0 * w 0 * w 1
    partials f [1,0,0] z = partials f [0,0,1] z := by
  intro f
  have a := contDiff_apply ℂ (n := 3) (fun _ : Fin 2 => ℂ) 0
  have b := contDiff_apply ℂ (n := 3) (fun _ : Fin 2 => ℂ) 1
  apply derivativePartialsPerm ((List.Perm.swap 0 1 [0]).trans (.cons 0 (.swap 0 1 [])))
  simpa using ((a.mul a).mul b).contDiffAt (x := z)

/-- The first value is undefined but never inspected near one. -/
theorem positiveBranch : HasDerivAt (fun t : ℝ =>
    (choose [(some (t < 0),none),(some (0 < t),some t)]).getD 0) 1 1 := by
  apply derivativePiecewise (fun t => [(some (t < 0),none)]) (fun _ => [])
    (fun t => some (0 < t)) (fun t => some t) _ _ (Eventually.of_forall fun _ => rfl) (hasDerivAt_id' _)
  · filter_upwards [lt_mem_nhds zero_lt_one] with t ht; simp [not_lt.mpr ht.le]
  · filter_upwards [lt_mem_nhds zero_lt_one] with t ht; simp [ht]

/-- Test the non-real alternatives even beyond the ends of the real cuts,
and vice versa. -/
theorem regularBranches :
    DifferentiableAt ℂ arcsin (2+I) ∧ DifferentiableAt ℂ arccos (2+I) ∧
    DifferentiableAt ℂ (fun z => (artanhValue z).getD 0) (2+I) ∧
    DifferentiableAt ℂ arsinh (1+2*I) ∧
    DifferentiableAt ℂ (fun z => (arctanValue z).getD 0) (1+2*I) ∧
    DifferentiableAt ℂ arcosh (-1+I) := by
  have a := hasDerivAt_id' (2+I)
  have b := hasDerivAt_id' (1+2*I)
  exact ⟨(derivativeArcsinOffCut a (.inl (by simp))).differentiableAt,
    (derivativeArccosOffCut a (.inl (by simp))).differentiableAt,
    (derivativeArtanhOffCut a (.inl (by simp))).differentiableAt,
    (derivativeArsinhOffCut b (.inl (by simp))).differentiableAt,
    (derivativeArctanOffCut b (.inl (by simp))).differentiableAt,
    (derivativeArcoshOffCut (hasDerivAt_id' _) (.inl (by simp))).differentiableAt⟩

theorem regularLogAndRoots :
    DifferentiableAt ℂ Complex.log I ∧ DifferentiableAt ℂ (fun z : ℂ => z^(1/2:ℂ)) I ∧
    DifferentiableAt ℂ (fun z : ℂ => z^(1/3:ℂ)) I := by
  have g : I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have h := hasDerivAt_id' I
  exact ⟨(derivativeLogSlitPlane h g).differentiableAt,(derivativeSqrtSlitPlane h g).differentiableAt,
    (derivativeConstantExponentSlitPlane h _ g).differentiableAt⟩

theorem regularAngles :
    DifferentiableAt ℝ (fun t : ℝ => (phaseValue (t+I)).getD 0) 0 ∧
    HasDerivAt (fun t : ℝ => Complex.arg ⟨t,1⟩) (-1) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  refine ⟨(derivativePhaseSlitPlane (h.ofReal_comp.add_const I) (by simp [Complex.mem_slitPlane_iff])).differentiableAt,?_⟩
  simpa using derivativeArctanXYOffCut h (hasDerivAt_const _ 1) (.inr one_ne_zero)
end Verin.Theory
