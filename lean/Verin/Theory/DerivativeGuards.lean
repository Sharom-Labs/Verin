module
public import Verin.Rules.PathDerivatives

/-! Verify the expressions used by `derivative/cuts.rs` against the domains
of the cited rules. Nonpositive reals include zero. -/
public section
namespace Verin.Theory
open Verin.Rules Filter Topology
open Complex (I slitPlane mem_slitPlane_iff)

theorem notNonpositive (w : ℂ) : ¬ (w.im = 0 ∧ w.re ≤ 0) ↔ w ∈ slitPlane := by
  rw [mem_slitPlane_iff]; grind

theorem minusSquareGuard (z : ℂ) :
    1-z^2 ∈ slitPlane ↔ z.im ≠ 0 ∨ -1 < z.re ∧ z.re < 1 := by
  refine ⟨fun h => ?_,fun g => (rays g).2.2⟩
  by_cases e : z.im = 0
  · simp [mem_slitPlane_iff,sq,e] at h
    right; constructor <;> nlinarith
  exact .inl e

theorem plusSquareGuard (z : ℂ) :
    1+z^2 ∈ slitPlane ↔ z.re ≠ 0 ∨ -1 < z.im ∧ z.im < 1 := by
  rw [show 1+z^2 = 1-(I*z)^2 by rw [mul_pow,Complex.I_sq]; ring,
    minusSquareGuard,Complex.I_mul_im,Complex.I_mul_re]; grind

theorem shiftedGuard (z : ℂ) : z-1 ∈ slitPlane ↔ z.im ≠ 0 ∨ 1 < z.re := by
  simp [mem_slitPlane_iff,or_comm]

theorem angleGuard (y x : ℝ) : (⟨x,y⟩ : ℂ) ∈ slitPlane ↔ 0 < x ∨ y ≠ 0 := Iff.rfl

/-- Negative bases on a complex path are not an obstruction for zpow. -/
theorem reciprocalAtMinusOne : HasDerivAt (fun z : ℂ => z^(-1:ℂ)) (-1) (-1) := by
  have h := derivativeIntegerPower (hasDerivAt_id' (-1:ℂ)) (-1) (by simp)
  rw [← Int.cast_one (R := ℂ),← Int.cast_sub,Complex.cpow_intCast] at h
  norm_num at h
  exact h

/-- Witnesses on the cuts, not just instances already covered by slit-plane rules. -/
theorem negativeRealBase :
    DifferentiableAt ℝ (fun t : ℝ => Complex.log t) (-1) ∧
    DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^(1/2:ℂ)) (-1) ∧
    DifferentiableAt ℝ (fun t : ℝ => (t:ℂ)^(t:ℂ)) (-1) ∧
    DifferentiableAt ℝ (fun t : ℝ => (phaseValue t).getD 0) (-1) := by
  have d := (hasDerivAt_id' (-1:ℝ)).ofReal_comp
  have r : ∀ᶠ (t : ℝ) in 𝓝 (-1:ℝ), (t:ℂ).im = 0 := Eventually.of_forall fun _ : ℝ => rfl
  have n : ((-1:ℝ):ℂ) ≠ 0 := by simp
  exact ⟨(derivativeLogRealPath d r n).differentiableAt,
    (derivativeConstantExponentRealPath d _ r n).differentiableAt,
    (derivativePowerRealPath d d r n).differentiableAt,
    (derivativePhaseRealPath d r n).differentiableAt⟩

theorem inverseRealCuts :
    DifferentiableAt ℝ (fun t : ℝ => arcsin t) (-2) ∧
    DifferentiableAt ℝ (fun t : ℝ => arccos t) (-2) ∧
    DifferentiableAt ℝ (fun t : ℝ => (artanhValue t).getD 0) (-2) ∧
    DifferentiableAt ℝ (fun t : ℝ => arcosh t) (-2) := by
  have d := (hasDerivAt_id' (-2:ℝ)).ofReal_comp
  have r : ∀ᶠ (t : ℝ) in 𝓝 (-2:ℝ), (t:ℂ).im = 0 := Eventually.of_forall fun _ : ℝ => rfl
  have n : 1-((-2:ℝ):ℂ)^2 ≠ 0 := by norm_num
  exact ⟨(derivativeArcsinRealPath d r n).differentiableAt,
    (derivativeArccosRealPath d r n).differentiableAt,
    (derivativeArtanhRealPath d r n).differentiableAt,
    (derivativeArcoshRealPath d r (by norm_num) (by norm_num)).differentiableAt⟩

theorem constantAngles :
    HasDerivAt (fun t : ℝ => Complex.arg ⟨t,0⟩) 0 (-1) ∧
    HasDerivAt (fun t : ℝ => Complex.arg ⟨t,t⟩) 0 (-1) := by
  constructor
  · simpa using derivativeArctanXYFixedY (hasDerivAt_id' (-1:ℝ)) 0 (by norm_num)
  · exact derivativeArctanXYZeroRate (a := fun t => t) (b := fun t => t) (by norm_num)
      (Eventually.of_forall fun t => ⟨1,1,hasDerivAt_id' t,hasDerivAt_id' t,sub_self _⟩)
end Verin.Theory
