module
public import Verin.Verified.Checking.Derivative.Identity

@[expose] public noncomputable section
open Aeneas Std Result verin_checking.core.derivative
open verin_checking.core.euler (Side)
open verin_checking.core.gaussian
namespace Verin.Verified.Checking.Derivative
open Euler Filter Topology Complex

/-- The complex logarithm jumps from π to negative arguments immediately
    below the cut. This implication does *not* hold for a real path. -/
private theorem slit_of_deriv {z : ℂ} (nz : z ≠ 0) (h : DifferentiableAt ℂ log z) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! bad
  have neg : z.re < 0 := _root_.lt_of_le_of_ne bad.1 (fun eq => nz (Complex.ext eq bad.2))
  have pos : 0 < (log z).im := by
    rw [log_im,arg_eq_pi_iff.mpr ⟨neg,bad.2⟩]; exact Real.pi_pos
  have nh : ∀ᶠ u in 𝓝 z, 0 < (log u).im :=
    (continuous_im.continuousAt.comp h.continuousAt).eventually (lt_mem_nhds pos)
  obtain ⟨ε,he,ball⟩ := Metric.eventually_nhds_iff.mp nh
  let w := z - (ε / 2 : ℝ) * I
  have hw : dist w z < ε := by
    rw [dist_eq_norm]; simp [w,abs_of_pos he]; linarith
  have low : arg w < 0 := arg_neg_iff.mpr (by simp [w,bad.2,he])
  exact low.not_ge (by simpa [log_im] using (ball hw).le)

/-- For the direct complex logarithm, the emitted slit and the matching
    result guard hold wherever this derivative claim has to answer. -/
theorem direct_log_sound {w : Usize} {run : Poly.Exec} {d : Gaussian} {i : Usize}
    {ρ args : ℕ → ℂ} {answer : Side} (vd : Canonical d)
    (v : valid ρ args (.Log i (.Symbol 1#usize))) (va : legalSide answer)
    (h : verin_checking.core.derivative.check w d (.Log i (.Symbol 1#usize)) answer run =
      ok (.Ok (some (.Slit i .None)))) (nz : ρ 1 ≠ 0) (hd : DifferentiableAt ℂ log (ρ 1)) :
    ρ 1 ∈ slitPlane ∧ ∃ y, states ρ answer y ∧ HasDerivAt log y (ρ 1) := by
  have cut := slit_of_deriv nz hd
  have eq : args i.val = ρ 1 := by simpa [eval,basis] using v.2.1
  have sat : discharged args (.Slit i .None) := ⟨eq.symm ▸ cut,trivial⟩
  have dom : domain ρ (.Log i (.Symbol 1#usize)) := by simp [domain,eval,basis,nz]
  exact ⟨cut,by simpa [eval,basis,vary] using (derivative_sound vd v va h sat dom).2⟩
