module
public import Verin.Rules.Rubi.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow

public section
namespace Verin.MustFail
open Filter Topology Complex
open scoped ComplexConjugate

/-- A total real rpow at a negative base is not a square root of
that base. No real convention can justify this substitution. -/
theorem rubiNegativeBase : ((-1 : ℝ) ^ (1/2 : ℝ)) ^ 2 ≠ -1 := by
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (sq_nonneg _))

/-- At exponent −1/2 the power primitive is twice a square root.
Its square would have derivative zero at zero, but equals 4x on the right. -/
theorem rubiZero (d : ℝ) : ¬ HasDerivAt (fun t : ℝ => t ^ (1/2:ℝ) / (1/2)) d 0 := by
  intro h
  have hsq := (h.pow 2).hasDerivWithinAt (s := Set.Ici 0)
  have lin := ((hasDerivAt_id' (0:ℝ)).const_mul 4).hasDerivWithinAt (s := Set.Ici 0)
  have eq : Set.EqOn ((fun t : ℝ => t ^ (1/2:ℝ) / (1/2)) ^ 2) (fun t => 4*t) (Set.Ici 0) := by
    intro x hx
    simp only [Pi.pow_apply, ← Real.sqrt_eq_rpow, div_pow, Real.sq_sqrt (show 0 ≤ x from hx)]
    ring
  have he := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hsq.congr eq.symm (eq (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)).symm) lin
  norm_num [← Real.sqrt_eq_rpow] at he

/-- The two lips of the cut give conjugate roots. Continuity at −1
would force a real square root of −1. -/
theorem rubiCut (d : ℂ) : ¬ HasDerivAt (fun t : ℂ => t ^ (1/2:ℂ) / (1/2)) d (-1) := by
  intro h
  let f := fun z : ℂ => z ^ (1/2:ℂ)
  have hc : ContinuousAt f (-1) := by
    have hh : ContinuousAt (fun t => (t ^ (1/2:ℂ) / (1/2)) * (1/2)) (-1:ℂ) :=
      h.continuousAt.mul continuousAt_const
    simpa only [div_mul_cancel₀ _ (show (1/2:ℂ) ≠ 0 by norm_num)] using hh
  let z := fun t : ℝ => (-1:ℂ) + t * I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (-1)) := by
    have hz' : Continuous z := by unfold z; fun_prop
    simpa [z] using (hz'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz' : Tendsto (fun t => conj (z t)) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa [Function.comp_def] using (continuous_conj.tendsto (-1)).comp hz
  have he : conj (f (-1)) = f (-1) := by
    apply tendsto_nhds_unique_of_eventuallyEq ((continuous_conj.tendsto _).comp (hc.tendsto.comp hz)) (hc.tendsto.comp hz')
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : (z t).arg ≠ Real.pi := fun e => (ne_of_gt (show 0 < t from ht)) (by simpa [z] using (arg_eq_pi_iff.mp e).2)
    simp [Function.comp_def, f, conj_cpow _ _ hn, map_ofNat]
  have sq : f (-1) ^ 2 = -1 := by
    unfold f
    rw [← cpow_mul_nat]
    norm_num
  have hr := congrArg Complex.re sq
  simp [pow_two, Complex.mul_re, conj_eq_iff_im.mp he] at hr
  nlinarith [sq_nonneg (f (-1)).re]
end Verin.MustFail
