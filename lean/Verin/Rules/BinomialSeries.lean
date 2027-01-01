module
public import Mathlib.Analysis.Analytic.Binomial

/-! The binomial series with its coefficients given by a recurrence instead of
a generalized binomial coefficient. -/
@[expose] public section
namespace Verin.Rules
open Complex

private theorem chooseOfRecurrence (a : ℂ) (d : ℕ → ℂ) (h0 : d 0 = 1)
    (hs : ∀ n : ℕ, ((n : ℂ) + 1) * d (n + 1) = d n * (a + n)) (n : ℕ) :
    Ring.choose (a + n - 1) n = d n := by
  have hf : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp : (ascPochhammer ℂ n).eval a = (n.factorial : ℂ) * d n := by
    clear hf
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
      push_cast
      linear_combination (-(n.factorial : ℂ)) * hs n
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, hp] at h
  exact mul_left_cancel₀ hf h

/-- `(1 - u) ^ (-a)` in the unit disk, for every complex `a`. -/
theorem binomialHasSum (a : ℂ) (d : ℕ → ℂ) (h0 : d 0 = 1)
    (hs : ∀ n : ℕ, ((n : ℂ) + 1) * d (n + 1) = d n * (a + n)) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => d n * u ^ n) ((1 - u) ^ a)⁻¹ := by
  have hm : u ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    exact mem_ball_zero_iff.2 hu
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hm
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, sub_zero, smul_eq_mul, one_div,
    chooseOfRecurrence a d h0 hs] at h
  exact h

end Verin.Rules
