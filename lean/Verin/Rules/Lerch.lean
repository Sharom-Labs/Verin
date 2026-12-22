module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace Verin.Rules
open Complex

noncomputable def lerchPhi (s a z : ℂ) := ∑' n : ℕ, z ^ n * (a + n) ^ (-s)

private theorem lerch_shift (s a : ℂ) (n : ℕ) (ha : 0 < a.re) :
    (↑n + 1 : ℂ) * (a + (↑n + 1)) ^ (-s) =
    (a + 1 + n) ^ (-(s - 1)) - a * (a + 1 + n) ^ (-s) := by
  have hb : (a + 1 + n : ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [add_re, one_re, natCast_re, zero_re] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [show (a + (↑n + 1) : ℂ) = a + 1 + n by ring,
      show -(s - 1) = -s + 1 by ring,
      Complex.cpow_add _ _ hb, Complex.cpow_one]
  ring

/-- Termwise argument differentiation on any certified disk. The hypotheses
state the absolute convergence bounds directly, independently of the chosen
geometric majorant used to establish them. -/
theorem derivativeLerchTranscendent (s a z : ℂ) (ha : 0 < a.re) {r : ℝ} (hz : ‖z‖ < r)
    (hbound : Summable (fun n : ℕ => ‖(n : ℂ) * (r : ℂ) ^ (n - 1) * (a + n) ^ (-s)‖))
    (hp : Summable (fun n : ℕ => z ^ n * (a + 1 + n) ^ (-(s - 1))))
    (hq : Summable (fun n : ℕ => z ^ n * (a + 1 + n) ^ (-s))) :
    HasDerivAt (lerchPhi s a) (lerchPhi (s - 1) (a + 1) z - a * lerchPhi s (a + 1) z) z := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have h := hasDerivAt_tsum_of_isPreconnected hbound Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n t _ => (hasDerivAt_pow n t).mul_const ((a + n) ^ (-s)))
    (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ)) (y := z)
    (by
      intro n t ht
      have ht' : ‖t‖ ≤ r := by simpa [dist_zero_right] using (Metric.mem_ball.mp ht).le
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      gcongr)
    (Metric.mem_ball_self hr)
    (by
      apply (summable_nat_add_iff 1).1
      simp)
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hsum : Summable (fun n : ℕ => (n : ℂ) * z ^ (n - 1) * (a + n) ^ (-s)) := by
    apply (summable_nat_add_iff 1).1
    convert hp.sub (hq.mul_left a) using 1
    funext n
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [mul_comm (↑n + 1 : ℂ), mul_assoc, lerch_shift s a n ha]
    ring
  rw [hsum.tsum_eq_zero_add] at h
  simp only [Nat.cast_zero, zero_mul, zero_add] at h
  have he : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * z ^ ((n + 1 : ℕ) - 1) * (a + ↑(n + 1 : ℕ)) ^ (-s)) =
      fun n : ℕ => z ^ n * (a + 1 + n) ^ (-(s - 1)) - a * (z ^ n * (a + 1 + n) ^ (-s)) := by
    funext n
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [mul_comm (↑n + 1 : ℂ), mul_assoc, lerch_shift s a n ha]
    ring
  rw [he, hp.tsum_sub (hq.mul_left a), tsum_mul_left] at h
  exact h

/-- The upper ratio used for the disk tail, once the logarithmic step bound
is at most a quarter of the distance of the radius to one. -/
theorem lerchTailRatio {r q : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hq₀ : 0 ≤ q)
    (hq₁ : 4 * q ≤ 1 - r) : r * Real.exp q ≤ (1 + r) / 2 := by
  have hq : |q| ≤ 1 := by rw [abs_of_nonneg hq₀]; linarith
  have he := (abs_le.mp (Real.abs_exp_sub_one_le hq)).2
  rw [abs_of_nonneg hq₀] at he
  calc
    r * Real.exp q ≤ r * (1 + 2 * q) := mul_le_mul_of_nonneg_left (by linarith) hr₀
    _ = r + r * (2 * q) := by ring
    _ ≤ r + 1 * (2 * q) := add_le_add_right
      (mul_le_mul_of_nonneg_right hr₁.le (by positivity)) r
    _ ≤ (1 + r) / 2 := by linarith

end Verin.Rules
