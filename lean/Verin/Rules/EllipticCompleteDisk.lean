module
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Verin.Rules.EllipticCompleteSeries

/-! The series hypotheses of the derivatives of the complete elliptic
integrals, proved at every point of the open unit disk. -/
@[expose] public section
namespace Verin.EllipticCompleteSeries
open Metric

theorem normMomentLeOne (n : ℕ) : ‖moment n‖ ≤ 1 := by
  induction n with
  | zero => rw [moment, norm_one]
  | succ n ih =>
    rw [moment, norm_mul, norm_pow]
    have hq : ‖(2 * (n : ℂ) + 1) / (2 * (n + 1))‖ ≤ 1 := by
      have he : (2 * (n : ℂ) + 1) / (2 * (n + 1)) =
          (((2 * (n : ℝ) + 1) / (2 * (n + 1)) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [he, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    exact (mul_le_of_le_one_left (by positivity) ih).trans (pow_le_one₀ (norm_nonneg _) hq)

theorem normSecondLe (c : ℕ → ℂ) (n : ℕ) : ‖second c n‖ ≤ ‖c n‖ := by
  have hi : (1 : ℤ) ≤ |1 - 2 * (n : ℤ)| := Int.one_le_abs (by omega)
  have hd : (1 : ℝ) ≤ ‖(1 - 2 * n : ℂ)‖ := by
    have he : (1 - 2 * n : ℂ) = ((1 - 2 * (n : ℤ) : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [he, Complex.norm_intCast]
    exact_mod_cast hi
  rw [second, norm_div]
  exact div_le_self (norm_nonneg _) hd

private theorem summableLinearGeometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add
    (summable_geometric_of_lt_one h0 h1)
  refine h.congr fun n => ?_
  rw [pow_one]
  ring

/-- Bounded coefficients give a series on the whole open unit disk. -/
theorem seriesDomainOfBounded {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    SeriesDomain c z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have h0 : 0 < r := (norm_nonneg z).trans_lt hzr
  refine ⟨ball 0 r, fun n => (n : ℝ) * r ^ (n - 1), isOpen_ball,
    (convex_ball (0 : ℂ) r).isPreconnected, mem_ball_self h0, mem_ball_zero_iff.2 hzr, ?_, ?_⟩
  · refine (summable_nat_add_iff 1).1 ?_
    refine (summableLinearGeometric h0.le hr).congr fun n => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    rfl
  · intro n t ht
    have htr : ‖t‖ ≤ r := (mem_ball_zero_iff.1 ht).le
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (by positivity) (hc n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) htr _) n.cast_nonneg)

theorem summableOfBounded {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n => c n * z ^ n) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (hc n)

theorem summableSlopeOfBounded {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n => slope c n * z ^ n) := by
  refine .of_norm_bounded (summableLinearGeometric (norm_nonneg z) hz) fun n => ?_
  have hn : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  rw [slope, norm_mul, norm_mul, norm_pow, hn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (hc (n + 1))) (by positivity)

end Verin.EllipticCompleteSeries

namespace Verin.Rules
open Verin.EllipticCompleteSeries

private theorem secondBound (n : ℕ) : ‖second moment n‖ ≤ 1 :=
  (normSecondLe moment n).trans (normMomentLeOne n)

/-- The derivative of `K` in the punctured unit disk, without side series. -/
theorem hasDerivAtCompleteEllipticFirst {m : ℂ} (hm : ‖m‖ < 1) (h0 : m ≠ 0) :
    HasDerivAt K ((E m - (1 - m) * K m) / (2 * m * (1 - m))) m := by
  have h1 : m ≠ 1 := by
    rintro rfl
    rw [norm_one] at hm
    exact lt_irrefl _ hm
  have h := derivativeCompleteEllipticFirstKind (hasDerivAt_id m) h0 h1
    (seriesDomainOfBounded normMomentLeOne hm) (summableOfBounded normMomentLeOne hm)
    (summableOfBounded secondBound hm) (summableSlopeOfBounded normMomentLeOne hm)
  exact h.congr_deriv (mul_one _)

theorem hasDerivAtCompleteEllipticSecond {m : ℂ} (hm : ‖m‖ < 1) (h0 : m ≠ 0) :
    HasDerivAt E ((E m - K m) / (2 * m)) m := by
  have h := derivativeCompleteEllipticSecondKind (hasDerivAt_id m) h0
    (seriesDomainOfBounded secondBound hm) (summableOfBounded normMomentLeOne hm)
    (summableOfBounded secondBound hm)
  exact h.congr_deriv (mul_one _)

theorem hasDerivAtCompleteEllipticFirstZero : HasDerivAt K ((Real.pi : ℂ) / 8) 0 := by
  have h := derivativeCompleteEllipticFirstKindAtZero (hasDerivAt_id (0 : ℂ)) rfl
    (seriesDomainOfBounded normMomentLeOne (by simp))
  exact h.congr_deriv (mul_one _)

theorem hasDerivAtCompleteEllipticSecondZero : HasDerivAt E (-(Real.pi : ℂ) / 8) 0 := by
  have h := derivativeCompleteEllipticSecondKindAtZero (hasDerivAt_id (0 : ℂ)) rfl
    (seriesDomainOfBounded secondBound (by simp))
  exact h.congr_deriv (mul_one _)

end Verin.Rules
