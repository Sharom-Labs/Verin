module
public import Verin.Certificates.Derivatives
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Antiderivatives, and the integrals that they give.

The derivative `F' = f` is checked as an identity modulo the relations between
the functions in it. What an antiderivative says about an integral depends on
the exceptional points, where the derivative is missing: if `F` is continuous
there, they don't matter; if it jumps, each piece needs its one-sided limits. -/
@[expose] public section
namespace Verin.Certificates
open Sparse

/-- `n * F' - m * f` is in the ideal of the relations, with the integer
factor `d`: then `(F / m)' = f / n`. -/
def checkAntiderivative (rules : List Sparse) (F : Sparse) (m : ℤ) (f : Sparse) (n : ℤ) (d : ℤ)
    (relations : List (Sparse × Sparse)) : Bool :=
  !decide (m = 0) && !decide (n = 0) &&
    checkMembership d (plus (scale n (derive rules F)) (scale (-m) f)) relations

section
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedField A] [NormedAlgebra 𝕜 A]
  [CharZero A] {rules : List Sparse} {F f : Sparse} {m n d : ℤ}
  {relations : List (Sparse × Sparse)} {u : ℕ → 𝕜 → A}

/-- **The derivative of the candidate is the integrand**, at every point where
the rules and the relations hold. -/
theorem antiderivative (h : checkAntiderivative rules F m f n d relations = true) {x : 𝕜}
    (derivatives : ∀ i, HasDerivAt (u i) (value (fun j => u j x) (rules.getD i [])) x)
    (related : ∀ row ∈ relations, value (fun i => u i x) row.2 = 0) :
    HasDerivAt (fun y => value (fun i => u i y) F / (m : A))
      (value (fun i => u i x) f / (n : A)) x := by
  simp only [checkAntiderivative, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨hm, hn⟩, member⟩ := h
  have zero := vanishes (fun i => u i x) member related
  rw [value_plus, value_scale, value_scale, Int.cast_neg] at zero
  have m0 : (m : A) ≠ 0 := Int.cast_ne_zero.mpr hm
  have n0 : (n : A) ≠ 0 := Int.cast_ne_zero.mpr hn
  have e : value (fun i => u i x) f / (n : A) =
      value (fun i => u i x) (derive rules F) / (m : A) := by
    rw [div_eq_div_iff n0 m0]
    linear_combination -zero
  rw [e]
  exact (hasDerivAt_value derivatives F).div_const (m : A)
end

section
open MeasureTheory Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exceptional points where the antiderivative is continuous.** The
derivative may be missing at countably many points. Integrability of `f` is
needed: an improper integral can converge without it. -/
theorem integralWithExceptions {F f : ℝ → E} {a b : ℝ} {exceptions : Set ℝ}
    (countable : exceptions.Countable) (continuous : ContinuousOn F (uIcc a b))
    (derivative : ∀ x ∈ Ioo (min a b) (max a b) \ exceptions, HasDerivAt F (f x) x)
    (integrable : IntervalIntegrable f volume a b) : ∫ x in a..b, f x = F b - F a :=
  integral_eq_of_hasDerivAt_off_countable F f countable continuous derivative integrable

/-- **Exceptional points where the antiderivative jumps** or has no value:
the one-sided limits at both ends of each piece give the integral. An
antiderivative such as `arctan (2 tan (x / 2))` has such jumps, where the
difference of its values at the ends would be wrong. -/
theorem integralWithJumps {F f : ℝ → E} {c : ℕ → ℝ} {n : ℕ} {right left : ℕ → E}
    (increasing : ∀ k < n, c k < c (k + 1))
    (derivative : ∀ k < n, ∀ x ∈ Ioo (c k) (c (k + 1)), HasDerivAt F (f x) x)
    (integrable : ∀ k < n, IntervalIntegrable f volume (c k) (c (k + 1)))
    (fromRight : ∀ k < n, Tendsto F (𝓝[>] c k) (𝓝 (right k)))
    (fromLeft : ∀ k < n, Tendsto F (𝓝[<] c (k + 1)) (𝓝 (left k))) :
    ∫ x in c 0..c n, f x = ∑ k ∈ Finset.range n, (left k - right k) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals integrable]
  apply Finset.sum_congr rfl
  intro k mem
  have hk := Finset.mem_range.mp mem
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (increasing k hk)
    (derivative k hk) (integrable k hk) (fromRight k hk) (fromLeft k hk)
end
end Verin.Certificates
