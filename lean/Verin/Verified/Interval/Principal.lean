module
public import Verin.Verified.Interval.Kahan
@[expose] public section
namespace Verin.Verified.Interval
open Real
open Complex (I)
open scoped ComplexConjugate

noncomputable def principal (z : ℂ) := z ^ (1/2:ℂ)

theorem branch (z : ℂ) : 0 ≤ (principal z).re ∧ ((principal z).re = 0 → 0 ≤ (principal z).im) := by
  refine ⟨Rules.squareRootRe _,fun h => ?_⟩
  have t := congrArg Complex.im (show principal z ^ 2 = z from Rules.squareRootSquared _)
  rw [sq,Complex.mul_im,h] at t
  rw [principal,one_div,Complex.cpow_inv_two_im_eq_sqrt (by linarith : 0 ≤ z.im)]; positivity

theorem principalUnique {z u : ℂ} (sq : u^2 = z) (h : 0 ≤ u.re) (cut : u.re = 0 → 0 ≤ u.im) : u = principal z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans (Rules.squareRootSquared z).symm) with e|e
  · exact e
  change u = -principal z at e
  rw [e,Complex.neg_re] at h; have b := branch z
  have r : (principal z).re = 0 := by linarith [b.1]
  rw [e,Complex.neg_re,Complex.neg_im] at cut
  apply Complex.ext <;> rw [e] <;> simp [r]; linarith [cut (by simp [r]),b.2 r]

theorem complementProduct (z : ℂ) : principal (1-z) * principal (1+z) = principal (1-z^2) := by
  set s := principal (1-z); set t := principal (1+z)
  have a : s^2 = 1-z := Rules.squareRootSquared _
  have b : t^2 = 1+z := Rules.squareRootSquared _
  have eq : s.re*s.im + t.re*t.im = 0 := by
    have h := congrArg Complex.im (show s^2+t^2 = 2 by rw [a,b]; ring)
    simp [sq] at h; linarith
  have hs := branch (1-z); have ht := branch (1+z)
  change 0 ≤ s.re ∧ (s.re = 0 → 0 ≤ s.im) at hs
  change 0 ≤ t.re ∧ (t.re = 0 → 0 ≤ t.im) at ht
  have nz : s.re ≠ 0 ∨ t.re ≠ 0 := by
    have h := congrArg Complex.re (show s^2+t^2 = 2 by rw [a,b]; ring)
    simp [sq] at h; by_contra! k; rw [k.1,k.2] at h; nlinarith [sq_nonneg s.im,sq_nonneg t.im]
  have le : s.im*t.im ≤ 0 := by
    rcases nz with n|n
    · apply nonpos_of_mul_nonpos_right _ (hs.1.lt_of_ne n.symm)
      nlinarith [mul_nonneg ht.1 (sq_nonneg t.im),congrArg (· * t.im) eq]
    · apply nonpos_of_mul_nonpos_right _ (ht.1.lt_of_ne n.symm)
      nlinarith [mul_nonneg hs.1 (sq_nonneg s.im),congrArg (· * s.im) eq]
  apply principalUnique
  · rw [mul_pow,a,b]; ring
  · rw [Complex.mul_re]; exact sub_nonneg.mpr (le.trans (mul_nonneg hs.1 ht.1))
  intro r; rw [Complex.mul_re] at r; rw [Complex.mul_im]
  rcases mul_eq_zero.mp (show s.re*t.re = 0 by linarith [mul_nonneg hs.1 ht.1]) with e|e
  · rw [e,zero_mul,zero_add]; exact mul_nonneg (hs.2 e) ht.1
  · rw [e,mul_zero,add_zero]; exact mul_nonneg hs.1 (ht.2 e)

theorem asinAxis (z : ℂ) :
    (Rules.arcsin z).re = Complex.arg ⟨(principal (1-z^2)).re,z.re⟩ ∧
    (Rules.arcsin z).im = -log ‖I*z+principal (1-z^2)‖ := by
  set s := principal (1-z^2)
  have eq : (I*z+s)*(s-I*z) = 1 := by
    have h : s^2 = 1-z^2 := Rules.squareRootSquared _
    linear_combination h - z^2 * Complex.I_sq
  have h := ray (r := 1) (by simpa using eq : (I*z+s)*(s-I*z) = ↑(1:ℝ)) zero_lt_one
  have e : I*z+s+conj (s-I*z) = (↑(2:ℝ):ℂ)*(⟨s.re,z.re⟩ : ℂ) := by apply Complex.ext <;> simp <;> ring
  rw [e,Complex.arg_real_mul _ (by norm_num : (0:ℝ) < 2)] at h
  change (-(I)*(I*z+s).log).re = _ ∧ (-(I)*(I*z+s).log).im = _
  simpa [Complex.log_im,Complex.log_re] using h.2.2.symm
end Verin.Verified.Interval
