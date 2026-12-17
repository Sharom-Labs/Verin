module
public import Cedar.Verified.Interval.Arcs
public import Cedar.Rules.Hyperbolic
public import Cedar.Rules.InverseTrigonometric
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open Complex (I)

theorem asinCut {x : ℝ} (h : 1 ≤ x) : Rules.arcsin x = (π:ℂ)/2 - (arcosh x:ℂ)*I := by
  have p : 0 < x + √(x^2-1) := by linarith [sqrt_nonneg (x^2-1)]
  unfold Rules.arcsin
  rw [show (1:ℂ)-(x:ℂ)^2 = ((-(x^2-1):ℝ):ℂ) by push_cast; ring,
      Rules.squareRootNegativeReal _ (by nlinarith),show I*x+I*↑(√(x^2-1)) = (↑(x+√(x^2-1)):ℂ)*I by push_cast; ring,
      Complex.log_ofReal_mul p Complex.I_ne_zero,Complex.log_I,Real.arcosh]
  linear_combination -(π:ℂ)/2 * Complex.I_sq

theorem acoshPos {x : ℝ} (h : 1 ≤ x) : Rules.arcosh x = (arcosh x:ℂ) := by
  obtain ⟨r,er,pr⟩ := Rules.arcoshNonnegative x h
  have t := Rules.coshArcosh x; rw [er,Rules.coshReal,Complex.ofReal_inj] at t
  rw [er,← t,arcosh_cosh pr]

theorem acoshMid {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1) : Rules.arcosh x = (arccos x:ℂ)*I := by
  have h := Rules.arcoshCos (arccos x) (arccos_nonneg _) (arccos_le_pi _)
  rw [← Complex.ofReal_cos,cos_arccos lo hi] at h; exact h

theorem acoshCut {x : ℝ} (h : 1 ≤ x) : Rules.arcosh (-x) = (arcosh x:ℂ)+(π:ℂ)*I := by
  have p : 0 < x + √(x^2-1) := by linarith [sqrt_nonneg (x^2-1)]
  have eq : √(x^2-1) = √(x-1)*√(x+1) := by rw [← sqrt_mul (by linarith : 0 ≤ x-1)]; congr 1; ring
  unfold Rules.arcosh
  rw [show -(x:ℂ)+1 = ((-(x-1):ℝ):ℂ) by push_cast; ring,show -(x:ℂ)-1 = ((-(x+1):ℝ):ℂ) by push_cast; ring,
      Rules.squareRootNegativeReal _ (by linarith),Rules.squareRootNegativeReal _ (by linarith),
      show -(x:ℂ)+I*↑(√(x-1))*(I*↑(√(x+1))) = (↑(x+√(x^2-1)):ℂ)*(-1) by
        rw [eq]; push_cast; linear_combination (↑(√(x-1)):ℂ)*↑(√(x+1))*Complex.I_sq,
      Complex.log_ofReal_mul p (by norm_num),Complex.log_neg_one,Real.arcosh]

theorem reflect {x a} (h : FitsB x a) : ball.Ball.negate a
    ⦃ b => FitsB (-x) b ∧ real b.midpoint = -real a.midpoint ∧ b.radius = a.radius ⦄ := by
  unfold ball.Ball.negate; apply spec_bind (negate _ h.mid); rintro m ⟨hm,e⟩
  simp only [clone_eq,bind_ok,spec_ok]
  refine ⟨⟨⟨hm,h.rad,?_⟩,⟨hm.toCanonical,?_,?_⟩,h.spread⟩,e,trivial⟩
  · simp only [contains,e,neg_sub_neg,abs_sub_comm (real a.midpoint) x]; exact h.mem
  · obtain ⟨z,hz⟩ := h.centre.grid; exact ⟨-z,by rw [e,hz,Int.cast_neg,neg_mul]⟩
  · rw [e,abs_neg]; exact h.centre.high
end Cedar.Verified.Interval
