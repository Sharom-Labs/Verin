module
public import Verin.Verified.Box.Entire
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Box
open Enclosure Exp Real

theorem right {z : ℂ} (h : 0 < z.re) : z.arg = arctan (z.im/z.re) := by
  obtain ⟨l,u⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg,arctan_tan l u]

theorem upper {z : ℂ} (h : 0 < z.im) : z.arg = π/2-arctan (z.re/z.im) := by
  have u := Complex.arg_lt_pi_iff.mpr (Or.inr h.ne' : 0 ≤ z.re ∨ z.im ≠ 0)
  have l : 0 < z.arg := by
    refine _root_.lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) ?_
    intro e; have a := Complex.sin_arg z; rw [← e,sin_zero] at a
    exact (div_pos h (norm_pos_iff.mpr (ne_of_apply_ne Complex.im h.ne'))).ne a
  have t := arctan_tan (x := π/2-z.arg) (by linarith) (by linarith)
  rw [tan_pi_div_two_sub,Complex.tan_arg,inv_div] at t; linarith

theorem lower {z : ℂ} (h : z.im < 0) : z.arg = -(π/2)-arctan (z.re/z.im) := by
  have t := upper (z := -z) (by simpa)
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,Complex.neg_re,Complex.neg_im,neg_div_neg_eq] at t
  linarith

theorem cut {z : ℂ} (h : z.re < 0) (b : 0 ≤ z.im) : z.arg = π+arctan (z.im/z.re) := by
  rcases b.eq_or_lt with e|e
  · rw [Complex.arg_eq_pi_iff.mpr ⟨h,e.symm⟩,← e,zero_div,arctan_zero,add_zero]
  have t := right (z := -z) (by simpa)
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos e,Complex.neg_re,Complex.neg_im,neg_div_neg_eq] at t
  linarith

theorem circle {k u v run} (tr : Trig.Environment k u v run) (p : U64) (hp : p.val + 24 ≤ 1048576) :
    constants.pi_ball k p run ⦃ success (Holds π) ⦄ := by
  unfold constants.pi_ball balls.GUARD; step as ⟨w,hw⟩
  have h : w.val ≤ 1048576 := by scalar_tac
  take_ok (Trig.cached tr w (by omega)) with z hz
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro i hi
  step as ⟨j,hj⟩
  have ho : Log.Output π z constants.CONSTANT_ERROR w :=
    ⟨h,hz.good,(hz.size (by norm_num)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),by
      unfold constants.CONSTANT_ERROR; change _ ≤ ((3:Nat):ℝ); simpa using hz.close⟩
  apply spec_mono (Log.output_ball ho j (by omega)); intro r t b e; exact (t b e).toHolds

theorem semicircle {k u v run} (tr : Trig.Environment k u v run) (p : U64) (hp : p.val + 24 ≤ 1048576) :
    complex.half_pi k p run ⦃ success (Holds (π/2)) ⦄ := by
  unfold complex.half_pi; take_ok (circle tr p hp) with z hz; exact half hz
end Verin.Verified.Box
