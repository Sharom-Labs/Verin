module
public import Verin.Verified.Interval.HyperBox
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

theorem tanhFar {z : ℂ} {n : Nat} (hn : 2 ≤ n) (hx : n ≤ z.re) :
    z.cosh ≠ 0 ∧ ‖z.sinh/z.cosh-1‖ ≤ unit (-(n:ℤ)) := by
  have p := unit_pos (-(n:ℤ))
  have l := exponentialGap hn hx
  have e : ‖Complex.exp (2*z)‖ = exp (2*z.re) := by simp [Complex.norm_exp]
  have b := norm_sub_norm_le (Complex.exp (2*z)) (-1)
  rw [sub_neg_eq_add,norm_neg,norm_one,e] at b
  have le : 2/unit (-(n:ℤ)) ≤ ‖Complex.exp (2*z)+1‖ := by linarith
  have pos := _root_.lt_of_lt_of_le (show 0 < 2/unit (-(n:ℤ)) by positivity) le
  have eq : 2*z.cosh*Complex.exp z = Complex.exp (2*z)+1 := by
    rw [Complex.two_cosh,Complex.exp_neg,two_mul z,Complex.exp_add,add_mul,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  have nz : z.cosh ≠ 0 := by intro h; rw [← eq,h] at pos; simp at pos
  refine ⟨nz,?_⟩
  rw [show z.sinh/z.cosh-1 = -2/(Complex.exp (2*z)+1) by
    rw [← eq]; have u := Complex.exp_ne_zero z; field_simp
    have f := Complex.two_sinh z; rw [Complex.exp_neg] at f
    have g := Complex.two_cosh z; rw [Complex.exp_neg] at g
    linear_combination Complex.exp z / 2 * f - Complex.exp z / 2 * g - inv_mul_cancel₀ u,
    norm_div,norm_neg,Complex.norm_ofNat,div_le_iff₀ pos,mul_comm]; exact (div_le_iff₀ p).mp le

theorem farBox {z : ℂ} {n : Nat} (hn : 2 ≤ n) (hx : n ≤ z.re) :
    z.cosh ≠ 0 ∧ |(z.sinh/z.cosh).re-1| ≤ unit (-(n:ℤ)) ∧ |(z.sinh/z.cosh).im| ≤ unit (-(n:ℤ)) := by
  obtain ⟨h,e⟩ := tanhFar hn hx
  exact ⟨h,by simpa using (Complex.abs_re_le_norm _).trans e,by simpa using (Complex.abs_im_le_norm _).trans e⟩

theorem farLeft {z : ℂ} {n : Nat} (hn : 2 ≤ n) (hx : n ≤ -z.re) :
    z.cosh ≠ 0 ∧ |(z.sinh/z.cosh).re-(-1)| ≤ unit (-(n:ℤ)) ∧ |(z.sinh/z.cosh).im| ≤ unit (-(n:ℤ)) := by
  obtain ⟨h,a,b⟩ := farBox (z := -z) hn hx
  simp only [Complex.cosh_neg,Complex.sinh_neg,neg_div,Complex.neg_re,Complex.neg_im,abs_neg] at h a b
  rw [show -(z.sinh/z.cosh).re-1 = -((z.sinh/z.cosh).re-(-1)) by ring,abs_neg] at a
  exact ⟨h,a,b⟩
end Verin.Verified.Interval
