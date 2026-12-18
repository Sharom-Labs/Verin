module
public import Verin.Verified.Atan.Cache
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

open Trig Finset

theorem tail_alt {u : ℝ} {w n b : Nat} (pos : 0 ≤ u) (small : u ≤ 1/4)
    (size : u*2^b ≤ 1) (stop : w+1 ≤ b*(2*n+1)) :
    |2^w * atanSum u n - 2^w * arctan u| ≤ 1 := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)]
  apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show w ≤ b*(2*n+1) by omega))
    (atan_tail u pos (by linarith) n) (abs_nonneg _) (by positivity)).trans
  rw [pow_mul,mul_comm,← mul_pow]; exact pow_le_one₀ (by positivity) size

noncomputable def orientZ (neg : Bool) (a : ℤ) : ℝ := if neg then -(a:ℝ) else a

theorem next_alt {w j c : Nat} {a b : ℤ} {u : ℝ} {neg : Bool}
    (h : |orientZ neg a-2^w*atanSum u j| ≤ 4*j) (p : |(c:ℝ)-2^w*u^(2*j+1)| ≤ 3)
    (e : b = a+signed (decide (j%2=1) != neg) (c/(2*j+1))) :
    |orientZ neg b-2^w*atanSum u (j+1)| ≤ 4*↑(j+1:Nat) := by
  have f := floor_error c (2*j+1) (by omega); push_cast at f
  have t : |((c/(2*j+1):Nat):ℝ) - 2^w*Trig.term u j| ≤ 4 := by
    apply (abs_sub_le _ _ _).trans; apply (add_le_add f le_rfl).trans
    rw [Trig.term,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*j+1)]
    linarith [div_le_self (abs_nonneg ((c:ℝ)-2^w*u^(2*j+1))) (by simp : (1:ℝ)≤2*j+1)]
  have s : orientZ neg b = orientZ neg a + (-1)^j*↑(c/(2*j+1):Nat) := by
    rw [e,← parity_sign]; cases neg <;> by_cases q : j%2=1 <;> simp [orientZ,signed,q,add_comm]
  unfold atanSum at *
  rw [s,sum_range_succ,mul_add ((2:ℝ)^w),add_sub_add_comm,Nat.cast_add,Nat.cast_one,
    mul_left_comm (2^w:ℝ) ((-1)^j),← mul_sub]
  apply (abs_add_le _ _).trans; rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; linarith

theorem result_alt {w n : Nat} {a : ℤ} {z : ℝ} {neg : Bool}
    (h : |orientZ neg a-2^w*atanSum |z| n| ≤ 4*n)
    (t : |2^w*atanSum |z| n-2^w*arctan (|z|)| ≤ 1) (b : neg = decide (z < 0)) :
    |(a:ℝ) - 2^w*arctan z| ≤ 4*n+1 := by
  have e := (abs_sub_le _ _ _).trans (add_le_add h t)
  by_cases hz : z < 0
  · rw [abs_of_neg hz,arctan_neg,mul_neg] at e
    simp only [orientZ,b,hz,decide_true,ite_true,neg_sub_neg] at e; rwa [abs_sub_comm]
  · simpa [orientZ,b,hz,abs_of_nonneg (le_of_not_gt hz)] using e
end Verin.Verified.Atan
