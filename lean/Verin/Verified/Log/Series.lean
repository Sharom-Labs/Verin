module
public import Verin.Verified.Exp.Examples
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

open Finset

noncomputable def ratio (z : ℝ) := log ((1+z)/(1-z))
noncomputable def series (u : ℝ) (n : Nat) := ∑ j ∈ range n, u^(2*j+1)/(2*j+1)

theorem tail {u : ℝ} {w n b : Nat} (pos : 0 ≤ u) (small : u ≤ 1/4)
    (size : u*2^b ≤ 1) (stop : w+1 ≤ b*(2*n+1)) :
    |2^w * series u n - 2^w * (1/2 * ratio u)| ≤ 1 := by
  have t := Real.sum_range_sub_log_div_le (x := u) (by rw [abs_of_nonneg pos]; linarith) n
  rw [abs_of_nonneg pos] at t
  have h := pow_le_pow_left₀ (by positivity) size (2*n+1)
  rw [mul_pow,← pow_mul,one_pow] at h
  have d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) stop) (show 0 ≤ u^(2*n+1) by positivity)
  rw [pow_succ _ w] at d
  rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)]
  apply (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^w)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by nlinarith : 0 < 1-u^2)]; nlinarith

theorem next_power {w j a b q : Nat} {u : ℝ} (pos : 0 ≤ u) (small : u ≤ 1/4)
    (sq : |(q:ℝ) - 2^w * u^2| ≤ 1) (low : (q:ℝ) ≤ 2^w*u^2)
    (h : |(a:ℝ) - 2^w*u^(2*j+1)| ≤ 3) (e : b = a*q/2^w) :
    |(b:ℝ) - 2^w*u^(2*(j+1)+1)| ≤ 3 := by
  have f := floor_error (a*q) (2^w) (by positivity); push_cast at f
  have p : (0:ℝ)<2^w := by positivity
  have l : (q:ℝ)/2^w ≤ 1/4 := by rw [div_le_iff₀ p,mul_comm]; exact low.trans (mul_le_mul_of_nonneg_left (by nlinarith) p.le)
  have r := mul_le_mul h l (by positivity) (by norm_num)
  have t := mul_le_mul sq (pow_le_one₀ pos (by linarith) (n := 2*j+1)) (by positivity) (by norm_num)
  rw [e]; apply (abs_sub_le _ _ _).trans; apply (add_le_add f le_rfl).trans
  rw [show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add,
    show (a:ℝ)*q/2^w-2^w*(u^(2*j+1)*u^2) = (a-2^w*u^(2*j+1))*(q/2^w)+(q-2^w*u^2)*u^(2*j+1) by field_simp; ring]
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)/2^w),abs_of_nonneg (by positivity : 0 ≤ u^(2*j+1))]
  linarith

theorem next_sum {w j a b c : Nat} {u : ℝ}
    (h : |(a:ℝ)-2^w*series u j| ≤ 4*j) (p : |(c:ℝ)-2^w*u^(2*j+1)| ≤ 3)
    (e : b = a+c/(2*j+1)) : |(b:ℝ)-2^w*series u (j+1)| ≤ 4*↑(j+1:Nat) := by
  have f := floor_error c (2*j+1) (by omega); push_cast at f
  have t : |((c/(2*j+1):Nat):ℝ) - 2^w*(u^(2*j+1)/(2*j+1))| ≤ 4 := by
    apply (abs_sub_le _ _ _).trans; apply (add_le_add f le_rfl).trans
    rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*j+1)]
    linarith [div_le_self (abs_nonneg ((c:ℝ)-2^w*u^(2*j+1))) (by simp : (1:ℝ)≤2*j+1)]
  rw [e,Nat.cast_add,series,sum_range_succ,mul_add,add_sub_add_comm,Nat.cast_add,Nat.cast_one]
  apply (abs_add_le _ _).trans; unfold series at h; linarith

theorem signed_result {w n a : Nat} {z : ℝ} {neg : Bool}
    (h : |(a:ℝ)-2^w*series |z| n| ≤ 4*n)
    (t : |2^w*series |z| n-2^w*(1/2*ratio |z|)| ≤ 1) (b : neg = decide (z < 0)) :
    |(signed neg a:ℝ) + (signed neg a:ℝ) - 2^w*ratio z| ≤ 8*n+2 := by
  have e := abs_le.mp ((abs_sub_le _ _ _).trans (add_le_add h t))
  rw [cast_signed,b,abs_le]; unfold Enclosure.orient
  by_cases hz : z < 0
  · have r : ratio (-z) = -ratio z := by simp [ratio,← log_inv,sub_eq_add_neg]
    rw [abs_of_neg hz,r] at e; simp only [hz,decide_true,ite_true]; constructor <;> linarith
  · rw [abs_of_nonneg (le_of_not_gt hz)] at e; simp only [hz,decide_false,Bool.false_eq_true,ite_false]; constructor <;> linarith
end Verin.Verified.Log
