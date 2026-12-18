module
public import Verin.Verified.Trig.Pi
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Trig
open Enclosure Exp Real

open Complex Finset

noncomputable def polynomial (x : ℝ) (n : Nat) : ℂ := ∑ j ∈ range n, (x*I)^j / j.factorial

theorem trig_tail {x : ℝ} {n w b : Nat} (pos : 0 < n) (hx : |x| ≤ 1)
    (small : |x| * 2^b ≤ 1) (stop : 2^(w+1) ≤ 2^(b*n)*n.factorial) :
    |2^w*(polynomial x n).im - 2^w*Real.sin x| ≤ 1 ∧
    |2^w*(polynomial x n).re - 2^w*Real.cos x| ≤ 1 := by
  have a : (2:ℝ)^w * 2 ≤ 2^(b*n) * n.factorial := by exact_mod_cast (show 2^w*2 ≤ _ by rwa [← pow_succ])
  have c := pow_le_pow_left₀ (by positivity) small n
  rw [one_pow,mul_pow,← pow_mul] at c
  have d := mul_le_mul_of_nonneg_left a (show 0 ≤ |x|^n by positivity)
  have h : 2^w * |x|^n * 2 ≤ (n.factorial:ℝ) := by
    nlinarith only [d,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) n.factorial)]
  have norm : ‖(x:ℂ)*I‖ = |x| := by simp
  have tail := Complex.exp_bound (x := (x:ℂ)*I) (norm.trans_le hx) pos
  rw [norm] at tail
  have bound : 2^w*‖Complex.exp (x*I)-polynomial x n‖ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left tail (by positivity : (0:ℝ) ≤ 2^w)).trans
    have pn : 1 ≤ (n:ℝ) := by exact_mod_cast pos
    rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left pn (show 0 ≤ (2:ℝ)^w*|x|^n by positivity)]
  constructor <;> rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)]
  · apply _root_.le_trans _ bound; apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using Complex.abs_im_le_norm (Complex.exp (x*I)-polynomial x n)
  · apply _root_.le_trans _ bound; apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using Complex.abs_re_le_norm (Complex.exp (x*I)-polynomial x n)

noncomputable def coefficient (x : ℝ) (k : Nat) := (-1)^(k/2)*x^k/k.factorial

theorem poly_next (x : ℝ) (k : Nat) : polynomial x (k+1) = polynomial x k +
    if k%2 = 1 then (coefficient x k:ℂ)*I else (coefficient x k:ℂ) := by
  unfold polynomial; rw [sum_range_succ,mul_pow]; congr 1
  have e : I^k = (-1:ℂ)^(k/2)*I^(k%2) := by
    conv => lhs; rw [show k = 2*(k/2)+k%2 by omega,pow_add,pow_mul,I_sq]
  rw [e]; split
  · rename_i h; simp only [h,pow_one,coefficient]; push_cast; ring
  · rw [show k%2 = 0 by omega,pow_zero,mul_one]; unfold coefficient; push_cast; ring

theorem flip_sign {x : ℝ} {k w a : Nat} {b : Bool}
    (h : |(a:ℝ)-2^w*(|x|^k/k.factorial)| ≤ 2)
    (hb : b = (decide (k/2%2=1) != (decide (x < 0) && decide (k%2=1)))) :
    |(signed b a:ℝ)-2^w*coefficient x k| ≤ 2 := by
  let neg := decide (x < 0) && decide (k%2=1)
  have e := sign_term x k w a (decide (x < 0)) neg rfl rfl h
  have eq : (signed b a:ℝ) = (-1)^(k/2)*(signed neg a:ℝ) := by
    change b = (decide (k/2%2=1) != neg) at hb
    rw [hb,← show (signed (decide (k/2%2=1)) 1:ℝ) = (-1)^(k/2) by simpa using parity_sign (k/2) 1]
    cases neg <;> cases decide (k/2%2=1) <;> simp [signed]
  rw [eq,coefficient,mul_div_assoc,mul_left_comm (2^w:ℝ),← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact e
end Verin.Verified.Trig
