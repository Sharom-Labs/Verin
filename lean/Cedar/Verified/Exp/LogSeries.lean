module
public import Cedar.Verified.Exp.Evaluate
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open Real Finset

noncomputable def logSum (n : Nat) := ∑ j ∈ range n, (1/3:ℝ)^(2*j+1)/(2*j+1)

theorem log_tail (w n : Nat) (h : w ≤ 3*n) :
    |(2:ℝ)^(w+1)*logSum n - 2^w * log 2| ≤ 1 := by
  have t := Real.sum_range_sub_log_div_le (x := 1/3) (by norm_num) n
  rw [show (1+(1/3:ℝ))/(1-1/3) = 2 by norm_num,abs_of_pos (by norm_num : (0:ℝ)<1/3),
      pow_succ,pow_mul,show 1-(1/3:ℝ)^2 = 8/9 by norm_num] at t
  have small : (2:ℝ)^w * ((1/3:ℝ)^2)^n ≤ 1 := by
    apply _root_.le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by positivity))
    rw [pow_mul,← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [show (2:ℝ)^(w+1)*logSum n - 2^w * log 2 = -(2^(w+1)*(1/2*log 2-logSum n)) by rw [pow_succ]; ring,
    abs_neg,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(w+1))]
  apply (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^(w+1))).trans
  rw [pow_succ]; linarith

def powerTerm (w j : Nat) := 2^(w+1) / 3^(2*j+1)

theorem log_step {w j a b : Nat} (h : |(a:ℝ) - 2^(w+1) * logSum j| ≤ j)
    (e : b = a + powerTerm w j / (2*j+1)) : |(b:ℝ)-2^(w+1)*logSum (j+1)| ≤ ↑(j+1:Nat) := by
  have f := floor_error (2^(w+1)) (3^(2*j+1)*(2*j+1)) (by positivity)
  push_cast at f
  rw [show (2:ℝ)^(w+1) / (3^(2*j+1)*(2*j+1)) = 2^(w+1)*((1/3)^(2*j+1)/(2*j+1)) by
    rw [div_pow,one_pow,← div_div,← mul_div_assoc,← mul_div_assoc,mul_one]] at f
  unfold logSum at *
  rw [e,powerTerm,Nat.div_div_eq_div_mul,sum_range_succ,mul_add ((2:ℝ)^(w+1)),Nat.cast_add,add_sub_add_comm,Nat.cast_add,Nat.cast_one]
  exact (abs_add_le _ _).trans (add_le_add h f)

theorem log_power (w j : Nat) : powerTerm w j / 9 = powerTerm w (j+1) := by
  unfold powerTerm; rw [Nat.div_div_eq_div_mul,show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add 3 (2*j+1) 2]; rfl

structure LogApprox (w : Nat) (err : ℝ) (z : Integer) : Prop where
  good : valid z
  pos : 0 ≤ value z
  close : |(value z:ℝ) - 2^w*log 2| ≤ err

theorem LogApprox.size {w err z} (h : LogApprox w err z) (le : err ≤ 3) : (value z).natAbs < 2^(w+3) := by
  have l : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have p := (abs_le.mp h.close).2
  have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := w)
  have lt : (value z:ℝ) < 2^(w+3) := by rw [pow_add]; nlinarith
  have eq : (value z:ℝ) = (value z).natAbs := by simp [abs_of_nonneg (by exact_mod_cast h.pos : (0:ℝ) ≤ value z)]
  rw [eq] at lt
  exact_mod_cast lt

theorem drop_guard {w n : Nat} {m : Integer} {err : ℝ} (h : LogApprox (w+n) err m)
    (r : room m) (e : U64) (he : e.val = n) : fixed.shift_right m e
    ⦃ z => LogApprox w (1+err/2^n) z ⦄ := by
  apply spec_mono (truncation m h.good r e); rintro z ⟨hz,ez⟩
  simp only [signed,decide_eq_true_eq,ite_eq_right (_root_.not_lt.mpr h.pos),he] at ez
  refine ⟨hz,by rw [ez]; positivity,?_⟩
  have t := h.close
  have f := floor_error (value m).natAbs (2^n) (by positivity)
  rw [ez]; simp only [Int.cast_natCast]; simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs] at f
  rw [abs_of_nonneg h.pos] at f
  apply (abs_sub_le _ _ _).trans; apply add_le_add f
  rw [show (value m:ℝ)/2^n - 2^w*log 2 = (value m-2^(w+n)*log 2)/2^n by rw [pow_add]; field_simp,
    abs_div,abs_of_pos (by positivity : (0:ℝ)<2^n)]
  gcongr
end Cedar.Verified.Exp
