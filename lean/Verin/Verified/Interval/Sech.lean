module
public import Verin.Verified.Interval.Hyperbolic
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

theorem expDouble (x : ℝ) : exp (2*x) = exp x^2 := by rw [two_mul,exp_add,sq]

theorem tanhDerivative (x : ℝ) : HasDerivAt tanh (1/cosh x^2) x := by
  have d := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  simpa only [← sq,cosh_sq_sub_sinh_sq,show sinh / cosh = tanh by funext t; exact tanh_eq_sinh_div_cosh t |>.symm] using d

theorem sechBound (x : ℝ) : |1/cosh x^2| ≤ 1 := by
  rw [abs_of_pos (by positivity),div_le_one (by positivity)]; nlinarith [one_le_cosh x]

theorem tinyTanh : Tiny tanh := by
  refine ⟨tanh_zero,fun x hx => ⟨_,tanhDerivative x,abs_le.mpr ?_⟩⟩
  have h := cosh_small hx; have p := one_le_cosh x
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    have a := mul_self_le_mul_self (cosh_pos x).le h
    nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ - (2*x^2) + 1 by nlinarith [abs_le.mp hx]),sq_nonneg (x^2),pow_nonneg (sq_nonneg x) 3]
  · linarith [le_abs_self (1/cosh x^2),sechBound x,sq_nonneg x]

theorem tanhLip {x m r : ℝ} (mem : |x-m| ≤ r) : |tanh x-tanh m| ≤ r*1 :=
  slope (g := fun t => 1/cosh t^2) mem zero_le_one (fun t _ => ⟨tanhDerivative t,sechBound t⟩)

theorem tanhNarrow {x m r s : ℝ} (mem : |x-m| ≤ r) (small : r ≤ 1/2)
    (bound : 12/exp (2*|m|) ≤ s) : |tanh x-tanh m| ≤ r*s := by
  apply slope (g := fun t => 1/cosh t^2) mem (_root_.le_trans (by positivity) bound)
  intro t ht; refine ⟨tanhDerivative t,?_⟩
  rw [abs_of_pos (by positivity)]; apply _root_.le_trans _ bound
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have e : exp (2*|m|) ≤ exp (2*|t|+1) := by
    rw [exp_le_exp]; linarith [abs_sub_abs_le_abs_sub m t,abs_sub_comm t m]
  rw [exp_add,expDouble |t|] at e
  have q : exp |t| ≤ 2*cosh t := by
    rw [← cosh_abs,Real.cosh_eq]; linarith [exp_pos (-|t|)]
  have b := mul_self_le_mul_self (exp_pos _).le q
  nlinarith [mul_le_mul_of_nonneg_left (show exp 1 ≤ 3 by linarith [abs_le.mp (abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))]) (sq_nonneg (exp |t|))]

theorem tanhRatio (x : ℝ) : tanh x = (exp (2*x)-1)/(exp (2*x)+1) := by
  rw [Real.tanh_eq,expDouble,exp_neg]; have h := exp_pos x
  field_simp

theorem exponentialGap {x : ℝ} {n : Nat} (hn : 2 ≤ n) (hx : n ≤ x) :
    2/unit (-(n:ℤ)) + 1 ≤ exp (2*x) := by
  have h : 4 ≤ (2:ℝ)^n := by exact (show (4:ℝ) = 2^2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hn)
  have b : (2:ℝ)^n ≤ exp x := by
    apply _root_.le_trans (pow_le_pow_left₀ (by norm_num) (show 2 ≤ exp 1 by linarith [add_one_le_exp (1:ℝ)]) n)
    rw [← exp_nat_mul,exp_le_exp]; simpa
  rw [show unit (-(n:ℤ)) = ((2:ℝ)^n)⁻¹ by simp [unit],div_inv_eq_mul,expDouble]; nlinarith

theorem saturatedError {x : ℝ} {n : Nat} (hn : 2 ≤ n) (hx : n ≤ x) :
    1-unit (-(n:ℤ)) ≤ tanh x := by
  have h := exponentialGap hn hx; have b := le_sub_iff_add_le.mpr h
  rw [tanhRatio,le_div_iff₀ (by positivity)]
  have u := unit_pos (-(n:ℤ)); nlinarith [(div_le_iff₀ u).mp b]
end Verin.Verified.Interval
