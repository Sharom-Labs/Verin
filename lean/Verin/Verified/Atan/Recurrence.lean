module
public import Verin.Verified.Atan.Euler
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

theorem step_term {x : ℝ} {p d j a b : Nat} (pd : 0 < d) (le : 2*p*p ≤ d)
    (hy : y x = (p:ℝ)*p/d) (w : Nat) (h : |(a:ℝ) - 2^w*term j x| ≤ 2)
    (e : b = a*(2*(j+1)*p*p)/((2*(j+1)+1)*d)) : |(b:ℝ) - 2^w*term (j+1) x| ≤ 2 := by
  let m := 2*(j+1)*p*p; let k := (2*(j+1)+1)*d
  have pk : 0 < k := by unfold k; positivity
  have lk : 2*m ≤ k := by unfold k m; nlinarith [Nat.mul_le_mul_left (2*(j+1)) le]
  have f := floor_error (a*m) k pk
  rw [← e,Nat.cast_mul] at f
  have t : term (j+1) x = term j x * (m/k:ℝ) := by
    unfold term m k; rw [coeff,pow_succ (y x) j]; set Y := y x ^ j; rw [hy]; push_cast; field_simp; ring
  rw [t,← mul_assoc]; apply (abs_sub_le _ _ _).trans; apply (add_le_add f le_rfl).trans
  rw [mul_div_assoc,← sub_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m/k)]
  have le' : (m/k:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]; exact_mod_cast lk
  linarith [mul_le_mul h le' (by positivity) (by norm_num)]

theorem step_sum {w j a b c : Nat} {x : ℝ}
    (h : |(a:ℝ)-2^w*partialSum j x| ≤ 2*j) (p : |(c:ℝ)-2^w*term j x| ≤ 2)
    (e : b = a+c) : |(b:ℝ)-2^w*partialSum (j+1) x| ≤ 2*↑(j+1:Nat) := by
  unfold partialSum at *
  rw [e,Nat.cast_add,Finset.sum_range_succ,mul_add,add_sub_add_comm,Nat.cast_add,Nat.cast_one]
  exact (abs_add_le _ _).trans (by linarith)

theorem initial {p q : Nat} (hq : 0 < q) (w : Nat) :
    |((p*q*2^w/(p*p+q*q):Nat):ℝ)-2^w*term 0 (p/q)| ≤ 2 ∧ y (p/q) = (p:ℝ)*p/(p*p+q*q) := by
  have f := floor_error (p*q*2^w) (p*p+q*q) (by positivity); push_cast at f
  constructor
  · apply _root_.le_trans _ (f.trans (by norm_num : (1:ℝ) ≤ 2)); apply _root_.le_of_eq; congr 2
    simp [term,coeff]; field_simp; ring
  · unfold y; field_simp; ring

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (lx : x ≤ 1) {w n b : Nat} (le : w ≤ b*n)
    (hy : y x*2^b ≤ 1) : |2^w*partialSum n x-2^w*arctan x| ≤ 1 := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)]
  apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) (tail hx lx n) (abs_nonneg _) (by positivity)).trans
  rw [pow_mul,mul_comm,← mul_pow]; exact pow_le_one₀ (by unfold y; positivity) hy
end Verin.Verified.Atan
