module
public import Verin.Verified.Exp.Length
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Exp
open Enclosure

open Finset Real

noncomputable def partialExp (u : ℝ) (n : Nat) := ∑ j ∈ range n, u^j / j.factorial

theorem tail_exp {u : ℝ} {n w b : Nat} (pos : 0 < n) (hu : |u| ≤ 1)
    (small : |u| * 2^b ≤ 1) (stop : 2^(w+1) ≤ 2^(b*n)*n.factorial) :
    |(2:ℝ)^w * partialExp u n - 2^w * exp u| ≤ 1 := by
  have a : (2:ℝ)^w * 2 ≤ 2^(b*n) * n.factorial := by exact_mod_cast (show 2^w*2 ≤ _ by rwa [← pow_succ])
  have c := pow_le_pow_left₀ (by positivity) small n
  rw [one_pow,mul_pow,← pow_mul] at c
  have d := mul_le_mul_of_nonneg_left a (show 0 ≤ |u|^n by positivity)
  have h : 2^w * |u|^n * 2 ≤ (n.factorial:ℝ) := by
    nlinarith only [d,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) n.factorial)]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w),abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (exp_bound hu pos) (by positivity : (0:ℝ)≤2^w)).trans
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast pos
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,Nat.cast_succ]
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left pn (show 0 ≤ (2:ℝ)^w*|u|^n by positivity)]

theorem floor_error (a b : Nat) (hb : 0 < b) : |((a/b:Nat):ℝ) - a/(b:ℝ)| ≤ 1 := by
  have h : ((a/b:Nat):ℝ) * b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
  have k : (a:ℝ) < (((a/b:Nat):ℝ)+1)*b := by exact_mod_cast Nat.lt_mul_div_succ a hb |>.trans_eq (Nat.mul_comm _ _)
  have p : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ p]; linarith
  · linarith [(le_div_iff₀ p).mpr h]

theorem term_step_general {a t w j : Nat} {u : ℝ} (hu : |u| ≤ 1)
    (first : j = 0 → |u| ≤ 1/2 ∨ (a:ℝ) = 2^w)
    (prev : |(a:ℝ) - 2^w * (|u|^j / j.factorial)| ≤ 2) {b : Nat} {s : Nat}
    (e : (t:ℝ)/2^s = |u|) (eb : b = a*t/2^s/(j+1)) :
    |(b:ℝ) - 2^w * (|u|^(j+1) / (j+1).factorial)| ≤ 2 := by
  rw [eb,Nat.div_div_eq_div_mul]
  have rnd := floor_error (a*t) (2^s*(j+1)) (by positivity)
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add rnd ?_).trans (by norm_num : (1:ℝ)+1 ≤ 2)
  push_cast; rw [Nat.factorial_succ,pow_succ]; push_cast
  have p : (0:ℝ) < j+1 := by positivity
  rw [show (a:ℝ)*t/(2^s*(j+1))-2^w*(|u|^j*|u|/((j+1)*j.factorial)) =
      (a-2^w*(|u|^j/j.factorial))*|u|/(j+1) by
        conv => lhs; lhs; rw [← div_div, mul_div_assoc,e]
        field_simp]
  rw [abs_div,abs_mul,abs_abs,abs_of_pos p,div_le_iff₀ p]
  by_cases z : j = 0
  · rcases first z with small|exactTerm
    · nlinarith [mul_le_mul prev small (abs_nonneg _) (by norm_num)]
    · simp [z,exactTerm]
  · have : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith [mul_le_mul prev hu (abs_nonneg _) (by norm_num)]

theorem term_step {a t w j : Nat} {u : ℝ} (hu : |u| ≤ 1/2)
    (prev : |(a:ℝ) - 2^w * (|u|^j / j.factorial)| ≤ 2) {b : Nat} {s : Nat}
    (e : (t:ℝ)/2^s = |u|) (eb : b = a*t/2^s/(j+1)) :
    |(b:ℝ) - 2^w * (|u|^(j+1) / (j+1).factorial)| ≤ 2 := by
  exact term_step_general (by linarith) (fun _ => .inl hu) prev e eb
end Verin.Verified.Exp
