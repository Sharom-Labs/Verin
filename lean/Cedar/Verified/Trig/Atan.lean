module
public import Cedar.Verified.Log.Inclusion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

open Finset Filter Topology

noncomputable def term (u : ℝ) (j : Nat) := u^(2*j+1)/(2*j+1)
noncomputable def atanSum (u : ℝ) (n : Nat) := ∑ j ∈ range n, (-1)^j * term u j

theorem atan_tail (u : ℝ) (pos : 0 ≤ u) (small : u < 1) (n : Nat) :
    |atanSum u n - arctan u| ≤ u^(2*n+1) := by
  have series : Tendsto (atanSum u) atTop (𝓝 (arctan u)) := by
    have h := (Real.hasSum_arctan (x := u) (by simpa [Real.norm_eq_abs,abs_of_nonneg pos])).tendsto_sum_nat
    unfold atanSum; simpa [term,mul_div_assoc] using h
  have dec : Antitone (term u) := by
    intro a b ab; unfold term
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one pos small.le (by omega)
    · gcongr
  apply _root_.le_trans (b := term u n) _ (div_le_self (by positivity) (by simp))
  have step (j : Nat) : atanSum u (j+1) = atanSum u j + (-1)^j*term u j := sum_range_succ _ _
  have even (k : Nat) : atanSum u (2*k) ≤ arctan u := dec.alternating_series_le_tendsto series k
  have odd (k : Nat) : arctan u ≤ atanSum u (2*k+1) := dec.tendsto_le_alternating_series series k
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨k,hk⟩ := h; rw [← two_mul] at hk; subst n
    have up := odd k; rw [step] at up; simp at up
    rw [abs_of_nonpos (sub_nonpos.mpr (even k))]; linarith
  · obtain ⟨k,rfl⟩ := h
    have lo := even (k+1); rw [show 2*(k+1) = 2*k+1+1 by omega,step] at lo; rw [Odd.neg_one_pow (show Odd (2*k+1) from ⟨k,rfl⟩),neg_one_mul] at lo
    rw [abs_of_nonneg (sub_nonneg.mpr (odd k))]; linarith

theorem atan_stop {w k n : Nat} (large : 2 ≤ k) (stop : 2^w ≤ k^(2*n+1)) :
    |2^w*atanSum (k:ℝ)⁻¹ n - 2^w*arctan (k:ℝ)⁻¹| ≤ 1 := by
  have h : (1:ℝ) < k := by exact_mod_cast large
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^w)]
  apply (mul_le_mul_of_nonneg_left (atan_tail _ (by positivity) (inv_lt_one_of_one_lt₀ h) n)
    (by positivity : (0:ℝ) ≤ 2^w)).trans
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]; exact_mod_cast stop

def digit (w k j : Nat) := 2^w/k^(2*j+1)

theorem digit_next (w k j : Nat) : digit w k j / (k*k) = digit w k (j+1) := by
  unfold digit; rw [Nat.div_div_eq_div_mul,show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add _ (2*j+1) 2,_root_.pow_two]

theorem parity_sign (j a : Nat) : (signed (decide (j%2=1)) a:ℝ) = (-1)^j*a := by
  rcases Nat.even_or_odd j with h|h
  · simp [h.neg_one_pow,signed,Nat.even_iff.mp h]
  · simp [h.neg_one_pow,signed,Nat.odd_iff.mp h]

theorem atan_step {w k j : Nat} (pk : 0 < k) {a b : ℤ}
    (h : |(a:ℝ)-2^w*atanSum (k:ℝ)⁻¹ j| ≤ j)
    (e : b = a + signed (decide (j%2=1)) (digit w k j / (2*j+1))) :
    |(b:ℝ)-2^w*atanSum (k:ℝ)⁻¹ (j+1)| ≤ ↑(j+1:Nat) := by
  have f := floor_error (2^w) (k^(2*j+1)*(2*j+1)) (by positivity)
  push_cast at f
  rw [show (2:ℝ)^w/((k:ℝ)^(2*j+1)*(2*j+1)) = 2^w*term (k:ℝ)⁻¹ j by
    rw [term,inv_pow,← div_div,← mul_div_assoc]; simp only [div_eq_mul_inv]] at f
  unfold atanSum at *
  rw [e,Int.cast_add,parity_sign,digit,Nat.div_div_eq_div_mul,sum_range_succ,mul_add ((2:ℝ)^w),
    add_sub_add_comm,Nat.cast_add,Nat.cast_one,mul_left_comm (2^w:ℝ) ((-1)^j),← mul_sub]
  apply (abs_add_le _ _).trans; rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]; exact add_le_add h f
end Cedar.Verified.Trig
