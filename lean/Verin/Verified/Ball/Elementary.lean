module
public import Verin.Verified.Ball.Verdict
public import Verin.Extracted.Elementary.Model
public import Mathlib.Basic.Complex.Basic
@[expose] public section
open Aeneas Std Result WP verin_arithmetic verin_elementary_functions.enclosure
namespace Verin.Verified.Enclosure

def box (z : ℂ) (b : complex.Complex) := Holds z.re b.real ∧ Holds z.im b.imaginary

/-- Unlike an implication on successes, the constant always succeeds. -/
theorem imaginary_unit (E : Type) (precision : U64) (run : Exec) :
    complex.constant_imaginary_unit E precision run
    ⦃ r => ∃ b, r = .Ok b ∧ box Complex.I b ⦄ := by
  simp only [complex.constant_imaginary_unit,balls.zero,balls.one,balls.exact,zero_def,one_eq,bind_ok]
  apply spec_bind (point zero zero_bound); intro a ha
  apply spec_bind one_ball; intro b hb
  rw [zero_val] at ha; simp [box,ha,hb]

/-- An actual non-singleton input, including both endpoints. -/
theorem unit_interval (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) : Holds x ⟨one,one⟩ := by
  refine ⟨one_bd,⟨one_bd.toCanonical,?_,by simp⟩,?_⟩
  · change (1:Nat) < 2^30; decide
  · rw [interval]; norm_num; exact hx

theorem exact_one (m : dyadic.rounding.Rounding) :
    dyadic.Dyadic.round one 1#u64 m = ok (.Ok (one,.eq)) ∧ Rounded 1 1 m (one,.eq) := by
  refine ⟨?_,rounded_exact one_bd.toCanonical (by change 1 < 2^1; decide) one_val m⟩
  have h := length _ one_bd.mant one_bd.cap
  cases e : integer.Integer.bit_length one.mantissa <;> simp [e] at h
  rename_i b
  have le : b.val ≤ 1 := by
    by_contra! gt
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b.val by omega)
    have t : 2^b.val ≤ 3 := h.2; omega
  simp [dyadic.Dyadic.round,e,le]
end Verin.Verified.Enclosure
