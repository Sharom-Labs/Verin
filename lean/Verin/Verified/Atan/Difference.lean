module
public import Verin.Verified.Atan.Series
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Atan
open Enclosure Exp Real

theorem lip (a b : ℝ) : |arctan a-arctan b| ≤ |a-b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := arctan) (f' := fun x => 1/(1+x^2))
    (C := 1) (fun x _ => (hasDerivAt_arctan x).hasDerivWithinAt) (by
      intro x _; rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)]; simp; positivity)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa using h

noncomputable def offset (x j : ℝ) := (8*x-j)/(8+j*x)

theorem identity {x j : ℝ} (hx : 0 ≤ x) (hj : 0 ≤ j) :
    arctan x = arctan (j/8) + arctan (offset x j) := by
  have e := arctan_add (x := x) (y := -(j/8)) (by nlinarith)
  rw [arctan_neg,show (x + -(j/8))/(1-x * -(j/8)) = offset x j by
    unfold offset; rw [div_eq_div_iff (by nlinarith) (by positivity)]; ring] at e
  linarith

theorem nearest {X J : ℤ} {w : Nat} (pw : 8 ≤ w) (px : 0 ≤ X)
    (e : J = signed (decide (X*2^3+2^(w-1)<0)) ((X*2^3+2^(w-1)).natAbs/2^w)) :
    |8*((X:ℝ)/2^w)-J| ≤ 1/2 := by
  let a := X*2^3+2^(w-1)
  have pa : 0 ≤ a := by unfold a; positivity
  have eq : J = (a.natAbs/2^w:Nat) := by rw [e]; change signed (decide (a<0)) _ = _; simp only [signed,decide_eq_true_eq,ite_eq_right (_root_.not_lt.mpr pa)]; rfl
  have lo : (J:ℝ)*2^w ≤ a := by
    have c : (J:ℝ)*2^w ≤ a.natAbs := by rw [eq,Int.cast_natCast]; exact_mod_cast Nat.div_mul_le_self a.natAbs (2^w)
    rwa [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast pa : (0:ℝ) ≤ a)] at c
  have hi : (a:ℝ) ≤ 2^w*(J+1) := by
    have t := (Nat.lt_mul_div_succ a.natAbs (Nat.two_pow_pos w)).le
    have c : (a.natAbs:ℝ) ≤ 2^w*(J+1) := by rw [eq,Int.cast_natCast]; exact_mod_cast t
    rwa [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast pa : (0:ℝ) ≤ a)] at c
  have v : (a:ℝ) = X*8+2^w/2 := by
    unfold a; push_cast
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ w by omega),pow_succ]
    ring
  rw [v] at lo hi; rw [abs_le,← mul_div_assoc,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]; constructor <;> linarith

theorem offset_error {x j z : ℝ} {w : Nat} (pw : 8 ≤ w) (px : 0 ≤ x) (pj : 0 ≤ j)
    (near : |8*x-j| ≤ 1/2) (hz : |z-offset x j| * 2^w ≤ 1) :
    |z| ≤ 1/4 ∧ |arctan (j/8)+arctan z-arctan x| * 2^w ≤ 1 := by
  have b : (256:ℝ) ≤ 2^w := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) pw)
  have u : |offset x j| ≤ 1/16 := by
    rw [offset,abs_div,abs_of_pos (by positivity : 0 < 8+j*x),div_le_iff₀ (by positivity)]; nlinarith
  constructor
  · have := mul_le_mul_of_nonneg_left b (abs_nonneg (z-offset x j)); have h := abs_sub_le z (offset x j) 0; rw [sub_zero,sub_zero] at h; linarith
  rw [identity px pj,add_sub_add_left_eq_sub]; exact (mul_le_mul_of_nonneg_right (lip _ _) (by positivity)).trans hz
end Verin.Verified.Atan
