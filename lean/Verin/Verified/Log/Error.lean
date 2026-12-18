module
public import Verin.Verified.Log.Evaluate
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Log
open Enclosure Exp Real

/-- Mean-value estimate, also used for the variation over the input ball. -/
theorem log_change {x y l : ℝ} (p : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    |log x-log y| ≤ |x-y|/l := by
  have px := p.trans_le hx; have py := p.trans_le hy
  have side (a b : ℝ) (ha : 0 < a) (hb : l ≤ b) : log a-log b ≤ |a-b|/l := by
    have pb := p.trans_le hb
    rw [← log_div ha.ne' pb.ne']
    apply (log_le_sub_one_of_pos (div_pos ha pb)).trans
    rw [div_sub_one pb.ne']; exact (div_le_div_of_nonneg_right (le_abs_self _) pb.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) p hb)
  rw [abs_le]; exact ⟨by rw [abs_sub_comm x y]; linarith [side y x py hx],side x y px hy⟩

theorem ratio_change {x y : ℝ} (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    |ratio x-ratio y| ≤ |x-y|/(3/4)+|x-y|/(3/4) := by
  rw [abs_le] at hx hy
  have a := log_change (x := 1+x) (y := 1+y) (by norm_num : (0:ℝ)<3/4) (by linarith) (by linarith)
  have b := log_change (x := 1-x) (y := 1-y) (by norm_num : (0:ℝ)<3/4) (by linarith) (by linarith)
  rw [add_sub_add_left_eq_sub] at a; rw [sub_sub_sub_cancel_left,abs_sub_comm y x] at b
  unfold ratio; rw [log_div (by linarith) (by linarith),log_div (by linarith) (by linarith),sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add a b)

noncomputable def transformValue (y : ℝ) := (y-1)/(y+1)

theorem transform_error {w : Nat} {x y z : ℝ} (hw : 8 ≤ w) (lo : 3/4 ≤ x) (hi : x ≤ 3/2)
    (ey : |y-x| *2^w ≤ 1) (ez : |z-transformValue y| *2^w ≤ 1) :
    |z| ≤ 1/4 ∧ |ratio z-log x| *2^w ≤ 5 := by
  have big : (256:ℝ) ≤ 2^w := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hw)
  have close (a : ℝ) (h : |a| *2^w ≤ 1) : |a| ≤ 1/256 := by nlinarith [abs_nonneg a]
  obtain ⟨a,b⟩ := abs_le.mp (close _ ey)
  have pos : 2/3 ≤ y := by linarith
  have den : 0 < y+1 := by linarith
  have u : |transformValue y| ≤ 6/25 := by
    rw [transformValue,abs_le,le_div_iff₀ den,div_le_iff₀ den]; constructor <;> linarith
  have v : |z| ≤ 1/4 := by linarith [abs_sub_abs_le_abs_sub z (transformValue y),close _ ez]
  have eq : ratio (transformValue y) = log y := by
    unfold ratio transformValue; congr 1; field_simp; ring
  have t := mul_le_mul_of_nonneg_right (ratio_change v (by linarith : |transformValue y| ≤ 1/4)) (show (0:ℝ) ≤ 2^w by positivity)
  rw [eq] at t
  refine ⟨v,?_⟩
  have c := mul_le_mul_of_nonneg_right (log_change (x := y) (y := x) (by norm_num : (0:ℝ)<2/3) pos (by linarith)) (show (0:ℝ) ≤ 2^w by positivity)
  linarith [mul_le_mul_of_nonneg_right (abs_sub_le (ratio z) (log y) (log x)) (show (0:ℝ) ≤ 2^w by positivity)]
end Verin.Verified.Log
