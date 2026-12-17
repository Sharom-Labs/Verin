module
public import Cedar.Verified.Trig.Series
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real

theorem size_bound {x : Integer} {w b : Nat} (fit : (value x).natAbs < 2^b) (le : b ≤ w) :
    |reduced x w| * 2^(w-b) ≤ 1 := by
  have ub : |(value x:ℝ)| < 2^b := by exact_mod_cast (show |value x| < (2:ℤ)^b by rw [← Int.natCast_natAbs]; exact_mod_cast fit)
  rw [reduced,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^w),div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right ub.le (by positivity : (0:ℝ) ≤ 2^(w-b))).trans
  rw [← pow_add,Nat.add_sub_of_le le]

theorem evaluate (x : Integer) (hx : valid x) (rx : room x) (w : U64) (hw : w.val ≤ limit) (b : U64)
    (hb : fixed.bits x = ok b) (fit : (value x).natAbs < 2^b.val) (le : b.val ≤ w.val)
    (run : Exec) (hr : ready (some run)) : trigonometric.evaluate x w run
    ⦃ success (fun z => Pair (reduced x w.val) w.val z.1 z.2.1 z.2.2) ⦄ := by
  have lim := limit_eq
  have u := size_bound fit le
  have h : |reduced x w.val| ≤ 1 := by
    apply _root_.le_trans _ u; exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
  unfold trigonometric.evaluate; rw [hb,bind_ok]
  step as ⟨d,hd⟩; step as ⟨i,hi⟩
  apply spec_bind (terms_general d i (by omega) (by omega) (by omega)); rintro n ⟨pn,sn,_,stop⟩
  rw [hi,hd] at stop; obtain ⟨ts,tc⟩ := trig_tail pn h u stop
  apply spec_bind (Exp.width w (by omega)); intro m hm
  take_ok (from_int x hx rx m) with arg ha
  rw [negative_eq _ hx,bind_ok]
  apply spec_bind (Exp.pow_two w (by omega)); rintro one ⟨ho,ro,eo⟩
  take_ok (from_int one ho ro m) with a h₀
  have ea := h₀.2; rw [eo,Int.natAbs_pow] at ea
  apply spec_bind (init m); rintro z ⟨hz,ez⟩
  mut_ok (Exp.accumulate z a false hz h₀.1) with r hrs
  apply Trig.series_spec arg a r _ w n run hr hw pn (by omega) h (ha.1.trans hm) (h₀.1.trans ha.1.symm)
    (by rw [ha.1]; exact hrs.1) ea (by rw [hrs.2,ez]; simp [signed]) _ _ ts tc
  · simp [reduced,div_lt_iff₀ (by positivity : (0:ℝ)<2^w.val)]
  · simp [ha.2,reduced,abs_div]
end Cedar.Verified.Trig
