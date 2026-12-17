module
public import Cedar.Verified.Exp.Output
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Exp
open Enclosure

open Real

theorem growth {x m r : ℝ} (hr : 0 ≤ r) (h : |x-m| ≤ r) (small : r ≤ 1/2) :
    |exp x-exp m| ≤ exp m * (r+r*r) := by
  have up := Real.exp_bound' hr (by linarith) (n := 2) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at up
  have le := exp_le_exp.mpr (abs_le.mp h).2
  have lo := add_one_le_exp (x-m)
  rw [show exp x-exp m = exp m*(exp (x-m)-1) by rw [exp_sub]; field_simp,
    abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [abs_le]; constructor <;> nlinarith [(abs_le.mp h).1]

theorem widen_spec {x y l u a d} (ha : Window l u x a) (hd : Band l u d)
    (cap : u+1-l ≤ limit) (h : |y-x| ≤ real d) : balls.widen a d ⦃ success (Holds y) ⦄ := by
  simp only [balls.widen,Enclosure.is_zero (hd.bd (by omega)),bind_ok,decide_eq_true_eq,
    ball.Ball.impl.radius,ball.Ball.impl.midpoint,clone_eq]
  split
  · rename_i z; rw [z,abs_nonpos_iff,sub_eq_zero] at h; rw [h]; simp [ha.toHolds]
  take_ok (band_add ha.spread hd (by omega)) with r hr
  apply new_ball _ _ ha.mid (hr.1.bd cap)
  rw [hr.2,add_comm]; exact (abs_sub_le _ _ _).trans (add_le_add h ha.mem)

theorem Window.mono {l u a x l' u'} (ha : Window l u x a) (hl : l' ≤ l) (hu : u ≤ u') :
    Window l' u' x a := ⟨ha.toHolds,ha.centre.mono hl hu,ha.spread.mono hl hu⟩

end Cedar.Verified.Exp
