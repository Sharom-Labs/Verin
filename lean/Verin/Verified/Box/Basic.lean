module
public import Verin.Verified.Exp.Examples
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Box
open Enclosure Exp Real

open complex

theorem half {x a} (h : Holds x a) : balls.scale a (-1)#i64 ⦃ success (Holds (x/2)) ⦄ := by
  simp only [balls.scale,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (shift_dyadic _ h.mid (-1)#i64) with m hm
  take_ok (shift_dyadic _ h.rad.bd (-1)#i64) with r hr
  apply new_ball _ _ hm.1 hr.1
  rw [hm.2.1,hr.2.1,show unit ((-1)#i64 : I64).val = 2⁻¹ by change unit (-1) = _; simp [unit],
    div_eq_mul_inv,← sub_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  exact mul_le_mul_of_nonneg_right h.mem (by norm_num)

theorem isReal {z a} (h : box z a) : a.is_real ⦃ b => b = true → z.im = 0 ⦄ := by
  exact origin h.2

theorem liftReal {x a} (h : Holds x a) : complex.Complex.impl.real a ⦃ box (x:ℂ) ⦄ := by
  simp only [complex.Complex.impl.real,balls.zero,balls.exact,zero_def,bind_ok]
  apply spec_bind (Enclosure.point zero zero_bound); intro b hb; simp [box,h,zero_val] at hb ⊢; exact hb

theorem hyp {c t s run} (env : Exp.Environment c t s run) (hr : ready (some run))
    {a x} (h : InputBall x a) (p : U64) (hp : p.val + 8 ≤ limit) :
    hyperbolic c t s a p run ⦃ success (fun r => Holds (cosh x) r.1 ∧ Holds (sinh x) r.2) ⦄ := by
  have := limit_eq
  unfold hyperbolic
  take_ok (Exp.inclusion env hr h p) with e he
  have o : balls.one ⦃ Holds 1 ⦄ := by unfold balls.one balls.exact; rw [Enclosure.one_eq,bind_ok]; exact one_ball
  apply spec_bind o; intro u hu; step as ⟨q,hq⟩
  take_ok (div_ball hu he q (by scalar_tac) run hr) with i hi
  rw [one_div,← exp_neg] at hi
  take_ok (add_ball he hi.2 p (by omega)) with b hb
  take_ok (half hb) with d hd
  take_ok (sub_ball he hi.2 p (by omega)) with f hf
  take_ok (half hf) with g hg
  simp [cosh_eq,sinh_eq,hd,hg]
end Verin.Verified.Box
