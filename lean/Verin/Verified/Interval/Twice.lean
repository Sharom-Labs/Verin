module
public import Verin.Verified.Interval.FarTanh
public import Verin.Verified.Interval.ComplexAtanh
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

abbrev Narrow (x : ℝ) (a : B) := Window (-1048546) 1048574 x a

theorem doubleD {a} (ha : Band (-1048546) 1048574 a) : dyadic.Dyadic.multiply_by_power_of_two a 1#i64
    ⦃ success (fun d => Band (-1048546) 1048575 d ∧ real d = 2*real a) ⦄ := by
  apply spec_mono (doubleInput (ha.mono (by decide) (by decide))); intro r h b e
  obtain ⟨hb,eb⟩ := h b e
  refine ⟨⟨hb.good,?_,?_⟩,eb⟩
  · obtain ⟨z,hz⟩ := ha.grid; exact ⟨2*z,by rw [eb,hz]; push_cast; ring⟩
  · rw [eb,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),show (1048575:ℤ) = 1+1048574 by decide,unit_add,
        show unit 1 = 2 by simp [unit]]; exact mul_lt_mul_of_pos_left ha.high (by norm_num)

theorem doubleWindow {x a} (ha : Narrow x a) : balls.scale a 1#i64 ⦃ success (Window (-1048576) 1048576 (2*x)) ⦄ := by
  simp only [balls.scale,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (doubleD ha.centre) with m hm
  take_ok (doubleD ha.spread) with r hr
  apply pack_ball hm.1 hr.1 (by rw [limit_eq]; decide)
  rw [hm.2,hr.2,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; exact mul_le_mul_of_nonneg_left ha.mem (by norm_num)

theorem doubleExp {x a} (ha : Narrow x a) (width : real a.radius ≤ 131072) :
    balls.scale a 1#i64 ⦃ success (InputBall (2*x)) ⦄ := by
  have bound : balls.scale a 1#i64 ⦃ success (fun b => real b.radius ≤ 1048576) ⦄ := by
    simp only [balls.scale,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
    take_ok (doubleD ha.centre) with m hm
    take_ok (doubleD ha.spread) with r hr
    have := limit_eq; have bd := hr.1.bd (by omega)
    have p : 0 ≤ real r := by rw [hr.2]; linarith [ha.rad.pos]
    have br : Band (-1048546) 19 r := ⟨hr.1.good,hr.1.grid,by rw [abs_of_nonneg p,hr.2]; norm_num [unit]; linarith⟩
    have hu : ball.bounds.upper r ⦃ success (fun b => real b ≤ 1048576) ⦄ := by
      unfold ball.bounds.upper
      take_ok (dyadic_round r bd.toCanonical bd.cap rp .TowardPositiveInfinity) with z hz
      obtain ⟨b,o⟩ := z; have h := (upward_band br p hz).high
      simp; norm_num [unit] at h; exact (le_abs_self _).trans h.le
    simp only [ball.Ball.new,dyadic.Dyadic.is_negative,negative_eq _ bd.mant,bind_ok,decide_eq_true_eq,
      mt (real_lt r).mpr (_root_.not_lt.mpr p),ite_false]
    take_ok hu with b hb; simp [hb]
  apply spec_mono (both (doubleWindow ha) bound); intro r h b e; exact ⟨(h b e).1,(h b e).2⟩
end Verin.Verified.Interval
