module
public import Verin.Verified.Interval.Parts
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open point_angle

def Side (x y : ℝ) : Axis → Prop
  | .Right => 0 < x
  | .Above => x < 0 ∧ 0 ≤ y
  | .Below => x < 0 ∧ y < 0
  | .Vertical b => if b then 0 < y else y < 0

set_option linter.unusedTactic false in
set_option maxHeartbeats 1800000 in
theorem choose {a b x y} (ha : FitsB x a) (hb : FitsB y b) :
    point_angle.choose b a ⦃ success (Side x y) ⦄ := by
  have ⟨la,ua⟩ := (interval _ _).mp ha.mem; have ⟨lb,ub⟩ := (interval _ _).mp hb.mem
  simp only [point_angle.choose,ball.Ball.impl.midpoint,bind_ok]
  apply spec_bind (magnitude_abs _ ha.mid); rintro c ⟨hc,_⟩
  apply spec_bind (magnitude_abs _ hb.mid); rintro d ⟨hd,_⟩
  apply spec_bind (cmp_ge hc hd); intro w _
  take_ok (pos hb) with up hu
  take_ok (neg hb) with down hd'
  cases w <;> cases up <;> cases down <;> simp only [ite_true,Bool.false_eq_true,ite_false]
  all_goals try solve | simp [Side]; first | exact (hu.mp rfl).trans_le lb | exact ub.trans_lt (hd'.mp rfl)
  all_goals
    take_ok (pos ha) with r er
    split
    · simp [Side]; exact (er.mp (by assumption)).trans_le la
    take_ok (neg ha) with l el
    split
    · have xn := ua.trans_lt (el.mp (by assumption))
      take_ok (nonneg hb) with n en
      split
      · simp [Side,xn]; exact (en.mp (by assumption)).trans lb
      · simp [Side,xn] <;> first | exact ub.trans_lt (hd'.mp rfl) | exact (hu.mp rfl).trans_le lb
    · simp [Side] <;> first | exact ub.trans_lt (hd'.mp rfl) | exact (hu.mp rfl).trans_le lb

theorem below {z : ℂ} (h : z.re < 0) (b : z.im < 0) : z.arg = arctan (z.im/z.re)-π := by
  have t := Box.right (z := -z) (by simpa)
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg b,Complex.neg_re,Complex.neg_im,neg_div_neg_eq] at t
  linarith

theorem angle {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {z : ℂ} {a b} (aok : Holds z.re a) (bok : Holds z.im b) (p : U64) (hp : p.val+24 ≤ 1048576) :
    point_angle.point_angle k e s b a p run ⦃ success (Holds z.arg) ⦄ := by
  have lp : p.val ≤ limit := by rw [limit_eq]; omega
  obtain ⟨_,_,tr⟩ := env.pi
  unfold point_angle.point_angle
  take_ok (check_spec bok) with ub hb; take_ok (check_spec aok) with ua ha
  take_ok (choose ha hb) with side hs
  cases side with
  | Right =>
    rw [Box.right hs]; take_ok (div_ball hb.toHolds ha.toHolds p lp run hr) with d hd
    exact Atan.inclusion env hr hd.2 p
  | Above =>
    rw [Box.cut hs.1 hs.2]; take_ok (div_ball hb.toHolds ha.toHolds p lp run hr) with d hd
    take_ok (Atan.inclusion env hr hd.2 p) with y hy
    take_ok (Box.circle tr p hp) with q hq; exact add_ball hq hy p lp
  | Below =>
    rw [below hs.1 hs.2]; take_ok (div_ball hb.toHolds ha.toHolds p lp run hr) with d hd
    take_ok (Atan.inclusion env hr hd.2 p) with y hy
    take_ok (Box.circle tr p hp) with q hq; exact sub_ball hy hq p lp
  | Vertical u =>
    take_ok (Box.circle tr p hp) with q hq
    take_ok (Box.half hq) with l hl
    take_ok (div_ball ha.toHolds hb.toHolds p lp run hr) with d hd
    take_ok (Atan.inclusion env hr hd.2 p) with y hy
    cases u
    · rw [Box.lower hs]; simp; apply spec_bind (negative_ball hl); intro v hv; exact sub_ball hv hy p lp
    · rw [Box.upper hs]; simp; exact sub_ball hl hy p lp
end Verin.Verified.Interval
