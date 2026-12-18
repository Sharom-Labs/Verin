module
public import Verin.Verified.Interval.Near
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open hyperbolic

theorem cosh_small {t : ℝ} (ht : |t| ≤ 1/2) : cosh t ≤ 1+t^2 := by
  rw [Real.cosh_eq]; have a := abs_exp_sub_one_sub_id_le (x := t) (by linarith)
  have b := abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_neg]; linarith)
  linarith [abs_le.mp a,abs_le.mp b]

theorem tinySinh : Tiny sinh := by
  refine ⟨sinh_zero,fun t ht => ⟨_,hasDerivAt_sinh t,abs_le.mpr ?_⟩⟩
  constructor <;> linarith [one_le_cosh t,cosh_small ht,sq_nonneg t]

theorem oneBall : balls.one ⦃ Holds 1 ⦄ := by
  unfold balls.one balls.exact; rw [Enclosure.one_eq,bind_ok]; exact one_ball

theorem zeroTest {x a} (ha : Holds x a) : intervals.is_zero a ⦃ z => z = true → x = 0 ⦄ :=
  Exp.origin ha

theorem pair {c t s run} (env : Exp.Environment c t s run) (hr : ready (some run))
    {x a} (ha : InputBall x a) (p : U64) (hp : p.val ≤ 1048576) :
    sinh_cosh c t s a p run ⦃ success (fun z => Holds (sinh x) z.1 ∧ Holds (cosh x) z.2) ⦄ := by
  have := limit_eq; have g := guard
  simp only [sinh_cosh,ball.Ball.impl.midpoint,bind_ok]; step as ⟨i,hi⟩
  apply spec_bind (stepSize ha.centre (by decide) (by decide) p (by omega)); intro j hj
  step as ⟨w,hw⟩; have sw : w.val ≤ limit := by omega
  take_ok (Exp.inclusion env hr ha w) with u hu
  apply spec_bind oneBall; intro b hb
  take_ok (div_ball hb hu w sw run hr) with d hd
  take_ok (sub_ball hu hd.2 w sw) with l hl
  take_ok (Box.half hl) with r er
  take_ok (add_ball hu hd.2 w sw) with h eh
  take_ok (Box.half eh) with q eq
  simp [Real.sinh_eq,Real.cosh_eq,exp_neg,← one_div,er,eq]

theorem sinhReal {c t s run} (env : Exp.Environment c t s run) (hr : ready (some run))
    {x a} (ha : InputBall x a) (p : U64) (hp : p.val ≤ 1048576) :
    sinh_real c t s a p run ⦃ success (Holds (sinh x)) ⦄ := by
  have := limit_eq; unfold sinh_real
  take_ok (nearZero (ha.mono (by decide) (by decide)) tinySinh p (by omega) hr) with v hv
  cases v with
  | some b => simp [hv b rfl]
  | none => simp; take_ok (pair env hr ha p hp) with z hz; cases z; simp; exact hz.1

theorem coshReal {c t s run} (env : Exp.Environment c t s run) (hr : ready (some run))
    {x a} (ha : InputBall x a) (p : U64) (hp : p.val ≤ 1048576) :
    cosh_real c t s a p run ⦃ success (Holds (cosh x)) ⦄ := by
  have := limit_eq; have g := guard
  unfold cosh_real; apply spec_bind (zeroTest ha.toHolds); intro b hb; split
  · rw [hb (by assumption),cosh_zero]; apply spec_bind oneBall; intro v hv; simp [hv]
  step as ⟨w,hw⟩; have sw : w.val ≤ limit := by omega
  take_ok (Exp.inclusion env hr ha w) with u hu
  apply spec_bind oneBall; intro o ho
  take_ok (div_ball ho hu w sw run hr) with d hd
  take_ok (add_ball hu hd.2 w sw) with h eh
  rw [Real.cosh_eq,exp_neg,← one_div]; exact Box.half eh
end Verin.Verified.Interval
