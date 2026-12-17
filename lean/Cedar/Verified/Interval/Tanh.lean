module
public import Cedar.Verified.Interval.Saturated
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open hyperbolic

theorem twelve : (do let i ← Integer.from_i64 12#i64; dyadic.Dyadic.from_integer i)
    ⦃ d => Bounded d ∧ real d = 12 ⦄ := by
  simp only [Integer.from_i64,Integer.small,bind_ok]; have := limit_eq
  apply spec_mono (from_integer _ (by trivial) (n := 4) (by omega) (by simp [value]))
  rintro d ⟨hd,pr,ed,_⟩; exact ⟨⟨hd,pr.mono (by omega)⟩,by simp [ed,value]⟩

theorem restore {m a} (ha : Holds (tanh |m|) a) :
    (if m < 0 then ball.Ball.negate a else ok a) ⦃ Holds (tanh m) ⦄ := by
  split
  · rename_i h; rw [abs_of_neg h,tanh_neg] at ha; simpa using negative_ball ha
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)] at ha; simp [ha]

set_option maxHeartbeats 1600000 in
theorem tanhReal {c t s run} (env : Exp.Environment c t s run) (hr : ready (some run))
    {x a} (ha : Window (-1048576) 1048575 x a) (p : U64) (hp : p.val ≤ 1048576) :
    tanh_real c t s a p run ⦃ success (Holds (tanh x)) ⦄ := by
  have := limit_eq; have g := guard
  have ⟨lo,hi⟩ := (interval _ _).mp ha.mem
  unfold tanh_real
  take_ok (nearZero (ha.mono (by decide) (by decide)) tinyTanh p (by omega) hr) with v hv
  cases v
  case some b => simp [hv b rfl]
  simp only [ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  apply spec_bind (threshold p hp); rintro l ⟨bl,el⟩
  apply spec_bind (abs_band ha.centre (by omega)); rintro d ⟨bd,ed⟩
  take_ok (band_sub bd ha.spread (by omega)) with b hb
  apply spec_bind (cmp_ge (hb.1.bd (by omega)) bl); rintro _ rfl
  simp only [dyadic.Dyadic.is_negative,negative_eq _ ha.mid.mant,← real_lt,bind_ok,decide_eq_true_eq]
  split
  · apply sat (m := real a.midpoint) p hp
    rename_i le; rw [hb.2,ed,el] at le
    split
    · rename_i n; rw [abs_of_neg n] at le; linarith
    · rename_i n; rw [abs_of_nonneg (le_of_not_gt n)] at le; linarith
  apply spec_bind (cmp_ge (bd.bd (by omega)) bl); rintro _ rfl
  simp only [decide_eq_true_eq]; split
  · rename_i le; rw [ed,el] at le
    have e : ↑(p.val+24 : Nat) ≤ if real a.midpoint < 0 then -real a.midpoint else real a.midpoint := by
      split <;> [rwa [abs_of_neg (by assumption)] at le; rwa [abs_of_nonneg (le_of_not_gt (by assumption))] at le]
    take_ok (sat p hp e) with q hq
    rw [Enclosure.one_eq,bind_ok]; exact spread_spec hq ha.rad.bd one_bd hr (by rw [one_val]; exact tanhLip ha.mem)
  step as ⟨i,ei⟩; apply spec_bind (stepSize ha.centre (by decide) (by decide) p (by omega)); intro j ej
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  take_ok (doubleInput bd) with m hm
  apply spec_bind (exactInput hm.1); intro y hy
  take_ok (Exp.inclusion env hr hy w) with u hu
  rw [hm.2,ed] at hu
  apply spec_bind oneBall; intro o ho
  take_ok (sub_ball hu ho w sw) with r er
  take_ok (add_ball hu ho w sw) with q eq
  take_ok (div_ball er eq w sw run hr) with z ez
  have hz := ez.2; rw [← tanhRatio] at hz
  apply spec_bind (restore hz); intro a' ha'
  rw [← Aeneas.Std.bind_assoc]; apply spec_bind (wide_test ha.rad); intro wide hw; cases wide
  case true =>
    simp only [ite_true,Enclosure.one_eq,bind_ok]; exact spread_spec ha' ha.rad.bd one_bd hr (by rw [one_val]; exact tanhLip ha.mem)
  simp only [Bool.false_eq_true,ite_false]
  take_ok (check_spec hu) with v hwu
  rw [← Aeneas.Std.bind_assoc]; apply spec_bind twelve; rintro k ⟨bk,ek⟩
  take_ok (lower_spec hwu (by omega)) with low hl
  take_ok (divUp bk (hl.1.bd (by omega)) hr) with bound hbound
  rw [Enclosure.one_eq,bind_ok]; apply spec_bind (cmp_lt hbound.1 one_bd); intro use _; split
  · rw [bind_ok]; apply spread_spec ha' ha.rad.bd hbound.1 hr
    apply tanhNarrow ha.mem (hw rfl); apply _root_.le_trans _ hbound.2.2
    rw [ek]; apply div_le_div_of_nonneg_left (by norm_num) hbound.2.1
    rw [hl.2]; exact ((interval _ _).mp hu.mem).1
  · rw [bind_ok]; exact spread_spec ha' ha.rad.bd one_bd hr (by rw [one_val]; exact tanhLip ha.mem)
end Cedar.Verified.Interval
