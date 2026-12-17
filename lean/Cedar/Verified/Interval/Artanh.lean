module
public import Cedar.Verified.Interval.ArtanhRange
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic_tangent

set_option maxHeartbeats 1800000 in
theorem realPart {c t run} (env : Log.Environment c t run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (i : Bool) (h : Region i (real a.midpoint) (real a.radius))
    (p : U64) (hp : p.val ≤ 1048576) : real_part c t a i p run ⦃ success (Holds (part x)) ⦄ := by
  have := limit_eq; have ⟨l,u⟩ := (interval _ _).mp ha.mem
  have hm : EndD a.midpoint := ha.centre.mono le_rfl (by decide)
  have nz := (region h (x := real a.midpoint) (by simpa using ha.rad.pos)).1
  simp only [real_part,ball.Ball.impl.midpoint,ball.Ball.impl.radius,Enclosure.is_zero ha.rad.bd,
    bind_ok,decide_eq_true_eq,Enclosure.one_eq]; split
  · rw [show x = real a.midpoint by linarith]; exact partPoint env hr hm nz p hp
  have left := partOrder h le_rfl u l; have right := partOrder h l le_rfl u
  have sl {d : ℝ} := partSlope (d := d) h (x := x) ha.mem
  have low := (region h (x := real a.midpoint-real a.radius) (abs_le.mpr (by constructor <;> linarith))).1
  have high := (region h (x := real a.midpoint+real a.radius) (abs_le.mpr (by constructor <;> linarith))).1
  cases i <;> simp only [ite_true,Bool.false_eq_true,ite_false] at left right sl ⊢
  case false =>
    apply spec_bind (abs_band ha.centre (by omega)); rintro v ⟨bv,ev⟩
    take_ok (band_sub bv ha.spread (by omega)) with d hd
    rw [ev] at hd
    take_ok (band_sub hd.1 oneEnd (by omega)) with b hb
    take_ok (shift_dyadic _ ha.rad.bd 2#i64) with w hw
    apply spec_bind (cmp_ge (hb.1.bd (by omega)) hw.1); intro _ _; split
    · take_ok (band_add hd.1 oneEnd (by omega)) with q hq
      take_ok (prodDown (hb.1.bd (by omega)) (hq.1.bd (by omega)) hr) with z hz
      take_ok (partPoint env hr hm nz p hp) with y hy
      apply spreadOver hy ha.rad.bd hz.1 hr (by intro; contradiction); intro pc
      apply sl pc; apply hz.2.1.trans; rw [hb.2,hq.2,hd.2,one_val]; exact _root_.le_of_eq (by ring)
    take_ok (lower_spec ha (by omega)) with m em
    take_ok (partPoint env hr em.1 (by rw [em.2]; exact low) p hp) with y hy
    take_ok (upper_spec ha (by omega)) with n en
    take_ok (partPoint env hr en.1 (by rw [en.2]; exact high) p hp) with z hz
    rw [em.2] at hy; rw [en.2] at hz; exact hull_spec hz hy right left
  case true =>
    take_ok (magnitude_spec ha (by omega)) with d hd
    take_ok (band_sub oneEnd hd.1 (by omega)) with b hb
    take_ok (shift_dyadic _ ha.rad.bd 2#i64) with w hw
    apply spec_bind (cmp_ge (hb.1.bd (by omega)) hw.1); intro _ _; split
    · take_ok (band_add hd.1 oneEnd (by omega)) with q hq
      take_ok (prodDown (hb.1.bd (by omega)) (hq.1.bd (by omega)) hr) with z hz
      take_ok (partPoint env hr hm nz p hp) with y hy
      apply spreadOver hy ha.rad.bd hz.1 hr (by intro; contradiction); intro pc
      apply sl pc; apply hz.2.1.trans; rw [hb.2,hq.2,hd.2,one_val]; exact _root_.le_of_eq (by ring)
    take_ok (lower_spec ha (by omega)) with m em
    take_ok (partPoint env hr em.1 (by rw [em.2]; exact low) p hp) with y hy
    take_ok (upper_spec ha (by omega)) with n en
    take_ok (partPoint env hr en.1 (by rw [en.2]; exact high) p hp) with z hz
    rw [em.2] at hy; rw [en.2] at hz; exact hull_spec hy hz left right
end Cedar.Verified.Interval
