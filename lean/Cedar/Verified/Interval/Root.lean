module
public import Cedar.Verified.Interval.Origin
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open square_root

theorem twiceBall {a x} (ha : Holds x a) : balls.scale a 1#i64 ⦃ success (Holds (x*2)) ⦄ := by
  simpa only [show unit (1#i64:I64).val = 2 by change unit 1 = _; simp [unit]] using scale ha 1#i64

theorem rootInput {a x} (ha : Holds x a) : intervals.root_input a ⦃ success (fun _ => RootInput x a) ⦄ := by
  simp only [intervals.root_input,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (within_spec ha.mid 3145728#i64 (by decide) (by decide)) with u hm
  apply spec_mono (within_spec ha.rad.bd 3145728#i64 (by decide) (by decide)); intro r t v e
  exact ⟨ha,hm,t v e⟩

set_option maxHeartbeats 3000000 in
theorem principalRoot {z : ℂ} {a : complex.Complex} {run} (h : box z a)
    (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    square_root.square_root a p run ⦃ success (box (rootC z)) ⦄ := by
  unfold square_root.square_root
  take_ok (rootInput h.1) with ua ha; take_ok (rootInput h.2) with ub hb
  have re : FitsB z.re a.real := ha.mono (by decide) (by decide)
  have im : FitsB z.im a.imaginary := hb.mono (by decide) (by decide)
  have prod := rootProd z
  unfold intervals.is_real; apply spec_bind (zeroTest hb.toHolds); intro b eb; cases b
  case true =>
    have eq : z = (z.re : ℂ) := by exact Complex.ext rfl (eb rfl)
    exact eq.symm ▸ realRoot re p hp hr
  rw [ite_eq_right (by decide)]
  take_ok (pos re) with right eq; split
  · take_ok (modulusSpec ha.toHolds hb.toHolds p hp hr) with m hm
    take_ok (add_ball hm ha.toHolds p hp) with y hy
    take_ok (Box.half hy) with q hq
    take_ok (root_spec hq p hp run hr) with u hu; rw [← rootRe] at hu
    take_ok (twiceBall hu) with t ht
    take_ok (div_ball hb.toHolds ht p hp run hr) with v hv
    have h := hv.2; rw [div_eq_iff hv.1 |>.mpr (show z.im = (rootC z).im*((rootC z).re*2) by linarith)] at h
    simp [box,hu,h]
  take_ok (nonneg im) with up eu
  take_ok (neg im) with down ed
  cases up <;> simp only [ite_true,Bool.false_eq_true,ite_false]
  case false =>
    split
    · have n := ((interval _ _).mp hb.mem).2.trans_lt (ed.mp (by assumption))
      take_ok (modulusSpec ha.toHolds hb.toHolds p hp hr) with m hm
      take_ok (sub_ball hm ha.toHolds p hp) with y hy
      take_ok (Box.half hy) with q hq
      take_ok (root_spec hq p hp run hr) with u hu
      have e := rootNeg n; rw [show √((‖z‖-z.re)/2) = -(rootC z).im by linarith] at hu
      take_ok (twiceBall hu) with t ht
      apply spec_bind (negative_ball hb.toHolds); intro w hw
      take_ok (div_ball hw ht p hp run hr) with v hv
      apply spec_bind (negative_ball hu); intro o ho
      have h := hv.2; rw [div_eq_iff hv.1 |>.mpr (show -z.im = (rootC z).re*(-(rootC z).im*2) by linarith)] at h
      simp at ho; simp [box,ho,h]
    take_ok (nonneg re) with c ec; split
    · exact nearOrigin ha hb false (by simp) hr
    · simp
  have positive := (eu.mp rfl).trans ((interval _ _).mp hb.mem).1
  apply spec_bind (contains_zero _ ha.mid ha.rad); intro r _; split
  · apply spec_bind (contains_zero _ hb.mid hb.rad); intro i _; split
    · exact nearOrigin ha hb true (fun _ => positive) hr
    · take_ok (modulusSpec ha.toHolds hb.toHolds p hp hr) with m hm
      take_ok (sub_ball hm ha.toHolds p hp) with y hy
      take_ok (Box.half hy) with q hq
      take_ok (root_spec hq p hp run hr) with u hu; rw [← rootIm positive] at hu
      take_ok (twiceBall hu) with t ht
      take_ok (div_ball hb.toHolds ht p hp run hr) with v hv
      have h := hv.2; rw [div_eq_iff hv.1 |>.mpr (show z.im = (rootC z).re*((rootC z).im*2) by linarith)] at h
      simp [box,hu,h]
  · take_ok (modulusSpec ha.toHolds hb.toHolds p hp hr) with m hm
    take_ok (sub_ball hm ha.toHolds p hp) with y hy
    take_ok (Box.half hy) with q hq
    take_ok (root_spec hq p hp run hr) with u hu; rw [← rootIm positive] at hu
    take_ok (twiceBall hu) with t ht
    take_ok (div_ball hb.toHolds ht p hp run hr) with v hv
    have h := hv.2; rw [div_eq_iff hv.1 |>.mpr (show z.im = (rootC z).re*((rootC z).im*2) by linarith)] at h
    simp [box,hu,h]
end Cedar.Verified.Interval
