module
public import Verin.Verified.Interval.Tiny
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

theorem nearZero {x a f run} (ha : FitsB x a) (hf : Tiny f) (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    near_zero.odd_near_zero a p run ⦃ success (fun v => ∀ b, v = some b → Holds (f x) b) ⦄ := by
  have := limit_eq; have g := guard
  unfold near_zero.odd_near_zero; take_ok (magnitude_spec ha (by omega)) with m hm
  simp only [Enclosure.is_zero (hm.1.bd (by omega)),bind_ok,decide_eq_true_eq]; split
  · rename_i z
    have eq : x = 0 := by
      have t := ha.mem; unfold contains at t
      exact abs_nonpos_iff.mp (by linarith [abs_sub_abs_le_abs_sub x (real a.midpoint),hm.2])
    simp [balls.zero,balls.exact,ball.Ball.from_dyadic,zero_def,eq,hf.origin,origin_input.toHolds]
  apply spec_bind (top_spec hm.1 (by decide) (by decide)); intro i hi
  obtain ⟨l,h,u⟩ := hi (by assumption); step as ⟨w,hw⟩
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro j hj
  step as ⟨k,hk⟩; step as ⟨n,hn⟩; split
  · simp
  have sm : unit i.val ≤ 1/2 := by
    rw [show (1:ℝ)/2 = unit (-1) by norm_num [unit]]; exact unit_mono.mpr (by scalar_tac)
  have le : |real a.midpoint|+real a.radius ≤ unit i.val := by rw [← hm.2]; exact (le_abs_self _).trans u.le
  simp only [ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  rw [← Aeneas.Std.bind_assoc]; apply spec_bind (cube ha.centre); rintro c ⟨bc,ec⟩
  rw [Enclosure.one_eq,bind_ok]; step as ⟨t,ht⟩
  apply spec_bind (powBand t (-8388608) 1048576 (by scalar_tac) (by scalar_tac)); rintro d ⟨bd,ed⟩
  take_ok (band_add (single_band.mono (by decide) le_rfl) bd (by omega)) with s hs
  rw [clone_eq,bind_ok]
  have e := hf.cube (x := real a.midpoint) (by linarith [ha.rad.pos])
  take_ok (new_ball _ _ ha.mid bc (e.trans ec)) with v hv
  have r := hf.bound ha.mem le sm
  have eq : real s = 1+2*(unit i.val)^2 := by
    rw [hs.2,one_val,ed,show t.val = i.val+i.val+1 by scalar_tac,unit_add,unit_add,show unit 1 = 2 by simp [unit]]; ring
  rw [← eq] at r
  take_ok (spread_spec hv ha.rad.bd (hs.1.bd (by omega)) hr r) with b hb; simp [hb]
end Verin.Verified.Interval
