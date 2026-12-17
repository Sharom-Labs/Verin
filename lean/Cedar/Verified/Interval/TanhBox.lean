module
public import Cedar.Verified.Interval.Twice
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open hyperbolic

set_option maxHeartbeats 1000000 in
theorem tanhBox {c t s k u v run} (env : Exp.Environment c t s run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : Narrow z.re a.real)
    (width : real a.real.radius ≤ 131072) (im : Narrow z.im a.imaginary) (p : U64) (hp : p.val+24 ≤ 1048576) :
    complex_tanh c t s k u v a p run ⦃ success (Encloses (Rules.tanhValue z)) ⦄ := by
  have := limit_eq; have g := guard
  simp only [complex_tanh,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  apply spec_bind (abs_band re.centre (by omega)); rintro d ⟨bd,ed⟩
  take_ok (band_sub bd re.spread (by omega)) with b hb
  apply spec_bind (threshold p (by omega)); rintro l ⟨bl,el⟩
  apply spec_bind (cmp_ge (hb.1.bd (by omega)) bl); rintro _ rfl
  simp only [decide_eq_true_eq]; split
  · rename_i le; rw [hb.2,ed,el] at le
    have ⟨lo,hi⟩ := (interval _ _).mp re.mem
    step as ⟨w,hw⟩; apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro j hj
    step as ⟨i,ei⟩; apply spec_bind (power_unit i); rintro r ⟨br,er⟩
    rw [show i.val = -↑(p.val+24 : Nat) by scalar_tac] at er
    simp only [dyadic.Dyadic.is_negative,negative_eq _ re.mid.mant,← real_lt,bind_ok,decide_eq_true_eq,Enclosure.one_eq,zero_def]
    split
    · rename_i h; rw [abs_of_neg h] at le
      obtain ⟨nz,rx,ry⟩ := farLeft (z := z) (n := p.val+24) (by omega) (by linarith)
      apply spec_bind (negate _ one_bd); rintro q ⟨bq,eq⟩
      take_ok (new_ball (x := (z.sinh/z.cosh).re) _ _ bq br.bd (by rw [eq,one_val,er]; exact rx)) with x hx
      take_ok (new_ball (x := (z.sinh/z.cosh).im) _ _ zero_bound br.bd (by simpa [er] using ry)) with y hy
      rw [spec_ok,success_ok]; exact ⟨_,Rules.tanhAt _ nz,hx,hy⟩
    rename_i h; rw [abs_of_nonneg (le_of_not_gt h)] at le
    obtain ⟨nz,rx,ry⟩ := farBox (z := z) (n := p.val+24) (by omega) (by linarith)
    rw [bind_ok]
    take_ok (new_ball (x := (z.sinh/z.cosh).re) _ _ one_bd br.bd (by rw [one_val,er]; exact rx)) with x hx
    take_ok (new_ball (x := (z.sinh/z.cosh).im) _ _ zero_bound br.bd (by simpa [er] using ry)) with y hy
    rw [spec_ok,success_ok]; exact ⟨_,Rules.tanhAt _ nz,hx,hy⟩
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  take_ok (doubleExp re width) with x hx
  take_ok (pair env hr hx w (by omega)) with r er; obtain ⟨l,q⟩ := r; simp only at er ⊢
  take_ok (doubleWindow im) with y hy
  take_ok (Trig.inclusion tr hr hy w) with j ej; obtain ⟨i,n⟩ := j; simp only at ej ⊢
  take_ok (add_ball er.2 ej.2 w sw) with h hh
  apply spec_bind (contains_zero _ hh.mid hh.rad); intro _ _; split
  · simp
  take_ok (div_ball er.1 hh w sw run hr) with m hm
  take_ok (div_ball ej.1 hh w sw run hr) with v hv
  obtain ⟨nz,fr,fi⟩ := tanhParts z hm.1
  rw [spec_ok,success_ok]; refine ⟨_,Rules.tanhAt _ nz,?_⟩; simp [box,fr,fi,hm.2,hv.2]
end Cedar.Verified.Interval
