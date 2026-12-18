module
public import Verin.Verified.Interval.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic
abbrev EndD (d : D) := Band (-4194304) 4194305 d

theorem oneEnd : EndD one := single_band.mono (by decide) (by decide)

theorem arcoshPoint {c t run} (env : Log.Environment c t run) (hr : ready (some run)) {m} (hm : EndD m)
    (p : U64) (hp : p.val ≤ 1048576) : arcosh_point c t m p run ⦃ success (Holds (arcosh (real m))) ⦄ := by
  have := limit_eq; have g := guard
  simp only [arcosh_point,Enclosure.one_eq,bind_ok,balls.exact,clone_eq]
  take_ok (band_sub hm oneEnd (by omega)) with d hd
  step as ⟨i,ei⟩; apply spec_bind (stepSize hd.1 (by decide) (by decide) p (by omega)); intro j ej
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind (point _ (hm.bd (by omega))); intro b hb
  apply spec_bind (point _ (hd.1.bd (by omega))); intro e he
  apply spec_bind oneBall; intro o ho
  take_ok (add_ball ho hb w sw) with q eq
  take_ok (mul_ball he eq w sw run hr) with a ha
  rw [hd.2,one_val,show (real m-1)*(1+real m) = real m^2-1 by ring] at ha
  take_ok (root_spec ha w sw run hr) with r er
  take_ok (add_ball hb er w sw) with y hy
  exact logarithm env hr hy w

theorem arcoshReal {c t run} (env : Log.Environment c t run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (lo : 1 ≤ real a.midpoint-real a.radius) (p : U64) (hp : p.val ≤ 1048576) :
    arcosh_real c t a p run ⦃ success (Holds (arcosh x)) ⦄ := by
  have := limit_eq; have ⟨l,u⟩ := (interval _ _).mp ha.mem
  have hm : EndD a.midpoint := ha.centre.mono le_rfl (by decide)
  simp only [arcosh_real,ball.Ball.impl.midpoint,ball.Ball.impl.radius,Enclosure.is_zero ha.rad.bd,
    bind_ok,decide_eq_true_eq,Enclosure.one_eq]; split
  · rw [show x = real a.midpoint by linarith]; exact arcoshPoint env hr hm p hp
  have pr : 0 < real a.radius := _root_.lt_of_le_of_ne ha.rad.pos (Ne.symm (by assumption))
  take_ok (lower_spec ha (by omega)) with d hd
  take_ok (band_sub hd.1 oneEnd (by omega)) with b hb
  take_ok (shift_dyadic _ ha.rad.bd 2#i64) with v hv
  apply spec_bind (cmp_ge (hb.1.bd (by omega)) hv.1); rintro _ rfl
  simp only [decide_eq_true_eq]; split
  · rename_i le; rw [hv.2.1,show unit (2#i64:I64).val = 4 by change unit 2 = _; norm_num [unit],hb.2,one_val] at le
    take_ok (band_add hd.1 oneEnd (by omega)) with q hq
    take_ok (prodDown (hb.1.bd (by omega)) (hq.1.bd (by omega)) hr) with z hz
    take_ok (arcoshPoint env hr hm p hp) with y hy
    take_ok (rootDown hz.1 hr) with r er
    apply spreadOver hy ha.rad.bd er.1 hr (by intro; contradiction); intro pc
    rw [div_eq_mul_inv]; apply slope (g := fun t => (√(t^2-1))⁻¹) ha.mem (by positivity)
    intro t ht; have h : real d ≤ t := by linarith [hd.2,abs_le.mp ht]
    refine ⟨hasDerivAt_arcosh (by show 1 < t; linarith),?_⟩
    rw [abs_of_nonneg (by positivity)]; apply inv_anti₀ pc; apply er.2.trans; apply Real.sqrt_le_sqrt
    apply hz.2.1.trans; rw [hb.2,hq.2,one_val]; nlinarith [hd.2]
  take_ok (arcoshPoint env hr hd.1 p hp) with y hy
  take_ok (upper_spec ha (by omega)) with e he
  take_ok (arcoshPoint env hr he.1 p hp) with z hz
  apply hull_spec hy hz
  · exact (arcosh_le_arcosh (by linarith [hd.2]) (by linarith)).mpr (by linarith [hd.2])
  · exact (arcosh_le_arcosh (by linarith) (by linarith [he.2])).mpr (by linarith [he.2])
end Verin.Verified.Interval
