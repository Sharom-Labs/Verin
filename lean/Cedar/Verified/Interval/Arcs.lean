module
public import Cedar.Verified.Interval.Circular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_trigonometric

theorem tinyAsin : Tiny arcsin := by
  refine ⟨arcsin_zero,fun t ht => ?_⟩
  obtain ⟨l,u⟩ := abs_le.mp ht
  have a : t^2 ≤ 1/4 := by nlinarith
  have b := sq_sqrt (show 0 ≤ 1-t^2 by linarith)
  have p : 0 < √(1-t^2) := sqrt_pos.mpr (by linarith)
  have hi : √(1-t^2) ≤ 1 := by nlinarith
  have lo : 1-t^2 ≤ √(1-t^2) := by nlinarith
  refine ⟨_,hasDerivAt_arcsin (by linarith) (by linarith),abs_le.mpr ?_⟩
  constructor
  · linarith [(one_le_div p).mpr hi,sq_nonneg t]
  · rw [sub_le_iff_le_add,div_le_iff₀ p]; nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg t),mul_le_mul_of_nonneg_left a (sq_nonneg t)]

theorem arcDeriv (sine : Bool) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (arc sine) (deriv (arc sine) t) t ∧ |deriv (arc sine) t| = (√(1-t^2))⁻¹ := by
  obtain ⟨l,h⟩ := abs_lt.mp ht
  cases sine
  · have d := hasDerivAt_arccos l.ne' h.ne; change HasDerivAt arccos _ _ ∧ |deriv arccos t| = _
    simp [arc,d.deriv,abs_of_nonneg (sqrt_nonneg _)]; simpa using d
  · have d := hasDerivAt_arcsin l.ne' h.ne; change HasDerivAt arcsin _ _ ∧ |deriv arcsin t| = _
    simp [arc,d.deriv,abs_of_nonneg (sqrt_nonneg _)]; simpa using d

set_option maxHeartbeats 1000000 in
theorem arcReal {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (lo : -1 ≤ real a.midpoint-real a.radius) (hi : real a.midpoint+real a.radius ≤ 1)
    (sine : Bool) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    inverse_trigonometric.unit_interval k e s a sine p run ⦃ success (Holds (arc sine x)) ⦄ := by
  have := limit_eq; have ⟨l,u⟩ := (interval _ _).mp ha.mem
  have hm : EndD a.midpoint := ha.centre.mono le_rfl (by decide)
  have mid : |real a.midpoint| ≤ 1 := abs_le.mpr (by constructor <;> linarith [ha.rad.pos])
  simp only [inverse_trigonometric.unit_interval,ball.Ball.impl.midpoint,ball.Ball.impl.radius,Enclosure.is_zero ha.rad.bd,
    bind_ok,decide_eq_true_eq,Enclosure.one_eq]; split
  · rw [show x = real a.midpoint by linarith]; exact arcPoint env hr hm mid sine p hp
  have pr : 0 < real a.radius := _root_.lt_of_le_of_ne ha.rad.pos (Ne.symm (by assumption))
  take_ok (magnitude_spec ha (by omega)) with d hd
  take_ok (band_sub oneEnd hd.1 (by omega)) with b hb
  take_ok (shift_dyadic _ ha.rad.bd 2#i64) with v hv
  apply spec_bind (cmp_ge (hb.1.bd (by omega)) hv.1); rintro _ rfl
  simp only [decide_eq_true_eq]; split
  · rename_i le; rw [hv.2.1,show unit (2#i64:I64).val = 4 by change unit 2 = _; norm_num [unit],hb.2,one_val] at le
    take_ok (band_add oneEnd hd.1 (by omega)) with q hq
    take_ok (prodDown (hb.1.bd (by omega)) (hq.1.bd (by omega)) hr) with z hz
    take_ok (arcPoint env hr hm mid sine p hp) with y hy
    take_ok (rootDown hz.1 hr) with r er
    apply spreadOver hy ha.rad.bd er.1 hr (by intro; contradiction); intro pc
    rw [div_eq_mul_inv]; apply slope (g := deriv (arc sine)) ha.mem (by positivity)
    intro t ht; have h : |t| ≤ real d := by linarith [hd.2,abs_sub_abs_le_abs_sub t (real a.midpoint)]
    obtain ⟨dt,et⟩ := arcDeriv sine (h.trans_lt (by linarith)); refine ⟨dt,?_⟩
    rw [et]; apply inv_anti₀ pc; apply er.2.trans; apply Real.sqrt_le_sqrt
    apply hz.2.1.trans; rw [hb.2,hq.2,one_val]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs t]
  take_ok (lower_spec ha (by omega)) with m em
  take_ok (arcPoint env hr em.1 (abs_le.mpr (by constructor <;> linarith [em.2])) sine p hp) with y hy
  take_ok (upper_spec ha (by omega)) with n en
  take_ok (arcPoint env hr en.1 (abs_le.mpr (by constructor <;> linarith [en.2])) sine p hp) with z hz
  cases sine
  · exact hull_spec hz hy (arccos_le_arccos (by linarith [en.2])) (arccos_le_arccos (by linarith [em.2]))
  · exact hull_spec hy hz (arcsin_le_arcsin (by linarith [em.2])) (arcsin_le_arcsin (by linarith [en.2]))

theorem asinReal {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (lo : -1 ≤ real a.midpoint-real a.radius) (hi : real a.midpoint+real a.radius ≤ 1)
    (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    arcsin_real k e s a p run ⦃ success (Holds (arcsin x)) ⦄ := by
  have := limit_eq; unfold arcsin_real
  take_ok (nearZero ha tinyAsin p (by omega) hr) with v hv; cases v
  · exact arcReal env hr ha lo hi true p hp
  · simp [hv _ rfl]

theorem acosReal {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (lo : -1 ≤ real a.midpoint-real a.radius) (hi : real a.midpoint+real a.radius ≤ 1)
    (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    arccos_real k e s a p run ⦃ success (Holds (arccos x)) ⦄ := arcReal env hr ha lo hi false p hp
end Cedar.Verified.Interval
