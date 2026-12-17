module
public import Cedar.Verified.Interval.RealCuts
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic_tangent
noncomputable def part (x : ℝ) := (log (1+x)-log (1-x))/2

theorem partDeriv {x : ℝ} (h : |x| ≠ 1) : HasDerivAt part (1/(1-x^2)) x := by
  have l : 1+x ≠ 0 := by intro e; apply h; rw [show x = -1 by linarith]; simp
  have u : 1-x ≠ 0 := by intro e; apply h; rw [show x = 1 by linarith]; simp
  have d := ((((hasDerivAt_id' x).const_add 1).log l).sub (((hasDerivAt_id' x).const_sub 1).log u)).div_const 2
  convert d using 1
  · rfl
  rw [show 1-x^2 = (1+x)*(1-x) by ring]; field_simp; ring

theorem tinyPart : Tiny part := by
  refine ⟨by simp [part],fun t ht => ⟨_,partDeriv (by linarith),abs_le.mpr ?_⟩⟩
  have h : t^2 ≤ 1/4 := by nlinarith [abs_le.mp ht]
  have p : 0 < 1-t^2 := by linarith
  constructor
  · linarith [(one_le_div p).mpr (show 1-t^2 ≤ 1 by nlinarith),sq_nonneg t]
  · rw [sub_le_iff_le_add,div_le_iff₀ p]; nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

theorem logOnePlus {c t run} (env : Log.Environment c t run) (hr : ready (some run)) {x a} (ha : Holds x a)
    (p : U64) (hp : p.val ≤ 4194304) : logarithm_of_one_plus c t a p run ⦃ success (Holds (log (1+x))) ⦄ := by
  have := limit_eq; simp only [logarithm_of_one_plus,ball.Ball.impl.midpoint,bind_ok]
  take_ok (check_spec ha) with u hu
  apply spec_bind (stepSize hu.centre (by decide) (by decide) p (by omega)); intro i hi
  step as ⟨w,hw⟩; apply spec_bind oneBall; intro o ho
  take_ok (add_ball ho ha w (by omega)) with v hv; exact logarithm env hr hv p

theorem scale {a x} (h : Holds x a) (i : I64) : balls.scale a i ⦃ success (Holds (x * unit i.val)) ⦄ := by
  simp only [balls.scale,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (shift_dyadic _ h.mid i) with m hm
  take_ok (shift_dyadic _ h.rad.bd i) with r hr
  apply new_ball _ _ hm.1 hr.1
  rw [hm.2.1,hr.2.1,← sub_mul,abs_mul,abs_of_pos (unit_pos _)]
  exact mul_le_mul_of_nonneg_right h.mem (unit_pos _).le

theorem partPoint {c t run} (env : Log.Environment c t run) (hr : ready (some run)) {m} (hm : EndD m)
    (nz : |real m| ≠ 1) (p : U64) (hp : p.val ≤ 1048576) : real_part_point c t m p run ⦃ success (Holds (part (real m))) ⦄ := by
  have := limit_eq; have g := guard; have bm := hm.bd (by omega)
  have l : 1+real m ≠ 0 := by intro e; apply nz; rw [show real m = -1 by linarith]; simp
  have u : 1-real m ≠ 0 := by intro e; apply nz; rw [show real m = 1 by linarith]; simp
  simp only [real_part_point,clone_eq,balls.exact,Enclosure.one_eq,bind_ok]
  step as ⟨i,ei⟩; apply spec_bind (stepSize hm (by decide) (by decide) p (by omega)); intro j ej
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind (point _ bm); intro b hb
  apply spec_bind (power_unit 1#i64); rintro d ⟨bd,ed⟩
  apply spec_bind (point _ bd.bd); intro two ht
  have eq : unit (1#i64:I64).val = 2 := by change unit 1 = _; simp [unit]
  rw [ed,eq] at ht
  apply spec_bind (magnitude_abs _ bm); rintro a ⟨ba,ea⟩
  apply spec_bind (cmp_lt ba one_bd); intro _ _; split
  · take_ok (scale hb 1#i64) with v hv; rw [eq] at hv
    apply spec_bind oneBall; intro o ho
    take_ok (sub_ball ho hb w sw) with q hq
    take_ok (div_ball hv hq w sw run hr) with y hy
    take_ok (logOnePlus env hr hy.2 w (by omega)) with z hz
    rw [show 1+real m*2/(1-real m) = (1+real m)/(1-real m) by field_simp; ring,log_div l u] at hz
    exact Box.half hz
  apply spec_bind oneBall; intro o ho
  take_ok (sub_ball hb ho w sw) with q hq
  take_ok (div_ball ht hq w sw run hr) with y hy
  take_ok (logOnePlus env hr hy.2 w (by omega)) with z hz
  rw [show 1+2/(real m-1) = -((1+real m)/(1-real m)) by rw [show real m-1 = -(1-real m) by ring]; field_simp; ring,log_neg_eq_log,log_div l u] at hz
  exact Box.half hz
end Cedar.Verified.Interval
