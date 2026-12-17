module
public import Cedar.Verified.Interval.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic

theorem tinyArsinh : Tiny arsinh := by
  refine ⟨arsinh_zero,fun t _ => ⟨_,hasDerivAt_arsinh t,abs_le.mpr ?_⟩⟩
  have le : 1 ≤ √(1+t^2) := by simpa using Real.sqrt_le_sqrt (show 1 ≤ 1+t^2 by nlinarith)
  have hi : √(1+t^2) ≤ 1+t^2 := by nlinarith [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)]
  rw [← one_div]; constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg t)]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg t)]

theorem arsinhPoint {c t run} (env : Log.Environment c t run) (hr : ready (some run)) {m} (hm : FitsD m)
    (p : U64) (hp : p.val ≤ 1048576) : arsinh_point c t m p run ⦃ success (Holds (arsinh (real m))) ⦄ := by
  have := limit_eq; have g := guard; have bm := hm.bd (by omega)
  unfold arsinh_point; step as ⟨i,ei⟩
  apply spec_bind (stepSize hm (by decide) (by decide) p (by omega)); intro j ej
  step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind (magnitude_abs _ bm); rintro d ⟨bd,ed⟩
  unfold balls.exact; apply spec_bind (point d bd); intro b hb; rw [ed] at hb
  take_ok (mul_ball hb hb w sw run hr) with a ha
  apply spec_bind oneBall; intro o ho
  take_ok (add_ball ho ha w sw) with q hq
  take_ok (root_spec hq w sw run hr) with r er
  take_ok (add_ball hb er w sw) with y hy
  take_ok (logarithm env hr hy w) with v hv
  rw [← sq,← Real.arsinh] at hv
  simp only [dyadic.Dyadic.is_negative,negative_eq _ bm.mant,← real_lt,bind_ok,decide_eq_true_eq]; split
  · rename_i h; rw [abs_of_neg h,arsinh_neg] at hv
    apply spec_bind (negative_ball hv); intro z hz; simp at hz; simp [hz]
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)] at hv; simp [hv]

theorem arsinhReal {c t run} (env : Log.Environment c t run) (hr : ready (some run))
    {x a} (aok : Holds x a) (p : U64) (hp : p.val ≤ 1048576) :
    arsinh_real c t a p run ⦃ success (Holds (arsinh x)) ⦄ := by
  have := limit_eq; unfold arsinh_real
  take_ok (check_spec aok) with ua ha
  take_ok (nearZero ha tinyArsinh p (by omega) hr) with v hv
  cases v
  case some b => simp [hv b rfl]
  simp only [ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (arsinhPoint env hr ha.centre p hp) with v hv

  simp only [Enclosure.is_zero ha.rad.bd,bind_ok,decide_eq_true_eq]; split
  · rename_i z; have eq := ha.mem; unfold contains at eq; rw [z,abs_nonpos_iff,sub_eq_zero] at eq; simp [eq,hv]
  apply spec_bind (abs_band ha.centre (by omega)); rintro m ⟨hm,em⟩
  take_ok (band_sub hm ha.spread (by omega)) with l hl
  have bl := hl.1.bd (by omega)
  have low : (do let i ← dyadic.Dyadic.is_negative l; if i then dyadic.Dyadic.ZERO else ok l)
      ⦃ d => Bounded d ∧ real d = max 0 (|real a.midpoint|-real a.radius) ⦄ := by
    simp only [dyadic.Dyadic.is_negative,negative_eq _ bl.mant,bind_ok,decide_eq_true_eq,← em,← hl.2,← real_lt]
    split
    · simp [zero_def,zero_bound,max_eq_left (by linarith : real l ≤ 0)]
    · simp [bl,max_eq_right (by linarith : 0 ≤ real l)]
  rw [← Aeneas.Std.bind_assoc]; apply spec_bind low; rintro d ⟨bd,ed⟩
  take_ok (prodDown bd bd hr) with q hq
  rw [Enclosure.one_eq,bind_ok]; take_ok (sumDown hq.1 one_bd) with c hc
  take_ok (rootDown hc.1 hr) with r er
  apply spreadOver hv ha.rad.bd er.1 hr (by intro; contradiction); intro pc
  rw [div_eq_mul_inv]; apply slope (g := fun t => (√(1+t^2))⁻¹) ha.mem (by positivity)
  intro t ht; refine ⟨hasDerivAt_arsinh t,?_⟩
  rw [abs_of_pos (by positivity)]; apply inv_anti₀ pc; apply er.2.trans; apply Real.sqrt_le_sqrt
  have le : real d ≤ |t| := by
    rw [ed]; exact max_le (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub (real a.midpoint) t,abs_sub_comm t (real a.midpoint)])
  have nn : 0 ≤ real d := by rw [ed]; exact le_max_left _ _
  linarith [hc.2,hq.2.1,one_val,mul_self_le_mul_self nn le,sq_abs t,sq (|t|)]
end Cedar.Verified.Interval
