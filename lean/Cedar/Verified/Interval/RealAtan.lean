module
public import Cedar.Verified.Interval.Directed
public import Cedar.Verified.Interval.Angle
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic_tangent

theorem slope {f g : ℝ → ℝ} {x m r c : ℝ} (mem : |x-m| ≤ r) (pc : 0 ≤ c)
    (der : ∀ t, |t-m| ≤ r → HasDerivAt f (g t) t ∧ |g t| ≤ c) : |f x-f m| ≤ r*c := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := g) (C := c)
    (fun t ht => (der t (by simpa [Real.dist_eq] using ht)).1.hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (der t (by simpa [Real.dist_eq] using ht)).2)
    (convex_closedBall m r) (Metric.mem_closedBall_self ((abs_nonneg _).trans mem))
    (show x ∈ Metric.closedBall m r by simpa [Real.dist_eq] using mem)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_comm] at h; exact h.trans (mul_le_mul_of_nonneg_right mem pc)

theorem guard : balls.GUARD.val = 24 := by rw [balls.GUARD]; rfl

theorem arctanReal {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {x a} (ha : FitsB x a) (p : U64) (hp : p.val ≤ limit) :
    arctan_real k e s a p run ⦃ success (Holds (arctan x)) ⦄ := by
  have := limit_eq; have g := guard
  simp only [arctan_real,ball.Ball.impl.midpoint,ball.Ball.impl.radius,clone_eq,balls.exact,bind_ok]
  apply spec_bind (point _ ha.mid); intro b hb; step as ⟨w,hw⟩
  take_ok (Atan.inclusion env hr hb w) with v hv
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
  apply spreadOver hv ha.rad.bd hc.1 hr (by intro; contradiction); intro pc
  rw [div_eq_mul_inv]; apply slope (g := fun t => 1/(1+t^2)) ha.mem (by positivity)
  intro t ht; refine ⟨hasDerivAt_arctan t,?_⟩
  rw [abs_of_pos (by positivity),one_div]; apply inv_anti₀ pc
  have le : real d ≤ |t| := by
    rw [ed]; exact max_le (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub (real a.midpoint) t,abs_sub_comm t (real a.midpoint)])
  have nn : 0 ≤ real d := by rw [ed]; exact le_max_left _ _
  linarith [hc.2,hq.2.1,one_val,mul_self_le_mul_self nn le,sq_abs t,sq (|t|)]
end Cedar.Verified.Interval
