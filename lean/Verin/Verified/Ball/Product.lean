module
public import Verin.Verified.Ball.Sum
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem is_zero {a : D} (h : Bounded a) : dyadic.Dyadic.is_zero a = ok (decide (real a = 0)) := by
  simp [dyadic.Dyadic.is_zero,zero_eq a.mantissa h.mant,real_zero]

theorem far_zero {a b : D} (ha : Bounded a) (hb : Bounded b) (z : real a = 0 ∨ real b = 0) :
    dyadic.Dyadic.is_far_from a b = ok false := by
  unfold dyadic.Dyadic.is_far_from
  rcases z with z|z <;> simp [is_zero ha,is_zero hb,z]

/-- The test for distant exponents never fails. Nothing else is needed of it:
    it only leads to an undecided result. -/
theorem far {a b : D} (ha : Bounded a) (hb : Bounded b) :
    dyadic.Dyadic.is_far_from a b ⦃ fun _ => True ⦄ := by
  by_cases z : real a = 0 ∨ real b = 0
  · simp [far_zero ha hb z]
  push Not at z
  unfold dyadic.Dyadic.is_far_from dyadic.MOST_ALIGNED_BITS
  simp only [is_zero ha,is_zero hb,z,decide_false,bind_ok,Bool.false_eq_true,ite_false]
  step*

theorem product_error {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b) :
    |x*y-real a.midpoint*real b.midpoint| ≤ |real a.midpoint| *real b.radius +
      |real b.midpoint| *real a.radius + real a.radius*real b.radius := by
  let m := real a.midpoint; let n := real b.midpoint
  have ax := ha.mem; have by' := hb.mem; unfold contains at ax by'
  have e : x*y-m*n = m*(y-n) + n*(x-m) + (x-m)*(y-n) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left by' (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left ax (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul ax by' (abs_nonneg _) ha.rad.pos

theorem product_finish {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b)
    {m r : D} (hm : Bounded m) (hr : Radius r)
    (bound : |real m-real a.midpoint*real b.midpoint| + |real a.midpoint| *real b.radius +
      |real b.midpoint| *real a.radius + real a.radius*real b.radius ≤ real r) :
    Holds (x*y) ⟨m,r⟩ := by
  refine ⟨hm,hr,?_⟩
  have d := abs_sub_le (x*y) (real a.midpoint*real b.midpoint) (real m)
  rw [abs_sub_comm (real a.midpoint*real b.midpoint) (real m)] at d
  change |x*y-real m| ≤ real r; linarith [product_error ha hb]

set_option maxHeartbeats 1800000 in
theorem mul_ball {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b) (p : U64) (hp : p.val ≤ limit)
    (run : Exec) (hr : ready (some run)) :
    ball.arithmetic.Ball.multiply a b p run ⦃ success (Holds (x*y)) ⦄ := by
  unfold ball.arithmetic.Ball.multiply
  take_ok (product_round _ _ ha.mid hb.mid p .Nearest run hr) with z hz
  obtain ⟨m,o⟩ := z; simp
  take_ok (rounding_bound hz hp) with err he
  have hm : Bounded m := hz.bounded hp
  have er : |real m-real a.midpoint*real b.midpoint| ≤ real err := he.bound
  simp only [is_zero ha.rad.bd,is_zero hb.rad.bd,bind_ok,decide_eq_true_eq]
  split
  · rename_i bz; split
    · rename_i az; simp only [spec_ok,success_ok]
      exact product_finish ha hb hm he.toRadius (by simpa [az,bz] using er)
    · take_ok (upper_abs _ hb.mid) with n hn
      take_ok (upper_mul _ _ hn.toRadius ha.rad run hr) with t ht
      take_ok (upper_add _ _ he.toRadius ht.toRadius) with u hu
      take_ok (upper_mul _ _ ha.rad hb.rad run hr) with v hv
      take_ok (upper_add _ _ hu.toRadius hv.toRadius) with r h
      simp only [spec_ok,success_ok]; apply product_finish ha hb hm h.toRadius
      have l := (mul_le_mul_of_nonneg_right hn.bound ha.rad.pos).trans ht.bound
      rw [bz,mul_zero]; linarith [hu.bound,h.bound,hv.bound,show real a.radius*real b.radius = 0 by rw [bz,mul_zero]]
  · take_ok (upper_abs _ ha.mid) with q hq
    take_ok (upper_mul _ _ hq.toRadius hb.rad run hr) with s hs
    take_ok (upper_add _ _ he.toRadius hs.toRadius) with w hw
    have k := (mul_le_mul_of_nonneg_right hq.bound hb.rad.pos).trans hs.bound
    split
    · rename_i az; simp only [spec_ok,success_ok]; apply product_finish ha hb hm hw.toRadius
      rw [az,mul_zero,zero_mul]; linarith [hw.bound]
    · take_ok (upper_abs _ hb.mid) with n hn
      take_ok (upper_mul _ _ hn.toRadius ha.rad run hr) with t ht
      take_ok (upper_add _ _ hw.toRadius ht.toRadius) with u hu
      take_ok (upper_mul _ _ ha.rad hb.rad run hr) with v hv
      take_ok (upper_add _ _ hu.toRadius hv.toRadius) with r h
      simp only [spec_ok,success_ok]; apply product_finish ha hb hm h.toRadius
      have l := (mul_le_mul_of_nonneg_right hn.bound ha.rad.pos).trans ht.bound
      linarith [hw.bound,hu.bound,h.bound,hv.bound]
end Verin.Verified.Enclosure
