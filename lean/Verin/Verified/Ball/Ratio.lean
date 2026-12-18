module
public import Verin.Verified.Ball.Zero
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer dyadic scaled rounding
namespace Verin.Verified.Enclosure

theorem zero_test_eq {x : ℝ} {a : B} (h : Holds x a) :
    ball.Ball.contains_zero a = ok (decide (|real a.midpoint| ≤ real a.radius)) := by
  have t := contains_zero _ h.mid h.rad
  cases e : ball.Ball.contains_zero a <;> simp [e] at t
  congr 1; exact Bool.eq_iff_iff.mpr (by simpa)

theorem away {y : ℝ} {b : B} (hb : Holds y b) (gap : real b.radius < |real b.midpoint|) :
    0 < |real b.midpoint| ∧ |real b.midpoint|-real b.radius ≤ |y| ∧ y ≠ 0 := by
  have d := abs_sub_abs_le_abs_sub (real b.midpoint) y
  rw [abs_sub_comm] at d
  have h := hb.mem; unfold contains at h
  have := hb.rad.pos
  exact ⟨by linarith,by linarith,abs_pos.mp (by linarith)⟩

theorem div_error {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b)
    (gap : real b.radius < |real b.midpoint|) {n d : ℝ}
    (num : |real a.midpoint| * real b.radius + |real b.midpoint| * real a.radius ≤ n)
    (pos : 0 < d) (den : d ≤ |real b.midpoint| * (|real b.midpoint|-real b.radius)) :
    |x/y-real a.midpoint/real b.midpoint| ≤ n/d := by
  obtain ⟨p,l,ny⟩ := away hb gap
  have nb := abs_pos.mp p
  let u := real a.midpoint; let v := real b.midpoint
  have e : x/y-u/v = (u*(v-y)+v*(x-u))/(v*y) := by
    unfold u v; field_simp; ring
  rw [e,div_eq_mul_inv,abs_mul,abs_inv,abs_mul,← div_eq_mul_inv]
  have ax := ha.mem; have by' := hb.mem; unfold contains at ax by'
  rw [abs_sub_comm] at by'
  have t : |u*(v-y)+v*(x-u)| ≤ |u| * real b.radius + |v| * real a.radius := (abs_add_le (u*(v-y)) (v*(x-u))).trans (by
    rw [abs_mul,abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left by' (abs_nonneg u))
      (mul_le_mul_of_nonneg_left ax (abs_nonneg v)))
  exact div_le_div₀ ((abs_nonneg _).trans (t.trans num)) (t.trans num) pos
    (den.trans (mul_le_mul_of_nonneg_left l p.le))

theorem quotient_finish {x y : ℝ} {a b : B} (ha : Holds x a) (hb : Holds y b)
    (gap : real b.radius < |real b.midpoint|) {m e n d r : D}
    (hm : Bounded m) (he : Upper |real m-real a.midpoint/real b.midpoint| e)
    (num : |real a.midpoint| * real b.radius + |real b.midpoint| * real a.radius ≤ real n)
    (den : Lower (|real b.midpoint| * (|real b.midpoint|-real b.radius)) d)
    (hr : Radius r) (le : real e + real n/real d ≤ real r) :
    Holds (x/y) ⟨m,r⟩ := by
  refine ⟨hm,hr,?_⟩
  have t := abs_sub_le (x/y) (real a.midpoint/real b.midpoint) (real m)
  rw [abs_sub_comm (real a.midpoint/real b.midpoint) (real m)] at t
  change |x/y-real m| ≤ real r
  linarith [he.bound,div_error ha hb gap num den.positive den.bound]
end Verin.Verified.Enclosure
