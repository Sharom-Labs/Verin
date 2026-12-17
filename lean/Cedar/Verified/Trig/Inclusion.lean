module
public import Cedar.Verified.Trig.Point
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Trig
open Enclosure Exp Real


theorem widen {x : ℝ} {a b : B} (ha : Window (-1048576) 1048576 x a) {f : ℝ → ℝ}
    (lip : ∀ u v, |f u-f v| ≤ |u-v|) (hb : Window (-1048606) 130 (f (real a.midpoint)) b) :
    balls.widen b a.radius ⦃ success (Holds (f x)) ⦄ := by
  apply widen_spec (l := -1048606) (u := 1048576) (hb.mono le_rfl (by decide))
    (ha.spread.mono (by decide) le_rfl) (by rw [limit_eq]; decide)
  exact (lip _ _).trans ha.mem

/-- Simultaneous inclusion, with no prior assumption on the quadrant, the
    accuracy of the floating-point hint or the numerical value of π in storage. -/
theorem inclusion {cache plan pick run} (env : Environment cache plan pick run) (hr : ready (some run))
    {x a} (h : Window (-1048576) 1048576 x a) (p : U64) :
    trigonometric.sine_cosine cache plan pick a p run
    ⦃ success (fun pair => Holds (sin x) pair.1 ∧ Holds (cos x) pair.2) ⦄ := by
  unfold trigonometric.sine_cosine
  apply spec_bind (origin h.toHolds); intro b hb; cases b
  case true =>
    rw [hb rfl,sin_zero,cos_zero,ite_eq_left rfl]
    have o : balls.one ⦃ Holds 1 ⦄ := by unfold balls.one balls.exact; rw [Enclosure.one_eq,bind_ok]; exact one_ball
    simp only [zero_def,balls.exact,bind_ok]
    apply spec_bind (Enclosure.point zero zero_bound); intro z hz; rw [zero_val] at hz
    apply spec_bind o; intro u hu; simp [hz,hu]
  simp only [Bool.false_eq_true,ite_false,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (Trig.point_spec env hr _ h.mid p) with result ht
  obtain ⟨v,u,e,w⟩ := result; unfold Both at ht; simp only at ht; simp
  have := ht.1.scale
  apply spec_bind (UScalar.hcast_inBounds_spec .I64 w (by scalar_tac)); intro i hi
  step as ⟨j,hj⟩
  take_ok (Log.output_ball ht.1 j (by omega)) with s hs
  take_ok (Trig.widen h abs_sin_sub_sin_le hs) with s' hs'
  take_ok (Log.output_ball ht.2 j (by omega)) with c hc
  take_ok (Trig.widen h abs_cos_sub_cos_le hc) with c' hc'
  simp [hs',hc']
end Cedar.Verified.Trig
