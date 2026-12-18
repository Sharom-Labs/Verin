module
public import Verin.Verified.Interval.Cuts
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

theorem zeroBall : balls.zero ⦃ Holds 0 ⦄ := by
  simp [balls.zero,balls.exact,ball.Ball.from_dyadic,zero_def,origin_input.toHolds]

theorem acoshAll {k e s c t run} (env : Atan.Environment k e s run) (logEnv : Log.Environment c t run)
    (hr : ready (some run)) {x a} (ha : FitsB x a) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    inverse_hyperbolic.real_argument c t k e s a p run
      ⦃ success (fun v => ∀ b, v = some b → box (Rules.arcosh x) b) ⦄ := by
  have := limit_eq; have g := guard; obtain ⟨_,_,tr⟩ := env.pi
  have ⟨l,u⟩ := (interval _ _).mp ha.mem
  simp only [inverse_hyperbolic.real_argument,Enclosure.one_eq,bind_ok]
  take_ok (lower_spec ha (by omega)) with m em; have bm := em.1.bd (by omega)
  take_ok (upper_spec ha (by omega)) with n en; have bn := en.1.bd (by omega)
  apply spec_bind (negate _ one_bd); rintro d ⟨bd,ed⟩; rw [one_val] at ed
  apply spec_bind (cmp_ge bm one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
  · take_ok (arcoshReal logEnv hr ha (by linarith [em.2]) p (by omega)) with y hy
    apply spec_bind (Box.liftReal hy); intro b hb; rw [acoshPos (by linarith [em.2] : 1 ≤ x)]; simp [hb]
  apply spec_bind (cmp_ge bm bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · apply spec_bind (cmp_le bn one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
    · apply spec_bind zeroBall; intro b hb
      take_ok (acosReal env hr ha (by linarith [em.2]) (by linarith [en.2]) p hp) with y hy
      rw [acoshMid (by linarith [em.2] : -1 ≤ x) (by linarith [en.2])]; simp [box,hb,hy]
    · apply spec_bind (cmp_le bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
      · exfalso; linarith
      · simp
  apply spec_bind (cmp_le bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · apply spec_bind (reflect ha); rintro b ⟨hb,eb,rb⟩
    take_ok (arcoshReal logEnv hr hb (by rw [eb,rb]; linarith [en.2]) p (by omega)) with y hy
    step as ⟨w,ew⟩; take_ok (Box.circle tr w (by omega)) with q hq
    have eq := acoshCut (x := -x) (by linarith [en.2]); rw [Complex.ofReal_neg,neg_neg] at eq
    simp [eq,box,hy,hq]
  · simp

set_option maxHeartbeats 2000000 in
theorem arcAll {k e s c t run} (env : Atan.Environment k e s run) (logEnv : Log.Environment c t run)
    (hr : ready (some run)) {x a} (ha : FitsB x a) (sine : Bool) (p : U64) (hp : 3*p.val+112 ≤ 1048576) :
    inverse_trigonometric.real_argument c t k e s a sine p run
      ⦃ success (fun v => ∀ b, v = some b → box (if sine then Rules.arcsin x else Rules.arccos x) b) ⦄ := by
  have := limit_eq; have g := guard; obtain ⟨_,_,tr⟩ := env.pi
  have ⟨l,u⟩ := (interval _ _).mp ha.mem
  simp only [inverse_trigonometric.real_argument,Enclosure.one_eq,bind_ok]
  take_ok (lower_spec ha (by omega)) with m em; have bm := em.1.bd (by omega)
  take_ok (upper_spec ha (by omega)) with n en; have bn := en.1.bd (by omega)
  apply spec_bind (negate _ one_bd); rintro d ⟨bd,ed⟩; rw [one_val] at ed
  apply spec_bind (cmp_ge bm bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · apply spec_bind (cmp_le bn one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
    · have lo : -1 ≤ real a.midpoint-real a.radius := by linarith [em.2]
      have hi : real a.midpoint+real a.radius ≤ 1 := by linarith [en.2]
      split
      · take_ok (asinReal env hr ha lo hi p hp) with y hy
        apply spec_bind (Box.liftReal hy); intro b hb; simp [Rules.arcsinReal x (by linarith) (by linarith),hb]
      · take_ok (acosReal env hr ha lo hi p hp) with y hy
        apply spec_bind (Box.liftReal hy); intro b hb; simp [Rules.arccosReal x (by linarith) (by linarith),hb]
    · step as ⟨w,ew⟩; take_ok (Box.circle tr w (by omega)) with q hq
      take_ok (Box.half hq) with b hb
      apply spec_bind (cmp_gt bm one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
      · take_ok (arcoshReal logEnv hr ha (by linarith [em.2]) p (by omega)) with y hy
        have eq := asinCut (x := x) (by linarith [em.2]); split
        · apply spec_bind (negative_ball hy); intro z hz; simp [box,eq,hb,hz]
        · rw [zero_def,bind_ok]; apply spec_bind (Enclosure.point _ zero_bound); intro z hz
          simp [box,Rules.arccos,eq,hy] at hz ⊢; exact hz
      apply spec_bind (cmp_lt bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
      · exfalso; linarith
      · simp
  step as ⟨w,ew⟩; take_ok (Box.circle tr w (by omega)) with q hq
  take_ok (Box.half hq) with b hb
  apply spec_bind (cmp_gt bm one_bd); rintro _ rfl; simp only [decide_eq_true_eq,one_val]; split
  · exfalso; linarith
  apply spec_bind (cmp_lt bn bd); rintro _ rfl; simp only [decide_eq_true_eq,ed]; split
  · apply spec_bind (reflect ha); rintro v ⟨hv,ev,rv⟩
    take_ok (arcoshReal logEnv hr hv (by rw [ev,rv]; linarith [en.2]) p (by omega)) with y hy
    have eq := asinCut (x := -x) (by linarith [en.2]); rw [Complex.ofReal_neg,Rules.arcsinNegate,neg_eq_iff_eq_neg] at eq
    split
    · apply spec_bind (negative_ball hb); intro z hz; simp [box,eq,hz,hy]
    · apply spec_bind (negative_ball hy); intro z hz; simp [box,Rules.arccos,eq,hz]
      exact hq
  · simp
end Verin.Verified.Interval
