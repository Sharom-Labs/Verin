module
public import Verin.Verified.Box.Argument
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Box
open Enclosure Exp Real

open complex

theorem signs {x a} (h : Holds x a) (ha : Regular a) :
    ball.Ball.compare a ⟨zero,zero⟩ ⦃ o =>
      (o = some .lt → x < 0 ∧ real a.midpoint + real a.radius < 0) ∧
      (o = some .gt → 0 < x ∧ real a.radius < real a.midpoint) ⦄ := by
  have l : Holds (real a.midpoint-real a.radius) a :=
    ⟨h.mid,h.rad,(interval _ _).mpr ⟨le_rfl,by linarith [h.rad.pos]⟩⟩
  have u : Holds (real a.midpoint+real a.radius) a :=
    ⟨h.mid,h.rad,(interval _ _).mpr ⟨by linarith [h.rad.pos],le_rfl⟩⟩
  have a1 := compareZero l ha; have a2 := compareZero u ha
  have t := compareZero h ha
  cases e : ball.Ball.compare a ⟨zero,zero⟩ <;> simp [e] at a1 a2 t ⊢
  exact ⟨fun g => ⟨t .lt g,a2 .lt g⟩,fun g => ⟨t .gt g,sub_pos.mp (a1 .gt g)⟩⟩

theorem negWindow {x a} (h : Window (-1048576) 1048576 x a) (lt : real a.midpoint + real a.radius < 0) :
    ball.Ball.negate a ⦃ b => Window (-1048576) 1048576 (-x) b ∧ real b.radius < real b.midpoint ⦄ := by
  unfold ball.Ball.negate; apply spec_bind (negate _ h.mid); rintro m ⟨hm,e⟩
  simp only [clone_eq,bind_ok,spec_ok]
  refine ⟨⟨⟨hm,h.rad,?_⟩,⟨hm.toCanonical,?_,?_⟩,h.spread⟩,?_⟩
  · simp only [contains,e,neg_sub_neg,abs_sub_comm (real a.midpoint) x]; exact h.mem
  · obtain ⟨z,hz⟩ := h.centre.grid; exact ⟨-z,by rw [e,hz,Int.cast_neg,neg_mul]⟩
  · rw [e,abs_neg]; exact h.centre.high
  · rw [e]; linarith

/-- The squared-norm result must be in the real logarithm's input range.
    This constrains only sizes and positivity, not accuracy. -/
def InRange (d : B) := Band (-1048576) 1048576 d.midpoint ∧ Band (-1048576) 1048576 d.radius ∧
    real d.radius < real d.midpoint

theorem squared {z a run} (h : box z a) (hr : ready (some run)) (p : U64) (hp : p.val ≤ limit)
    (fit : ∀ d, norm_square a p run = ok (.Ok d) → InRange d) :
    norm_square a p run ⦃ success (fun d => Window (-1048576) 1048576 (‖z‖^2) d ∧
      real d.radius < real d.midpoint) ⦄ := by
  have sound : norm_square a p run ⦃ success (Holds (‖z‖^2)) ⦄ := by
    unfold norm_square
    take_ok (mul_ball h.1 h.1 p hp run hr) with x hx
    take_ok (mul_ball h.2 h.2 p hp run hr) with y hy
    rw [Complex.sq_norm,Complex.normSq_apply]; exact add_ball hx hy p hp
  cases e : norm_square a p run <;> simp [e] at sound ⊢
  intro d ed
  obtain ⟨m,r,l⟩ := fit d (by rw [e,ed])
  exact ⟨⟨sound d ed,m,r⟩,l⟩

/-- Principal logarithm. On the negative real axis the imaginary part is +π. -/
theorem logarithm {c t k u v run f scale} (env : Log.Environment c t run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : Window (-1048576) 1048576 z.re a.real)
    (im : Holds z.im a.imaginary) (ra : Regular a.real) (rb : Regular a.imaginary)
    (p : U64) (hp : p.val + 24 ≤ 1048576) (atn : Atan.Environment k f scale run)
    (fit : ∀ d, norm_square a p run = ok (.Ok d) → InRange d) :
    log_box c t k f scale a p run ⦃ success (box z.log) ⦄ := by
  have both : box z a := ⟨re.toHolds,im⟩
  unfold log_box; apply spec_bind (isReal both); intro b hb; split
  · rename_i e; have i := hb e
    have eq : (z.re:ℂ) = z := by simpa [i] using Complex.re_add_im z
    have l : z.log.re = log z.re := by simpa only [eq] using Complex.log_ofReal_re z.re
    simp only [balls.zero,zero_def,balls.exact,ball.Ball.from_dyadic,bind_ok]
    apply spec_bind (signs re.toHolds ra); intro o ho
    rcases o with _|(_|_|_) <;> simp
    · obtain ⟨lt,neg⟩ := ho.1 rfl
      apply spec_bind (negWindow re neg); rintro d ⟨hd,pos⟩
      take_ok (Log.inclusion env hr hd pos p) with y hy
      take_ok (circle tr p hp) with q hq
      rw [log_neg_eq_log] at hy
      simp [box,l,Complex.log_im,Complex.arg_eq_pi_iff.mpr ⟨lt,i⟩,hy,hq]
    · obtain ⟨gt,pos⟩ := ho.2 rfl
      take_ok (Log.inclusion env hr re pos p) with y hy
      apply spec_bind (liftReal hy); intro w hw
      have a0 := Complex.arg_ofReal_of_nonneg gt.le; rw [eq] at a0
      simp [box,l,Complex.log_im,a0] at hw ⊢; exact hw
  take_ok (squared both hr p (by rw [limit_eq]; omega) fit) with n hn
  take_ok (Log.inclusion env hr hn.1 hn.2 p) with l hl
  take_ok (half hl) with x hx
  take_ok (argument tr hr re.toHolds im ra rb p hp atn) with y hy
  rw [log_pow,show ((2:Nat):ℝ) * log ‖z‖ / 2 = log ‖z‖ by push_cast; ring] at hx
  simp [box,Complex.log_re,Complex.log_im,hx,hy]
end Verin.Verified.Box
