module
public import Verin.Verified.Interval.ArtanhCuts
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open square_root
noncomputable def rootC (z : ℂ) := z ^ (1/2:ℂ)

theorem rootRe (z : ℂ) : (rootC z).re = √((‖z‖+z.re)/2) := by rw [rootC,one_div,Complex.cpow_inv_two_re]
theorem rootIm {z : ℂ} (h : 0 ≤ z.im) : (rootC z).im = √((‖z‖-z.re)/2) := by
  rw [rootC,one_div,Complex.cpow_inv_two_im_eq_sqrt h]
theorem rootNeg {z : ℂ} (h : z.im < 0) : (rootC z).im = -√((‖z‖-z.re)/2) := by
  rw [rootC,one_div,Complex.cpow_inv_two_im_eq_neg_sqrt h]
theorem rootNorm (z : ℂ) : ‖rootC z‖ = √‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (rootC z)),← norm_pow,rootC,Rules.squareRootSquared]
theorem rootProd (z : ℂ) : (rootC z).re*(rootC z).im*2 = z.im := by
  have h := congrArg Complex.im (Rules.squareRootSquared z); rw [sq,Complex.mul_im] at h; unfold rootC; linarith

theorem both {α} {P Q : α → Prop} {f : Result (core.result.Result α error.ArithmeticError)}
    (p : f ⦃ success P ⦄) (q : f ⦃ success Q ⦄) : f ⦃ success (fun d => P d ∧ Q d) ⦄ := by
  cases f <;> simp_all; intro d e; exact ⟨p d e,q d e⟩

theorem rootUp {a run} (ha : Bounded a) (hr : ready (some run)) :
    root_up a run ⦃ success (fun d => Bounded d ∧ √(real a) ≤ real d) ⦄ := by
  unfold root_up
  take_ok (root_round _ ha 30#u64 (by rw [limit_eq]; decide) .TowardPositiveInfinity run hr) with z hz
  have h := hz.bounded (by rw [limit_eq]; decide); have g := hz.upper h.cap; cases z; simp; exact ⟨h,g⟩

theorem squareSpec {x a run} (ha : Holds x a) (p : U64) (hp : p.val ≤ limit) (hr : ready (some run)) :
    intervals.square a p run ⦃ success (Holds (x*x)) ⦄ := by
  unfold intervals.square; take_ok (mul_ball ha ha p hp run hr) with b hb; exact clamp hb (mul_self_nonneg _)

theorem modulusSpec {z : ℂ} {a b run} (ha : Holds z.re a) (hb : Holds z.im b) (p : U64) (hp : p.val ≤ limit)
    (hr : ready (some run)) : modulus a b p run ⦃ success (Holds ‖z‖) ⦄ := by
  unfold modulus; take_ok (squareSpec ha p hp hr) with r er; take_ok (squareSpec hb p hp hr) with i ei
  take_ok (add_ball er ei p hp) with n en; rw [Complex.norm_def,Complex.normSq_apply]; exact root_spec en p hp run hr

theorem zeroDisk {d} {z : ℂ} (hd : Bounded d) (le : √‖z‖ ≤ real d) : ball.Ball.new zero d
    ⦃ success (fun b => Holds (rootC z).re b ∧ Holds (rootC z).im b) ⦄ := by
  rw [← rootNorm] at le
  exact both (new_ball _ _ zero_bound hd (by simpa using (Complex.abs_re_le_norm (rootC z)).trans le))
    (new_ball _ _ zero_bound hd (by simpa using (Complex.abs_im_le_norm (rootC z)).trans le))

theorem diskClamp {a z} (h : Holds (rootC z).re a ∧ Holds (rootC z).im a) (up : 0 ≤ z.im) :
    intervals.clamp_nonnegative a ⦃ success (fun b => Holds (rootC z).re b ∧ Holds (rootC z).im b) ⦄ :=
  both (clamp h.1 (by rw [rootRe]; positivity)) (clamp h.2 (by rw [rootIm up]; positivity))

theorem cloneBall (a : B) : ball.Ball.Insts.CoreCloneClone.clone a = ok a := by
  simp [ball.Ball.Insts.CoreCloneClone.clone]
end Verin.Verified.Interval
