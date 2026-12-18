module
public import Verin.Verified.Interval.Bounds
public import Verin.Verified.Box.Examples
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open intervals

theorem logarithm {c t run} (env : Log.Environment c t run) (hr : ready (some run))
    {x a} (h : Holds x a) (p : U64) : log_positive c t a p run ⦃ success (Holds (log x)) ⦄ := by
  simp only [log_positive,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  take_ok (within_spec h.mid 1048576#i64 (by decide) (by decide)) with u hu
  take_ok (within_spec h.rad.bd 1048576#i64 (by decide) (by decide)) with v hv
  by_cases pos : real a.radius < real a.midpoint
  · exact Log.inclusion env hr ⟨h,hu,hv⟩ pos p
  have chk : core.cmp.impls.PartialOrdShared.le dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic
      a.midpoint a.radius ⦃ b => b = true ⦄ := by
    change core.cmp.PartialOrd.le.trait_default dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic a.midpoint a.radius ⦃ _ ⦄
    simpa only [decide_eq_true (le_of_not_gt pos)] using cmp_le h.mid h.rad.bd
  simp only [verin_elementary_functions.enclosure.logarithm.logarithm,ball.Ball.impl.midpoint,ball.Ball.impl.radius,bind_ok]
  apply spec_bind chk; rintro _ rfl; simp

theorem magnitude {z : ℂ} {a b} (ha : Holds z.re a) (hb : Holds z.im b)
    (p : U64) (hp : p.val+8 ≤ limit) (run : Exec) (hr : ready (some run)) :
    parts.magnitude a b p run ⦃ success (Holds ‖z‖) ⦄ := by
  have := limit_eq; unfold parts.magnitude; step as ⟨w,hw⟩
  have sw : w.val ≤ limit := by omega
  take_ok (mul_ball ha ha w sw run hr) with r er
  take_ok (mul_ball hb hb w sw run hr) with i ei
  take_ok (add_ball er ei w sw) with s es
  rw [← Complex.normSq_apply,← Complex.sq_norm] at es
  take_ok (clamp es (sq_nonneg _)) with d hd
  simpa using root_spec hd p (by omega) run hr

theorem sign_box {z : ℂ} {a b} (ha : Holds z.re a) (hb : Holds z.im b)
    (p : U64) (hp : p.val+16 ≤ limit) (run : Exec) (hr : ready (some run)) :
    parts.sign a b p run ⦃ success (fun v => z ≠ 0 ∧ box (z/‖z‖) ⟨v.1,v.2⟩) ⦄ := by
  have := limit_eq; unfold parts.sign; step as ⟨w,hw⟩
  take_ok (magnitude ha hb w (by omega) run hr) with m hm
  apply spec_bind (contains_zero m hm.mid hm.rad); intro q _; split
  · simp
  take_ok (div_ball ha hm p (by omega) run hr) with x hx
  take_ok (div_ball hb hm p (by omega) run hr) with y hy
  simp [box,Complex.div_ofReal_re,Complex.div_ofReal_im,hx.2,hy.2,norm_ne_zero_iff.mp hx.1]

theorem sign_origin : box ((0:ℂ)/‖(0:ℂ)‖) Box.originBox := by
  simp only [zero_div]; exact ⟨origin_input.toHolds,origin_input.toHolds⟩

/-- The phase hook projects the imaginary component of the principal logarithm. -/
theorem phase {c t k u v run f s} (env : Log.Environment c t run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : Window (-1048576) 1048576 z.re a.real)
    (im : Holds z.im a.imaginary) (ra : Regular a.real) (rb : Regular a.imaginary)
    (p : U64) (hp : p.val + 24 ≤ 1048576) (atn : Atan.Environment k f s run)
    (fit : ∀ d, complex.norm_square a p run = ok (.Ok d) → Box.InRange d) :
    complex.log_box c t k f s a p run ⦃ success (fun v => Holds z.arg v.imaginary) ⦄ := by
  apply spec_mono (Box.logarithm env tr hr re im ra rb p hp atn fit); intro r h b e
  simpa only [Complex.log_im] using (h b e).2
end Verin.Verified.Interval
