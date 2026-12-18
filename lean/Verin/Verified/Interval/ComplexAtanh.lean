module
public import Verin.Verified.Interval.Inverse
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer verin_elementary_functions.enclosure
namespace Verin.Verified.Interval
open Enclosure Exp Real

open inverse_hyperbolic_tangent

theorem angleNz {k e s run} (env : Atan.Environment k e s run) (hr : ready (some run))
    {z : ℂ} {a b} (aok : Holds z.re a) (bok : Holds z.im b) (p : U64) (hp : p.val+24 ≤ 1048576) :
    point_angle.point_angle k e s b a p run ⦃ success (fun v => z ≠ 0 ∧ Holds z.arg v) ⦄ := by
  by_cases h : z = 0
  · unfold point_angle.point_angle
    take_ok (check_spec bok) with ub hb; take_ok (check_spec aok) with ua ha
    take_ok (choose ha hb) with side hs
    cases side <;> simp [Side,h] at hs
  simpa [h] using angle env hr aok bok p hp

theorem normRatio {z : ℂ} (l : 1+z ≠ 0) (r : 1-z ≠ 0) :
    log (1+z.re*4/((1-z.re)*(1-z.re)+z.im*z.im)) * (4:ℝ)⁻¹ = (log ‖1+z‖-log ‖1-z‖)/2 := by
  have a : ‖1-z‖^2 = (1-z.re)*(1-z.re)+z.im*z.im := by rw [Complex.sq_norm,Complex.normSq_apply]; simp
  have b : ‖1+z‖^2 = ‖1-z‖^2 + z.re*4 := by rw [a,Complex.sq_norm,Complex.normSq_apply]; simp; ring
  have u := norm_ne_zero_iff.mpr r; have v := norm_ne_zero_iff.mpr l
  rw [← a,show 1+z.re*4/‖1-z‖^2 = ‖1+z‖^2/‖1-z‖^2 by rw [b]; field_simp,
    log_div (pow_ne_zero _ v) (pow_ne_zero _ u),log_pow,log_pow]; push_cast; ring

theorem artanhBox {k e s c t run} (env : Atan.Environment k e s run) (lg : Log.Environment c t run)
    (hr : ready (some run)) {z a} (h : box z a) (p : U64) (hp : p.val+48 ≤ 1048576) :
    complex_artanh c t k e s a p run ⦃ success (Encloses (Rules.artanhValue z)) ⦄ := by
  have := limit_eq; have g := guard; unfold complex_artanh; step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  apply spec_bind oneBall; intro o ho
  take_ok (sub_ball ho h.1 w sw) with b hb
  take_ok (add_ball ho h.1 w sw) with d hd
  take_ok (squareSpec hb w sw hr) with m hm
  take_ok (squareSpec h.2 w sw hr) with n hn
  take_ok (add_ball hm hn w sw) with q hq
  take_ok (scale h.1 2#i64) with y hy
  rw [show unit (2#i64:I64).val = 4 by change unit 2 = _; norm_num [unit]] at hy
  take_ok (div_ball hy hq w sw run hr) with r er
  take_ok (logOnePlus lg hr er.2 w (by omega)) with x hx
  take_ok (scale hx (-2)#i64) with re hre
  take_ok (angleNz env hr (z := 1+z) (by simpa using hd : Holds (1+z).re d) (by simpa using h.2 : Holds (1+z).im a.imaginary) w (by omega)) with l hl
  apply spec_bind (negative_ball h.2); intro v hv
  take_ok (angleNz env hr (z := 1-z) (by simpa using hb : Holds (1-z).re b) (by simpa using hv : Holds (1-z).im v) w (by omega)) with j hj
  take_ok (sub_ball hl.2 hj.2 w sw) with f hf
  take_ok (Box.half hf) with i hi
  rw [show unit ((-2)#i64:I64).val = (4:ℝ)⁻¹ by change unit (-2) = _; norm_num [unit],normRatio hl.1 hj.1] at hre
  rw [spec_ok,success_ok,Rules.artanhAt z (by rw [show 1-z^2 = (1+z)*(1-z) by ring]; exact mul_ne_zero hl.1 hj.1)]
  refine ⟨_,rfl,?_⟩; simp [box,Complex.log_re,Complex.log_im,hre,hi]
end Verin.Verified.Interval
