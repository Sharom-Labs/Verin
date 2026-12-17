module
public import Cedar.Verified.Interval.Tanh
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Interval
open Enclosure Exp Real

open hyperbolic

theorem components (z : ℂ) :
    z.sinh.re = sinh z.re*cos z.im ∧ z.sinh.im = cosh z.re*sin z.im ∧
    z.cosh.re = cosh z.re*cos z.im ∧ z.cosh.im = sinh z.re*sin z.im := by
  have a := Complex.sinh_add (z.re:ℂ) (z.im*Complex.I)
  have b := Complex.cosh_add (z.re:ℂ) (z.im*Complex.I)
  rw [Complex.re_add_im,Complex.sinh_mul_I,Complex.cosh_mul_I] at a b
  simp [a,b,← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh]

theorem pairBox {c t s k u v run} (env : Exp.Environment c t s run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : InputBall z.re a.real)
    (im : Window (-1048576) 1048576 z.im a.imaginary) (p : U64) (hp : p.val+24 ≤ 1048576) :
    complex_sinh_cosh c t s k u v a p run ⦃ success (fun r => box z.sinh r.1 ∧ box z.cosh r.2) ⦄ := by
  have := limit_eq; have g := guard; unfold complex_sinh_cosh; step as ⟨w,ew⟩; have sw : w.val ≤ limit := by omega
  take_ok (pair env hr re w (by omega)) with r er
  obtain ⟨b,d⟩ := r; simp only at er ⊢
  take_ok (Trig.inclusion tr hr im w) with q eq
  obtain ⟨y,x⟩ := q; simp only at eq ⊢
  take_ok (mul_ball er.1 eq.2 w sw run hr) with m hm
  take_ok (mul_ball er.2 eq.1 w sw run hr) with n hn
  take_ok (mul_ball er.2 eq.2 w sw run hr) with l hl
  take_ok (mul_ball er.1 eq.1 w sw run hr) with f hf
  obtain ⟨a,b,c,d⟩ := components z; simp [box,a,b,c,d,hm,hn,hl,hf]

theorem tanhParts (z : ℂ) (nz : cosh (2*z.re)+cos (2*z.im) ≠ 0) :
    z.cosh ≠ 0 ∧ (z.sinh/z.cosh).re = sinh (2*z.re)/(cosh (2*z.re)+cos (2*z.im)) ∧
    (z.sinh/z.cosh).im = sin (2*z.im)/(cosh (2*z.re)+cos (2*z.im)) := by
  obtain ⟨a,b,c,d⟩ := components z
  have e : cosh (2*z.re)+cos (2*z.im) = 2*Complex.normSq z.cosh := by
    rw [Complex.normSq_apply,c,d,cosh_two_mul,cos_two_mul,← sq,← sq,mul_pow,mul_pow,cosh_sq,show sin z.im^2 = 1-cos z.im^2 by linarith [sin_sq_add_cos_sq z.im]]
    ring
  refine ⟨fun h => nz (by rw [e,h]; simp),?_⟩
  rw [Complex.div_re,Complex.div_im,a,b,c,d,e,sinh_two_mul,sin_two_mul]
  constructor
  · rw [← add_div,show sinh z.re*cos z.im*(cosh z.re*cos z.im)+cosh z.re*sin z.im*(sinh z.re*sin z.im) = sinh z.re*cosh z.re by
          linear_combination sinh z.re*cosh z.re*sin_sq_add_cos_sq z.im]; ring
  · rw [← sub_div,show cosh z.re*sin z.im*(cosh z.re*cos z.im)-sinh z.re*cos z.im*(sinh z.re*sin z.im) = sin z.im*cos z.im by
          linear_combination sin z.im*cos z.im*cosh_sq_sub_sinh_sq z.re]; ring
end Cedar.Verified.Interval
