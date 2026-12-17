module
public import Cedar.Verified.Box.Basic
public import Cedar.Verified.Trig.Inclusion
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic integer cedar_elementary_functions.enclosure
namespace Cedar.Verified.Box
open Enclosure Exp Real

open complex

theorem exponential {c t s k u v run} (env : Exp.Environment c t s run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : InputBall z.re a.real)
    (im : Window (-1048576) 1048576 z.im a.imaginary) (p : U64) (hp : p.val ≤ limit) :
    exp_box c t s k u v a p run ⦃ success (box z.exp) ⦄ := by
  unfold exp_box
  take_ok (Exp.inclusion env hr re p) with m hm
  apply spec_bind (isReal (z := z) (a := a) ⟨re.toHolds,im.toHolds⟩); intro b hb; split
  · rename_i e; apply spec_bind (liftReal hm); intro d hd
    have eq : (z.re:ℂ) = z := by simpa [hb e] using Complex.re_add_im z
    rw [Complex.ofReal_exp,eq] at hd; simp [hd]
  take_ok (Trig.inclusion tr hr im p) with r ht
  obtain ⟨i,j⟩ := r; simp only at ht; simp
  take_ok (mul_ball hm ht.2 p hp run hr) with x hx
  take_ok (mul_ball hm ht.1 p hp run hr) with y hy
  simp [box,Complex.exp_re,Complex.exp_im,hx,hy]

theorem components (z : ℂ) :
    z.sin.re = sin z.re*cosh z.im ∧ z.sin.im = cos z.re*sinh z.im ∧
    z.cos.re = cos z.re*cosh z.im ∧ z.cos.im = -(sin z.re*sinh z.im) := by
  have e := Complex.re_add_im z
  have a := Complex.sin_add (z.re:ℂ) (z.im*Complex.I)
  have b := Complex.cos_add (z.re:ℂ) (z.im*Complex.I)
  rw [e,Complex.sin_mul_I,Complex.cos_mul_I] at a b
  simp [a,b,← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_sinh,← Complex.ofReal_cosh]

theorem sine_cosine {c t s k u v run} (env : Exp.Environment c t s run) (tr : Trig.Environment k u v run)
    (hr : ready (some run)) {z : ℂ} {a : complex.Complex} (re : Window (-1048576) 1048576 z.re a.real)
    (im : InputBall z.im a.imaginary) (p : U64) (hp : p.val + 8 ≤ limit) :
    compute_sine_and_cosine c t s k u v a p run ⦃ success (fun r => box z.sin r.1 ∧ box z.cos r.2) ⦄ := by
  have lp : p.val ≤ limit := by omega
  unfold compute_sine_and_cosine
  take_ok (Trig.inclusion tr hr re p) with r ht
  obtain ⟨i,j⟩ := r; simp only at ht; simp
  apply spec_bind (isReal (z := z) (a := a) ⟨re.toHolds,im.toHolds⟩); intro b hb; split
  · rename_i e; apply spec_bind (liftReal ht.1); intro d hd; apply spec_bind (liftReal ht.2); intro f hf
    have eq : (z.re:ℂ) = z := by simpa [hb e] using Complex.re_add_im z
    rw [Complex.ofReal_sin,eq] at hd; rw [Complex.ofReal_cos,eq] at hf; simp [hd,hf]
  take_ok (hyp env hr im p hp) with r hh
  obtain ⟨l,m⟩ := r; simp only at hh; simp
  take_ok (mul_ball ht.1 hh.1 p lp run hr) with x hx
  take_ok (mul_ball ht.2 hh.2 p lp run hr) with y hy
  take_ok (mul_ball ht.2 hh.1 p lp run hr) with w hw
  take_ok (mul_ball ht.1 hh.2 p lp run hr) with q hq
  apply spec_bind (negative_ball hq); intro d hd
  obtain ⟨e,f,g,h⟩ := components z
  simp [box,e,f,g,h,hx,hy,hw,hd]
end Cedar.Verified.Box
