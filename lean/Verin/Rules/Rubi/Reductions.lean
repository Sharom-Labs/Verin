module
public import Verin.Rules.Rubi.Powers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Verin extensions of Rubi reduction formulas, not OSR v1. The residual
hypotheses are local, so these lemmas do not assume termination. Ordering
predicates on exponents are search heuristics, not needed for the identities. -/
public section
namespace Verin.Rules.Rubi

private lemma raised (a b x m : ℝ) (ha : Regular (a+b*x) m) :
    HasDerivAt (fun t => (a+b*t)^(m+1)) (b*(m+1)*(a+b*x)^m) x := by
  simpa using ((((hasDerivAt_id' x).const_mul b).const_add a).rpow_const
    (p := m+1) (.inl ha.ne))

private lemma basic (a b x m : ℝ) (ha : Regular (a+b*x) m) :
    HasDerivAt (fun t => (a+b*t)^m) (b*m*((a+b*x)^m / (a+b*x))) x := by
  simpa only [mul_one, Real.rpow_sub_one ha.ne] using
    ((((hasDerivAt_id' x).const_mul b).const_add a).rpow_const (p := m) (.inl ha.ne))

theorem rubi1113r26Nondeg_real (a b c d e f m n p x : ℝ)
    (ha : Regular (a+b*x) m) (hc : Regular (c+d*x) n) (he : Regular (e+f*x) p)
    (h : (m+1)*(b*e-a*f) ≠ 0) (R : ℝ → ℝ)
    (hr : HasDerivAt R ((a+b*x)^(m+1)*(c+d*x)^(n-1)*(e+f*x)^p *
      (d*e*n + c*f*(m+p+2) + d*f*(m+n+p+2)*x)) x) :
    HasDerivAt (fun t => ((a+b*t)^(m+1)*(c+d*t)^n*(e+f*t)^(p+1) - R t) /
      ((m+1)*(b*e-a*f))) ((a+b*x)^m*(c+d*x)^n*(e+f*x)^p) x := by
  convert (((((raised a b x m ha).mul (basic c d x n hc)).mul
    (raised e f x p he)).sub hr).div_const ((m+1)*(b*e-a*f))) using 1
  simp only [Pi.mul_apply]
  rw [eq_div_iff h, Real.rpow_add_one ha.ne, Real.rpow_add_one he.ne, Real.rpow_sub_one hc.ne]
  have hn := hc.ne
  rw [mul_comm d] at hn
  field_simp
  ring

theorem rubi1113r28Nondeg_real (a b c d e f m n p x : ℝ)
    (ha : Regular (a+b*x) m) (hc : Regular (c+d*x) n) (he : Regular (e+f*x) p)
    (h : f*(m+n+p+1) ≠ 0) (R : ℝ → ℝ)
    (hr : HasDerivAt R ((a+b*x)^(m-1)*(c+d*x)^(n-1)*(e+f*x)^p *
      (c*m*(b*e-a*f) + a*n*(d*e-c*f) + (d*m*(b*e-a*f)+b*n*(d*e-c*f))*x)) x) :
    HasDerivAt (fun t => ((a+b*t)^m*(c+d*t)^n*(e+f*t)^(p+1) - R t) /
      (f*(m+n+p+1))) ((a+b*x)^m*(c+d*x)^n*(e+f*x)^p) x := by
  convert (((((basic a b x m ha).mul (basic c d x n hc)).mul
    (raised e f x p he)).sub hr).div_const (f*(m+n+p+1))) using 1
  simp only [Pi.mul_apply]
  rw [eq_div_iff h, Real.rpow_sub_one ha.ne, Real.rpow_add_one he.ne, Real.rpow_sub_one hc.ne]
  have hn := hc.ne
  rw [mul_comm d] at hn
  have hm := ha.ne
  field_simp
  ring

theorem rubi1135r30Nondeg_real (a b c d e f n p q r x : ℝ)
    (ha : Regular (a+b*x^n) p) (hc : Regular (c+d*x^n) q) (hb : b ≠ 0)
    (R S : ℝ → ℝ)
    (hr : HasDerivAt R ((a+b*x^n)^(p+1)*(c+d*x^n)^(q-1)*(e+f*x^n)^r) x)
    (hs : HasDerivAt S ((a+b*x^n)^p*(c+d*x^n)^(q-1)*(e+f*x^n)^r) x) :
    HasDerivAt (fun t => d/b * R t + (b*c-a*d)/b * S t)
      ((a+b*x^n)^p*(c+d*x^n)^q*(e+f*x^n)^r) x := by
  convert (hr.const_mul (d/b)).add (hs.const_mul ((b*c-a*d)/b)) using 1
  rw [Real.rpow_add_one ha.ne, Real.rpow_sub_one hc.ne]
  have hn := hc.ne
  rw [mul_comm d] at hn
  field_simp
  ring

theorem splitBinomial_real (a b c d e f n p q x : ℝ) (R S : ℝ → ℝ)
    (hr : HasDerivAt R ((a+b*x^n)^p*(c+d*x^n)^q) x)
    (hs : HasDerivAt S (x^n*(a+b*x^n)^p*(c+d*x^n)^q) x) :
    HasDerivAt (fun t => e * R t + f * S t)
      ((a+b*x^n)^p*(c+d*x^n)^q*(e+f*x^n)) x := by
  convert (hr.const_mul e).add (hs.const_mul f) using 1
  ring

set_option maxHeartbeats 800000 in
theorem rubi1113r25Nondeg_real (a b c d e f m n p x : ℝ)
    (ha : Regular (a+b*x) m) (hc : Regular (c+d*x) n) (he : Regular (e+f*x) p)
    (h : b*(b*e-a*f)*(m+1) ≠ 0) (R : ℝ → ℝ)
    (hr : HasDerivAt R ((a+b*x)^(m+1)*(c+d*x)^(n-2)*(e+f*x)^p *
      (a*d*(d*e*(n-1)+c*f*(p+1)) + b*c*(d*e*(m-n+2)-c*f*(m+p+2)) +
       d*(a*d*f*(n+p)+b*(d*e*(m+1)-c*f*(m+n+p+1)))*x)) x) :
    HasDerivAt (fun t => ((b*c-a*d)*((a+b*t)^(m+1)*(c+d*t)^(n-1)*(e+f*t)^(p+1)) + R t) /
      (b*(b*e-a*f)*(m+1))) ((a+b*x)^m*(c+d*x)^n*(e+f*x)^p) x := by
  have D := (((hasDerivAt_id' x).const_mul d).const_add c).rpow_const (p := n-1) (.inl hc.ne)
  convert ((((((raised a b x m ha).mul D).mul (raised e f x p he)).const_mul
    (b*c-a*d)).add hr).div_const (b*(b*e-a*f)*(m+1))) using 1
  simp only [Pi.mul_apply, mul_one, eq_div_iff h, Real.rpow_add_one ha.ne,
    Real.rpow_add_one he.ne, show n-2 = n-1-1 by ring, Real.rpow_sub_one hc.ne]
  have hn := hc.ne
  rw [mul_comm d] at hn
  field_simp
  ring

theorem binomPowLinNondeg_real (a b c d e m n p x : ℝ)
    (he : Regular (e*x) m) (hn : Regular x n) (ha : Regular (a+b*x^n) p)
    (h : b*e*(m+n*(p+1)+1) ≠ 0) (R : ℝ → ℝ)
    (hr : HasDerivAt R ((e*x)^m*(a+b*x^n)^p) x) :
    HasDerivAt (fun t => d*((e*t)^(m+1)*(a+b*t^n)^(p+1)) / (b*e*(m+n*(p+1)+1)) -
      (a*d*(m+1)-b*c*(m+n*(p+1)+1))/(b*(m+n*(p+1)+1))*R t)
      ((e*x)^m*(a+b*x^n)^p*(c+d*x^n)) x := by
  have D := ((hasDerivAt_id' x).const_mul e).rpow_const (p := m+1) (.inl he.ne)
  have A := ((((hasDerivAt_id' x).rpow_const (p := n) (.inl hn.ne)).const_mul b).const_add a).rpow_const
    (p := p+1) (.inl ha.ne)
  convert ((((D.mul A).const_mul d).div_const (b*e*(m+n*(p+1)+1))).sub
    (hr.const_mul ((a*d*(m+1)-b*c*(m+n*(p+1)+1))/(b*(m+n*(p+1)+1))))) using 1
  simp only [mul_one, one_mul, add_sub_cancel_right, Real.rpow_add_one he.ne,
    Real.rpow_add_one ha.ne, Real.rpow_sub_one hn.ne]
  have hx := hn.ne
  obtain ⟨⟨hb,he'⟩,hk⟩ := (mul_ne_zero_iff.trans (and_congr_left' mul_ne_zero_iff)).mp h
  field_simp
  ring

end Verin.Rules.Rubi
