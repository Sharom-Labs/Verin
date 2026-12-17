module
public import Cedar.Rules.Rubi.Powers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two highest-ranking direct (no residual) binomial formulas.
The resonance equation is multiplied through by n, which must be nonzero. -/
public section
namespace Cedar.Rules.Rubi

theorem rubi1132r3Nondeg_real (a b n p x : ℝ)
    (hx : Regular x n) (ha : Regular (a+b*x^n) p) (h : b*n*(p+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t^n)^(p+1) / (b*n*(p+1)))
      (x^(n-1)*(a+b*x^n)^p) x := by
  have A := ((((hasDerivAt_id' x).rpow_const (p := n) (.inl hx.ne)).const_mul b).const_add a).rpow_const
     (p := (p+1)) (.inl ha.ne)
  convert A.div_const (b*n*(p+1)) using 1
  simp only [one_mul, add_sub_cancel_right]
  rw [eq_div_iff h]
  ring

theorem rubi1132r6Nondeg_real (a b c m n p x : ℝ)
    (hx : Regular x n) (hc : Regular (c*x) m) (ha : Regular (a+b*x^n) p)
    (hs : m+1+n*(p+1) = 0) (h : a*c*(m+1) ≠ 0) :
    HasDerivAt (fun t => (c*t)^(m+1)*(a+b*t^n)^(p+1) / (a*c*(m+1)))
      ((c*x)^m*(a+b*x^n)^p) x := by
  have C := ((hasDerivAt_id' x).const_mul c).rpow_const (p := (m+1)) (.inl hc.ne)
  have A := ((((hasDerivAt_id' x).rpow_const (p := n) (.inl hx.ne)).const_mul b).const_add a).rpow_const
     (p := (p+1)) (.inl ha.ne)
  convert (C.mul A).div_const (a*c*(m+1)) using 1
  have hz := hx.ne
  simp only [mul_one, one_mul, add_sub_cancel_right, eq_div_iff h, Real.rpow_add_one hc.ne, Real.rpow_add_one ha.ne, Real.rpow_sub_one hz]
  field_simp
  linear_combination -b*c*(c*x)^m*(a+b*x^n)^p*x^n * hs

theorem linLinPow_real (a b c d m n x : ℝ)
    (ha : Regular (a+b*x) m) (hc : Regular (c+d*x) n) (hs : m+n+2 = 0) (h : (b*c-a*d)*(m+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t)^(m+1)*(c+d*t)^(n+1) / ((b*c-a*d)*(m+1)))
      ((a+b*x)^m*(c+d*x)^n) x := by
  have A := (((hasDerivAt_id' x).const_mul b).const_add a).rpow_const
     (p := (m+1)) (.inl ha.ne)
  have C := (((hasDerivAt_id' x).const_mul d).const_add c).rpow_const (p := (n+1)) (.inl hc.ne)
  convert (A.mul C).div_const ((b*c-a*d)*(m+1)) using 1
  simp only [mul_one, add_sub_cancel_right, eq_div_iff h, Real.rpow_add_one ha.ne, Real.rpow_add_one hc.ne]
  linear_combination -d*(a+b*x)*(a+b*x)^m*(c+d*x)^n * hs

theorem rubi1132r3Nondeg_complex (a b n p x : ℂ)
    (hx : x ∈ Complex.slitPlane) (ha : a+b*x^n ∈ Complex.slitPlane) (h : b*n*(p+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t^n)^(p+1) / (b*n*(p+1)))
      (x^(n-1)*(a+b*x^n)^p) x := by
  have A := ((((hasDerivAt_id' x).cpow_const (c := n) hx).const_mul b).const_add a).cpow_const
     (c := (p+1)) ha
  convert A.div_const (b*n*(p+1)) using 1
  simp only [mul_one, add_sub_cancel_right]
  rw [eq_div_iff h]
  ring

theorem rubi1132r6Nondeg_complex (a b c m n p x : ℂ)
    (hx : x ∈ Complex.slitPlane) (hc : c*x ∈ Complex.slitPlane) (ha : a+b*x^n ∈ Complex.slitPlane)
    (hs : m+1+n*(p+1) = 0) (h : a*c*(m+1) ≠ 0) :
    HasDerivAt (fun t => (c*t)^(m+1)*(a+b*t^n)^(p+1) / (a*c*(m+1)))
      ((c*x)^m*(a+b*x^n)^p) x := by
  have C := ((hasDerivAt_id' x).const_mul c).cpow_const (c := (m+1)) hc
  have A := ((((hasDerivAt_id' x).cpow_const (c := n) hx).const_mul b).const_add a).cpow_const
     (c := (p+1)) ha
  convert (C.mul A).div_const (a*c*(m+1)) using 1
  have hz := Complex.slitPlane_ne_zero hx
  simp only [mul_one, add_sub_cancel_right, eq_div_iff h, Complex.cpow_add m 1 (Complex.slitPlane_ne_zero hc),
    Complex.cpow_add p 1 (Complex.slitPlane_ne_zero ha), Complex.cpow_sub n 1 hz, Complex.cpow_one]
  field_simp
  linear_combination -b*c*(c*x)^m*(a+b*x^n)^p*x^n * hs

theorem linLinPow_complex (a b c d m n x : ℂ)
    (ha : a+b*x ∈ Complex.slitPlane) (hc : c+d*x ∈ Complex.slitPlane) (hs : m+n+2 = 0) (h : (b*c-a*d)*(m+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t)^(m+1)*(c+d*t)^(n+1) / ((b*c-a*d)*(m+1)))
      ((a+b*x)^m*(c+d*x)^n) x := by
  have A := (((hasDerivAt_id' x).const_mul b).const_add a).cpow_const
     (c := (m+1)) ha
  have C := (((hasDerivAt_id' x).const_mul d).const_add c).cpow_const (c := (n+1)) hc
  convert (A.mul C).div_const ((b*c-a*d)*(m+1)) using 1
  simp only [mul_one, add_sub_cancel_right, eq_div_iff h, Complex.cpow_add m 1 (Complex.slitPlane_ne_zero ha),
    Complex.cpow_add n 1 (Complex.slitPlane_ne_zero hc), Complex.cpow_one]
  linear_combination -d*(a+b*x)*(a+b*x)^m*(c+d*x)^n * hs

end Cedar.Rules.Rubi
