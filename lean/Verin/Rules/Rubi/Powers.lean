module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Provisional Verin semantics, not part of OSR. Use `HasDerivAt` rather
than an equation of totalized derivatives. All parameters are constants;
a residual integral stands for any local primitive with the stated derivative. -/
public section
namespace Verin.Rules.Rubi

/-- The intersection of the integer and fractional domains used when
shifting a real exponent. Negative bases are only for integer powers. -/
def Regular (u p : ℝ) : Prop := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The p = 1 specialization of the logarithmic recurrence. The OSR
complex record is unproved. The residual integrates just the power. -/
theorem rubi312r5Nondeg_complex (a b c d m n x : ℂ)
    (hd : d*x ∈ Complex.slitPlane) (hx : x ∈ Complex.slitPlane)
    (hc : c*x^n ∈ Complex.slitPlane) (h : d*(m+1) ≠ 0)
    (R : ℂ → ℂ) (hr : HasDerivAt R ((d*x)^m) x) :
    HasDerivAt (fun t => (d*t)^(m+1) * (a+b*Complex.log (c*t^n)) / (d*(m+1)) -
      b*n/(m+1) * R t) ((d*x)^m * (a+b*Complex.log (c*x^n))) x := by
  have D := ((hasDerivAt_id' x).const_mul d).cpow_const (c := m+1) hd
  have L := (((hasDerivAt_id' x).cpow_const (c := n) hx).const_mul c).clog hc
  have hn := Complex.slitPlane_ne_zero hx
  have dl : HasDerivAt (fun t => Complex.log (c*t^n)) (n/x) x := by
    convert L using 1
    have hcx := Complex.slitPlane_ne_zero hc
    rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, eq_div_iff hcx]
    field_simp
  convert (((D.mul ((dl.const_mul b).const_add a)).div_const (d*(m+1))).sub
    (hr.const_mul (b*n/(m+1)))) using 1
  simp only [mul_one, add_sub_cancel_right, Complex.cpow_add m 1 (Complex.slitPlane_ne_zero hd),
    Complex.cpow_one]
  obtain ⟨hd',hm⟩ := mul_ne_zero_iff.mp h
  field_simp
  ring

end Verin.Rules.Rubi
