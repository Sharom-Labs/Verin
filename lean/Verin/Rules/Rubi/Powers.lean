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

lemma Regular.ne {u p : ℝ} (h : Regular u p) : u ≠ 0 :=
  h.elim ne_of_gt And.left

theorem power_real (x m : ℝ) (hx : 0 < x) (hm : m + 1 ≠ 0) :
    HasDerivAt (fun t => t ^ (m+1) / (m+1)) (x ^ m) x := by
  convert ((hasDerivAt_id' x).rpow_const (p := m+1) (.inl hx.ne')).div_const (m+1) using 1
  simp [hm]

theorem power_complex (x m : ℂ) (hx : x ∈ Complex.slitPlane) (hm : m + 1 ≠ 0) :
    HasDerivAt (fun t => t ^ (m+1) / (m+1)) (x ^ m) x := by
  convert ((hasDerivAt_id' x).cpow_const (c := m+1) hx).div_const (m+1) using 1
  simp [hm]

theorem linearPowerNondeg_real (a b x m : ℝ) (hx : 0 < a+b*x) (h : b*(m+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t) ^ (m+1) / (b*(m+1))) ((a+b*x)^m) x := by
  have d := ((hasDerivAt_id' x).const_mul b).const_add a
  convert (d.rpow_const (p := m+1) (.inl hx.ne')).div_const (b*(m+1)) using 1
  simp only [mul_one, add_sub_cancel_right]
  rw [mul_div_cancel_left₀ _ h]

theorem linearPowerNondeg_complex (a b x m : ℂ) (hx : a+b*x ∈ Complex.slitPlane)
    (h : b*(m+1) ≠ 0) :
    HasDerivAt (fun t => (a+b*t) ^ (m+1) / (b*(m+1))) ((a+b*x)^m) x := by
  have d := ((hasDerivAt_id' x).const_mul b).const_add a
  convert (d.cpow_const (c := m+1) hx).div_const (b*(m+1)) using 1
  simp only [mul_one, add_sub_cancel_right]
  rw [mul_comm _ b, ← mul_assoc, mul_div_cancel_left₀ _ h]

/-- Scale the integration coordinate, not the factors of a principal power.
In particular this does not assume `(c*x)^n = c^n*x^n`. -/
theorem rubi1132r83Nondeg_real (a b c d m n p x : ℝ) (hc : c ≠ 0)
    (R : ℝ → ℝ) (hR : HasDerivAt R ((d*(c*x)/c)^m * (a+b*(c*x)^n)^p) (c*x)) :
    HasDerivAt (fun t => R (c*t) / c) ((d*x)^m * (a+b*(c*x)^n)^p) x := by
  convert (hR.comp x ((hasDerivAt_id' x).const_mul c)).div_const c using 1
  dsimp
  rw [mul_one, mul_div_cancel_right₀ _ hc, mul_comm c x, ← mul_assoc, mul_div_cancel_right₀ _ hc]

theorem rubi1132r83Nondeg_complex (a b c d m n p x : ℂ) (hc : c ≠ 0)
    (R : ℂ → ℂ) (hR : HasDerivAt R ((d*(c*x)/c)^m * (a+b*(c*x)^n)^p) (c*x)) :
    HasDerivAt (fun t => R (c*t) / c) ((d*x)^m * (a+b*(c*x)^n)^p) x := by
  convert (hR.comp x ((hasDerivAt_id' x).const_mul c)).div_const c using 1
  dsimp
  rw [mul_one, mul_div_cancel_right₀ _ hc, mul_comm c x, ← mul_assoc, mul_div_cancel_right₀ _ hc]

theorem powerLogLinearNondeg_real (a b c d m n x : ℝ)
    (hd : Regular (d*x) m) (hn : Regular x n) (hc : 0 < c*x^n)
    (h : d*(m+1) ≠ 0) :
    HasDerivAt (fun t => (d*t)^(m+1) * (a+b*Real.log (c*t^n)) / (d*(m+1)) -
      b*n*(d*t)^(m+1) / (d*(m+1)^2)) ((d*x)^m * (a+b*Real.log (c*x^n))) x := by
  have D := ((hasDerivAt_id' x).const_mul d).rpow_const (p := m+1) (.inl hd.ne)
  have L := ((((hasDerivAt_id' x).rpow_const (p := n) (.inl hn.ne)).const_mul c).log hc.ne')
  have dl : HasDerivAt (fun t => Real.log (c*t^n)) (n/x) x := by
    convert L using 1
    have hcx := hc.ne'
    have hx := hn.ne
    rw [Real.rpow_sub_one hx]
    field_simp
    rw [mul_assoc, mul_div_cancel_right₀ _ hcx]
  convert (((D.mul ((dl.const_mul b).const_add a)).div_const (d*(m+1))).sub
    ((D.const_mul (b*n)).div_const (d*(m+1)^2))) using 1
  simp only [mul_one, add_sub_cancel_right, Real.rpow_add_one hd.ne]
  have hx := hn.ne
  obtain ⟨hd',hm⟩ := mul_ne_zero_iff.mp h
  field_simp
  ring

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
