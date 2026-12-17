module
public import Cedar.Rules.Hyperbolic
public import Cedar.Rules.InverseTrigonometric
@[expose] public section
namespace Cedar.Verified.Interval
open Real
open Complex (I)
open scoped ComplexConjugate

/-- If uv is positive real, u and conj v lie on the same ray. -/
theorem ray {u v : ℂ} {r : ℝ} (eq : u*v = r) (p : 0 < r) :
    u ≠ 0 ∧ u+conj v ≠ 0 ∧ (u+conj v).arg = u.arg := by
  have a : u ≠ 0 := left_ne_zero_of_mul (eq ▸ (by exact_mod_cast p.ne') : u*v ≠ 0)
  have b : v ≠ 0 := right_ne_zero_of_mul (eq ▸ (by exact_mod_cast p.ne') : u*v ≠ 0)
  have pos : 0 < 1+Complex.normSq v/r := by have := Complex.normSq_nonneg v; positivity
  have e : u+conj v = (↑(1+Complex.normSq v/r):ℂ)*u := by
    push_cast; rw [← Complex.mul_conj]; have q : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp; rw [← eq]; ring
  rw [e]; exact ⟨a,mul_ne_zero (by exact_mod_cast pos.ne') a,Complex.arg_real_mul _ pos⟩

theorem halfAngle {t w : ℂ} (eq : t^2-w^2 = 2) :
    (⟨t.re,w.im⟩ : ℂ) ≠ 0 ∧ (t+w).arg = Complex.arg ⟨t.re,w.im⟩ := by
  have h := ray (u := t+w) (v := t-w) (r := 2) (by push_cast; linear_combination eq) (by norm_num)
  have e : t+w+conj (t-w) = (↑(2:ℝ):ℂ)*(⟨t.re,w.im⟩ : ℂ) := by apply Complex.ext <;> simp <;> ring
  rw [e,Complex.arg_real_mul _ (by norm_num : (0:ℝ) < 2)] at h
  exact ⟨right_ne_zero_of_mul h.2.1,h.2.2.symm⟩

theorem logHalf {t w : ℂ} (eq : t^2-w^2 = 2) :
    log ‖(t+w)^2/2‖ = arsinh (t.re*w.re+t.im*w.im) := by
  have e : (t+w)*(t-w) = 2 := by linear_combination eq
  have p := left_ne_zero_of_mul (show (t+w)*(t-w) ≠ 0 by rw [e]; norm_num)
  have a : 0 < ‖t+w‖^2/2 := by have := norm_pos_iff.mpr p; positivity
  have b := congrArg norm e; rw [norm_mul,Complex.norm_ofNat] at b
  have inv : (‖t+w‖^2/2)⁻¹ = ‖t-w‖^2/2 := by
    apply inv_eq_of_mul_eq_one_right; rw [show ‖t+w‖^2/2*(‖t-w‖^2/2) = (‖t+w‖*‖t-w‖)^2/4 by ring,b]; norm_num
  rw [norm_div,norm_pow,Complex.norm_ofNat,← arsinh_sinh (log _),Real.sinh_eq,exp_neg,exp_log a,inv]
  congr 1; rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp; ring

theorem argHalf {t w : ℂ} (eq : t^2-w^2 = 2) (h : 0 ≤ t.re) (cut : t.re = 0 → 0 ≤ w.im) :
    Complex.arg ((t+w)^2/2) = 2*Complex.arg ⟨t.re,w.im⟩ := by
  obtain ⟨nz,e⟩ := halfAngle eq
  have p := left_ne_zero_of_mul (show (t+w)*(t-w) ≠ 0 by rw [show (t+w)*(t-w) = 2 by linear_combination eq]; norm_num)
  have a : (t+w).arg+(t+w).arg ∈ Set.Ioc (-π) π := by
    rw [e]; obtain ⟨l,u⟩ := abs_le.mp ((Complex.abs_arg_le_pi_div_two_iff (z := ⟨t.re,w.im⟩)).mpr h)
    have ne : Complex.arg ⟨t.re,w.im⟩ ≠ -(π/2) := by
      intro x; obtain ⟨r,i⟩ := Complex.arg_eq_neg_pi_div_two_iff.mp x; exact i.not_ge (cut r)
    have := l.lt_of_ne ne.symm; constructor <;> linarith
  rw [div_eq_mul_inv,show (2:ℂ)⁻¹ = ↑((2:ℝ)⁻¹) by push_cast; rfl,Complex.arg_mul_real (by norm_num : (0:ℝ) < 2⁻¹),sq,
      (Complex.arg_mul_eq_add_arg_iff p p).mpr a,e,two_mul]
end Cedar.Verified.Interval
