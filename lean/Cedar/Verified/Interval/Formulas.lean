module
public import Cedar.Verified.Interval.Principal
@[expose] public section
namespace Cedar.Verified.Interval
open Real
open Complex (I)

theorem acoshFormula (z : ℂ) {s t : ℂ} (es : s = principal (z-1)) (et : t = principal (z+1)) :
    (Rules.arcosh z).re = arsinh (s.re*t.re+s.im*t.im) ∧
    (Rules.arcosh z).im = Complex.arg ⟨t.re,s.im⟩ * 2 := by
  have a : s^2 = z-1 := es ▸ Rules.squareRootSquared _
  have b : t^2 = z+1 := et ▸ Rules.squareRootSquared _
  have eq : t^2-s^2 = 2 := by rw [a,b]; ring
  have e : Rules.arcosh z = Complex.log ((t+s)^2/2) := by
    change Complex.log (z+principal (z+1)*principal (z-1)) = _
    rw [← es,← et]; congr 1; linear_combination -a/2-b/2
  rw [e,Complex.log_re,Complex.log_im,logHalf eq,argHalf eq (by rw [et]; exact (branch _).1)]
  · constructor <;> [congr 1; skip] <;> ring
  intro h
  have c := congrArg Complex.im b; rw [sq,Complex.mul_im,h] at c; simp at c
  rw [es,principal,one_div,Complex.cpow_inv_two_im_eq_sqrt (by simp [c] : 0 ≤ (z-1).im)]; positivity

theorem asinFormula (z : ℂ) {s t : ℂ} (es : s = principal (1-z)) (et : t = principal (1+z)) :
    (Rules.arcsin z).re = Complex.arg ⟨s.re*t.re-s.im*t.im,z.re⟩ ∧
    (Rules.arcsin z).im = arsinh (s.re*t.im-s.im*t.re) := by
  have a : s^2 = 1-z := es ▸ Rules.squareRootSquared _
  have b : t^2 = 1+z := et ▸ Rules.squareRootSquared _
  have e : principal (1-z^2) = s*t := by rw [es,et,complementProduct]
  obtain ⟨l,h⟩ := asinAxis z; rw [e,Complex.mul_re] at l; refine ⟨l,?_⟩
  have eq : t^2-(-I*s)^2 = 2 := by rw [mul_pow,neg_sq,Complex.I_sq,a,b]; ring
  have k : (t+ -I*s)^2/2 = -I*(I*z+s*t) := by
    linear_combination b/2-a/2+(s^2/2+z)*Complex.I_sq
  have q := logHalf eq; rw [k,norm_mul,norm_neg,Complex.norm_I,one_mul] at q
  rw [h,e,q,← arsinh_neg]; congr 1; simp; ring

theorem acosFormula (z : ℂ) {s t : ℂ} (es : s = principal (1-z)) (et : t = principal (1+z)) :
    (Rules.arccos z).re = Complex.arg ⟨t.re,s.re⟩ * 2 ∧
    (Rules.arccos z).im = arsinh (t.re*s.im-t.im*s.re) := by
  have a : s^2 = 1-z := es ▸ Rules.squareRootSquared _
  have b : t^2 = 1+z := et ▸ Rules.squareRootSquared _
  have eq : t^2-(I*s)^2 = 2 := by rw [mul_pow,Complex.I_sq,a,b]; ring
  have e := argHalf eq (by rw [et]; exact (branch _).1) (by intro; simp [es,(branch (1-z)).1])
  have k : (t+I*s)^2/2 = z+I*(s*t) := by linear_combination b/2-a/2+s^2/2*Complex.I_sq
  have inv : (I*z+s*t)*(s*t-I*z) = 1 := by
    have u : (s*t)^2 = 1-z^2 := by rw [mul_pow,a,b]; ring
    linear_combination u-z^2*Complex.I_sq
  have h := (asinAxis z).1
  have v : principal (1-z^2) = s*t := by rw [es,et,complementProduct]
  have bounds : |(Rules.arcsin z).re| ≤ π/2 := by rw [h]; exact Complex.abs_arg_le_pi_div_two_iff.mpr (branch _).1
  have arg : (Rules.arcsin z).re = (I*z+s*t).arg := by
    change (-I * (I*z+principal (1-z^2)).log).re = _; simp [v,Complex.log_im]
  have lt := abs_le.mp bounds
  have j : (z+I*(s*t)).arg = π/2 - (Rules.arcsin z).re := by
    rw [show z+I*(s*t) = I*(I*z+s*t)⁻¹ by rw [inv_eq_of_mul_eq_one_right inv]; linear_combination z*Complex.I_sq]
    have nz := left_ne_zero_of_mul_eq_one inv
    have y : ((I*z+s*t)⁻¹).arg = -(Rules.arcsin z).re := by
      rw [Complex.arg_inv,← arg,ite_eq_right (by linarith [pi_pos])]
    rw [(Complex.arg_mul_eq_add_arg_iff Complex.I_ne_zero (inv_ne_zero nz)).mpr (by rw [y,Complex.arg_I]; constructor <;> linarith [pi_pos]),y,Complex.arg_I,sub_eq_add_neg]
  rw [k,j,Complex.mul_im,Complex.I_re,Complex.I_im] at e
  have u := (asinFormula z es et).2
  unfold Rules.arccos; simp [u] at e ⊢
  constructor
  · linarith
  · rw [← arsinh_neg]; congr 1; ring
end Cedar.Verified.Interval
