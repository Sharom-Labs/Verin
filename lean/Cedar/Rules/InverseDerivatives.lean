module
public import Cedar.Rules.Derivatives
public section
namespace Cedar.Rules
open Complex (I)
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
variable {x : K} {u : K → ℂ} {du : ℂ}

private lemma cosArcsinRoot (z : ℂ) : Complex.cos (arcsin z) = (1-z^2)^(1/2:ℂ) := by
  set r := (1-z^2)^(1/2:ℂ) with er
  have h : (I*z+r)*(-I*z+r) = 1 := by
    have e : r^2 = 1-z^2 := squareRootSquared _
    linear_combination e-z^2*Complex.I_sq
  have e := Complex.cos_add_sin_I (arcsin z)
  rw [sinArcsin,show arcsin z*I = Complex.log (I*z+r) by
    unfold arcsin; rw [← er]; linear_combination -Complex.log (I*z+r)*Complex.I_sq,
    Complex.exp_log (left_ne_zero_of_mul_eq_one h)] at e
  linear_combination e

private lemma coshArsinhRoot (z : ℂ) : Complex.cosh (arsinh z) = (1+z^2)^(1/2:ℂ) := by
  set r := (1+z^2)^(1/2:ℂ) with er
  have h : (z+r)*(-z+r) = 1 := by
    have e : r^2 = 1+z^2 := squareRootSquared _
    linear_combination e
  have e := Complex.cosh_add_sinh (arsinh z)
  rw [sinhArsinh,arsinh,← er,Complex.exp_log (left_ne_zero_of_mul_eq_one h)] at e
  rw [arsinh,← er]
  linear_combination e

private lemma sinhArcoshRoot (z : ℂ) :
    Complex.sinh (arcosh z) = (z+1)^(1/2:ℂ)*(z-1)^(1/2:ℂ) := by
  set r := (z+1)^(1/2:ℂ)*(z-1)^(1/2:ℂ) with er
  have h : (z+r)*(z-r) = 1 := by
    have e : r^2 = z^2-1 := by rw [er,mul_pow,squareRootSquared,squareRootSquared]; ring
    linear_combination -e
  have e := Complex.cosh_add_sinh (arcosh z)
  rw [coshArcosh,arcosh,← er,Complex.exp_log (left_ne_zero_of_mul_eq_one h)] at e
  rw [arcosh,← er]
  linear_combination e

private lemma rootNe {z : ℂ} (h : z ≠ 0) : z^(1/2:ℂ) ≠ 0 := by
  intro e; have t := squareRootSquared z; rw [e] at t; simp [← t] at h

theorem derivativeArcsin (h : HasDerivAt u du x) (nz : 1-u x^2 ≠ 0)
    (branch : ContinuousAt (fun t => arcsin (u t)) x) :
    HasDerivAt (fun t => arcsin (u t)) ((1-u x^2)^(-1/2:ℂ)*du) x := by
  rw [neg_div,Complex.cpow_neg]
  apply inversePath h branch (f := Complex.sin) _ (rootNe nz)
  · exact Eventually.of_forall fun t => sinArcsin _
  · rw [← cosArcsinRoot]; exact Complex.hasDerivAt_sin _

theorem derivativeArccos (h : HasDerivAt u du x) (nz : 1-u x^2 ≠ 0)
    (branch : ContinuousAt (fun t => arccos (u t)) x) :
    HasDerivAt (fun t => arccos (u t)) (-((1-u x^2)^(-1/2:ℂ))*du) x := by
  have c : ContinuousAt (fun t => arcsin (u t)) x := by
    simpa [ContinuousAt,arccos] using branch.const_sub ((Real.pi:ℂ)/2)
  simpa only [arccos,neg_mul] using (derivativeArcsin h nz c).const_sub ((Real.pi:ℂ)/2)

theorem derivativeArsinh (h : HasDerivAt u du x) (nz : 1+u x^2 ≠ 0)
    (branch : ContinuousAt (fun t => arsinh (u t)) x) :
    HasDerivAt (fun t => arsinh (u t)) ((1+u x^2)^(-1/2:ℂ)*du) x := by
  rw [neg_div,Complex.cpow_neg]
  apply inversePath h branch (f := Complex.sinh) _ (rootNe nz)
  · exact Eventually.of_forall fun t => sinhArsinh _
  · rw [← coshArsinhRoot]; exact Complex.hasDerivAt_sinh _

theorem derivativeArcosh (h : HasDerivAt u du x) (l : u x+1 ≠ 0) (r : u x-1 ≠ 0)
    (branch : ContinuousAt (fun t => arcosh (u t)) x) :
    HasDerivAt (fun t => arcosh (u t)) ((u x+1)^(-1/2:ℂ)*(u x-1)^(-1/2:ℂ)*du) x := by
  rw [neg_div,Complex.cpow_neg,Complex.cpow_neg,← mul_inv]
  apply inversePath h branch (f := Complex.cosh) _ (mul_ne_zero (rootNe l) (rootNe r))
  · exact Eventually.of_forall fun t => coshArcosh _
  · rw [← sinhArcoshRoot]; exact Complex.hasDerivAt_cosh _

private lemma tanAtArctan {z : ℂ} (hz : 1+z^2 ≠ 0) :
    let w := (arctanValue z).getD 0
    Complex.cos w ≠ 0 ∧ Complex.sin w / Complex.cos w = z := by
  obtain ⟨w,hw,e⟩ := tanArctan z hz
  have nz := (tanDomain w).mp (by simp [e])
  rw [tanAt _ nz] at e; simp [hw,nz,Option.some.inj e]

private lemma tanhAtArtanh {z : ℂ} (hz : 1-z^2 ≠ 0) :
    let w := (artanhValue z).getD 0
    Complex.cosh w ≠ 0 ∧ Complex.sinh w / Complex.cosh w = z := by
  obtain ⟨w,hw,e⟩ := tanhArtanh z hz
  have nz := (tanhDomain w).mp (by simp [e])
  rw [tanhAt _ nz] at e; simp [hw,nz,Option.some.inj e]

theorem derivativeArctan (h : HasDerivAt u du x) (nz : 1+u x^2 ≠ 0)
    (branch : ContinuousAt (fun t => (arctanValue (u t)).getD 0) x) :
    HasDerivAt (fun t => (arctanValue (u t)).getD 0) ((1+u x^2)⁻¹*du) x := by
  apply inversePath h branch (f := fun y => Complex.sin y / Complex.cos y) _ nz
  · filter_upwards [(continuousAt_const.add (h.continuousAt.pow 2)).eventually_ne nz] with t ht using (tanAtArctan ht).2
  · have d := derivativeTan (hasDerivAt_id' _) (tanAtArctan nz).1
    rw [(tanAtArctan nz).2,mul_one] at d; exact d

theorem derivativeArtanh (h : HasDerivAt u du x) (nz : 1-u x^2 ≠ 0)
    (branch : ContinuousAt (fun t => (artanhValue (u t)).getD 0) x) :
    HasDerivAt (fun t => (artanhValue (u t)).getD 0) ((1-u x^2)⁻¹*du) x := by
  apply inversePath h branch (f := fun y => Complex.sinh y / Complex.cosh y) _ nz
  · filter_upwards [(continuousAt_const.sub (h.continuousAt.pow 2)).eventually_ne nz] with t ht using (tanhAtArtanh ht).2
  · have d := derivativeTanh (hasDerivAt_id' _) (tanhAtArtanh nz).1
    rw [(tanhAtArtanh nz).2,mul_one] at d; exact d
end Cedar.Rules
