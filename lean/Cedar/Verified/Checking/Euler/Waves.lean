module
public import Cedar.Verified.Checking.Claim.Identity
public import Mathlib.Analysis.Complex.Trigonometric

/-! Values and *partial* domains. In particular Mathlib's totalized
    division is never taken to imply that tangent has no poles. -/
@[expose] public noncomputable section
namespace Cedar.Verified.Checking.Euler
open Complex Reading
variable {p q z : ℂ}

private theorem hyperbolic (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp z) :
    sinh z = (p*p-q*q)/(p*q+p*q) ∧ cosh z = (p*p+q*q)/(p*q+p*q) := by
  have nz : p*q+p*q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)
  rw [sinh,cosh,exp_neg,← e,inv_div]
  constructor <;> field_simp <;> ring

private theorem circular (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp (I*z)) :
    sin z = (p*p-q*q)/((p*q+p*q)*I) ∧ cos z = (p*p+q*q)/(p*q+p*q) := by
  have nz : p*q+p*q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)
  rw [sin,cos,neg_mul,mul_comm z I,exp_neg,← e,inv_div]
  constructor
  · field_simp; ring_nf; simp [I_sq]
  · field_simp; ring

theorem sine (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp (I*z)) :
    present ((p*q+p*q)*I ≠ 0) ((p*p-q*q)/((p*q+p*q)*I)) = .number (sin z) := by
  rw [(circular hp hq e).1,present,ite_eq_left]
  rw [← two_mul]; exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hp hq)) I_ne_zero

theorem cosine (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp (I*z)) :
    present (p*q+p*q ≠ 0) ((p*p+q*q)/(p*q+p*q)) = .number (cos z) := by
  rw [(circular hp hq e).2,present,ite_eq_left]
  rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)

theorem tangent (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp (I*z)) :
    present ((p*p+q*q)*I ≠ 0) ((p*p-q*q)/((p*p+q*q)*I)) = present (cos z ≠ 0) (tan z) := by
  have nz : p*q+p*q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)
  rw [tan,(circular hp hq e).1,(circular hp hq e).2]
  apply present_congr
  · simp [nz,I_ne_zero]
  · intro h; have := (div_ne_zero_iff.mp h).1; field_simp

theorem hypSine (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp z) :
    present (p*q+p*q ≠ 0) ((p*p-q*q)/(p*q+p*q)) = .number (sinh z) := by
  rw [(hyperbolic hp hq e).1,present,ite_eq_left]
  rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)

theorem hypCosine (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp z) :
    present (p*q+p*q ≠ 0) ((p*p+q*q)/(p*q+p*q)) = .number (cosh z) := by
  rw [(hyperbolic hp hq e).2,present,ite_eq_left]
  rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)

theorem hypTangent (hp : p ≠ 0) (hq : q ≠ 0) (e : p/q = exp z) :
    present (p*p+q*q ≠ 0) ((p*p-q*q)/(p*p+q*q)) = present (cosh z ≠ 0) (tanh z) := by
  have nz : p*q+p*q ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hp hq)
  rw [tanh,(hyperbolic hp hq e).1,(hyperbolic hp hq e).2]
  apply present_congr
  · simp [nz]
  · intro h; have := (div_ne_zero_iff.mp h).1; field_simp
