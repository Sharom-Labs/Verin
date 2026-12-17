module
public import Cedar.Rules.InverseTrigonometric
public import Cedar.Rules.Hyperbolic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Chain rules for complex expressions along either real or complex variables.
Definedness and differentiability are separate: at a branch cut we require
continuity along the actual path, not membership in the open slit plane. -/
public section
namespace Cedar.Rules
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
variable {x : K} {u v : K → ℂ} {du dv : ℂ}

theorem derivativeConstant (x : K) (c : ℂ) : HasDerivAt (fun _ => c) 0 x := hasDerivAt_const _ _

omit [NormedAlgebra K ℂ] in
theorem derivativeVariable (x : K) : HasDerivAt (fun y => y) 1 x := hasDerivAt_id' _

theorem derivativeSum {ι : Type*} {s : Finset ι} {f : ι → K → ℂ} {d : ι → ℂ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, d i) x := HasDerivAt.fun_sum h

/-- Indices distinguish repeated factors; no division by a possibly vanishing factor. -/
theorem derivativeProduct {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → K → ℂ} {d : ι → ℂ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun y => ∏ i ∈ s, f i y) (∑ i ∈ s, (∏ j ∈ s.erase i, f j x)*d i) x :=
  HasDerivAt.fun_finsetProd h

/-- Differentiate an inverse branch via the forward map. This also covers
real paths lying entirely on a cut, where the outer map has no complex derivative. -/
lemma inversePath {f : ℂ → ℂ} {df : ℂ} (hu : HasDerivAt u du x) (hv : ContinuousAt v x)
    (hf : HasDerivAt f df (v x)) (nz : df ≠ 0) (eq : f ∘ v =ᶠ[𝓝 x] u) :
    HasDerivAt v (df⁻¹ * du) x := by
  let inv := (ContinuousLinearMap.toSpanSingleton ℂ (df⁻¹)).restrictScalars K
  have h := HasFDerivAt.of_comp_of_leftInverse hv (hf.hasFDerivAt.restrictScalars K) hu.hasFDerivAt eq
    (f'symm := inv) (fun y => by simp [inv,nz])
  simpa [inv,mul_comm] using h.hasDerivAt

theorem derivativeExp (h : HasDerivAt u du x) :
    HasDerivAt (fun t => Complex.exp (u t)) (Complex.exp (u x)*du) x :=
  (Complex.hasDerivAt_exp _).comp x h

theorem derivativeLog (h : HasDerivAt u du x) (nz : u x ≠ 0)
    (branch : ContinuousAt (fun t => Complex.log (u t)) x) :
    HasDerivAt (fun t => Complex.log (u t)) ((u x)⁻¹*du) x := by
  apply inversePath h branch (f := Complex.exp) _ nz
  · filter_upwards [h.continuousAt.eventually_ne nz] with t ht using Complex.exp_log ht
  · simpa [Complex.exp_log nz] using Complex.hasDerivAt_exp (Complex.log (u x))

theorem derivativeSin (h : HasDerivAt u du x) :
    HasDerivAt (fun t => Complex.sin (u t)) (Complex.cos (u x)*du) x := (Complex.hasDerivAt_sin _).comp x h

theorem derivativeCos (h : HasDerivAt u du x) :
    HasDerivAt (fun t => Complex.cos (u t)) (-Complex.sin (u x)*du) x := (Complex.hasDerivAt_cos _).comp x h

theorem derivativeSinh (h : HasDerivAt u du x) :
    HasDerivAt (fun t => Complex.sinh (u t)) (Complex.cosh (u x)*du) x := (Complex.hasDerivAt_sinh _).comp x h

theorem derivativeCosh (h : HasDerivAt u du x) :
    HasDerivAt (fun t => Complex.cosh (u t)) (Complex.sinh (u x)*du) x := (Complex.hasDerivAt_cosh _).comp x h

theorem derivativeTan (h : HasDerivAt u du x) (nz : Complex.cos (u x) ≠ 0) :
    HasDerivAt (fun t => Complex.sin (u t)/Complex.cos (u t))
      ((1+(Complex.sin (u x)/Complex.cos (u x))^2)*du) x := by
  convert (derivativeSin h).div (derivativeCos h) nz using 1
  · field_simp; ring

theorem derivativeTanh (h : HasDerivAt u du x) (nz : Complex.cosh (u x) ≠ 0) :
    HasDerivAt (fun t => Complex.sinh (u t)/Complex.cosh (u t))
      ((1-(Complex.sinh (u x)/Complex.cosh (u x))^2)*du) x := by
  convert (derivativeSinh h).div (derivativeCosh h) nz using 1
  · field_simp

/-- Both the base and the exponent may vary. -/
theorem derivativePower (h : HasDerivAt u du x) (k : HasDerivAt v dv x) (nz : u x ≠ 0)
    (branch : ContinuousAt (fun t => Complex.log (u t)) x) :
    HasDerivAt (fun t => u t ^ v t)
      (u x ^ v x * (dv * Complex.log (u x) + v x * du * (u x)⁻¹)) x := by
  have d := derivativeExp ((derivativeLog h nz branch).mul k)
  rw [Complex.cpow_def_of_ne_zero nz,show dv * Complex.log (u x) + v x * du * (u x)⁻¹ =
      (u x)⁻¹*du*v x+Complex.log (u x)*dv by ring]
  apply d.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually_ne nz] with t ht using Complex.cpow_def_of_ne_zero ht _

theorem derivativeConstantExponent (h : HasDerivAt u du x) (c : ℂ) (nz : u x ≠ 0)
    (branch : ContinuousAt (fun t => Complex.log (u t)) x) :
    HasDerivAt (fun t => u t ^ c) (c*u x^(c-1)*du) x := by
  have d := derivativePower h (derivativeConstant x c) nz branch
  convert d using 1; rw [Complex.cpow_sub _ _ nz,Complex.cpow_one]; ring

theorem derivativeConstantBase (c : ℂ) (h : HasDerivAt u du x) (nz : c ≠ 0) :
    HasDerivAt (fun t => c ^ u t) (c^u x*Complex.log c*du) x := by
  convert derivativePower (derivativeConstant x c) h nz continuousAt_const using 1; ring

/-- Integer powers require no logarithm, including at zero. -/
theorem derivativeNaturalPower (h : HasDerivAt u du x) (n : ℕ) :
    HasDerivAt (fun t => u t ^ n) ((n:ℂ)*u x^(n-1)*du) x := (hasDerivAt_pow n (u x)).comp x h

/-- The checkable varying-power guard. Membership at the point suffices:
continuity of the base keeps it in the open slit plane nearby. -/
theorem derivativePowerSlitPlane (h : HasDerivAt u du x) (k : HasDerivAt v dv x)
    (guard : u x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => u t ^ v t)
      (u x ^ v x * (dv * Complex.log (u x) + v x * du * (u x)⁻¹)) x :=
  derivativePower h k (Complex.slitPlane_ne_zero guard) (h.continuousAt.clog guard)
end Cedar.Rules
