module
public import Cedar.Verified.Checking.Jet.Path
import all Cedar.Verified.Checking.Gaussian

@[expose] public noncomputable section
open Filter Topology Asymptotics Aeneas Std Result
open cedar_checking.core.jet cedar_checking.core.gaussian
namespace Cedar.Verified.Checking.Jet
open Returned Identity Derivative
variable {α : Type} {s : Scale α} {a b c r : Sparse} {x y : Mono} {run : Poly.Exec} {k l : Usize}

open scoped ComplexConjugate

/-- A real polynomial with a simple zero and unit slope preserves the
    two sides of the cut, *even tangentially*. Merely knowing that
    f(z)/z tends to one would not justify splitting the logarithm. -/
theorem preserves_side {f : ℂ → ℂ} (real : ∀ z, f (conj z) = conj (f z))
    (slope : HasStrictDerivAt f 1 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), (f z).im < 0 ↔ z.im < 0 := by
  have t : Tendsto (fun z : ℂ => (z,conj z)) (𝓝 0) (𝓝 (0,0)) := by
    exact tendsto_id.prodMk_nhds (by simpa using Complex.continuous_conj.tendsto 0)
  have h := slope.hasStrictFDerivAt.isLittleO.bound (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [t.eventually h] with z hz
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_one,real,
    Complex.sub_conj,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs] at hz
  rw [abs_le,abs_of_pos (by norm_num : (0:ℝ)<2)] at hz
  cases le_total z.im 0 with
  | inl h => rw [abs_of_nonpos h] at hz; constructor <;> intro <;> linarith
  | inr h => rw [abs_of_nonneg h] at hz; constructor <;> intro <;> linarith

private theorem split_log {x y : ℂ} (nx : x ≠ 0) (ny : y ≠ 0)
    (pos : 0 < (y / x).re) (side : y.im < 0 ↔ x.im < 0) : Complex.log y = Complex.log x + Complex.log (y / x) := by
  have e : y / x = Complex.exp (Complex.log y - Complex.log x) := by
    rw [Complex.exp_sub,Complex.exp_log ny,Complex.exp_log nx]
  have a : -Real.pi < y.arg - x.arg ∧ y.arg - x.arg ≤ Real.pi := by
    by_cases h : x.im < 0
    · have u := Complex.arg_neg_iff.mpr h
      have v := Complex.arg_neg_iff.mpr (side.mpr h)
      constructor <;> linarith [Complex.neg_pi_lt_arg x,Complex.neg_pi_lt_arg y]
    have u := Complex.arg_nonneg_iff.mpr (le_of_not_gt h)
    have v := Complex.arg_nonneg_iff.mpr (le_of_not_gt (mt side.mp h))
    have ne : y.arg - x.arg ≠ -Real.pi := by
      intro eq
      rw [e,Complex.exp_re,Complex.sub_im,Complex.log_im,Complex.log_im,eq,Real.cos_neg,Real.cos_pi] at pos
      linarith [Real.exp_pos (Complex.log y - Complex.log x).re]
    constructor <;> grind [Complex.arg_le_pi]
  rw [e,Complex.log_exp (by simpa [Complex.log_im] using a.1) (by simpa [Complex.log_im] using a.2)]; ring

/-- The branch-sensitive split allowed on *both* sides. The checked unit
    tends to 1, and the adapter admits only conjugation-preserving polynomials. -/
theorem simple_log {f : ℂ → ℂ} (real : ∀ z, f (conj z) = conj (f z))
    (smooth : HasStrictDerivAt f (deriv f 0) 0)
    (unit : Tendsto (fun z => f z / z) (𝓝[≠] 0) (𝓝 1)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 ∧ Complex.log (f z) = Complex.log z + Complex.log (f z / z) := by
  have zero : f 0 = 0 := by
    have t : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
      have u := unit.mul (show Tendsto (fun x : ℂ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
      rw [mul_zero] at u
      exact u.congr' (eventually_mem_nhdsWithin.mono fun x hx => div_mul_cancel₀ _ hx)
    exact tendsto_nhds_unique (smooth.hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) t
  have de : deriv f 0 = 1 := tendsto_nhds_unique (by
    simpa [zero,div_eq_mul_inv,mul_comm] using! smooth.hasDerivAt.tendsto_slope_zero) unit
  rw [de] at smooth
  have pos := (Complex.continuous_re.tendsto _).comp unit
  filter_upwards [eventually_mem_nhdsWithin,(preserves_side real smooth).filter_mono nhdsWithin_le_nhds,
    pos.eventually (lt_mem_nhds (show 0 < (1:ℂ).re by simp))] with x hx side p
  change 0 < (f x / x).re at p
  have ny : f x ≠ 0 := by intro h; simp [h] at p
  exact ⟨ny,split_log hx ny p side⟩
