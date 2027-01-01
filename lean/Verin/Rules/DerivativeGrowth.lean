module
public import Verin.Rules.LimitEquivalents
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Growth of a function known by its derivative. If `f' ~ g'`, `g' ≥ 0`, and
`g → ∞`, then `f ~ g`: l'Hôpital's rule at `∞/∞`, for equivalents. The
constant of integration does not matter, so each corollary holds for every
function with the stated derivative on a tail. -/
public section
namespace Verin.Rules
open Filter Topology Asymptotics

private lemma monotoneTail {u u' : ℝ → ℝ} {A : ℝ}
    (derivative : ∀ x, A ≤ x → HasDerivAt u (u' x) x) (nonneg : ∀ x, A ≤ x → 0 ≤ u' x) :
    MonotoneOn u (Set.Ici A) := by
  have inside {x : ℝ} (hx : x ∈ interior (Set.Ici A)) : A ≤ x := interior_subset hx
  refine monotoneOn_of_deriv_nonneg (convex_Ici A)
    (fun x hx => (derivative x hx).continuousAt.continuousWithinAt)
    (fun x hx => (derivative x (inside hx)).differentiableAt.differentiableWithinAt)
    fun x hx => ?_
  rw [(derivative x (inside hx)).deriv]
  exact nonneg x (inside hx)

theorem limitEquivalentFromDerivative {f g f' g' : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x)
    (nonneg : ∀ᶠ x in atTop, 0 ≤ g' x) (large : Tendsto g atTop atTop)
    (h : f' ~[atTop] g') : f ~[atTop] g := by
  refine IsLittleO.isEquivalent (isLittleO_iff.mpr fun ε hε => ?_)
  have half : 0 < ε / 2 := half_pos hε
  have small : ∀ᶠ x in atTop, ‖f' x - g' x‖ ≤ ε / 2 * ‖g' x‖ :=
    isLittleO_iff.mp h.isLittleO half
  obtain ⟨A, hA⟩ := eventually_atTop.mp (((hf.and hg).and nonneg).and small)
  have bound (x : ℝ) (hx : A ≤ x) : |f' x - g' x| ≤ ε / 2 * g' x := by
    have b := (hA x hx).2
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (hA x hx).1.2] at b
  have above : MonotoneOn (fun x => ε / 2 * g x - (f x - g x)) (Set.Ici A) :=
    monotoneTail (u' := fun x => ε / 2 * g' x - (f' x - g' x))
      (fun x hx => ((hA x hx).1.1.2.const_mul (ε / 2)).fun_sub
        ((hA x hx).1.1.1.fun_sub (hA x hx).1.1.2))
      fun x hx => sub_nonneg.mpr ((le_abs_self _).trans (bound x hx))
  have below : MonotoneOn (fun x => ε / 2 * g x + (f x - g x)) (Set.Ici A) :=
    monotoneTail (u' := fun x => ε / 2 * g' x + (f' x - g' x))
      (fun x hx => ((hA x hx).1.1.2.const_mul (ε / 2)).fun_add
        ((hA x hx).1.1.1.fun_sub (hA x hx).1.1.2))
      fun x hx => by linarith [neg_le_of_abs_le (bound x hx)]
  let K := |ε / 2 * g A| + |f A - g A|
  filter_upwards [eventually_ge_atTop A, large.eventually (eventually_ge_atTop (K / (ε / 2))),
    large.eventually (eventually_ge_atTop 0)] with x hx size pos
  have size' : K ≤ ε / 2 * g x := by
    have s := (div_le_iff₀ half).mp size
    rwa [mul_comm] at s
  have p : ε / 2 * g A - (f A - g A) ≤ ε / 2 * g x - (f x - g x) :=
    above (Set.mem_Ici.mpr le_rfl) hx hx
  have q : ε / 2 * g A + (f A - g A) ≤ ε / 2 * g x + (f x - g x) :=
    below (Set.mem_Ici.mpr le_rfl) hx hx
  have unfolded : K = |ε / 2 * g A| + |f A - g A| := rfl
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg pos, abs_le]
  constructor
  · linarith [neg_abs_le (ε / 2 * g A), neg_abs_le (f A - g A)]
  · linarith [neg_abs_le (ε / 2 * g A), le_abs_self (f A - g A)]

private lemma nearlyEqual {l : Filter ℝ} {u v ρ : ℝ → ℝ} (one : Tendsto ρ l (𝓝 1))
    (e : ∀ᶠ x in l, v x = ρ x * u x) : u ~[l] v :=
  (isEquivalent_iff_exists_eq_mul.mpr ⟨ρ, one, e⟩).symm

private lemma oneMinusInverse : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
  have t := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1
  rwa [sub_zero] at t

private lemma oneMinusNonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ 1 - x⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)

private lemma exponentialQuotient : Tendsto (fun x : ℝ => Real.exp x * x⁻¹) atTop atTop :=
  (Real.tendsto_exp_div_pow_atTop 1).congr fun x => by rw [pow_one, div_eq_mul_inv]

private lemma exponentialQuotientDerivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => Real.exp x * x⁻¹) (Real.exp x * x⁻¹ * (1 - x⁻¹)) x := by
  refine ((Real.hasDerivAt_exp x).fun_mul (hasDerivAt_inv hx)).congr_deriv ?_
  rw [← inv_pow]; ring

/-- `Ei x ~ exp(x)/x`. -/
theorem limitEquivalentExponentialIntegral {f : ℝ → ℝ}
    (derivative : ∀ᶠ x in atTop, HasDerivAt f (Real.exp x * x⁻¹) x) :
    f ~[atTop] fun x => Real.exp x * x⁻¹ := by
  refine limitEquivalentFromDerivative derivative
    ((eventually_ne_atTop 0).mono fun _ hx => exponentialQuotientDerivative hx) ?_
    exponentialQuotient (nearlyEqual oneMinusInverse
      (Eventually.of_forall fun x => mul_comm _ _))
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact mul_nonneg (mul_nonneg (Real.exp_pos x).le
    (inv_nonneg.mpr (zero_le_one.trans hx))) (oneMinusNonneg hx)

/-- A derivative `½·exp(x)·ρ(x)/x` with `ρ → 1`: `Shi` and `Chi`. -/
private lemma halfExponential {f ρ : ℝ → ℝ} (one : Tendsto ρ atTop (𝓝 1))
    (derivative : ∀ᶠ x in atTop, HasDerivAt f (ρ x * (1 / 2 * (Real.exp x * x⁻¹))) x) :
    f ~[atTop] fun x => 1 / 2 * (Real.exp x * x⁻¹) := by
  have first : (fun x => ρ x * (1 / 2 * (Real.exp x * x⁻¹))) ~[atTop]
      fun x => 1 / 2 * (Real.exp x * x⁻¹) :=
    IsEquivalent.symm (nearlyEqual one (Eventually.of_forall fun _ => rfl))
  have second : (fun x => 1 / 2 * (Real.exp x * x⁻¹)) ~[atTop]
      fun x => 1 / 2 * (Real.exp x * x⁻¹ * (1 - x⁻¹)) :=
    nearlyEqual oneMinusInverse (Eventually.of_forall fun x => by ring)
  refine limitEquivalentFromDerivative derivative ((eventually_ne_atTop 0).mono fun _ hx =>
    (exponentialQuotientDerivative hx).const_mul (1 / 2)) ?_
    (exponentialQuotient.const_mul_atTop one_half_pos) (first.trans second)
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact mul_nonneg one_half_pos.le (mul_nonneg (mul_nonneg (Real.exp_pos x).le
    (inv_nonneg.mpr (zero_le_one.trans hx))) (oneMinusNonneg hx))

private lemma decay : Tendsto (fun x : ℝ => Real.exp (-x) * Real.exp (-x)) atTop (𝓝 0) := by
  have t := Real.tendsto_exp_neg_atTop_nhds_zero.mul Real.tendsto_exp_neg_atTop_nhds_zero
  rwa [mul_zero] at t

private lemma exponentialInverse (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `Shi x ~ exp(x)/(2x)`. -/
theorem limitEquivalentHyperbolicSineIntegral {f : ℝ → ℝ}
    (derivative : ∀ᶠ x in atTop, HasDerivAt f (Real.sinh x * x⁻¹) x) :
    f ~[atTop] fun x => 1 / 2 * (Real.exp x * x⁻¹) := by
  have one := decay.const_sub 1
  rw [sub_zero] at one
  refine halfExponential one (derivative.mono fun x h => h.congr_deriv ?_)
  rw [Real.sinh_eq]
  linear_combination (1 / 2 * x⁻¹ * Real.exp (-x)) * exponentialInverse x

/-- `Chi x ~ exp(x)/(2x)`. -/
theorem limitEquivalentHyperbolicCosineIntegral {f : ℝ → ℝ}
    (derivative : ∀ᶠ x in atTop, HasDerivAt f (Real.cosh x * x⁻¹) x) :
    f ~[atTop] fun x => 1 / 2 * (Real.exp x * x⁻¹) := by
  have one := decay.const_add 1
  rw [add_zero] at one
  refine halfExponential one (derivative.mono fun x h => h.congr_deriv ?_)
  rw [Real.cosh_eq]
  linear_combination (-1 / 2 * x⁻¹ * Real.exp (-x)) * exponentialInverse x

/-- `li x ~ x/log x`. -/
theorem limitEquivalentLogarithmicIntegral {f : ℝ → ℝ}
    (derivative : ∀ᶠ x in atTop, HasDerivAt f (Real.log x)⁻¹ x) :
    f ~[atTop] fun x => x * (Real.log x)⁻¹ := by
  have logarithm := Real.tendsto_log_atTop
  have size : Tendsto (fun x : ℝ => x * (Real.log x)⁻¹) atTop atTop := by
    refine (exponentialQuotient.comp logarithm).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, Real.exp_log hx]
  have slope : ∀ᶠ x : ℝ in atTop, HasDerivAt (fun x => x * (Real.log x)⁻¹)
      ((1 - (Real.log x)⁻¹) * (Real.log x)⁻¹) x := by
    filter_upwards [eventually_gt_atTop 0,
      logarithm.eventually (eventually_ne_atTop 0)] with x hx hl
    refine ((hasDerivAt_id' x).fun_mul ((Real.hasDerivAt_log hx.ne').fun_inv hl)).congr_deriv ?_
    linear_combination (-(Real.log x)⁻¹ ^ 2) * mul_inv_cancel₀ hx.ne'
  refine limitEquivalentFromDerivative derivative slope ?_ size
    (nearlyEqual (oneMinusInverse.comp logarithm) (Eventually.of_forall fun _ => rfl))
  filter_upwards [logarithm.eventually (eventually_ge_atTop 1)] with x hx
  exact mul_nonneg (oneMinusNonneg hx) (inv_nonneg.mpr (zero_le_one.trans hx))

/-- `erfi x ~ exp(x²)/(√π·x)`, for the value Verin writes. -/
theorem limitEquivalentImaginaryError :
    (fun x : ℝ => (imaginaryErrorFunction (x : ℂ)).re) ~[atTop]
      fun x => Real.exp (x ^ 2) * (√Real.pi * x)⁻¹ := by
  have root : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have derivative (x : ℝ) : HasDerivAt (fun x : ℝ => (imaginaryErrorFunction (x : ℂ)).re)
      (2 / √Real.pi * Real.exp (x ^ 2)) x := by
    have h := hasDerivAtImaginaryErrorFunction (x : ℂ)
    have e : errorScale * Complex.exp ((x : ℂ) ^ 2) =
        ((2 / √Real.pi * Real.exp (x ^ 2) : ℝ) : ℂ) := by
      rw [errorScale]; push_cast; rfl
    rw [e] at h
    have real := h.real_of_complex
    rwa [Complex.ofReal_re] at real
  have slope {x : ℝ} (hx : x ≠ 0) :
      HasDerivAt (fun x => Real.exp (x ^ 2) * (√Real.pi * x)⁻¹)
        ((1 - 1 / 2 * (x ^ 2)⁻¹) * (2 / √Real.pi * Real.exp (x ^ 2))) x := by
    have p : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
      refine (hasDerivAt_pow 2 x).exp.congr_deriv ?_
      simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
    have q : HasDerivAt (fun x : ℝ => (√Real.pi * x)⁻¹)
        (-(√Real.pi * 1) / (√Real.pi * x) ^ 2) x :=
      ((hasDerivAt_id' x).const_mul √Real.pi).fun_inv (mul_ne_zero root.ne' hx)
    refine (p.fun_mul q).congr_deriv ?_
    linear_combination
      (2 * Real.exp (x ^ 2) * (√Real.pi)⁻¹) * mul_inv_cancel₀ hx -
        (Real.exp (x ^ 2) * (√Real.pi)⁻¹ * x⁻¹ ^ 2) * mul_inv_cancel₀ root.ne'
  have one : Tendsto (fun x : ℝ => 1 - 1 / 2 * (x ^ 2)⁻¹) atTop (𝓝 1) := by
    have s := ((tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (1 / 2)).const_sub 1
    rwa [mul_zero, sub_zero] at s
  have size : Tendsto (fun x : ℝ => Real.exp (x ^ 2) * (√Real.pi * x)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (exponentialQuotient.const_mul_atTop (inv_pos.mpr root))
    filter_upwards [eventually_ge_atTop 1] with x hx
    have pos : 0 < x := zero_lt_one.trans_le hx
    have grows : Real.exp x ≤ Real.exp (x ^ 2) :=
      Real.exp_le_exp.mpr (by rw [pow_two]; exact le_mul_of_one_le_left pos.le hx)
    calc (√Real.pi)⁻¹ * (Real.exp x * x⁻¹) = Real.exp x * (√Real.pi * x)⁻¹ := by
          rw [mul_inv]; ring
      _ ≤ Real.exp (x ^ 2) * (√Real.pi * x)⁻¹ :=
          mul_le_mul_of_nonneg_right grows (inv_nonneg.mpr (mul_pos root pos).le)
  refine limitEquivalentFromDerivative (Eventually.of_forall derivative)
    ((eventually_ne_atTop 0).mono fun _ hx => slope hx) ?_ size
    (nearlyEqual one (Eventually.of_forall fun _ => rfl))
  filter_upwards [one.eventually (lt_mem_nhds zero_lt_one)] with x hx
  exact mul_nonneg hx.le (mul_nonneg (div_nonneg zero_le_two root.le) (Real.exp_pos _).le)
end Verin.Rules
