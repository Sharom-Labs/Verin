module
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Verin.Rules.ErrorFunctions
public import Verin.Rules.Hyperbolic

/-! Asymptotic equivalents that may stand for a function inside products,
powers, sums, and logarithms. `f ~ g` is Mathlib's `IsEquivalent`:
`f - g = o(g)`. Exponentials are missing on purpose: `exp f ~ exp g` needs
`f - g → 0`, which `f ~ g` does not give. -/
@[expose] public section
namespace Verin.Rules
open Filter Topology Asymptotics

variable {α : Type*} {l : Filter α}

/-- Products of equivalents, of any length. -/
theorem limitEquivalentProduct {ι K : Type*} [NormedField K] (s : Finset ι)
    {f g : ι → α → K} (h : ∀ i ∈ s, f i ~[l] g i) :
    (fun x => ∏ i ∈ s, f i x) ~[l] fun x => ∏ i ∈ s, g i x :=
  IsEquivalent.finsetProd h

/-- Integer powers, also negative ones and also across a branch cut. -/
theorem limitEquivalentIntegerPower {K : Type*} [NormedField K] {f g : α → K}
    (h : f ~[l] g) (n : ℤ) (_defined : 0 ≤ n ∨ ∀ᶠ x in l, g x ≠ 0) :
    (fun x => f x ^ n) ~[l] fun x => g x ^ n := h.zpow n

/-- A sum against its dominant term `b`. Each ratio has a finite limit, and
the limits must not add up to zero: then nothing is known. -/
theorem limitEquivalentSum {ι K : Type*} [NormedField K] (s : Finset ι)
    {f g : ι → α → K} {b : α → K} {c : ι → K} (h : ∀ i ∈ s, f i ~[l] g i)
    (ratio : ∀ i ∈ s, Tendsto (fun x => g i x / b x) l (𝓝 (c i)))
    (total : ∑ i ∈ s, c i ≠ 0) :
    (fun x => ∑ i ∈ s, f i x) ~[l] fun x => (∑ i ∈ s, c i) * b x := by
  have each : ∀ i ∈ s, Tendsto (fun x => f i x / b x) l (𝓝 (c i)) := by
    intro i hi
    obtain ⟨φ, hφ, e⟩ := (h i hi).exists_eq_mul
    have t := hφ.mul (ratio i hi)
    rw [one_mul] at t
    refine t.congr' ?_
    filter_upwards [e] with x hx
    rw [hx, Pi.mul_apply, mul_div_assoc]
  have sum : Tendsto (fun x => ∑ i ∈ s, f i x / b x) l (𝓝 (∑ i ∈ s, c i)) :=
    tendsto_finsetSum s each
  have one := sum.div_const (∑ i ∈ s, c i)
  rw [div_self total] at one
  refine isEquivalent_of_tendsto_one (one.congr fun x => ?_)
  rw [Pi.div_apply, ← Finset.sum_div, div_div, mul_comm (b x)]

/-- Real powers of equivalents. The equivalent has to be positive: on the
negative axis the two sides of the cut differ. -/
theorem limitEquivalentPower {f g : α → ℝ} (h : f ~[l] g) (positive : ∀ᶠ x in l, 0 < g x)
    (p : ℝ) : (fun x => f x ^ p) ~[l] fun x => g x ^ p := by
  obtain ⟨φ, hφ, e⟩ := h.exists_eq_mul
  have t := hφ.rpow_const (p := p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at t
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun x => φ x ^ p, t, ?_⟩
  filter_upwards [e, positive, hφ.eventually (lt_mem_nhds zero_lt_one)] with x hx hg pos
  rw [hx, Pi.mul_apply, Pi.mul_apply, Real.mul_rpow pos.le hg.le]

/-- `log f ~ log g` where `|log g|` grows without bound: `g → ∞` or `g → 0⁺`.
At a finite nonzero limit it can fail (`g → 1`). -/
theorem limitEquivalentLog {f g : α → ℝ} (h : f ~[l] g) (positive : ∀ᶠ x in l, 0 < g x)
    (large : Tendsto (fun x => |Real.log (g x)|) l atTop) :
    (fun x => Real.log (f x)) ~[l] fun x => Real.log (g x) := by
  obtain ⟨φ, hφ, e⟩ := h.exists_eq_mul
  have t : Tendsto (fun x => Real.log (φ x)) l (𝓝 0) := by
    have s := (Real.continuousAt_log one_ne_zero).tendsto.comp hφ
    rwa [Real.log_one] at s
  have small : (fun x => Real.log (φ x)) =o[l] fun x => Real.log (g x) := by
    refine (t.isBigO_one ℝ).trans_isLittleO ?_
    exact (isLittleO_one_left_iff ℝ).mpr (large.congr fun x => (Real.norm_eq_abs _).symm)
  refine IsLittleO.isEquivalent (small.congr' ?_ EventuallyEq.rfl)
  filter_upwards [e, positive, hφ.eventually (lt_mem_nhds zero_lt_one)] with x hx hg pos
  rw [Pi.sub_apply, hx, Pi.mul_apply, Real.log_mul pos.ne' hg.ne', add_sub_cancel_right]

theorem limitEquivalentLogLarge {f g : α → ℝ} (h : f ~[l] g) (large : Tendsto g l atTop) :
    (fun x => Real.log (f x)) ~[l] fun x => Real.log (g x) :=
  limitEquivalentLog h (large.eventually (eventually_gt_atTop 0))
    (tendsto_abs_atTop_atTop.comp (Real.tendsto_log_atTop.comp large))

theorem limitEquivalentLogSmall {f g : α → ℝ} (h : f ~[l] g) (small : Tendsto g l (𝓝[>] 0)) :
    (fun x => Real.log (f x)) ~[l] fun x => Real.log (g x) :=
  limitEquivalentLog h (small.eventually self_mem_nhdsWithin)
    (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp small))

/-- Every solution of `w·exp w = z` that grows without bound is `~ log z`.
This is the principal Lambert branch at `+∞`. -/
theorem limitEquivalentLambert {w z : α → ℝ} (large : Tendsto w l atTop)
    (equation : ∀ᶠ x in l, w x * Real.exp (w x) = z x) : w ~[l] fun x => Real.log (z x) := by
  have small : (fun x => Real.log (w x)) =o[l] w :=
    Real.isLittleO_log_id_atTop.comp_tendsto large
  refine IsEquivalent.symm (IsLittleO.isEquivalent (small.congr' ?_ EventuallyEq.rfl))
  filter_upwards [equation, large.eventually (eventually_gt_atTop 0)] with x hx pos
  rw [Pi.sub_apply, ← hx, Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    add_sub_cancel_right]

/-- Between `log x` and `log (3·x)`, so equivalent to `log x`. -/
theorem limitEquivalentArsinh : Real.arsinh ~[atTop] Real.log := by
  have bounded : (fun x => Real.arsinh x - Real.log x) =O[atTop] fun _ => (1:ℝ) := by
    refine IsBigO.of_bound (Real.log 3) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have pos : 0 < x := lt_of_lt_of_le one_pos hx
    have root : 0 ≤ √(1 + x ^ 2) := Real.sqrt_nonneg _
    have upper : √(1 + x ^ 2) ≤ 2 * x :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by rw [mul_pow]; linarith [one_le_pow₀ hx (n := 2)]⟩
    have low : Real.log x ≤ Real.arsinh x :=
      Real.log_le_log pos (le_add_of_nonneg_right root)
    have high : Real.arsinh x ≤ Real.log 3 + Real.log x := by
      rw [← Real.log_mul (three_ne_zero : (3:ℝ) ≠ 0) pos.ne']
      exact Real.log_le_log (add_pos_of_pos_of_nonneg pos root) (by linarith)
    rw [norm_one, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr low)]
    linarith
  refine IsLittleO.isEquivalent (bounded.trans_isLittleO ?_)
  exact (isLittleO_one_left_iff ℝ).mpr
    (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)

/-- The value Verin writes is the complex logarithmic form, on the real axis. -/
theorem limitEquivalentArsinhValue :
    (fun x : ℝ => (arsinh (x : ℂ)).re) ~[atTop] Real.log :=
  limitEquivalentArsinh.congr_left
    (Eventually.of_forall fun x => by
      change Real.arsinh x = (arsinh (x : ℂ)).re
      rw [arsinhReal, Complex.ofReal_re])

/-- `arcosh x ~ log x`, for the value Verin writes with two square roots. -/
theorem limitEquivalentArcoshValue :
    (fun x : ℝ => (arcosh (x : ℂ)).re) ~[atTop] Real.log := by
  have real {x : ℝ} (hx : 1 ≤ x) :
      (arcosh (x : ℂ)).re = Real.log (x + √(x + 1) * √(x - 1)) := by
    unfold arcosh
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl,
      squareRootReal _ (by linarith), squareRootReal _ (by linarith),
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.log_ofReal_re]
  have bounded : (fun x : ℝ => (arcosh (x : ℂ)).re - Real.log x) =O[atTop]
      fun _ => (1:ℝ) := by
    refine IsBigO.of_bound (Real.log 3) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have pos : 0 < x := lt_of_lt_of_le one_pos hx
    have roots : 0 ≤ √(x + 1) * √(x - 1) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have upper : √(x + 1) * √(x - 1) ≤ x + 1 :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by linarith))
    have low : Real.log x ≤ Real.log (x + √(x + 1) * √(x - 1)) :=
      Real.log_le_log pos (le_add_of_nonneg_right roots)
    have high : Real.log (x + √(x + 1) * √(x - 1)) ≤ Real.log 3 + Real.log x := by
      rw [← Real.log_mul (three_ne_zero : (3:ℝ) ≠ 0) pos.ne']
      exact Real.log_le_log (add_pos_of_pos_of_nonneg pos roots) (by linarith)
    rw [real hx, norm_one, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr low)]
    linarith
  refine IsLittleO.isEquivalent (bounded.trans_isLittleO ?_)
  exact (isLittleO_one_left_iff ℝ).mpr
    (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)

private lemma tailQuotient {n s q : ℝ} (hn : n ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) :
    2 * q⁻¹ = -(2 / s) * n / -(n * s⁻¹ * q) := by
  rw [eq_div_iff (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hn (inv_ne_zero hs)) hq))]
  linear_combination (-2 * n * s⁻¹) * mul_inv_cancel₀ hq

/-- `erfc x ~ exp(-x²)/(√π·x)`: both sides vanish at `+∞`, and the quotient of
the derivatives is `2/(2 + x⁻²)`. -/
theorem limitEquivalentComplementaryError :
    (fun x : ℝ => (complementaryErrorFunction (x : ℂ)).re) ~[atTop]
      fun x => Real.exp (-x ^ 2) * (√Real.pi * x)⁻¹ := by
  have root : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have numerator (x : ℝ) : HasDerivAt (fun x : ℝ => (complementaryErrorFunction (x : ℂ)).re)
      (-(2 / √Real.pi) * Real.exp (-x ^ 2)) x := by
    have h := hasDerivAtComplementaryErrorFunction (x : ℂ)
    have e : -errorScale * Complex.exp (-((x : ℂ) ^ 2)) =
        ((-(2 / √Real.pi) * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
      rw [errorScale]; push_cast; rfl
    rw [e] at h
    have real := h.real_of_complex
    rwa [Complex.ofReal_re] at real
  have denominator {x : ℝ} (hx : x ≠ 0) :
      HasDerivAt (fun x => Real.exp (-x ^ 2) * (√Real.pi * x)⁻¹)
        (-(Real.exp (-x ^ 2) * (√Real.pi)⁻¹ * (2 + (x ^ 2)⁻¹))) x := by
    have p : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * -(2 * x)) x := by
      refine ((hasDerivAt_pow 2 x).fun_neg).exp.congr_deriv ?_
      simp only [Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
    have q : HasDerivAt (fun x : ℝ => (√Real.pi * x)⁻¹)
        (-(√Real.pi * 1) / (√Real.pi * x) ^ 2) x :=
      ((hasDerivAt_id' x).const_mul √Real.pi).fun_inv (mul_ne_zero root.ne' hx)
    refine (p.fun_mul q).congr_deriv ?_
    linear_combination
      (-2 * Real.exp (-x ^ 2) * (√Real.pi)⁻¹) * mul_inv_cancel₀ hx -
        (Real.exp (-x ^ 2) * (√Real.pi)⁻¹ * x⁻¹ ^ 2) * mul_inv_cancel₀ root.ne'
  have factor (x : ℝ) : 2 + (x ^ 2)⁻¹ ≠ 0 :=
    (add_pos_of_pos_of_nonneg two_pos (inv_nonneg.mpr (sq_nonneg x))).ne'
  refine isEquivalent_of_tendsto_one ?_
  change Tendsto (fun x : ℝ => (complementaryErrorFunction (x : ℂ)).re /
    (Real.exp (-x ^ 2) * (√Real.pi * x)⁻¹)) atTop (𝓝 1)
  refine HasDerivAt.lhopital_zero_atTop (Eventually.of_forall numerator)
    ((eventually_ne_atTop 0).mono fun _ hx => denominator hx) ?_
    complementaryErrorFunctionAtTop ?_ ?_
  · exact Eventually.of_forall fun x => neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
      (Real.exp_pos _).ne' (inv_ne_zero root.ne')) (factor x))
  · have first : Tendsto (fun x : ℝ => Real.exp (-x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have second : Tendsto (fun x : ℝ => (√Real.pi * x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop root)
    have product := first.mul second
    rwa [mul_zero] at product
  · have inverse : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have t : Tendsto (fun x : ℝ => 2 * (2 + (x ^ 2)⁻¹)⁻¹) atTop (𝓝 1) := by
      have s := ((inverse.const_add 2).inv₀ (by norm_num)).const_mul 2
      rwa [add_zero, mul_inv_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)] at s
    refine t.congr fun x => ?_
    exact tailQuotient (Real.exp_pos _).ne' root.ne' (factor x)
end Verin.Rules
