module
public import Verin.Rules.EllipticCentral
public import Verin.Rules.EllipticCompleteSeries
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Verin.Rules
open Verin.EllipticCompleteSeries
open Filter Set MeasureTheory
open scoped Topology Interval

private theorem complete_series_zero (c : ℕ → ℂ) : value c 0 = c 0 := by
  unfold value
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

theorem completeEllipticFirstAtParameterZero : K 0 = (Real.pi : ℂ) / 2 := by
  rw [K, complete_series_zero, moment, mul_one]

theorem completeEllipticSecondAtParameterZero : E 0 = (Real.pi : ℂ) / 2 := by
  rw [E, complete_series_zero]
  norm_num [second, moment]

private theorem moment_wallis (n : ℕ) :
    (2*(n : ℂ)+1) * moment n * (Real.Wallis.W n : ℂ) = 1 := by
  induction n with
  | zero => simp [Real.Wallis.W, moment]
  | succ n ih =>
    rw [moment, Real.Wallis.W_succ]
    push_cast
    have h1 : (2 : ℂ)*(n : ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : 0 < 2*n+1).ne'
    have h2 : (2 : ℂ)*(n : ℂ)+2 ≠ 0 := by exact_mod_cast (by positivity : 0 < 2*n+2).ne'
    have h3 : (2 : ℂ)*(n : ℂ)+3 ≠ 0 := by exact_mod_cast (by positivity : 0 < 2*n+3).ne'
    have h4 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [show 2*((n : ℂ)+1)+1 = 2*(n : ℂ)+3 by ring,
      show 2*((n : ℂ)+1) = 2*(n : ℂ)+2 by ring]
    calc
      _ = (2*(n : ℂ)+1) * moment n * (Real.Wallis.W n : ℂ) := by
        field_simp [h1, h2, h3, h4]
      _ = 1 := ih

private theorem second_partial_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), second moment k) = (2*(n : ℂ)+1) * moment n := by
  induction n with
  | zero => norm_num [moment, second]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, second, moment]
    push_cast
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hm : (2 : ℂ)*(n : ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : 0 < 2*n+1).ne'
    rw [show (1 : ℂ)-2*((n : ℂ)+1) = -(2*(n : ℂ)+1) by ring]
    field_simp [hn, hm]
    ring

/-- The second-kind boundary series really converges: its partial sums are
    the reciprocals of the Wallis products. -/
theorem completeEllipticSecondAtParameterOneHasSum : HasSum (second moment) ((Real.pi : ℂ) / 2)⁻¹ := by
  let f (n : ℕ) := (Real.Wallis.W n)⁻¹ - (Real.Wallis.W (n+1))⁻¹
  have hf (n : ℕ) : 0 ≤ f n := by
    apply sub_nonneg.mpr
    apply inv_anti₀ (Real.Wallis.W_pos n)
    rw [Real.Wallis.W_succ]
    conv_lhs => rw [← mul_one (Real.Wallis.W n)]
    apply mul_le_mul_of_nonneg_left _ (Real.Wallis.W_pos n).le
    rw [div_mul_div_comm]
    have h1 : 0 < (2 : ℝ) * n + 1 := by positivity
    have h3 : 0 < (2 : ℝ) * n + 3 := by positivity
    apply (le_div_iff₀ (mul_pos h1 h3)).2
    nlinarith
  have hp (n : ℕ) : (2*(n : ℂ)+1) * moment n = ((Real.Wallis.W n)⁻¹ : ℝ) := by
    push_cast
    exact eq_inv_of_mul_eq_one_left (moment_wallis n)
  have ht (n : ℕ) : (f n : ℂ) = -second moment (n+1) := by
    change (((Real.Wallis.W n)⁻¹ - (Real.Wallis.W (n+1))⁻¹ : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, ← hp, ← hp, ← second_partial_sum, ← second_partial_sum,
      Finset.sum_range_succ (n := n+1)]
    ring
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, f k) = 1 - (Real.Wallis.W n)⁻¹ := by
    induction n with
    | zero => simp [Real.Wallis.W]
    | succ n ih => rw [Finset.sum_range_succ, ih]; unfold f; ring
  have hr : HasSum f (1 - (Real.pi / 2)⁻¹) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf, show (fun n => ∑ k ∈ Finset.range n, f k) =
      (fun n => 1 - (Real.Wallis.W n)⁻¹) from funext hsum]
    exact (Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ Real.pi_div_two_pos.ne').const_sub 1
  have hc : HasSum (fun n => -second moment (n+1)) ((1 - (Real.pi / 2)⁻¹ : ℝ) : ℂ) :=
    by simpa only [ht] using (Complex.hasSum_ofReal.mpr hr)
  apply (hasSum_nat_add_iff' 1).mp
  convert hc.neg using 1 <;> simp [second, moment]

theorem completeEllipticSecondAtParameterOne : E 1 = 1 := by
  rw [E, value, tsum_congr (fun n => by rw [one_pow, mul_one]),
    completeEllipticSecondAtParameterOneHasSum.tsum_eq, mul_inv_cancel₀]
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)

/-- On its real domain, the amplitude is integrated in the angle itself,
    with no reduction modulo a period. -/
noncomputable def ellipticFirstReal (φ m : ℝ) : ℝ :=
  ∫ t in 0..φ, (Real.sqrt (1 - m * Real.sin t ^ 2))⁻¹

noncomputable def ellipticSecondReal (φ m : ℝ) : ℝ :=
  ∫ t in 0..φ, Real.sqrt (1 - m * Real.sin t ^ 2)

theorem ellipticFirstAtParameterZero (φ : Option ℝ) :
    φ.map (fun t => ellipticFirstReal t 0) = φ := by
  cases φ <;> simp [ellipticFirstReal]

theorem ellipticSecondAtParameterZero (φ : Option ℝ) :
    φ.map (fun t => ellipticSecondReal t 0) = φ := by
  cases φ <;> simp [ellipticSecondReal]

private theorem eq_on_amplitude_interval {f g d : ℝ → ℂ} {φ : ℝ}
    (hf : ∀ t ∈ uIcc 0 φ, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ uIcc 0 φ, HasDerivAt g (d t) t)
    (h : f 0 = g 0) : f φ = g φ := by
  have hh : ∀ t ∈ uIcc 0 φ, f t - g t = f (min 0 φ) - g (min 0 φ) :=
    constant_of_has_deriv_right_zero (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' : t ∈ uIcc 0 φ := ⟨ht.1, ht.2.le⟩
        change HasDerivWithinAt (f - g) 0 (Ici t) t
        simpa only [sub_self] using ((hf t ht').sub (hg t ht')).hasDerivWithinAt)
  exact sub_eq_zero.mp ((hh φ right_mem_uIcc).trans ((hh 0 left_mem_uIcc).symm.trans (sub_eq_zero.mpr h)))

private theorem amplitude_root_cast {u : ℝ} (hu : 0 ≤ u) :
    Verin.EllipticCentral.root (u : ℂ) = (Real.sqrt u : ℂ) := by
  rw [Verin.EllipticCentral.root, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_inv,
    ← Complex.ofReal_cpow hu, Real.sqrt_eq_rpow]
  norm_num

/-- The usual real integrals agree with the central chart on a segment
    inside its strip on which the real radicand is positive. -/
theorem ellipticReal_agrees_on_central_chart (φ m : ℝ) (hφ : |φ| < Real.pi / 2)
    (hm : ∀ t ∈ uIcc 0 φ, 0 < 1 - m * Real.sin t ^ 2) :
    (ellipticFirstReal φ m : ℂ) = Verin.EllipticCentral.first (φ : ℂ) (m : ℂ) ∧
    (ellipticSecondReal φ m : ℂ) = Verin.EllipticCentral.second (φ : ℂ) (m : ℂ) := by
  let r (t : ℝ) := 1 - m * Real.sin t ^ 2
  let d (t : ℝ) := Real.sqrt (r t)
  have hd : Continuous d := by unfold d r; fun_prop
  have hb (t : ℝ) (ht : t ∈ uIcc 0 φ) : |t| < Real.pi / 2 := by
    have hp := Real.pi_div_two_pos
    rw [abs_lt] at hφ ⊢
    rcases le_total 0 φ with h | h <;>
      simp [uIcc_of_le, uIcc_of_ge, h] at ht <;> constructor <;> linarith [ht.1, ht.2]
  have hs (t : ℝ) (ht : t ∈ uIcc 0 φ) :
      1 - (m : ℂ) * Complex.sin (t : ℂ)^2 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub]
    exact Or.inl (hm t ht)
  have he (t : ℝ) (ht : t ∈ uIcc 0 φ) :
      Verin.EllipticCentral.root (1 - (m : ℂ) * Complex.sin (t : ℂ)^2) = (d t : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, amplitude_root_cast (hm t ht).le]
  have hsub (t : ℝ) (ht : t ∈ uIcc 0 φ) : uIcc 0 t ⊆ uIcc 0 φ :=
    uIcc_subset_uIcc_left ht
  constructor
  · refine eq_on_amplitude_interval (f := fun t => (ellipticFirstReal t m : ℂ))
      (g := fun t => Verin.EllipticCentral.first (t : ℂ) (m : ℂ)) (d := fun t => ((d t)⁻¹ : ℝ)) ?_ ?_ ?_
    · intro t ht
      have hne (v : ℝ) (hv : v ∈ uIcc 0 φ) : d v ≠ 0 := (Real.sqrt_pos.2 (hm v hv)).ne'
      have hcont : ContinuousAt (fun v => (d v)⁻¹) t := hd.continuousAt.inv₀ (hne t ht)
      have hi : IntervalIntegrable (fun v => (d v)⁻¹) volume 0 t :=
        ((hd.continuousOn.inv₀ hne).mono (hsub t ht)).intervalIntegrable
      exact (intervalIntegral.integral_hasDerivAt_right hi (hd.measurable.inv.aestronglyMeasurable.stronglyMeasurableAtFilter) hcont).ofReal_comp
    · intro t ht
      have h := derivativeEllipticFirstKindAmplitude (m := (m : ℂ))
        (hasDerivAt_id (t : ℂ)) (by simpa using hb t ht) (by simpa using hs t ht)
      simpa only [id_eq, mul_one, he t ht, Complex.ofReal_inv] using h.comp_ofReal
    · simp [ellipticFirstReal, Verin.EllipticCentral.first, Verin.EllipticCentral.amplitude,
        Verin.GammaBranch.primitive]
  · refine eq_on_amplitude_interval (f := fun t => (ellipticSecondReal t m : ℂ))
      (g := fun t => Verin.EllipticCentral.second (t : ℂ) (m : ℂ)) (d := fun t => (d t : ℂ)) ?_ ?_ ?_
    · intro t _
      exact (intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
        hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt).ofReal_comp
    · intro t ht
      have h := derivativeEllipticSecondKindAmplitude (m := (m : ℂ))
        (hasDerivAt_id (t : ℂ)) (by simpa using hb t ht) (by simpa using hs t ht)
      simpa only [id_eq, mul_one, he t ht] using h.comp_ofReal
    · simp [ellipticSecondReal, Verin.EllipticCentral.second, Verin.EllipticCentral.amplitude,
        Verin.GammaBranch.primitive]

end Verin.Rules
