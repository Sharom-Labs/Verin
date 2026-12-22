/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in ThirdParty/LeanDLMF/LICENSE.md.
Authors: Bastiaan J Braams

Modified for OSR-Lean: see ThirdParty/LeanDLMF/NOTICE.md.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The polylogarithm of complex order on the cut plane

The polylogarithm `Li_s(z)` is the analytic continuation of `∑_{n≥1} zⁿ/n^s` from the unit disk
to `ℂ \ [1, ∞)`.  It exists for every complex `s`: for `Re s > 0` it is
`(z/Γ(s)) ∫_0^∞ x^{s-1} e^{-x}/(1 - z e^{-x}) dx`, and `z d/dz` lowers the order by one.
The equation numbers are those of the NIST Digital Library of Mathematical Functions.

* `polylog`: the function; `hasSum_polylog`: its series in the unit disk.
* `analyticOnNhd_polylog`, `hasDerivAt_polylog`: it is analytic on the cut plane, with
  `Li_s'(z) = Li_{s-1}(z)/z` for `z ≠ 0`.
* `polylog_zero_order`, `polylog_one_eq_neg_log`: `Li_0(z) = z/(1-z)`, `Li_1(z) = -log(1-z)`.
-/

public section

open Complex Filter Set MeasureTheory Metric
open scoped Topology Real

noncomputable section

namespace Verin.PolylogBranch

/-- The cut plane `ℂ \ [1, ∞)`. -/
@[expose]
def slitOne : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 1}

/-- Membership in the cut plane `ℂ \ [1, ∞)`. -/
theorem mem_slitOne_iff {z : ℂ} : z ∈ slitOne ↔ z.im ≠ 0 ∨ z.re < 1 :=
  Iff.rfl

open scoped Classical in
/-- The analytic continuation of `f` from the open unit disk to `ℂ \ [1, ∞)`, if one exists
(unique, the cut plane being connected); otherwise `f` itself. -/
@[expose]
def slitContinuation (f : ℂ → ℂ) : ℂ → ℂ :=
  if h : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitOne ∧ ∀ z, ‖z‖ < 1 → F z = f z then h.choose
  else f

/-- **The polylogarithm series of complex order** `∑_{n≥1} zⁿ/n^s` (DLMF 25.12.10), as a `tsum`
(principal powers `n^s = e^{s ln n}`). Convergent for `|z| < 1`, and for `|z| = 1` when
`Re s > 1`. -/
@[expose]
def polylogSeries (s z : ℂ) : ℂ := ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ s

open scoped Classical in
/-- **The polylogarithm** `Li_s(z)` (DLMF §25.12(ii), and `Li₂` of §25.12(i)): the analytic
continuation of 25.12.10 to `ℂ \ [1, ∞)` (principal branch); on `[1, ∞)` the value of the series
(so `Li_s(1) = ζ(s)` for `Re s > 1`, and junk on `(1, ∞)`). -/
@[expose]
def polylog (s z : ℂ) : ℂ :=
  if z ∈ slitOne then slitContinuation (polylogSeries s) z else polylogSeries s z

/-- The open unit disk lies in the cut plane `ℂ \ [1, ∞)`. -/
theorem mem_slitOne_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : z ∈ slitOne :=
  Or.inr (lt_of_le_of_lt (re_le_norm z) hz)

/-- The cut plane `ℂ \ [1, ∞)` is open. -/
theorem isOpen_slitOne : IsOpen slitOne :=
  (isOpen_ne_fun continuous_im continuous_const).union
    (isOpen_lt continuous_re continuous_const)

/-- The cut plane is star-shaped about `0`. -/
theorem starConvex_slitOne : StarConvex ℝ 0 slitOne := by
  intro y hy p q hp hq hpq
  simp only [smul_zero, zero_add]
  rcases eq_or_lt_of_le hq with hq0 | hq0
  · subst hq0; right; simp
  rcases hy with h | h
  · left
    simp only [Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero hq0.ne' h
  · right
    simp only [Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hq1 : q ≤ 1 := by linarith
    rcases le_or_gt y.re 0 with h0 | h0
    · nlinarith
    · nlinarith

/-- The cut plane `ℂ \ [1, ∞)` is preconnected (it is star-shaped about `0`). -/
theorem isPreconnected_slitOne : IsPreconnected slitOne :=
  (starConvex_slitOne.isPathConnected (Or.inr (by simp))).isConnected.isPreconnected

/-- **Uniqueness of the continuation**: two analytic functions on the cut plane that agree on the
unit disk agree on the cut plane. -/
theorem eqOn_slitOne_of_eq_on_ball {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F slitOne)
    (hG : AnalyticOnNhd ℂ G slitOne) (h : ∀ z, ‖z‖ < 1 → F z = G z) :
    EqOn F G slitOne := by
  refine hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_slitOne
    (mem_slitOne_of_norm_lt_one (z := 0) (by simp)) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact h z (by simpa using hz)

/-- `1 - z t ≠ 0` for `z` in the cut plane and `0 ≤ t ≤ 1`. -/
private lemma one_sub_mul_ofReal_ne_zero {z : ℂ} (hz : z ∈ slitOne) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - z * t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re, sub_im,
    one_im, mul_im, zero_add, zero_im, zero_sub, neg_eq_zero] at hre him
  have ht0 : t ≠ 0 := by rintro rfl; simp at hre
  rcases hz with h1 | h1
  · exact h1 ((mul_eq_zero.mp him).resolve_right ht0)
  · rcases le_or_gt z.re 0 with h2 | h2
    · nlinarith [mul_nonneg (neg_nonneg.mpr h2) ht.1]
    · nlinarith [mul_nonneg h2.le (sub_nonneg.mpr ht.2)]

/-- A uniform lower bound for `‖1 - z t‖`, `0 ≤ t ≤ 1`, near a point of the cut plane. -/
private lemma exists_le_norm_one_sub_mul_ofReal {z₀ : ℂ} (hz₀ : z₀ ∈ slitOne) :
    ∃ ε > 0, closedBall z₀ ε ⊆ slitOne ∧ ∃ c > 0, ∀ z ∈ closedBall z₀ ε,
      ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖1 - z * t‖ := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp isOpen_slitOne z₀ hz₀
  have hsub : closedBall z₀ (ε / 2) ⊆ slitOne :=
    (closedBall_subset_ball (by linarith)).trans hεs
  refine ⟨ε / 2, by positivity, hsub, ?_⟩
  have hK : IsCompact (closedBall z₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ _).prod isCompact_Icc
  have hne : (closedBall z₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(z₀, 0), mem_closedBall_self (by positivity), by simp⟩
  have hc : ContinuousOn (fun p : ℂ × ℝ => ‖1 - p.1 * p.2‖) (closedBall z₀ (ε / 2) ×ˢ
      Icc (0 : ℝ) 1) := by fun_prop
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
  refine ⟨‖1 - p.1 * p.2‖, norm_pos_iff.mpr (one_sub_mul_ofReal_ne_zero (hsub hp.1) hp.2),
    fun z hz t ht => ?_⟩
  exact hmin (show (z, t) ∈ closedBall z₀ (ε / 2) ×ˢ Icc (0 : ℝ) 1 from ⟨hz, ht⟩)

/-- The integral `∫_0^∞ x^{s-1} e^{-ax}/(1 - z e^{-x}) dx` of DLMF 25.14.5 (without `1/Γ(s)`). -/
@[expose]
def lerchIntegral (s a z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (1 - z * cexp (-(x : ℂ)))

/-- The complex exponential of a negative real number is the real exponential. -/
private lemma exp_neg_ofReal_eq_ofReal (x : ℝ) : cexp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := by
  rw [ofReal_exp, ofReal_neg]

/-- For `x > 0`, `‖x^{s-1} e^{-bx}‖ = x^{Re s - 1} e^{-(Re b) x}`. -/
theorem norm_cpow_mul_exp_neg {s b : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) * cexp (-(b * x))‖ = x ^ (s.re - 1) * Real.exp (-(b.re * x)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]
  simp

/-- The Gamma kernel `x^{s-1} e^{-bx}` is a.e. strongly measurable on `(0, ∞)`. -/
theorem aestronglyMeasurable_cpow_mul_exp_neg (s b : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(b * x)))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ (by fun_prop)
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx)))

/-- The Gamma kernel `x^(σ-1) e^{-βx}` is integrable on `(0, ∞)`. -/
private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => x ^ (σ - 1) * Real.exp (-(β * x))) (Ioi 0) := by
  simpa [neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (by linarith) one_pos hβ

/-- The kernel `(fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(b * x)))` is integrable on `(Ioi 0)`. -/
theorem integrableOn_cpow_mul_exp_neg {s b : ℂ} (hs : 0 < s.re) (hb : 0 < b.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(b * x))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi hs hb).mono'
    (aestronglyMeasurable_cpow_mul_exp_neg s b) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_cpow_mul_exp_neg hx]

/-- The integral 25.14.5 is analytic in `z` on the cut plane, for `Re s > 0`, `Re a > 0`. -/
private lemma analyticOnNhd_lerchIntegral {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    AnalyticOnNhd ℂ (lerchIntegral s a) slitOne := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) isOpen_slitOne
  have hx01 : ∀ x : ℝ, 0 < x → Real.exp (-x) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hne : ∀ z ∈ slitOne, ∀ x : ℝ, 0 < x → 1 - z * cexp (-(x : ℂ)) ≠ 0 := fun z hz x hx => by
    rw [exp_neg_ofReal_eq_ofReal]; exact one_sub_mul_ofReal_ne_zero hz (hx01 x hx)
  have hk : ∀ x : ℝ, 0 < x →
      ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(a * x))) x := fun x hx =>
    (continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul (by fun_prop)
  have hmeas : ∀ z ∈ slitOne, AEStronglyMeasurable
      (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(a * x)) / (1 - z * cexp (-(x : ℂ))))
      (volume.restrict (Ioi 0)) := fun z hz =>
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((hk x hx).div (by fun_prop) (hne z hz x hx)).continuousWithinAt) measurableSet_Ioi
  obtain ⟨ε, hε, hsub, c, hc, hcb⟩ := exists_le_norm_one_sub_mul_ofReal hz₀
  have hkint := integrableOn_rpow_mul_exp_neg_mul_Ioi hs ha
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := closedBall z₀ ε)
    (F' := fun z (x : ℝ) => (x : ℂ) ^ (s - 1) * cexp (-(a * x)) * cexp (-(x : ℂ)) /
      (1 - z * cexp (-(x : ℂ))) ^ 2)
    (bound := fun x => x ^ (s.re - 1) * Real.exp (-(a.re * x)) / c ^ 2)
    (closedBall_mem_nhds z₀ hε) ?_ ?_ ?_ ?_ (hkint.div_const _) ?_).2.differentiableAt
      ).differentiableWithinAt
  · filter_upwards [isOpen_slitOne.mem_nhds hz₀] with z hz using hmeas z hz
  · refine (hkint.div_const c).mono' (hmeas z₀ hz₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hb := hcb z₀ (mem_closedBall_self hε.le) _ (hx01 x hx)
    rw [norm_div, norm_cpow_mul_exp_neg hx, exp_neg_ofReal_eq_ofReal]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le) hc hb
  · exact ContinuousOn.aestronglyMeasurable (fun x hx =>
      (((hk x hx).mul (by fun_prop)).div (by fun_prop)
        (pow_ne_zero 2 (hne z₀ hz₀ x hx))).continuousWithinAt) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    have hb := hcb z hz _ (hx01 x hx)
    have hK : 0 ≤ x ^ (s.re - 1) * Real.exp (-(a.re * x)) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le
    rw [norm_div, norm_mul, norm_cpow_mul_exp_neg hx, exp_neg_ofReal_eq_ofReal, norm_pow,
      norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_of_le_one_right hK (hx01 x hx).2
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    have hd : HasDerivAt (fun w : ℂ => 1 - w * cexp (-(x : ℂ))) (-cexp (-(x : ℂ))) z := by
      simpa using ((hasDerivAt_id z).mul_const (cexp (-(x : ℂ)))).const_sub 1
    refine ((hasDerivAt_const z ((x : ℂ) ^ (s - 1) * cexp (-(a * x)))).fun_div hd
      (hne z (hsub hz) x hx)).congr_deriv ?_
    ring

/-- **The series by the integral** (DLMF 25.14.5 read backwards): for real `a > 0`, `Re s > 0` and
`|z| < 1` (or `|z| ≤ 1` when `Re s > 1`), `∑ zⁿ/(a+n)^s = (1/Γ(s)) ∫_0^∞ …`. -/
theorem hasSum_lerch_lerchIntegral {s z : ℂ} {a : ℝ} (hs : 0 < s.re) (ha : 0 < a)
    (hz : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    HasSum (fun n : ℕ => z ^ n / (a + n) ^ s) ((Gamma s)⁻¹ * lerchIntegral s a z) := by
  have hz1 : ‖z‖ ≤ 1 := by rcases hz with h | h; exacts [h.le, h.1]
  have han : ∀ n : ℕ, 0 < ((a : ℂ) + n).re := fun n => by simp; positivity
  set F : ℕ → ℝ → ℂ := fun n x => z ^ n * ((x : ℂ) ^ (s - 1) * cexp (-((a + n) * x)))
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    (integrableOn_cpow_mul_exp_neg hs (han n)).const_mul _
  have hnorm : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ =
      ‖z‖ ^ n * ((1 / (a + n)) ^ s.re * Real.Gamma s.re) := by
    intro n
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity : 0 < a + n),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [F, norm_mul, norm_pow]
    rw [← norm_mul, norm_cpow_mul_exp_neg hx]
    simp
  have hsum : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp_rw [hnorm]
    rcases hz with h | ⟨-, h⟩
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((summable_geometric_of_lt_one (norm_nonneg z) h).mul_right
          ((1 / a) ^ s.re * Real.Gamma s.re))
      gcongr
      simp
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (((Real.summable_one_div_nat_add_rpow a s.re).mpr h).mul_right (Real.Gamma s.re))
      rw [abs_of_pos (by positivity : 0 < (n : ℝ) + a),
        Real.div_rpow zero_le_one (by positivity), Real.one_rpow, add_comm (n : ℝ)]
      calc ‖z‖ ^ n * (1 / (a + n) ^ s.re * Real.Gamma s.re)
          ≤ 1 * (1 / (a + n) ^ s.re * Real.Gamma s.re) := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hz1
        _ = _ := one_mul _
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have hval : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = z ^ n * (Gamma s * (a + n) ^ (-s)) := by
    intro n
    simp only [F]
    have hr : 0 < a + n := by positivity
    have h := integral_cpow_mul_exp_neg_mul_Ioi hs hr
    push_cast at h
    have hinv : (1 / ((a : ℂ) + n)) ^ s = ((a : ℂ) + n) ^ (-s) := by
      rw [one_div, show (a : ℂ) + n = ((a + n : ℝ) : ℂ) by push_cast; ring,
        inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne), cpow_neg]
    rw [integral_const_mul, h, hinv, mul_comm (Gamma s)]
  have htsum : ∫ x in Ioi (0 : ℝ), (∑' n, F n x) = lerchIntegral s a z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hξ : ‖z * cexp (-(x : ℂ))‖ < 1 := by
      rw [norm_mul, exp_neg_ofReal_eq_ofReal, norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      calc ‖z‖ * Real.exp (-x) ≤ 1 * Real.exp (-x) := by gcongr
        _ < 1 := by rw [one_mul, Real.exp_lt_one_iff]; simpa using hx
    have hF : ∀ n, F n x = (x : ℂ) ^ (s - 1) * cexp (-(a * x)) * (z * cexp (-(x : ℂ))) ^ n := by
      intro n
      simp only [F, mul_pow, ← Complex.exp_nat_mul]
      rw [show -((a + n) * (x : ℂ)) = -(a * x) + n * -(x : ℂ) by ring, Complex.exp_add]
      ring
    simp_rw [hF]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hξ, div_eq_mul_inv]
  rw [htsum] at h
  simp_rw [hval] at h
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  refine (h.mul_left (Gamma s)⁻¹).congr_fun fun n => ?_
  rw [cpow_neg]
  field_simp

/-- Absolute convergence of a power series inside its disk of convergence, from convergence on
the open unit disk. -/
private lemma summable_norm_mul_pow_of_summable_mul_pow {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, ‖z‖ < 1 → Summable fun n => c n * z ^ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : Summable fun n => ‖c n‖ * r ^ n := by
  set r' := (1 + r) / 2 with hr'
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'1 : r' < 1 := by rw [hr']; linarith
  have h := (hc (r' : ℂ) (by rw [norm_real, Real.norm_eq_abs, abs_of_pos hr'0]; exact hr'1))
  have hev : ∀ᶠ n in atTop, ‖c n * (r' : ℂ) ^ n‖ ≤ 1 :=
    (h.tendsto_atTop_zero.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)))
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr'0).mpr hrr')) ?_
  filter_upwards [hev] with n hn
  rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr'0] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow]
  rw [le_div_iff₀ (by positivity)]
  calc ‖c n‖ * r ^ n * r' ^ n = (‖c n‖ * r' ^ n) * r ^ n := by ring
    _ ≤ 1 * r ^ n := by gcongr
    _ = r ^ n := one_mul _

/-- The continuation property: `F` is analytic on the cut plane and sums `∑ zⁿ/(a+n)^s` on the
open unit disk. -/
@[expose]
def IsLerchContinuation (s a : ℂ) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F slitOne ∧ ∀ z, ‖z‖ < 1 → HasSum (fun n : ℕ => z ^ n / (a + n) ^ s) (F z)

/-- **Lowering the order**: `Φ(z, s-1, a) = z ∂_z Φ(z, s, a) + a Φ(z, s, a)`, for
`a ≠ 0, -1, -2, …`. -/
theorem isLerchContinuation_sub_one {s a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) {F : ℂ → ℂ}
    (hF : IsLerchContinuation s a F) :
    IsLerchContinuation (s - 1) a (fun z => z * deriv F z + a * F z) := by
  refine ⟨(analyticOnNhd_id.mul hF.1.deriv).add (analyticOnNhd_const.mul hF.1), fun z hz => ?_⟩
  set c : ℕ → ℂ := fun n => 1 / (a + n) ^ s
  have hc : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n => c n * w ^ n := fun w hw =>
    (hF.2 w hw).summable.congr fun n => by simp only [c]; ring
  set r := (1 + ‖z‖) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hzr : ‖z‖ < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hu := summable_norm_mul_pow_of_summable_mul_pow hc hr0 hr1
  have hD := Complex.hasSum_deriv_of_summable_norm (F := fun n w => c n * w ^ n) hu
    (fun n => by fun_prop) isOpen_ball
    (fun n w hw => by
      rw [norm_mul, norm_pow]
      gcongr
      simpa using (mem_ball.mp hw).le)
    (mem_ball_zero_iff.mpr hzr)
  have hFeq : F =ᶠ[𝓝 z] fun w => ∑' n, c n * w ^ n := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [(hF.2 w (mem_ball_zero_iff.mp hw)).tsum_eq.symm]
    congr 1; funext n; simp only [c]; ring
  rw [← hFeq.deriv_eq] at hD
  have hd : ∀ n : ℕ, deriv (fun w => c n * w ^ n) z = c n * (n * z ^ (n - 1)) := fun n =>
    ((hasDerivAt_pow n z).const_mul (c n)).deriv
  simp_rw [hd] at hD
  refine ((hD.mul_left z).add ((hF.2 z hz).mul_left a)).congr_fun fun n => ?_
  have hn := ha n
  simp only [c]
  rw [cpow_sub _ _ hn, cpow_one]
  rcases n with _ | n
  · simp [div_eq_mul_inv]
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

/-- For real `a > 0` the continuation exists for every order `s`. -/
private lemma exists_isLerchContinuation_of_pos {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ∃ F, IsLerchContinuation s a F := by
  have han : ∀ n : ℕ, (a : ℂ) + n ≠ 0 := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  suffices ∀ k : ℕ, ∀ s : ℂ, 0 < s.re + k → ∃ F, IsLerchContinuation s a F by
    obtain ⟨k, hk⟩ := exists_nat_gt (-s.re)
    exact this k s (by linarith)
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [Nat.cast_zero, add_zero] at hs
    exact ⟨fun z => (Gamma s)⁻¹ * lerchIntegral s a z,
      analyticOnNhd_const.mul (analyticOnNhd_lerchIntegral hs (by simpa using ha)),
      fun z hz => hasSum_lerch_lerchIntegral hs ha (Or.inl hz)⟩
  | succ k ih =>
    intro s hs
    obtain ⟨F, hF⟩ := ih (s + 1) (by simp; push_cast at hs; linarith)
    have := isLerchContinuation_sub_one han hF
    rw [add_sub_cancel_right] at this
    exact ⟨_, this⟩

/-- The case `a = 1` of the continuation. -/
private lemma exists_isLerchContinuation_one (s : ℂ) : ∃ F, IsLerchContinuation s 1 F := by
  simpa using exists_isLerchContinuation_of_pos one_pos s

/-- The series 25.12.10 converges absolutely in the open unit disk, for every complex `s`. -/
theorem summable_polylogSeries_of_norm_lt_one (s : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-s.re)
  have hg : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ K * ‖z‖ ^ (n + 1) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one K (r := ‖z‖) (by simpa using hz)
    exact (summable_nat_add_iff 1).mpr h
  refine Summable.of_norm_bounded hg fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_div, norm_pow, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hn, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hn.le]
  gcongr
  rw [← Real.rpow_natCast]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hK

/-- The polylogarithm series from Lerch's series with `a = 1`. -/
private lemma hasSum_polylogSeries_of_hasSum_lerch {s z w : ℂ}
    (h : HasSum (fun n : ℕ => z ^ n / (1 + n) ^ s) w) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s) (z * w) :=
  (h.mul_left z).congr_fun fun n => by rw [pow_succ, add_comm (1 : ℂ)]; ring

/-- **Continuation of `Li_s`** (DLMF §25.12(ii)): for every complex `s` the series 25.12.10 extends
analytically from the unit disk to `ℂ \ [1, ∞)`. -/
theorem exists_polylog_continuation (s : ℂ) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F slitOne ∧ ∀ z, ‖z‖ < 1 → F z = polylogSeries s z := by
  obtain ⟨F, hF⟩ := exists_isLerchContinuation_one s
  exact ⟨fun z => z * F z, analyticOnNhd_id.mul hF.1, fun z hz =>
    (hasSum_polylogSeries_of_hasSum_lerch (hF.2 z hz)).tsum_eq.symm⟩

/-- The slit-plane continuation of the series 25.12.10 is analytic on `ℂ \ [1, ∞)` and equals
the series on the open unit disk. -/
private lemma polylog_slitContinuation_spec (s : ℂ) :
    AnalyticOnNhd ℂ (slitContinuation (polylogSeries s)) slitOne ∧
      ∀ z, ‖z‖ < 1 → slitContinuation (polylogSeries s) z = polylogSeries s z := by
  have h := exists_polylog_continuation s
  unfold slitContinuation
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- On the cut plane, `Li_s(z) = z Φ(z, s, 1)` for any continuation `Φ(·, s, 1)` of Lerch's
series. -/
private lemma polylog_eq_mul_of_isLerchContinuation {s : ℂ} {F : ℂ → ℂ}
    (hF : IsLerchContinuation s 1 F) {z : ℂ}
    (hz : z ∈ slitOne) : polylog s z = z * F z := by
  simp only [polylog, hz, ↓reduceIte]
  refine eqOn_slitOne_of_eq_on_ball (polylog_slitContinuation_spec s).1 (analyticOnNhd_id.mul hF.1)
      (fun w hw => ?_) hz
  rw [(polylog_slitContinuation_spec s).2 w hw]
  exact (hasSum_polylogSeries_of_hasSum_lerch (hF.2 w hw)).tsum_eq

/-- **The series in the unit disk** (DLMF 25.12.10, 25.12.1 for `s = 2`): for `|z| < 1`,
`Li_s(z) = ∑_{n≥1} zⁿ/n^s`. -/
theorem hasSum_polylog {s z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ s) (polylog s z) := by
  simp only [polylog, mem_slitOne_of_norm_lt_one hz, ↓reduceIte]
  rw [(polylog_slitContinuation_spec s).2 z hz]
  exact (summable_polylogSeries_of_norm_lt_one s hz).hasSum

/-- **Analyticity** (DLMF §25.12(i)–(ii)): `Li_s` is analytic on `ℂ \ [1, ∞)`. -/
theorem analyticOnNhd_polylog (s : ℂ) : AnalyticOnNhd ℂ (polylog s) slitOne := by
  refine (polylog_slitContinuation_spec s).1.congr isOpen_slitOne fun z hz => ?_
  simp only [polylog, hz, ↓reduceIte]

/-- `Li_s` is differentiable on the cut plane; in terms of `Φ(z, s, 1) = F z`,
`Li_s'(z) = F z + z F'(z)`. -/
private lemma exists_hasDerivAt_polylog (s : ℂ) {z : ℂ} (hz : z ∈ slitOne) :
    ∃ F : ℂ → ℂ, IsLerchContinuation s 1 F ∧ HasDerivAt (polylog s) (F z + z * deriv F z) z := by
  obtain ⟨F, hF⟩ := exists_isLerchContinuation_one s
  refine ⟨F, hF, ?_⟩
  have hev : polylog s =ᶠ[𝓝 z] fun w => w * F w := by
    filter_upwards [isOpen_slitOne.mem_nhds hz] with w hw
    exact polylog_eq_mul_of_isLerchContinuation hF hw
  have hd : HasDerivAt (fun w => w * F w) (1 * F z + z * deriv F z) z :=
    (hasDerivAt_id z).mul ((hF.1 z hz).differentiableAt.hasDerivAt)
  rw [one_mul] at hd
  exact hd.congr_of_eventuallyEq hev

/-- `z Li_s'(z) = Li_{s-1}(z)` on the cut plane. -/
private lemma mul_deriv_polylog (s : ℂ) {z : ℂ} (hz : z ∈ slitOne) :
    z * deriv (polylog s) z = polylog (s - 1) z := by
  obtain ⟨F, hF, hd⟩ := exists_hasDerivAt_polylog s hz
  have h1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n => by
    have : (0 : ℝ) < 1 + n := by positivity
    exact_mod_cast this.ne'
  rw [hd.deriv, polylog_eq_mul_of_isLerchContinuation (isLerchContinuation_sub_one h1 hF) hz]
  ring

/-- The derivative recurrence `Li_s'(z) = Li_{s-1}(z)/z` on the principal cut plane,
away from the origin. -/
theorem hasDerivAt_polylog (s : ℂ) {z : ℂ} (hz : z ∈ slitOne) (hz0 : z ≠ 0) :
    HasDerivAt (polylog s) (polylog (s - 1) z / z) z := by
  have hd := (analyticOnNhd_polylog s z hz).differentiableAt.hasDerivAt
  convert hd using 1
  rw [← mul_deriv_polylog s hz, mul_div_cancel_left₀ _ hz0]

/-- The order-zero principal polylogarithm is the rational function `z/(1-z)`. -/
theorem polylog_zero_order {z : ℂ} (hz : z ∈ slitOne) :
    polylog 0 z = z / (1 - z) := by
  have hn : ∀ w ∈ slitOne, (1 : ℂ) - w ≠ 0 := by
    intro w hw he
    have he' : w = 1 := by linear_combination -he
    simp [he', slitOne] at hw
  refine eqOn_slitOne_of_eq_on_ball (analyticOnNhd_polylog 0)
    (analyticOnNhd_id.div (analyticOnNhd_const.sub analyticOnNhd_id) hn) ?_ hz
  intro w hw
  have h := (hasSum_geometric_of_norm_lt_one hw).mul_left w
  have h' : HasSum (fun n : ℕ => w ^ (n + 1) / ((n : ℂ) + 1) ^ (0 : ℂ))
      (w / (1 - w)) := by
    simpa only [cpow_zero, div_one, div_eq_mul_inv, pow_succ, mul_comm, inv_one, mul_one] using h
  exact (hasSum_polylog hw).unique h'

/-- `Li_1(z) = -ln(1 - z)` on the cut plane. -/
theorem polylog_one_eq_neg_log {z : ℂ} (hz : z ∈ slitOne) :
    polylog 1 z = -Complex.log (1 - z) := by
  have hmem : ∀ w ∈ slitOne, 1 - w ∈ slitPlane := fun w hw => by
    rcases hw with h | h
    · right; simpa using h
    · left; simp; linarith
  refine eqOn_slitOne_of_eq_on_ball (F := polylog 1) (G := fun z => -Complex.log (1 - z))
    (analyticOnNhd_polylog 1) (fun w hw => ((analyticAt_clog (hmem w hw)).comp
      (analyticAt_const.sub analyticAt_id)).neg) (fun w hw => ?_) hz
  have h := hasSum_polylog (s := 1) hw
  simp only [cpow_one] at h
  exact h.unique (Complex.hasSum_taylorSeries_neg_log' hw)

/-- The removable derivative at the origin is one for every order. -/
theorem hasDerivAt_polylog_zero (s : ℂ) : HasDerivAt (polylog s) 1 0 := by
  have h0 : (0 : ℂ) ∈ slitOne := mem_slitOne_of_norm_lt_one (by simp)
  obtain ⟨F, hF, hd⟩ := exists_hasDerivAt_polylog s h0
  have hsum := (hF.2 0 (by simp)).tsum_eq
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])] at hsum
  have heq : F 0 = 1 := by simpa using hsum.symm
  simpa [heq] using hd

end Verin.PolylogBranch

end
