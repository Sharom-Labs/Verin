module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Verin.Rules.BinomialSeries
public import Verin.Rules.EllipticCentral
public import Verin.Rules.EllipticCompleteDisk

/-! The complete elliptic integrals on their whole principal domain.

`EllipticCompleteSeries.K` and `E` are series, so they have their meaning only
in the unit disk. Here the integrals from `0` to `π/2` are defined for every
parameter off `[1, ∞)`, proved analytic there, and proved equal to the series
in the disk. The derivative formulas then hold on the whole domain. -/
@[expose] public section
namespace Verin.EllipticCompleteIntegral
open Complex Filter MeasureTheory Set
open Verin.EllipticCentral (root)
open scoped Interval Topology

noncomputable def sineSquare (t : ℝ) : ℝ := Real.sin t ^ 2

/-- The parameters off the cut `[1, ∞)`. -/
def domain : Set ℂ := {m | 1 - m ∈ slitPlane}

noncomputable def first (m : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi / 2, (root (1 - m * (sineSquare t : ℂ)))⁻¹

noncomputable def second (m : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi / 2, root (1 - m * (sineSquare t : ℂ))

/-- The characteristic `n` and the parameter `m` have the same cut. -/
noncomputable def third (n m : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi / 2,
    ((1 - n * (sineSquare t : ℂ)) * root (1 - m * (sineSquare t : ℂ)))⁻¹

theorem isOpenDomain : IsOpen domain := isOpen_slitPlane.preimage (by fun_prop)

theorem zeroMemDomain : (0 : ℂ) ∈ domain := by
  change (1 : ℂ) - 0 ∈ slitPlane
  rw [sub_zero]
  exact one_mem_slitPlane

theorem starConvexDomain : StarConvex ℝ 0 domain := by
  refine starConvex_zero_iff.2 fun m hm a h0 h1 => ?_
  have h := starConvex_one_slitPlane.add_smul_sub_mem (show 1 - m ∈ slitPlane from hm) h0 h1
  have he : (1 : ℂ) + a • (1 - m - 1) = 1 - a • m := by
    simp only [real_smul]
    ring
  rw [he] at h
  exact h

theorem isPreconnectedDomain : IsPreconnected domain :=
  (starConvexDomain.isPathConnected zeroMemDomain).isConnected.isPreconnected

theorem ballSubsetDomain {m : ℂ} (hm : ‖m‖ < 1) : m ∈ domain := by
  have h := mem_slitPlane_of_norm_lt_one (z := -m) (by rwa [norm_neg])
  rw [← sub_eq_add_neg] at h
  exact h

private theorem sineSquareNonneg (t : ℝ) : 0 ≤ sineSquare t := sq_nonneg _

private theorem sineSquareLeOne (t : ℝ) : sineSquare t ≤ 1 := Real.sin_sq_le_one t

private theorem baseMem {m : ℂ} (hm : m ∈ domain) (t : ℝ) :
    1 - m * (sineSquare t : ℂ) ∈ slitPlane := by
  have h := starConvexDomain.smul_mem hm (sineSquareNonneg t) (sineSquareLeOne t)
  rw [real_smul, mul_comm] at h
  exact h

private theorem rootNe {z : ℂ} (hz : z ∈ slitPlane) : root z ≠ 0 := by
  simp [root, cpow_eq_zero_iff, slitPlane_ne_zero hz]

/-! ### Differentiation under the integral over a compact interval -/

private theorem continuousSlice {F : ℂ → ℝ → ℂ} {U : Set ℂ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ uIcc a b)) {w : ℂ} (hw : w ∈ U) :
    ContinuousOn (F w) (uIcc a b) := by
  have hp : ContinuousOn (fun t : ℝ => (w, t)) (uIcc a b) := by fun_prop
  have h := hF.comp hp (fun t ht => mk_mem_prod hw ht)
  exact h

private theorem hasDerivAtIntegral {F F' : ℂ → ℝ → ℂ} {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (U ×ˢ uIcc a b))
    (hF' : ContinuousOn (Function.uncurry F') (U ×ˢ uIcc a b))
    (hd : ∀ w ∈ U, ∀ t ∈ uIcc a b, HasDerivAt (fun z => F z t) (F' w t) w)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, F' z t) z := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  have hp : IsCompact (Metric.closedBall z r ×ˢ uIcc a b) :=
    (isCompact_closedBall z r).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hp.exists_bound_of_continuousOn (hF'.mono (prod_mono_left hs))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ => C) (Metric.closedBall_mem_nhds z hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact ((continuousSlice hF hw).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (continuousSlice hF hz).intervalIntegrable
  · exact ((continuousSlice hF' hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht w hw => hC (w, t) (mk_mem_prod hw (uIoc_subset_uIcc ht))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht w hw => hd w (hs hw) t (uIoc_subset_uIcc ht)

private theorem continuousBase (S : Set (ℂ × ℝ)) :
    ContinuousOn (fun p : ℂ × ℝ => 1 - p.1 * (sineSquare p.2 : ℂ)) S := by
  unfold sineSquare
  fun_prop

private theorem hasDerivAtBase (s w : ℂ) : HasDerivAt (fun z : ℂ => 1 - z * s) (-s) w := by
  have h := ((hasDerivAt_id w).mul_const s).const_sub 1
  refine h.congr_deriv ?_
  rw [one_mul]

private theorem differentiablePower (c : ℂ) :
    DifferentiableOn ℂ (fun m => ∫ t in (0 : ℝ)..Real.pi / 2,
      (1 - m * (sineSquare t : ℂ)) ^ c) domain := by
  intro m hm
  have hb (S : Set ℝ) : ∀ p ∈ domain ×ˢ S,
      1 - p.1 * (sineSquare p.2 : ℂ) ∈ slitPlane := fun p hp => baseMem hp.1 p.2
  have hs : ContinuousOn (fun p : ℂ × ℝ => -(sineSquare p.2 : ℂ))
      (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
    unfold sineSquare
    fun_prop
  refine (hasDerivAtIntegral (F := fun w t => (1 - w * (sineSquare t : ℂ)) ^ c)
    (F' := fun w t => c * (1 - w * (sineSquare t : ℂ)) ^ (c - 1) * -(sineSquare t : ℂ))
    isOpenDomain ?_ ?_ ?_ hm).differentiableAt.differentiableWithinAt
  · exact (continuousBase _).cpow_const (hb _)
  · exact ((continuousOn_const (c := c)).mul ((continuousBase _).cpow_const (hb _))).mul hs
  · intro w hw t _
    exact (hasDerivAtBase _ w).cpow_const (baseMem hw t)

private theorem rootInverse (z : ℂ) : (root z)⁻¹ = z ^ (-(2⁻¹) : ℂ) := by
  rw [root, cpow_neg]

theorem differentiableFirst : DifferentiableOn ℂ first domain := by
  refine (differentiablePower (-(2⁻¹))).congr fun m _ => ?_
  unfold first
  simp only [rootInverse]

theorem differentiableSecond : DifferentiableOn ℂ second domain :=
  differentiablePower (2⁻¹)

/-- The third kind is analytic in the characteristic, with its cut. -/
theorem differentiableThirdCharacteristic {m : ℂ} (hm : m ∈ domain) :
    DifferentiableOn ℂ (fun n => third n m) domain := by
  intro n hn
  have hne : ∀ p ∈ domain ×ˢ uIcc 0 (Real.pi / 2),
      1 - p.1 * (sineSquare p.2 : ℂ) ≠ 0 := fun p hp =>
    slitPlane_ne_zero (baseMem hp.1 p.2)
  have hr : ContinuousOn (fun p : ℂ × ℝ => (root (1 - m * (sineSquare p.2 : ℂ)))⁻¹)
      (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
    have hc : ContinuousOn (fun p : ℂ × ℝ => 1 - m * (sineSquare p.2 : ℂ))
        (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
      unfold sineSquare
      fun_prop
    exact (hc.cpow_const (b := 2⁻¹) fun p _ => baseMem hm p.2).inv₀
      fun p _ => rootNe (baseMem hm p.2)
  have hs : ContinuousOn (fun p : ℂ × ℝ => -(sineSquare p.2 : ℂ))
      (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
    unfold sineSquare
    fun_prop
  have hq : ContinuousOn (fun p : ℂ × ℝ => -(-(sineSquare p.2 : ℂ)) /
      (1 - p.1 * (sineSquare p.2 : ℂ)) ^ 2) (domain ×ˢ uIcc 0 (Real.pi / 2)) :=
    hs.fun_neg.div ((continuousBase _).fun_pow 2) fun p hp => pow_ne_zero 2 (hne p hp)
  have hd := hasDerivAtIntegral (a := 0) (b := Real.pi / 2)
    (F := fun w t => (1 - w * (sineSquare t : ℂ))⁻¹ * (root (1 - m * (sineSquare t : ℂ)))⁻¹)
    (F' := fun w t => -(-(sineSquare t : ℂ)) / (1 - w * (sineSquare t : ℂ)) ^ 2 *
      (root (1 - m * (sineSquare t : ℂ)))⁻¹) isOpenDomain
    (((continuousBase _).inv₀ hne).mul hr)
    (hq.fun_mul hr)
    (fun w hw t _ => ((hasDerivAtBase _ w).fun_inv
      (slitPlane_ne_zero (baseMem hw t))).mul_const _) hn
  have he : (fun w => third w m) = fun w => ∫ t in (0 : ℝ)..Real.pi / 2,
      (1 - w * (sineSquare t : ℂ))⁻¹ * (root (1 - m * (sineSquare t : ℂ)))⁻¹ := by
    funext w
    unfold third
    simp only [mul_inv]
  rw [he]
  exact hd.differentiableAt.differentiableWithinAt

/-- The third kind is analytic in the parameter, with its cut. -/
theorem differentiableThirdParameter {n : ℂ} (hn : n ∈ domain) :
    DifferentiableOn ℂ (fun m => third n m) domain := by
  intro m hm
  have hr : ContinuousOn (fun p : ℂ × ℝ => (1 - n * (sineSquare p.2 : ℂ))⁻¹)
      (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
    have hc : ContinuousOn (fun p : ℂ × ℝ => 1 - n * (sineSquare p.2 : ℂ))
        (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
      unfold sineSquare
      fun_prop
    exact hc.inv₀ fun p _ => slitPlane_ne_zero (baseMem hn p.2)
  have hs : ContinuousOn (fun p : ℂ × ℝ => -(sineSquare p.2 : ℂ))
      (domain ×ˢ uIcc 0 (Real.pi / 2)) := by
    unfold sineSquare
    fun_prop
  have hb : ∀ p ∈ domain ×ˢ uIcc 0 (Real.pi / 2),
      1 - p.1 * (sineSquare p.2 : ℂ) ∈ slitPlane := fun p hp => baseMem hp.1 p.2
  have hd := hasDerivAtIntegral (a := 0) (b := Real.pi / 2)
    (F := fun w t => (1 - n * (sineSquare t : ℂ))⁻¹ *
      (1 - w * (sineSquare t : ℂ)) ^ (-(2⁻¹) : ℂ))
    (F' := fun w t => (1 - n * (sineSquare t : ℂ))⁻¹ *
      (-(2⁻¹) * (1 - w * (sineSquare t : ℂ)) ^ (-(2⁻¹) - 1 : ℂ) * -(sineSquare t : ℂ)))
    isOpenDomain
    (hr.mul ((continuousBase _).cpow_const hb))
    (hr.mul (((continuousOn_const (c := (-(2⁻¹) : ℂ))).mul
      ((continuousBase _).cpow_const hb)).mul hs))
    (fun w hw t _ => ((hasDerivAtBase _ w).cpow_const (baseMem hw t)).const_mul _) hm
  have he : (fun w => third n w) = fun w => ∫ t in (0 : ℝ)..Real.pi / 2,
      (1 - n * (sineSquare t : ℂ))⁻¹ * (1 - w * (sineSquare t : ℂ)) ^ (-(2⁻¹) : ℂ) := by
    funext w
    unfold third
    simp only [mul_inv, rootInverse]
  rw [he]
  exact hd.differentiableAt.differentiableWithinAt

/-- A zero characteristic gives the first kind, for every parameter. -/
theorem thirdAtCharacteristicZero (m : ℂ) : third 0 m = first m := by
  unfold third first
  simp only [zero_mul, sub_zero, one_mul]

/-! ### Agreement with the series in the unit disk -/

/-- `(2n choose n) / 4 ^ n`, the coefficients of `(1 - u) ^ (-1/2)`. -/
noncomputable def ratio : ℕ → ℝ
  | 0 => 1
  | n + 1 => ratio n * ((2 * (n : ℝ) + 1) / (2 * (n + 1)))

private theorem ratioBounds (n : ℕ) : 0 ≤ ratio n ∧ ratio n ≤ 1 := by
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    have h0 : 0 ≤ (2 * (n : ℝ) + 1) / (2 * (n + 1)) := by positivity
    have h1 : (2 * (n : ℝ) + 1) / (2 * (n + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact ⟨mul_nonneg ih.1 h0, (mul_le_of_le_one_left h0 ih.2).trans h1⟩

private theorem normRatio (n : ℕ) : ‖(ratio n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (ratioBounds n).1]
  exact (ratioBounds n).2

private theorem momentEqRatio (n : ℕ) :
    EllipticCompleteSeries.moment n = (ratio n : ℂ) * ratio n := by
  induction n with
  | zero => simp [EllipticCompleteSeries.moment, ratio]
  | succ n ih =>
    rw [EllipticCompleteSeries.moment, ih, ratio]
    push_cast
    ring

/-- Wallis's integral over a quarter period. -/
private theorem wallisMoment (n : ℕ) :
    ∫ t in (0 : ℝ)..Real.pi / 2, Real.sin t ^ (2 * n) = Real.pi / 2 * ratio n := by
  induction n with
  | zero => simp [ratio]
  | succ n ih =>
    have hn : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    have hm : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h := integral_sin_pow (a := 0) (b := Real.pi / 2) (2 * n)
    rw [ih, Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _)] at h
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, h, ratio]
    simp only [mul_zero, zero_mul, sub_self, zero_div, zero_add]
    push_cast
    field_simp

private theorem ratioRecurrence (n : ℕ) :
    ((n : ℂ) + 1) * (ratio (n + 1) : ℂ) = (ratio n : ℂ) * (2⁻¹ + n) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [ratio]
  push_cast
  field_simp
  ring

private theorem secondRatioRecurrence (n : ℕ) :
    ((n : ℂ) + 1) * EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) (n + 1) =
      EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) n * (-(2⁻¹) + n) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  have h2 : (1 : ℂ) - 2 * n ≠ 0 := by
    exact_mod_cast (show (1 - 2 * (n : ℤ) : ℤ) ≠ 0 by omega)
  have hl : ((n : ℂ) + 1) * EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) (n + 1) =
      -(ratio n : ℂ) / 2 := by
    rw [EllipticCompleteSeries.second, ratio]
    push_cast
    rw [show (1 : ℂ) - 2 * ((n : ℂ) + 1) = -(2 * n + 1) by ring]
    have unit := mul_inv_cancel₀ h1
    field_simp
    linear_combination -(ratio n : ℂ) * unit
  have hr : EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) n * (-(2⁻¹) + n) =
      -(ratio n : ℂ) / 2 := by
    rw [EllipticCompleteSeries.second,
      show (-(2⁻¹) + n : ℂ) = (1 - 2 * n) * (-(2⁻¹)) by ring, ← mul_assoc, div_mul_cancel₀ _ h2]
    ring
  rw [hl, hr]

private theorem hasSumRootInverse {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => (ratio n : ℂ) * u ^ n) (root (1 - u))⁻¹ :=
  Verin.Rules.binomialHasSum 2⁻¹ (fun n => (ratio n : ℂ)) (by simp [ratio]) ratioRecurrence hu

private theorem hasSumRoot {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) n * u ^ n)
      (root (1 - u)) := by
  have h := Verin.Rules.binomialHasSum (-(2⁻¹)) (EllipticCompleteSeries.second fun k => (ratio k : ℂ))
    (by simp [EllipticCompleteSeries.second, ratio]) secondRatioRecurrence hu
  rw [cpow_neg, inv_inv] at h
  exact h

private theorem integrateSeries {c : ℕ → ℂ} {g : ℂ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hg : ∀ u : ℂ, ‖u‖ < 1 → HasSum (fun n : ℕ => c n * u ^ n) (g u)) {m : ℂ} (hm : ‖m‖ < 1) :
    ∫ t in (0 : ℝ)..Real.pi / 2, g (m * (sineSquare t : ℂ)) =
      (Real.pi : ℂ) / 2 * EllipticCompleteSeries.value (fun n => (ratio n : ℂ) * c n) m := by
  have hb (t : ℝ) : ‖m * (sineSquare t : ℂ)‖ ≤ ‖m‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sineSquareNonneg t)]
    exact mul_le_of_le_one_right (norm_nonneg m) (sineSquareLeOne t)
  have hcont (n : ℕ) : Continuous (fun t : ℝ => c n * (m * (sineSquare t : ℂ)) ^ n) := by
    unfold sineSquare
    fun_prop
  have hle (n : ℕ) (t : ℝ) : ‖c n * (m * (sineSquare t : ℂ)) ^ n‖ ≤ ‖m‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hc n)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb t) n)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := Real.pi / 2) (F := fun (n : ℕ) (t : ℝ) => c n * (m * (sineSquare t : ℂ)) ^ n)
    (f := fun t => g (m * (sineSquare t : ℂ))) (fun n _ => ‖m‖ ^ n)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => hle n t)
    (Eventually.of_forall fun t _ => summable_geometric_of_lt_one (norm_nonneg m) hm)
    (show IntervalIntegrable (fun _ : ℝ => ∑' n : ℕ, ‖m‖ ^ n) volume 0 (Real.pi / 2) from
      intervalIntegrable_const)
    (Eventually.of_forall fun t _ => hg _ ((hb t).trans_lt hm))
  rw [← h.tsum_eq, EllipticCompleteSeries.value, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have he (t : ℝ) : c n * (m * (sineSquare t : ℂ)) ^ n =
      (c n * m ^ n) * ((Real.sin t ^ (2 * n) : ℝ) : ℂ) := by
    unfold sineSquare
    push_cast
    rw [mul_pow, ← pow_mul]
    ring
  calc ∫ t in (0 : ℝ)..Real.pi / 2, c n * (m * (sineSquare t : ℂ)) ^ n
      = ∫ t in (0 : ℝ)..Real.pi / 2, (c n * m ^ n) * ((Real.sin t ^ (2 * n) : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun t _ => he t
    _ = (c n * m ^ n) * ((Real.pi / 2 * ratio n : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, wallisMoment]
    _ = (Real.pi : ℂ) / 2 * ((ratio n : ℂ) * c n * m ^ n) := by
        push_cast
        ring

theorem firstEqSeries {m : ℂ} (hm : ‖m‖ < 1) : first m = EllipticCompleteSeries.K m := by
  have h := integrateSeries (g := fun u => (root (1 - u))⁻¹) normRatio
    (fun u hu => hasSumRootInverse hu) hm
  have he : (fun n => (ratio n : ℂ) * ratio n) = EllipticCompleteSeries.moment :=
    funext fun n => (momentEqRatio n).symm
  exact h.trans (congrArg (fun c => (Real.pi : ℂ) / 2 * EllipticCompleteSeries.value c m) he)

theorem secondEqSeries {m : ℂ} (hm : ‖m‖ < 1) : second m = EllipticCompleteSeries.E m := by
  have h := integrateSeries (g := fun u => root (1 - u))
    (fun n => (EllipticCompleteSeries.normSecondLe _ n).trans (normRatio n))
    (fun u hu => hasSumRoot hu) hm
  have he : (fun n => (ratio n : ℂ) * EllipticCompleteSeries.second (fun k => (ratio k : ℂ)) n) =
      EllipticCompleteSeries.second EllipticCompleteSeries.moment := by
    funext n
    simp only [EllipticCompleteSeries.second, momentEqRatio, mul_div_assoc]
  exact h.trans (congrArg (fun c => (Real.pi : ℂ) / 2 * EllipticCompleteSeries.value c m) he)

end Verin.EllipticCompleteIntegral
