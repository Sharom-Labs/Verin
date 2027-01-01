module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Verin.Rules.BinomialSeries
public import Verin.Rules.EllipticCompleteDisk
public import Verin.Rules.HypergeometricSeries

/-! The hypergeometric series on its whole disk of convergence.

`derivativeHypergeometric` asks for an open set and a summable majorant. Here
both are constructed: on the plane when there are at most as many upper as
lower parameters, and on the unit disk when there is one more. The only
condition on the parameters is the one of the series itself, that no lower
parameter is a nonpositive integer. -/
@[expose] public section
namespace Verin.HypergeometricSeries
open Complex Metric
open scoped ENNReal NNReal

/-- No lower parameter is zero or a negative integer. -/
def LowerDefined (b : List ℂ) : Prop := ∀ c ∈ b, ∀ k : ℕ, c ≠ -k

noncomputable def lowerGamma (b : List ℂ) : ℂ := (b.map Gamma).prod

private theorem gammaShift {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) :
    Gamma (c + n) = poch c n * Gamma c := by
  induction n with
  | zero => rw [Nat.cast_zero, add_zero, poch, ascPochhammer_zero, Polynomial.eval_one, one_mul]
  | succ n ih =>
    have hn : c + n ≠ 0 := fun h => hc n (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ hn, ih, poch, poch, ascPochhammer_succ_eval]
    ring

private theorem pochNe {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (n : ℕ) : poch c n ≠ 0 := by
  intro h
  have hg := gammaShift hc n
  rw [h, zero_mul] at hg
  refine Gamma_ne_zero (fun k hk => hc (k + n) ?_) hg
  push_cast
  linear_combination hk

private theorem lowerGammaShift {b : List ℂ} (hb : LowerDefined b) (n : ℕ) :
    (b.map fun c => Gamma (c + n)).prod = (b.map (poch · n)).prod * lowerGamma b := by
  induction b with
  | nil => simp [lowerGamma]
  | cons c b ih =>
    have hr := ih fun d hd => hb d (List.mem_cons_of_mem c hd)
    have hc := gammaShift (hb c List.mem_cons_self) n
    unfold lowerGamma at hr ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [hr, hc]
    ring

private theorem lowerGammaNe {b : List ℂ} (hb : LowerDefined b) : lowerGamma b ≠ 0 := by
  induction b with
  | nil => simp [lowerGamma]
  | cons c b ih =>
    have hr := ih fun d hd => hb d (List.mem_cons_of_mem c hd)
    have hc := Gamma_ne_zero (hb c List.mem_cons_self)
    unfold lowerGamma at hr ⊢
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero hc hr

/-- The coefficients are Mathlib's regularized ones times `∏ Γ(bⱼ)`. -/
theorem coefficientRegularized (a : List ℂ) {b : List ℂ} (hb : LowerDefined b) (n : ℕ) :
    coefficient a b n =
      lowerGamma b * regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) n := by
  have hc : regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) n =
      (a.map (poch · n)).prod /
        ((n.factorial : ℂ) * (b.map fun c => Gamma (c + n)).prod) := by
    simp only [regularizedHGFunCoeff, Multiset.map_coe, Multiset.prod_coe]
    rfl
  rw [hc, lowerGammaShift hb, coefficient,
    show (n.factorial : ℂ) * ((b.map (poch · n)).prod * lowerGamma b) =
      lowerGamma b * ((b.map (poch · n)).prod * (n.factorial : ℂ)) by ring,
    ← mul_div_assoc, mul_div_mul_left _ _ (lowerGammaNe hb)]

/-- The series is Mathlib's regularized function times `∏ Γ(bⱼ)`. -/
theorem pfqRegularized (a : List ℂ) {b : List ℂ} (hb : LowerDefined b) (z : ℂ) :
    pfq a b z = lowerGamma b * regularizedHGFun (a : Multiset ℂ) (b : Multiset ℂ) z := by
  have hs : regularizedHGFun (a : Multiset ℂ) (b : Multiset ℂ) z =
      ∑' n : ℕ, regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) n * z ^ n := by
    simp [regularizedHGFun, FormalMultilinearSeries.sum, mul_comm]
  rw [hs, pfq, ← tsum_mul_left]
  exact tsum_congr fun n => by rw [coefficientRegularized a hb, mul_assoc]

/-- The majorant that the termwise derivative needs, at every point strictly
inside the disk of convergence. -/
private theorem existsMajorant (a : List ℂ) {b : List ℂ} (hb : LowerDefined b) {z : ℂ}
    (hz : (‖z‖₊ : ℝ≥0∞) < (regularizedHGFunSeries (a : Multiset ℂ) (b : Multiset ℂ)).radius) :
    ∃ (r : ℝ) (u : ℕ → ℝ), 0 < r ∧ z ∈ ball (0 : ℂ) r ∧ Summable u ∧
      ∀ n : ℕ, ∀ t ∈ ball (0 : ℂ) r, ‖coefficient a b n * (n * t ^ (n - 1))‖ ≤ u n := by
  obtain ⟨r, hzr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hz
  have hzr' : ‖z‖ < (r : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hzr)
  have h0 : 0 < (r : ℝ) := (norm_nonneg z).trans_lt hzr'
  obtain ⟨q, hq, C, hC, hp⟩ :=
    (regularizedHGFunSeries (a : Multiset ℂ) (b : Multiset ℂ)).norm_mul_pow_le_mul_pow_of_lt_radius
      hr
  have hqn : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.1.le]
    exact hq.2
  have hs : Summable (fun n : ℕ => ‖lowerGamma b‖ * (C / r) * ((n : ℝ) * q ^ n)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 hqn
    simp only [pow_one] at h
    exact h.mul_left _
  refine ⟨r, _, h0, mem_ball_zero_iff.2 hzr', hs, fun n t ht => ?_⟩
  have htr : ‖t‖ ≤ r := (mem_ball_zero_iff.1 ht).le
  cases n with
  | zero => simp
  | succ k =>
    have hb' : ‖regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) (k + 1)‖ * (r : ℝ) ^ k ≤
        C / r * q ^ (k + 1) := by
      have h := hp (k + 1)
      rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, regularizedHGFunSeries_coeff] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_assoc, ← pow_succ]
      exact h
    have hpow : ‖t‖ ^ k ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg t) htr k
    rw [coefficientRegularized a hb, Nat.add_sub_cancel, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_natCast]
    calc ‖lowerGamma b‖ * ‖regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) (k + 1)‖ *
          (((k + 1 : ℕ) : ℝ) * ‖t‖ ^ k)
        ≤ ‖lowerGamma b‖ * ‖regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) (k + 1)‖ *
          (((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
            (by positivity)
      _ = ‖lowerGamma b‖ * ((k + 1 : ℕ) : ℝ) *
          (‖regularizedHGFunCoeff (a : Multiset ℂ) (b : Multiset ℂ) (k + 1)‖ * (r : ℝ) ^ k) := by
          ring
      _ ≤ ‖lowerGamma b‖ * ((k + 1 : ℕ) : ℝ) * (C / r * q ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = ‖lowerGamma b‖ * (C / r) * (((k + 1 : ℕ) : ℝ) * q ^ (k + 1)) := by ring

private theorem hasDerivAtInside (a : List ℂ) {b : List ℂ} (hb : LowerDefined b) {z : ℂ}
    (hz : (‖z‖₊ : ℝ≥0∞) < (regularizedHGFunSeries (a : Multiset ℂ) (b : Multiset ℂ)).radius) :
    HasDerivAt (pfq a b) (multiplier a b * pfq (increment a) (increment b) z) z := by
  obtain ⟨r, u, h0, hzr, hu, hbound⟩ := existsMajorant a hb hz
  exact (Verin.Rules.derivativeHypergeometric (hasDerivAt_id z) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self h0) hzr hu hbound).congr_deriv
      (mul_one _)

end Verin.HypergeometricSeries

namespace Verin.Rules
open Complex Verin.HypergeometricSeries
open scoped ENNReal NNReal

/-- With at most as many upper as lower parameters the series is entire, and
this is its derivative everywhere. -/
theorem hasDerivAtHypergeometricEntire {a b : List ℂ} (hc : a.length ≤ b.length)
    (hb : LowerDefined b) (z : ℂ) :
    HasDerivAt (pfq a b) (multiplier a b * pfq (increment a) (increment b) z) z := by
  refine hasDerivAtInside a hb ?_
  have hcard : Multiset.card (a : Multiset ℂ) ≤ Multiset.card (b : Multiset ℂ) := by
    simpa only [Multiset.coe_card] using hc
  rw [radius_regularizedHGFunSeries_eq_top hcard]
  exact ENNReal.coe_lt_top

/-- With one upper parameter more, the derivative in the open unit disk. -/
theorem hasDerivAtHypergeometricDisk {a b : List ℂ} (hc : a.length = b.length + 1)
    (hb : LowerDefined b) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (pfq a b) (multiplier a b * pfq (increment a) (increment b) z) z := by
  refine hasDerivAtInside a hb (lt_of_lt_of_le ?_
    (radius_regularizedHGFunSeries_ge_one (by simpa only [Multiset.coe_card] using hc)))
  refine ENNReal.coe_lt_one_iff.2 ?_
  rw [← NNReal.coe_lt_one, coe_nnNorm]
  exact hz

theorem analyticHypergeometricEntire {a b : List ℂ} (hc : a.length ≤ b.length)
    (hb : LowerDefined b) : AnalyticOnNhd ℂ (pfq a b) Set.univ :=
  DifferentiableOn.analyticOnNhd (fun z _ =>
    (hasDerivAtHypergeometricEntire hc hb z).differentiableAt.differentiableWithinAt) isOpen_univ

theorem analyticHypergeometricDisk {a b : List ℂ} (hc : a.length = b.length + 1)
    (hb : LowerDefined b) : AnalyticOnNhd ℂ (pfq a b) (Metric.ball 0 1) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (hasDerivAtHypergeometricDisk hc hb
      (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt) Metric.isOpen_ball

/-! ### Reductions between parameters -/

/-- The point where the series has a value: every coefficient is defined, and the
terms can be summed. A terminating series is defined everywhere. -/
def SeriesAt (a b : List ℂ) (z : ℂ) : Prop :=
  LowerDefined b ∧ Summable fun n : ℕ => coefficient a b n * z ^ n

private theorem coefficientPermutation {a a' b b' : List ℂ} (ha : a.Perm a') (hb : b.Perm b')
    (n : ℕ) : coefficient a b n = coefficient a' b' n := by
  unfold coefficient
  rw [(ha.map _).prod_eq, (hb.map _).prod_eq]

/-- The order of the upper and of the lower parameters doesn't matter, for the
domain and for the value. -/
theorem hypergeometricPermutation {a a' b b' : List ℂ} (ha : a.Perm a') (hb : b.Perm b') {z : ℂ}
    (h : SeriesAt a b z) : SeriesAt a' b' z ∧ pfq a b z = pfq a' b' z := by
  refine ⟨⟨fun c hc => h.1 c (hb.mem_iff.2 hc), ?_⟩, ?_⟩
  · simpa only [coefficientPermutation ha hb] using h.2
  unfold pfq
  exact tsum_congr fun n => by rw [coefficientPermutation ha hb]

/-- A parameter in both lists cancels if it isn't zero or a negative integer.
Without that condition the cancelled series may have terms that the original
one doesn't define. -/
theorem hypergeometricCancellation {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {a b : List ℂ} {z : ℂ}
    (h : SeriesAt a b z) :
    SeriesAt (c :: a) (c :: b) z ∧ pfq (c :: a) (c :: b) z = pfq a b z := by
  have e (n : ℕ) : coefficient (c :: a) (c :: b) n = coefficient a b n := by
    unfold coefficient
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc (poch c n),
      mul_div_mul_left _ _ (pochNe hc n)]
  refine ⟨⟨fun d hd => ?_, ?_⟩, ?_⟩
  · rcases List.mem_cons.1 hd with rfl | hd
    · exact hc
    · exact h.1 d hd
  · simpa only [e] using h.2
  · unfold pfq
    exact tsum_congr fun n => by rw [e]

private theorem pochSuccessor (a : ℂ) (n : ℕ) : poch a (n + 1) = poch a n * (a + n) := by
  rw [poch, poch, ascPochhammer_succ_eval]

/-- `₁F₀(a; ; z) = (1 - z) ^ (-a)` in the unit disk. -/
theorem hypergeometricBinomial (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    pfq [a] [] z = (1 - z) ^ (-a) := by
  have hd (n : ℕ) : coefficient [a] [] n = poch a n / (n.factorial : ℂ) := by
    simp only [coefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      one_mul]
  have h0 : coefficient [a] [] 0 = 1 := by
    rw [hd, poch, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one,
      div_one]
  have hs (n : ℕ) : ((n : ℂ) + 1) * coefficient [a] [] (n + 1) =
      coefficient [a] [] n * (a + n) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hd, hd, pochSuccessor, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← mul_div_assoc,
      mul_div_mul_left _ _ hn, div_mul_eq_mul_div]
  rw [cpow_neg]
  exact (binomialHasSum a (coefficient [a] []) h0 hs hz).tsum_eq

/-! ### The complete elliptic integrals as Gauss series -/

private theorem gaussStep (a b : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) ^ 2 * coefficient [a, b] [1] (n + 1) =
      coefficient [a, b] [1] n * ((a + n) * (b + n)) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hg (k : ℕ) : coefficient [a, b] [1] k =
      poch a k * poch b k / (poch 1 k * (k.factorial : ℂ)) := by
    simp only [coefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hg, hg, pochSuccessor, pochSuccessor, pochSuccessor, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ, ← mul_div_assoc,
    show poch 1 n * (1 + (n : ℂ)) * (((n : ℂ) + 1) * (n.factorial : ℂ)) =
      ((n : ℂ) + 1) ^ 2 * (poch 1 n * (n.factorial : ℂ)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hn), div_mul_eq_mul_div]
  congr 1
  ring

private theorem gaussStart (a b : ℂ) : coefficient [a, b] [1] 0 = 1 := by
  simp [coefficient, poch]

/-- Coefficients with the same start and the same recurrence are equal. -/
private theorem coefficientUnique {c : ℕ → ℂ} {a b : ℂ} (h0 : c 0 = 1)
    (hs : ∀ n : ℕ, ((n : ℂ) + 1) ^ 2 * c (n + 1) = c n * ((a + n) * (b + n))) (n : ℕ) :
    c n = coefficient [a, b] [1] n := by
  induction n with
  | zero => rw [h0, gaussStart]
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast Nat.succ_ne_zero n)
    refine mul_left_cancel₀ hn ?_
    rw [hs, gaussStep, ih]

open Verin.EllipticCompleteSeries in
/-- `K(m) = π/2 · ₂F₁(1/2, 1/2; 1; m)` in the unit disk, where both series have values. -/
theorem completeEllipticFirstHypergeometric {m : ℂ} (_hm : ‖m‖ < 1) :
    K m = (Real.pi : ℂ) / 2 * pfq [1 / 2, 1 / 2] [1] m := by
  have h (n : ℕ) : moment n = coefficient [1 / 2, 1 / 2] [1] n := by
    refine coefficientUnique (by rw [moment]) (fun n => ?_) n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [moment]
    field_simp
    ring
  rw [K, value, pfq]
  simp only [h]

open Verin.EllipticCompleteSeries in
/-- `E(m) = π/2 · ₂F₁(-1/2, 1/2; 1; m)` in the unit disk, where both series have values. -/
theorem completeEllipticSecondHypergeometric {m : ℂ} (_hm : ‖m‖ < 1) :
    E m = (Real.pi : ℂ) / 2 * pfq [-1 / 2, 1 / 2] [1] m := by
  have h (n : ℕ) : second moment n = coefficient [-1 / 2, 1 / 2] [1] n := by
    refine coefficientUnique (by simp [second, moment]) (fun n => ?_) n
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h1 : (2 : ℂ) * n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
    have h2 : (1 : ℂ) - 2 * n ≠ 0 := by
      exact_mod_cast (show (1 - 2 * (n : ℤ) : ℤ) ≠ 0 by omega)
    have hl : ((n : ℂ) + 1) ^ 2 * second moment (n + 1) = -(moment n * (2 * n + 1)) / 4 := by
      rw [second, moment]
      push_cast
      rw [show (1 : ℂ) - 2 * ((n : ℂ) + 1) = -(2 * n + 1) by ring]
      field_simp
      ring
    have hr : second moment n * ((-1 / 2 + n) * (1 / 2 + n)) =
        -(moment n * (2 * n + 1)) / 4 := by
      rw [second, show ((-1 / 2 + n) * (1 / 2 + n) : ℂ) =
        (1 - 2 * n) * (-(2 * n + 1) / 4) by ring, ← mul_assoc, div_mul_cancel₀ _ h2]
      ring
    rw [hl, hr]
  rw [E, value, pfq]
  simp only [h]

end Verin.Rules
