module
public import Verin.Rules.SeriesRemainders
import all Verin.Rules.SeriesRemainders
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Arithmetic of truncated expansions. The size `δ` is any real function
tending to zero: `‖t‖` for a Taylor series, `‖t‖^(1/q)` for a Puiseux
series. Natural powers of `δ` therefore cover ramified expansions. -/
public section
namespace Verin.Rules
open Filter Topology Asymptotics Complex

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {f g w P Q : α → ℂ}

theorem seriesOrder (small : Tendsto δ l (𝓝 0)) {M N : ℕ} (le : M ≤ N) :
    (fun x => δ x ^ N) =O[l] fun x => δ x ^ M := by
  have one : (fun x => δ x ^ (N - M)) =O[l] fun _ => (1:ℝ) :=
    (small.pow (N - M)).isBigO_one ℝ
  refine (one.mul (isBigO_refl (fun x => δ x ^ M) l)).congr (fun x => ?_) fun x => one_mul _
  rw [← pow_add, Nat.sub_add_cancel le]

theorem seriesSum {M N K : ℕ} (small : Tendsto δ l (𝓝 0)) (hf : (fun x => f x - P x) =O[l] (δ · ^ M))
    (hg : (fun x => g x - Q x) =O[l] (δ · ^ N)) (hM : K ≤ M) (hN : K ≤ N) :
    (fun x => f x + g x - (P x + Q x)) =O[l] (δ · ^ K) :=
  ((hf.trans (seriesOrder small hM)).add (hg.trans (seriesOrder small hN))).congr_left
    fun x => by ring

/-- Products of expansions with a pole: the orders are integers, and a pole
of one factor costs accuracy of the other. -/
theorem seriesLaurentProduct {M N p q K : ℤ} (small : Tendsto δ l (𝓝[>] 0))
    (hf : (fun x => f x - P x) =O[l] (δ · ^ M)) (hg : (fun x => g x - Q x) =O[l] (δ · ^ N))
    (sizeP : P =O[l] (δ · ^ p)) (size : g =O[l] (δ · ^ q)) (hM : K ≤ M + q) (hN : K ≤ N + p) :
    (fun x => f x * g x - P x * Q x) =O[l] (δ · ^ K) := by
  have order {a b : ℤ} (h : K ≤ a + b) :
      (fun x => δ x ^ a * δ x ^ b) =O[l] fun x => δ x ^ K := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [small.eventually self_mem_nhdsWithin,
      (small.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds one_pos)] with x pos lt
    have pos' : 0 < δ x := pos
    rw [← zpow_add₀ pos'.ne', one_mul, Real.norm_of_nonneg (zpow_pos pos' _).le,
      Real.norm_of_nonneg (zpow_pos pos' _).le]
    exact zpow_le_zpow_right_of_le_one₀ pos' lt.le h
  have a := (hf.mul size).trans (order hM)
  have b := (hg.mul sizeP).trans (order hN)
  exact (a.add b).congr_left fun x => by ring

private lemma powerDifference {N : ℕ} (hw : w =O[l] fun _ => (1:ℝ))
    (hP : P =O[l] fun _ => (1:ℝ)) (h : (fun x => w x - P x) =O[l] (δ · ^ N)) (k : ℕ) :
    (fun x => w x ^ k - P x ^ k) =O[l] (δ · ^ N) := by
  induction k with
  | zero => simp only [pow_zero, sub_self]; exact isBigO_zero _ _
  | succ k ih =>
    have a : (fun x => w x ^ k * (w x - P x)) =O[l] (δ · ^ N) := by
      have p : (fun x => w x ^ k) =O[l] fun _ => (1:ℝ) := by
        have q := hw.pow k
        simpa only [one_pow] using q
      exact (p.mul h).congr_right fun x => one_mul _
    have b : (fun x => (w x ^ k - P x ^ k) * P x) =O[l] (δ · ^ N) :=
      (ih.mul hP).congr_right fun x => mul_one _
    exact (a.add b).congr_left fun x => by ring

/-- Composition. The outer truncation after `n` terms costs order `m·n` when
the inner displacement has order `m ≥ 1`; the inner truncation costs its own
order `N`. Neither function need be analytic. -/
theorem seriesCompose {G : ℂ → ℂ} {b : ℂ} {v : ℕ → ℂ} {m n N K : ℕ}
    (small : Tendsto δ l (𝓝 0)) (outer : SeriesBound G b v n) (hm : 0 < m)
    (order : w =O[l] (δ · ^ m)) (inner : (fun x => w x - P x) =O[l] (δ · ^ N))
    (hn : K ≤ m * n) (hN : K ≤ N) :
    (fun x => G (b + w x) - ∑ k ∈ Finset.range n, P x ^ k * v k) =O[l] (δ · ^ K) := by
  have powers : Tendsto (fun x => δ x ^ m) l (𝓝 0) := by
    have t := small.pow m
    rwa [zero_pow hm.ne'] at t
  have zero : Tendsto w l (𝓝 0) := order.trans_tendsto powers
  have bounded : w =O[l] fun _ => (1:ℝ) := zero.isBigO_one ℝ
  have boundedDifference : (fun x => w x - P x) =O[l] fun _ => (1:ℝ) :=
    inner.trans ((small.pow N).isBigO_one ℝ)
  have boundedP : P =O[l] fun _ => (1:ℝ) :=
    (bounded.sub boundedDifference).congr_left fun x => by ring
  have first : (fun x => G (b + w x) - ∑ k ∈ Finset.range n, w x ^ k * v k) =O[l]
      (δ · ^ K) := by
    refine (seriesAlong outer zero).trans ?_
    have t := (order.norm_left.pow n).trans
      ((isBigO_refl (fun x => (δ x ^ m) ^ n) l).congr_right fun x => (pow_mul _ _ _).symm)
    exact t.trans (seriesOrder small hn)
  have second : (fun x => ∑ k ∈ Finset.range n, (w x ^ k - P x ^ k) * v k) =O[l]
      (δ · ^ K) := by
    refine IsBigO.fun_sum fun k _ => ?_
    refine (((powerDifference bounded boundedP inner k).trans (seriesOrder small hN)).mul
      (isBigO_const_const (v k) (one_ne_zero : (1:ℝ) ≠ 0) l)).congr_right fun x => mul_one _
  refine (first.add second).congr_left fun x => ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- Reversion, checked by substitution: a candidate `p` for the inverse whose
residual `f (p s) - (b+s)` has order `n` has error of order `n`. -/
theorem seriesReversion {f g p : ℂ → ℂ} {a b g' : ℂ} {n : ℕ} (inverse : HasStrictDerivAt g g' b)
    (left : ∀ᶠ z in 𝓝 a, g (f z) = z) (value : f a = b) (continuous : ContinuousAt f a)
    (start : Tendsto p (𝓝 0) (𝓝 a))
    (residual : (fun s => f (p s) - (b + s)) =O[𝓝 0] fun s => ‖s‖ ^ n) :
    (fun s => g (b + s) - p s) =O[𝓝 0] fun s => ‖s‖ ^ n := by
  have shift : Tendsto (fun s : ℂ => b + s) (𝓝 0) (𝓝 b) := by
    have t := (continuous_const_add b).tendsto 0
    rwa [add_zero] at t
  have image : Tendsto (fun s => f (p s)) (𝓝 0) (𝓝 b) := by
    have t := continuous.tendsto.comp start
    rwa [value] at t
  have lipschitz := inverse.hasStrictFDerivAt.isBigO_sub.comp_tendsto
    (shift.prodMk_nhds image)
  have swapped : (fun s => b + s - f (p s)) =O[𝓝 0] fun s => ‖s‖ ^ n :=
    residual.neg_left.congr_left fun s => by ring
  refine (lipschitz.trans swapped).congr' ?_ EventuallyEq.rfl
  filter_upwards [start.eventually left] with s hs
  simp only [Function.comp_apply, hs]

/-- The inverse the previous theorem needs exists and is analytic at a
simple value: nonvanishing of the first derivative is the whole condition. -/
theorem seriesInverseExists {f : ℂ → ℂ} {a : ℂ} (h : AnalyticAt ℂ f a) (simple : deriv f a ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ᶠ z in 𝓝 a, g (f z) = z) ∧ (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧
      HasStrictDerivAt g (deriv f a)⁻¹ (f a) := by
  have d : HasStrictDerivAt f (deriv f a) a := h.hasStrictDerivAt
  exact ⟨d.localInverse f (deriv f a) a simple, d.eventually_left_inverse simple,
    d.eventually_right_inverse simple, d.to_localInverse simple⟩

variable {u y p q : ℂ → ℂ} {a : ℂ}

/-- A function known by its derivative: integrate the coefficients. The
constant term is the value at the centre. -/
theorem seriesIntegral (hy : AnalyticAt ℂ y a) (derivative : deriv y =ᶠ[𝓝 a] p) (n : ℕ) :
    SeriesBound y a (seriesCoeff y a) n ∧ seriesCoeff y a 0 = y a ∧
    weighted (seriesCoeff y a) = seriesCoeff p a := by
  refine ⟨seriesRemainder hy n, ?_, ?_⟩
  · simp only [seriesCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  · rw [← seriesCoeffDerivative]; exact seriesCoeffCongr derivative

/-- A first-order relation `q·y' = p`, such as `(1+u²)·y' = u'` for an
arctangent, is a triangular recurrence where `q(a) ≠ 0`. -/
theorem seriesDerivativeRelation (hy : AnalyticAt ℂ y a) (hq : AnalyticAt ℂ q a)
    (relation : (fun z => q z * deriv y z) =ᶠ[𝓝 a] p) (n : ℕ) :
    SeriesBound y a (seriesCoeff y a) n ∧
    cauchy (seriesCoeff q a) (weighted (seriesCoeff y a)) = seriesCoeff p a := by
  refine ⟨seriesRemainder hy n, ?_⟩
  rw [← seriesCoeffDerivative, ← seriesCoeffProduct hq hy.deriv]
  exact seriesCoeffCongr relation

theorem seriesSinhCosh (h : AnalyticAt ℂ u a) (n : ℕ) :
    let s := seriesCoeff (sinh ∘ u) a
    let c := seriesCoeff (cosh ∘ u) a
    let d := weighted (seriesCoeff u a)
    SeriesBound (sinh ∘ u) a s n ∧ SeriesBound (cosh ∘ u) a c n ∧
    weighted s = cauchy c d ∧ weighted c = cauchy s d := by
  have hs := Complex.analyticAt_sinh.comp h
  have hc := Complex.analyticAt_cosh.comp h
  refine ⟨seriesRemainder hs n, seriesRemainder hc n, ?_, ?_⟩
  · rw [← seriesCoeffDerivative, ← seriesCoeffDerivative, ← seriesCoeffProduct hc h.deriv]
    apply seriesCoeffCongr
    filter_upwards [h.eventually_analyticAt] with z hz using
      hz.differentiableAt.hasDerivAt.csinh.deriv
  · rw [← seriesCoeffDerivative, ← seriesCoeffDerivative, ← seriesCoeffProduct hs h.deriv]
    apply seriesCoeffCongr
    filter_upwards [h.eventually_analyticAt] with z hz using
      hz.differentiableAt.hasDerivAt.ccosh.deriv

/-- A quotient, and with `v = 1` a reciprocal: the convolution with the
divisor gives the dividend back. -/
theorem seriesQuotient {v : ℂ → ℂ} (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a)
    (nonzero : v a ≠ 0) (n : ℕ) :
    SeriesBound (fun z => u z / v z) a (seriesCoeff (fun z => u z / v z) a) n ∧
    cauchy (seriesCoeff v a) (seriesCoeff (fun z => u z / v z) a) = seriesCoeff u a := by
  have h : AnalyticAt ℂ (fun z => u z / v z) a := hu.fun_div hv nonzero
  refine ⟨seriesRemainder h n, ?_⟩
  rw [← seriesCoeffProduct hv h]
  apply seriesCoeffCongr
  filter_upwards [hv.continuousAt.eventually_ne nonzero] with z hz
  exact mul_div_cancel₀ (u z) hz

/-- The recurrence determines the coefficients: two sequences with the same
nonzero leading divisor and the same convolution agree. -/
theorem seriesRecurrenceUnique {c x z : ℕ → ℂ} (lead : c 0 ≠ 0)
    (same : cauchy c x = cauchy c z) : x = z := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e := congrFun same n
    simp only [cauchy, Finset.sum_range_succ', Nat.sub_zero] at e
    have tail : ∑ i ∈ Finset.range n, c (i+1) * x (n-(i+1)) =
        ∑ i ∈ Finset.range n, c (i+1) * z (n-(i+1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have lt := Finset.mem_range.mp hi
      rw [ih (n-(i+1)) (by omega)]
    rw [tail] at e
    exact mul_left_cancel₀ lead (add_left_cancel e)
end Verin.Rules
