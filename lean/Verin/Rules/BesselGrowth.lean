module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Verin.Rules.Airy

/-! Growth of `I` at every real order and of `Bi` on the positive real axis.

The series of `I` has positive coefficients from some index on, whatever the
order. One positive term of a higher power then dominates the finitely many
terms before it. For `Bi` all terms are positive and the linear one is enough. -/
@[expose] public section
namespace Verin.Rules
open Filter
open Complex (regularizedHGFun regularizedHGFunCoeff summable_pow_mul_regularizedHGFunCoeff_zero)
open scoped Topology

/-! ### The series at real parameters -/

private noncomputable def realCoefficient (b : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * Real.Gamma (b + n))⁻¹

private theorem coefficientPositive {b : ℝ} {n : ℕ} (h : 0 < b + n) : 0 < realCoefficient b n :=
  inv_pos.2 (mul_pos (Nat.cast_pos.2 n.factorial_pos) (Real.Gamma_pos_of_pos h))

private theorem realSeries (b w : ℝ) : ∃ r : ℝ, regularized01 (b : ℂ) (w : ℂ) = (r : ℂ) ∧
    HasSum (fun n : ℕ => realCoefficient b n * w ^ n) r := by
  have hs := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(b : ℂ)}) (w : ℂ)).hasSum
  have he : ∑' n : ℕ, (w : ℂ) ^ n * regularizedHGFunCoeff 0 {(b : ℂ)} n =
      regularized01 (b : ℂ) (w : ℂ) := by
    simp [regularizedHGFun, FormalMultilinearSeries.sum]
  rw [he] at hs
  have hc : HasSum (fun n : ℕ => ((realCoefficient b n * w ^ n : ℝ) : ℂ))
      (regularized01 (b : ℂ) (w : ℂ)) := by
    refine hs.congr_fun fun n => ?_
    have hg : Complex.Gamma ((b : ℂ) + n) = ((Real.Gamma (b + n) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_natCast]
    simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [hg, realCoefficient, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow, one_div, mul_comm]
  have hr := Complex.hasSum_re hc
  simp only [Complex.ofReal_re] at hr
  exact ⟨_, hc.unique (Complex.hasSum_ofReal.2 hr), hr⟩

/-- From index `k + 1` on the coefficients are positive. The term of that
index against the sum of the absolute values of the earlier coefficients. -/
private theorem seriesLowerBound {b w r : ℝ} {k : ℕ} (hk : 0 < b + k + 1) (hw : 1 ≤ w)
    (hr : HasSum (fun n : ℕ => realCoefficient b n * w ^ n) r) :
    w ^ k * (realCoefficient b (k + 1) * w -
      ∑ n ∈ Finset.range (k + 1), |realCoefficient b n|) ≤ r := by
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hp : ∀ n ∉ Finset.range (k + 1 + 1), 0 ≤ realCoefficient b n * w ^ n := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hc : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
    push_cast at hc
    exact mul_nonneg (coefficientPositive (by linarith)).le (pow_nonneg hw0 n)
  have h := sum_le_hasSum (Finset.range (k + 1 + 1)) hp hr
  rw [Finset.sum_range_succ] at h
  have hm : -(w ^ k * ∑ n ∈ Finset.range (k + 1), |realCoefficient b n|) ≤
      ∑ n ∈ Finset.range (k + 1), realCoefficient b n * w ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hle : n ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have h1 : |realCoefficient b n| * w ^ n ≤ |realCoefficient b n| * w ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hle) (abs_nonneg _)
    have h2 : -|realCoefficient b n| * w ^ n ≤ realCoefficient b n * w ^ n :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hw0 n)
    linarith
  have he : w ^ k * (realCoefficient b (k + 1) * w -
      ∑ n ∈ Finset.range (k + 1), |realCoefficient b n|) =
      realCoefficient b (k + 1) * w ^ (k + 1) -
        w ^ k * ∑ n ∈ Finset.range (k + 1), |realCoefficient b n| := by
    rw [pow_succ]
    ring
  rw [he]
  linarith

/-! ### The modified function of the first kind -/

private theorem powerLowerBound {ν t : ℝ} {k : ℕ} (hk : -ν ≤ k) (ht : 1 ≤ t) :
    1 ≤ t ^ ν * (t ^ 2) ^ k := by
  have h0 : 0 < t := zero_lt_one.trans_le ht
  have hp : 0 < t ^ k := pow_pos h0 k
  have h1 : (t ^ k)⁻¹ ≤ t ^ ν := by
    rw [← Real.rpow_natCast t k, ← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  calc (1 : ℝ) ≤ t ^ k := one_le_pow₀ ht
    _ = (t ^ k)⁻¹ * (t ^ 2) ^ k := by
      rw [← pow_mul, mul_comm 2 k, pow_mul, pow_two, inv_mul_cancel_left₀ hp.ne']
    _ ≤ t ^ ν * (t ^ 2) ^ k := mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg t) k)

/-- On the positive axis the value is real, and it is the product of the real
power and the real series. -/
private theorem modifiedFirstReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, modifiedBesselI (ν : ℂ) (x : ℂ) = (((x / 2) ^ ν * r : ℝ) : ℂ) ∧
      HasSum (fun n : ℕ => realCoefficient (ν + 1) n * ((x / 2) ^ 2) ^ n) r := by
  obtain ⟨r, h1, h2⟩ := realSeries (ν + 1) ((x / 2) ^ 2)
  refine ⟨r, ?_, h2⟩
  have hh : ((x / 2 : ℝ) : ℂ) = (x : ℂ) / 2 := by rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, hh] at h1
  unfold modifiedBesselI cylindrical
  rw [one_mul, h1, Complex.ofReal_mul, Complex.ofReal_cpow (div_pos hx two_pos).le, hh]

/-- `Iᵥ(x)` is real for real orders and positive arguments. -/
theorem modifiedBesselFirstIm (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (modifiedBesselI (ν : ℂ) (x : ℂ)).im = 0 := by
  obtain ⟨r, h, -⟩ := modifiedFirstReal ν hx
  rw [h, Complex.ofReal_im]

/-- `Iᵥ(x) → ∞` for every real order, negative ones included. -/
theorem modifiedBesselFirstAtTop (ν : ℝ) :
    Tendsto (fun x : ℝ => (modifiedBesselI (ν : ℂ) (x : ℂ)).re) atTop atTop := by
  obtain ⟨k, hk⟩ := exists_nat_ge (-ν)
  have hb : 0 < ν + 1 + k + 1 := by linarith
  have hc : 0 < realCoefficient (ν + 1) (k + 1) := by
    refine coefficientPositive ?_
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hg : Tendsto (fun x : ℝ => realCoefficient (ν + 1) (k + 1) * (x / 2) +
      -∑ n ∈ Finset.range (k + 1), |realCoefficient (ν + 1) n|) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_id.atTop_div_const two_pos).const_mul_atTop hc)
  refine tendsto_atTop_mono' atTop ?_ hg
  filter_upwards [eventually_ge_atTop (2 : ℝ), hg.eventually (eventually_ge_atTop (0 : ℝ))]
    with x hx h0
  have hx0 : 0 < x := by linarith
  have ht : 1 ≤ x / 2 := by linarith
  have hw : x / 2 ≤ (x / 2) ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left (zero_le_one.trans ht) ht
  obtain ⟨r, he, hr⟩ := modifiedFirstReal ν hx0
  have hl := seriesLowerBound hb (ht.trans hw) hr
  have hm := mul_le_mul_of_nonneg_left hw hc.le
  have hpow := powerLowerBound hk ht
  have hp : 0 ≤ (x / 2) ^ ν := Real.rpow_nonneg (zero_le_one.trans ht) ν
  rw [he, Complex.ofReal_re]
  set s := ∑ n ∈ Finset.range (k + 1), |realCoefficient (ν + 1) n| with hs
  set c := realCoefficient (ν + 1) (k + 1) with hcdef
  have hd : c * (x / 2) + -s ≤ c * (x / 2) ^ 2 - s := by linarith
  calc c * (x / 2) + -s ≤ c * (x / 2) ^ 2 - s := hd
    _ = 1 * (c * (x / 2) ^ 2 - s) := (one_mul _).symm
    _ ≤ (x / 2) ^ ν * ((x / 2) ^ 2) ^ k * (c * (x / 2) ^ 2 - s) :=
        mul_le_mul_of_nonneg_right hpow (h0.trans hd)
    _ = (x / 2) ^ ν * (((x / 2) ^ 2) ^ k * (c * (x / 2) ^ 2 - s)) := mul_assoc _ _ _
    _ ≤ (x / 2) ^ ν * r := mul_le_mul_of_nonneg_left hl hp

/-! ### The Airy function of the second kind -/

private theorem airySeriesReal {a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    ∃ r : ℝ, airySeries (a : ℂ) (w : ℂ) = (r : ℂ) ∧ 1 ≤ r := by
  obtain ⟨r, h1, h2⟩ := realSeries a w
  refine ⟨Real.Gamma a * r, ?_, ?_⟩
  · rw [airySeries, h1, Complex.Gamma_ofReal, Complex.ofReal_mul]
  · have hg := Real.Gamma_pos_of_pos ha
    have h := le_hasSum h2 0 fun n _ =>
      mul_nonneg (coefficientPositive (add_pos_of_pos_of_nonneg ha n.cast_nonneg)).le
        (pow_nonneg hw n)
    rw [realCoefficient, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
      pow_zero, mul_one] at h
    have hm := mul_le_mul_of_nonneg_left h hg.le
    rw [mul_inv_cancel₀ hg.ne'] at hm
    exact hm

private theorem scaleReal {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, scale (a : ℂ) = (s : ℂ) ∧ 0 < s := by
  refine ⟨((3 : ℝ) ^ a * Real.Gamma a)⁻¹, ?_,
    inv_pos.2 (mul_pos (Real.rpow_pos_of_pos three_pos a) (Real.Gamma_pos_of_pos ha))⟩
  rw [scale, Complex.Gamma_ofReal, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_cpow three_pos.le, Complex.ofReal_ofNat]

/-- For nonnegative arguments `Bi` is real and at least a positive multiple
of its argument. -/
private theorem airyBiLinearBound : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x →
    ∃ y : ℝ, airyBi (x : ℂ) = (y : ℂ) ∧ c * x ≤ y := by
  obtain ⟨s₂, e₂, p₂⟩ := scaleReal (a := 2 / 3) (by norm_num)
  obtain ⟨s₁, e₁, p₁⟩ := scaleReal (a := 1 / 3) (by norm_num)
  have hq : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos three_pos _
  refine ⟨(3 : ℝ) ^ (1 / 2 : ℝ) * s₁, mul_pos hq p₁, fun x hx => ?_⟩
  have hw : 0 ≤ x ^ 3 / 9 := div_nonneg (pow_nonneg hx 3) (by norm_num)
  obtain ⟨r₂, f₂, g₂⟩ := airySeriesReal (a := 2 / 3) (by norm_num) hw
  obtain ⟨r₄, f₄, g₄⟩ := airySeriesReal (a := 4 / 3) (by norm_num) hw
  have c₂ : ((2 / 3 : ℝ) : ℂ) = 2 / 3 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  have c₁ : ((1 / 3 : ℝ) : ℂ) = 1 / 3 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have c₄ : ((4 / 3 : ℝ) : ℂ) = 4 / 3 := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  have ch : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have cw : ((x ^ 3 / 9 : ℝ) : ℂ) = phase (x : ℂ) := by
    rw [phase, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have cq : (((3 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = (3 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_cpow three_pos.le, Complex.ofReal_ofNat, ch]
  rw [c₂] at e₂ f₂
  rw [c₁] at e₁
  rw [c₄] at f₄
  rw [cw] at f₂ f₄
  refine ⟨(3 : ℝ) ^ (1 / 2 : ℝ) * (s₂ * r₂ + s₁ * (x * r₄)), ?_, ?_⟩
  · rw [airyBi, u, v, e₂, e₁, f₂, f₄, Complex.ofReal_mul, cq, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  · have h1 : 0 ≤ s₂ * r₂ := mul_nonneg p₂.le (zero_le_one.trans g₂)
    have h2 : s₁ * x ≤ s₁ * (x * r₄) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx g₄) p₁.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le

/-- `Bi(x) → ∞` on the positive real axis. -/
theorem airyBiAtTop : Tendsto (fun x : ℝ => (airyBi (x : ℂ)).re) atTop atTop := by
  obtain ⟨c, hc, h⟩ := airyBiLinearBound
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  obtain ⟨y, he, hy⟩ := h x hx
  rw [he, Complex.ofReal_re]
  exact hy

end Verin.Rules
