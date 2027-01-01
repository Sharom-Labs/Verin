module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! Arithmetic on the infinite values (core-function-rules, numbers.md).
    `infinity` and `-infinity` are `EReal`'s `⊤` and `⊥`: sums with finite
    reals, signed products, and integer powers are Mathlib's `EReal`
    operations (never at its junk points `⊤ + ⊥` and `0 * ⊤`, which Verin
    rejects: see `Verin.MustFail.Infinities`). Real powers of `∞` are
    `ℝ≥0∞`'s `rpow`. `complex_infinity` is the point at infinity of the
    Riemann sphere, modelled by the filter `Bornology.cobounded ℂ` of its
    punctured neighborhoods: a rule `f(complex_infinity) = v` is the limit of
    `f` there. A finite base raised to `±∞` is the limit of `Real.rpow`. -/
public section
namespace Verin.Rules
open Filter Topology

theorem infinityAddReal (x : ℝ) : (⊤ : EReal) + x = ⊤ := EReal.top_add_coe x

theorem negativeInfinityAddReal (x : ℝ) : (⊥ : EReal) + x = ⊥ := EReal.bot_add _

theorem infinityAddInfinity : (⊤ : EReal) + ⊤ = ⊤ := EReal.top_add_top

theorem negativeInfinityAddNegativeInfinity : (⊥ : EReal) + ⊥ = ⊥ := EReal.bot_add _

theorem infinityMultiplyPositive (x : EReal) (h : 0 < x) : ⊤ * x = ⊤ := EReal.top_mul_of_pos h

theorem infinityMultiplyNegative (x : EReal) (h : x < 0) : ⊤ * x = ⊥ := EReal.top_mul_of_neg h

theorem negativeInfinityMultiplyPositive (x : EReal) (h : 0 < x) : ⊥ * x = ⊥ :=
  EReal.bot_mul_of_pos h

theorem negativeInfinityMultiplyNegative (x : EReal) (h : x < 0) : ⊥ * x = ⊤ :=
  EReal.bot_mul_of_neg h

/-- `∞^0 = 1`, and the same at `complex_infinity`. -/
theorem infinityPowerZero :
    (⊤ : EReal) ^ 0 = 1 ∧ Tendsto (fun z : ℂ => z ^ 0) (Bornology.cobounded ℂ) (𝓝 1) :=
  ⟨pow_zero _, by simp only [pow_zero]; exact tendsto_const_nhds⟩

theorem negativeInfinityPowerZero : (⊥ : EReal) ^ 0 = 1 := pow_zero _

theorem infinityPower (n : ℕ) (h : 0 < n) : (⊤ : EReal) ^ n = ⊤ := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, ih hk, EReal.top_mul_top]

theorem negativeInfinityEvenPower (n : ℕ) (h : 0 < n) : (⊥ : EReal) ^ (2 * n) = ⊤ := by
  rw [pow_mul, pow_two, EReal.bot_mul_bot, infinityPower n h]

theorem negativeInfinityOddPower (n : ℕ) : (⊥ : EReal) ^ (2 * n + 1) = ⊥ := by
  rw [pow_succ, pow_mul, pow_two, EReal.bot_mul_bot]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [infinityPower n hn, EReal.top_mul_bot]

/-- `1/∞ = 0` and `1/(-∞) = 0` in the extended reals. -/
theorem infinityInverse : (⊤ : EReal)⁻¹ = 0 ∧ (⊥ : EReal)⁻¹ = 0 := ⟨EReal.inv_top, EReal.inv_bot⟩

theorem infinityRealPowerPositive (y : ℝ) (h : 0 < y) : (⊤ : ENNReal) ^ y = ⊤ :=
  ENNReal.top_rpow_of_pos h

/-- `∞^y = 0` for a negative real `y` (in `ℝ≥0∞`), and so `∞⁻¹ = 0`
    (also in the extended reals). -/
theorem infinityRealPowerNegative (y : ℝ) (h : y < 0) :
    (⊤ : ENNReal) ^ y = 0 ∧ (⊤ : EReal)⁻¹ = 0 :=
  ⟨ENNReal.top_rpow_of_neg h, EReal.inv_top⟩

/-- `(-∞)^q = 0` for a negative real `q`: along the negative reals the
    principal power's magnitude tends to zero. -/
theorem negativeInfinityRealPowerNegative (q : ℝ) (h : q < 0) :
    Tendsto (fun t : ℝ => ‖(((-t : ℝ) : ℂ)) ^ (q : ℂ)‖) atTop (𝓝 0) := by
  have key : Tendsto (fun t : ℝ => t ^ q) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := -q) (by linarith)
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]

/-- `complex_infinity + c = complex_infinity` for finite `c`: adding `c`
    maps neighborhoods of the point at infinity to such neighborhoods. -/
theorem complexInfinityAdd (c : ℂ) :
    Tendsto (· + c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun z => ?_)
    (tendsto_atTop_add_const_right _ (-‖c‖) tendsto_norm_cobounded_atTop)
  have := norm_sub_norm_le z (-c)
  simp only [sub_neg_eq_add, norm_neg] at this
  linarith

theorem complexInfinityMultiply (c : ℂ) (h : c ≠ 0) :
    Tendsto (· * c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_mul]
  exact tendsto_norm_cobounded_atTop.atTop_mul_const (norm_pos_iff.mpr h)

theorem complexInfinityMultiplyInfinity :
    Tendsto (fun p : ℂ × ℂ => p.1 * p.2)
      (Bornology.cobounded ℂ ×ˢ Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_mul]
  exact (tendsto_norm_cobounded_atTop.comp tendsto_fst).atTop_mul_atTop₀
    (tendsto_norm_cobounded_atTop.comp tendsto_snd)

/-- `complex_infinity^n = complex_infinity` for a positive integer `n`.
    Verin's rule also takes positive real non-integer exponents; along the
    point at infinity `‖z^a‖ = ‖z‖^a·exp(-arg z·Im a)`, so for real `a > 0`
    the magnitude grows as `‖z‖^a`; only the integer case is proved here. -/
theorem complexInfinityRealPowerPositive (n : ℕ) (h : 0 < n) :
    Tendsto (· ^ n) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_pow]
  exact (tendsto_pow_atTop h.ne').comp tendsto_norm_cobounded_atTop

/-- `complex_infinity^a = 0` for a negative real `a`: the inverse, and for a
    negative real power the magnitude `‖z‖^a`, tend to zero. -/
theorem complexInfinityRealPowerNegative (a : ℝ) (h : a < 0) :
    Tendsto (·⁻¹) (Bornology.cobounded ℂ) (𝓝 0) ∧
      Tendsto (fun z : ℂ => ‖z ^ (a : ℂ)‖) (Bornology.cobounded ℂ) (𝓝 0) := by
  refine ⟨tendsto_inv₀_cobounded, ?_⟩
  simp only [Complex.norm_cpow_real]
  have key : Tendsto (fun x : ℝ => x ^ a) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := -a) (by linarith)
  exact key.comp tendsto_norm_cobounded_atTop

theorem powerInfinityAboveOne (r : ℝ) (h : 1 < r) : Tendsto (r ^ · : ℝ → ℝ) atTop atTop :=
  tendsto_rpow_atTop_of_base_gt_one r h

theorem powerInfinityBelowOne (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) :
    Tendsto (r ^ · : ℝ → ℝ) atTop (𝓝 0) :=
  tendsto_rpow_atTop_of_base_lt_one r (by linarith) h₁

theorem powerNegativeInfinityAboveOne (r : ℝ) (h : 1 < r) :
    Tendsto (r ^ · : ℝ → ℝ) atBot (𝓝 0) :=
  tendsto_rpow_atBot_of_base_gt_one r h

theorem powerNegativeInfinityBelowOne (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) :
    Tendsto (r ^ · : ℝ → ℝ) atBot atTop :=
  tendsto_rpow_atBot_of_base_lt_one r h₀ h₁

/-- `0^∞ = 0`: zero to any positive power is zero. -/
theorem zeroPowerInfinity : ∀ᶠ y : ℝ in atTop, (0 : ℝ) ^ y = 0 := by
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact Real.zero_rpow hy.ne'

theorem infinityPowerInfinity :
    Tendsto (fun p : ℝ × ℝ => p.1 ^ p.2) (atTop ×ˢ atTop) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_fst
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_snd.eventually (eventually_ge_atTop (1 : ℝ))] with p h₁ h₂
  simpa using Real.rpow_le_rpow_of_exponent_le h₁ h₂

theorem infinityPowerNegativeInfinity :
    Tendsto (fun p : ℝ × ℝ => p.1 ^ p.2) (atTop ×ˢ atBot) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_fst) ?_ ?_
  · filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0 : ℝ))] with p h
    exact (Real.rpow_pos_of_pos h _).le
  · filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_snd.eventually (eventually_le_atBot (-1 : ℝ))] with p h₁ h₂
    have := Real.rpow_le_rpow_of_exponent_le h₁ h₂
    simpa [Real.rpow_neg_one] using this

end Verin.Rules
