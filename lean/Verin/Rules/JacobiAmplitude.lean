module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Logic.Function.Basic
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Verin.Rules.JacobiElliptic

/-! The Jacobi amplitude as a function on the whole real line, for a parameter
in `[0, 1)`.

`JacobiElliptic` differentiates any local inverse of the elliptic integral.
Here the inverse is constructed: the integral is strictly increasing and onto,
so there is exactly one. Its derivative, parity, and behavior at infinity
follow without further hypotheses. -/
@[expose] public section
namespace Verin.Rules
open Filter MeasureTheory Set
open scoped Topology

private theorem radicandBounds {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) (t : ℝ) :
    0 < jacobiRadicand m t ∧ jacobiRadicand m t ≤ 1 := by
  have hs := sq_nonneg (Real.sin t)
  have hl : m * Real.sin t ^ 2 ≤ m * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) h0
  have hg := mul_nonneg h0 hs
  unfold jacobiRadicand
  constructor <;> linarith

private theorem hasDerivAtIncomplete {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) (t : ℝ) :
    HasDerivAt (jacobiIntegral m) (Real.sqrt (jacobiRadicand m t))⁻¹ t := by
  have hr : Continuous (fun t => Real.sqrt (jacobiRadicand m t)) := by
    unfold jacobiRadicand
    fun_prop
  have hi : Continuous (fun t => (Real.sqrt (jacobiRadicand m t))⁻¹) :=
    hr.inv₀ fun y => (Real.sqrt_pos.2 (radicandBounds h0 h1 y).1).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable _ _)
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt

private theorem integrandBound {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) (t : ℝ) :
    1 ≤ (Real.sqrt (jacobiRadicand m t))⁻¹ := by
  obtain ⟨hp, hl⟩ := radicandBounds h0 h1 t
  exact (one_le_inv₀ (Real.sqrt_pos.2 hp)).2 ((Real.sqrt_le_sqrt hl).trans_eq Real.sqrt_one)

theorem jacobiIntegralZero (m : ℝ) : jacobiIntegral m 0 = 0 :=
  intervalIntegral.integral_same

theorem jacobiIntegralStrictMono {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    StrictMono (jacobiIntegral m) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAtIncomplete h0 h1 t).deriv]
  exact zero_lt_one.trans_le (integrandBound h0 h1 t)

/-- The integral grows at least as fast as its amplitude. -/
private theorem differenceMonotone {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    Monotone (fun a => jacobiIntegral m a - a) := by
  have hd (t : ℝ) : HasDerivAt (fun a => jacobiIntegral m a - a)
      ((Real.sqrt (jacobiRadicand m t))⁻¹ - 1) t :=
    (hasDerivAtIncomplete h0 h1 t).fun_sub (hasDerivAt_id t)
  refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  exact sub_nonneg.2 (integrandBound h0 h1 t)

private theorem integralAtTop {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    Tendsto (jacobiIntegral m) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have h := differenceMonotone h0 h1 ha
  simp only [jacobiIntegralZero, sub_zero] at h
  exact sub_nonneg.1 h

private theorem integralAtBot {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    Tendsto (jacobiIntegral m) atBot atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [eventually_le_atBot (0 : ℝ), eventually_le_atBot b] with a ha hb
  have h := differenceMonotone h0 h1 ha
  simp only [jacobiIntegralZero, sub_zero] at h
  exact (sub_nonpos.1 h).trans hb

theorem jacobiIntegralSurjective {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) :
    Function.Surjective (jacobiIntegral m) := by
  have hc : Continuous (jacobiIntegral m) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAtIncomplete h0 h1 t).continuousAt
  exact hc.surjective (integralAtTop h0 h1) (integralAtBot h0 h1)

/-- The amplitude `am(x | m)`. It is the inverse of the elliptic integral for
`0 ≤ m < 1`; no theorem below speaks about another parameter. -/
noncomputable def jacobiAmplitude (m : ℝ) : ℝ → ℝ := Function.invFun (jacobiIntegral m)

variable {m : ℝ}

theorem jacobiIntegralAmplitude (h0 : 0 ≤ m) (h1 : m < 1) (x : ℝ) :
    jacobiIntegral m (jacobiAmplitude m x) = x :=
  Function.rightInverse_invFun (jacobiIntegralSurjective h0 h1) x

theorem jacobiAmplitudeIntegral (h0 : 0 ≤ m) (h1 : m < 1) (a : ℝ) :
    jacobiAmplitude m (jacobiIntegral m a) = a :=
  Function.leftInverse_invFun (jacobiIntegralStrictMono h0 h1).injective a

theorem jacobiAmplitudeZero (h0 : 0 ≤ m) (h1 : m < 1) : jacobiAmplitude m 0 = 0 := by
  have h := jacobiAmplitudeIntegral h0 h1 0
  rwa [jacobiIntegralZero] at h

theorem jacobiAmplitudeStrictMono (h0 : 0 ≤ m) (h1 : m < 1) : StrictMono (jacobiAmplitude m) := by
  intro x y hxy
  refine (jacobiIntegralStrictMono h0 h1).lt_iff_lt.1 ?_
  rw [jacobiIntegralAmplitude h0 h1, jacobiIntegralAmplitude h0 h1]
  exact hxy

theorem jacobiAmplitudeContinuous (h0 : 0 ≤ m) (h1 : m < 1) : Continuous (jacobiAmplitude m) :=
  (jacobiAmplitudeStrictMono h0 h1).monotone.continuous_of_surjective
    fun a => ⟨jacobiIntegral m a, jacobiAmplitudeIntegral h0 h1 a⟩

/-- The elliptic integral is odd in the amplitude. Where the integrand has a
singularity on the path, this is about junk values. -/
private theorem jacobiIntegralOdd (m a : ℝ) : jacobiIntegral m (-a) = -jacobiIntegral m a := by
  unfold jacobiIntegral
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := a)
    (fun t : ℝ => (Real.sqrt (jacobiRadicand m t))⁻¹)
  simp only [jacobiRadicand, Real.sin_neg, neg_sq, neg_zero] at h
  simp only [jacobiRadicand]
  rw [h, intervalIntegral.integral_symm]

theorem jacobiAmplitudeOdd (h0 : 0 ≤ m) (h1 : m < 1) (x : ℝ) :
    jacobiAmplitude m (-x) = -jacobiAmplitude m x := by
  refine (jacobiIntegralStrictMono h0 h1).injective ?_
  rw [jacobiIntegralAmplitude h0 h1, jacobiIntegralOdd, jacobiIntegralAmplitude h0 h1]

/-- `am' = dn` everywhere, with no hypothesis about an inverse. -/
theorem hasDerivAtJacobiAmplitude (h0 : 0 ≤ m) (h1 : m < 1) (x : ℝ) :
    HasDerivAt (jacobiAmplitude m) (jacobiDn (jacobiAmplitude m) m x) x :=
  derivativeJacobiAmplitude h0 h1 (jacobiAmplitudeContinuous h0 h1).continuousAt
    (Eventually.of_forall fun y => jacobiIntegralAmplitude h0 h1 y)

theorem hasDerivAtJacobiDn (h0 : 0 ≤ m) (h1 : m < 1) (x : ℝ) :
    HasDerivAt (jacobiDn (jacobiAmplitude m) m)
      (-m * jacobiSn (jacobiAmplitude m) x * jacobiCn (jacobiAmplitude m) x) x :=
  derivativeJacobiDn (hasDerivAtJacobiAmplitude h0 h1 x) (radicandBounds h0 h1 _).1

/-! ### Values at zero and parity of the three functions -/

theorem jacobiZero (h0 : 0 ≤ m) (h1 : m < 1) :
    jacobiSn (jacobiAmplitude m) 0 = 0 ∧ jacobiCn (jacobiAmplitude m) 0 = 1 ∧
      jacobiDn (jacobiAmplitude m) m 0 = 1 := by
  simp [jacobiSn, jacobiCn, jacobiDn, jacobiRadicand, jacobiAmplitudeZero h0 h1]

theorem jacobiParity (h0 : 0 ≤ m) (h1 : m < 1) (x : ℝ) :
    jacobiSn (jacobiAmplitude m) (-x) = -jacobiSn (jacobiAmplitude m) x ∧
      jacobiCn (jacobiAmplitude m) (-x) = jacobiCn (jacobiAmplitude m) x ∧
      jacobiDn (jacobiAmplitude m) m (-x) = jacobiDn (jacobiAmplitude m) m x := by
  simp [jacobiSn, jacobiCn, jacobiDn, jacobiRadicand, jacobiAmplitudeOdd h0 h1]

/-! ### Behavior at infinity -/

theorem jacobiAmplitudeAtTop (h0 : 0 ≤ m) (h1 : m < 1) :
    Tendsto (jacobiAmplitude m) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (jacobiIntegral m b)] with x hx
  have h := (jacobiAmplitudeStrictMono h0 h1).monotone hx
  rwa [jacobiAmplitudeIntegral h0 h1] at h

theorem jacobiAmplitudeAtBot (h0 : 0 ≤ m) (h1 : m < 1) :
    Tendsto (jacobiAmplitude m) atBot atBot := by
  refine tendsto_atBot.2 fun b => ?_
  filter_upwards [eventually_le_atBot (jacobiIntegral m b)] with x hx
  have h := (jacobiAmplitudeStrictMono h0 h1).monotone hx
  rwa [jacobiAmplitudeIntegral h0 h1] at h

/-- Beyond every point the amplitude takes each value again, up to full turns. -/
private theorem amplitudeRecurs (h0 : 0 ≤ m) (h1 : m < 1) (a X : ℝ) :
    ∃ x, X ≤ x ∧ ∃ n : ℕ, jacobiAmplitude m x = a + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((jacobiAmplitude m X - a) / (2 * Real.pi))
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hb : jacobiAmplitude m X ≤ a + n * (2 * Real.pi) := by
    have h := (div_le_iff₀ hp).1 hn
    linarith
  refine ⟨jacobiIntegral m (a + n * (2 * Real.pi)), ?_, n, jacobiAmplitudeIntegral h0 h1 _⟩
  have h := (jacobiIntegralStrictMono h0 h1).monotone hb
  rwa [jacobiIntegralAmplitude h0 h1] at h

/-- `sn` takes the values one and minus one beyond every point, so it has no
limit at infinity. -/
theorem jacobiSnOscillates (h0 : 0 ≤ m) (h1 : m < 1) (X : ℝ) :
    (∃ x, X ≤ x ∧ jacobiSn (jacobiAmplitude m) x = 1) ∧
      ∃ x, X ≤ x ∧ jacobiSn (jacobiAmplitude m) x = -1 := by
  constructor
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 (Real.pi / 2) X
    refine ⟨x, hx, ?_⟩
    rw [jacobiSn, h, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 (-(Real.pi / 2)) X
    refine ⟨x, hx, ?_⟩
    rw [jacobiSn, h, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

theorem jacobiCnOscillates (h0 : 0 ≤ m) (h1 : m < 1) (X : ℝ) :
    (∃ x, X ≤ x ∧ jacobiCn (jacobiAmplitude m) x = 1) ∧
      ∃ x, X ≤ x ∧ jacobiCn (jacobiAmplitude m) x = -1 := by
  constructor
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 0 X
    refine ⟨x, hx, ?_⟩
    rw [jacobiCn, h, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 Real.pi X
    refine ⟨x, hx, ?_⟩
    rw [jacobiCn, h, Real.cos_add_nat_mul_two_pi, Real.cos_pi]

/-- `dn` takes the values one and `√(1 - m)` beyond every point. They differ
unless the parameter is zero, where `dn` is the constant one. -/
theorem jacobiDnOscillates (h0 : 0 ≤ m) (h1 : m < 1) (X : ℝ) :
    (∃ x, X ≤ x ∧ jacobiDn (jacobiAmplitude m) m x = 1) ∧
      ∃ x, X ≤ x ∧ jacobiDn (jacobiAmplitude m) m x = Real.sqrt (1 - m) := by
  constructor
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 0 X
    refine ⟨x, hx, ?_⟩
    rw [jacobiDn, jacobiRadicand, h, Real.sin_add_nat_mul_two_pi, Real.sin_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero, Real.sqrt_one]
  · obtain ⟨x, hx, n, h⟩ := amplitudeRecurs h0 h1 (Real.pi / 2) X
    refine ⟨x, hx, ?_⟩
    rw [jacobiDn, jacobiRadicand, h, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, one_pow,
      mul_one]

/-- The same values before every point, by parity. -/
theorem jacobiOscillatesAtBot (h0 : 0 ≤ m) (h1 : m < 1) (X : ℝ) :
    ((∃ x, x ≤ X ∧ jacobiSn (jacobiAmplitude m) x = 1) ∧
      ∃ x, x ≤ X ∧ jacobiSn (jacobiAmplitude m) x = -1) ∧
    ((∃ x, x ≤ X ∧ jacobiCn (jacobiAmplitude m) x = 1) ∧
      ∃ x, x ≤ X ∧ jacobiCn (jacobiAmplitude m) x = -1) ∧
    ((∃ x, x ≤ X ∧ jacobiDn (jacobiAmplitude m) m x = 1) ∧
      ∃ x, x ≤ X ∧ jacobiDn (jacobiAmplitude m) m x = Real.sqrt (1 - m)) := by
  obtain ⟨⟨a, ha, sa⟩, b, hb, sb⟩ := jacobiSnOscillates h0 h1 (-X)
  obtain ⟨⟨c, hc, sc⟩, d, hd, sd⟩ := jacobiCnOscillates h0 h1 (-X)
  obtain ⟨⟨e, he, se⟩, f, hf, sf⟩ := jacobiDnOscillates h0 h1 (-X)
  refine ⟨⟨⟨-b, neg_le.1 hb, ?_⟩, -a, neg_le.1 ha, ?_⟩,
    ⟨⟨-c, neg_le.1 hc, ?_⟩, -d, neg_le.1 hd, ?_⟩,
    ⟨-e, neg_le.1 he, ?_⟩, -f, neg_le.1 hf, ?_⟩
  · rw [(jacobiParity h0 h1 b).1, sb, neg_neg]
  · rw [(jacobiParity h0 h1 a).1, sa]
  · rw [(jacobiParity h0 h1 c).2.1, sc]
  · rw [(jacobiParity h0 h1 d).2.1, sd]
  · rw [(jacobiParity h0 h1 e).2.2, se]
  · rw [(jacobiParity h0 h1 f).2.2, sf]

/-- At parameter zero `dn` is the constant one, so it has a limit there. -/
theorem jacobiDnAtZero (a : ℝ → ℝ) (x : ℝ) : jacobiDn a 0 x = 1 := by
  rw [jacobiDn, jacobiRadicand, zero_mul, sub_zero, Real.sqrt_one]

end Verin.Rules
