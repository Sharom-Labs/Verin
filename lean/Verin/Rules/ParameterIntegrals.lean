module
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiation of a definite integral with respect to an endpoint, a
parameter of the integrand, or both (Leibniz's rule). -/
public section
namespace Verin.Rules
open Filter Topology MeasureTheory Set
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The moving upper and lower endpoint. Integrability up to the point,
measurability near it, and continuity at it alone are needed. -/
theorem derivativeIntegralEndpoint {f : ℝ → E} {a b : ℝ}
    (integrable : IntervalIntegrable f volume a b) :
    (StronglyMeasurableAtFilter f (𝓝 b) → ContinuousAt f b →
      HasDerivAt (fun t => ∫ s in a..t, f s) (f b) b) ∧
    (StronglyMeasurableAtFilter f (𝓝 a) → ContinuousAt f a →
      HasDerivAt (fun t => ∫ s in t..b, f s) (-f a) a) :=
  ⟨fun m c => intervalIntegral.integral_hasDerivAt_right integrable m c,
   fun m c => intervalIntegral.integral_hasDerivAt_left integrable m c⟩

/-- The form the rule checks: continuity on the whole line. The bounds may
then be in either order. -/
theorem derivativeIntegralEndpointContinuous {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun t => ∫ s in a..t, f s) (f b) b ∧
    HasDerivAt (fun t => ∫ s in t..b, f s) (-f a) a :=
  have h := derivativeIntegralEndpoint (hf.intervalIntegrable a b);
  ⟨h.1 (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt,
   h.2 (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt⟩

/-- Both endpoints move differentiably. -/
theorem derivativeIntegralBounds {f : ℝ → E} (hf : Continuous f) {p q : ℝ → ℝ} {p' q' x : ℝ}
    (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x) :
    HasDerivAt (fun t => ∫ s in p t..q t, f s) (q' • f (q x) - p' • f (p x)) x := by
  have upper := (derivativeIntegralEndpointContinuous hf 0 (q x)).1.scomp x hq
  have lower := (derivativeIntegralEndpointContinuous hf 0 (p x)).1.scomp x hp
  refine (upper.sub lower).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable 0 (q t)) (hf.intervalIntegrable 0 (p t))).symm

/-- A parameter of the integrand, real or complex, on a fixed interval. One
integrable bound for the derivatives near the point is the whole condition;
the integrand need not be continuous in the variable of integration. -/
theorem derivativeIntegralParameter {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace K E] {a b : ℝ} {f f' : K → ℝ → E} {x : K} {s : Set K}
    {bound : ℝ → ℝ} (near : s ∈ 𝓝 x)
    (measurable : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) (volume.restrict (Ι a b)))
    (integrable : IntervalIntegrable (f x) volume a b)
    (measurable' : AEStronglyMeasurable (f' x) (volume.restrict (Ι a b)))
    (dominated : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ y ∈ s, ‖f' y t‖ ≤ bound t)
    (finite : IntervalIntegrable bound volume a b)
    (derivative : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ y ∈ s, HasDerivAt (f · t) (f' y t) y) :
    HasDerivAt (fun y => ∫ t in a..b, f y t) (∫ t in a..b, f' x t) x :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le near measurable
    integrable measurable' dominated finite derivative).2

/-- The same over any measurable set, so also over `[0, ∞)` and `ℝ`. -/
theorem derivativeIntegralSet {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace K E] {m : Measure ℝ} {f f' : K → ℝ → E} {x : K} {s : Set K}
    {bound : ℝ → ℝ} (near : s ∈ 𝓝 x)
    (measurable : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (f y) m) (integrable : Integrable (f x) m)
    (measurable' : AEStronglyMeasurable (f' x) m)
    (dominated : ∀ᵐ t ∂m, ∀ y ∈ s, ‖f' y t‖ ≤ bound t) (finite : Integrable bound m)
    (derivative : ∀ᵐ t ∂m, ∀ y ∈ s, HasDerivAt (f · t) (f' y t) y) :
    Integrable (f' x) m ∧ HasDerivAt (fun y => ∫ t, f y t ∂m) (∫ t, f' x t ∂m) x :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le near measurable integrable measurable'
    dominated finite derivative

omit [CompleteSpace E] in
/-- On a compact interval continuity of the integrand and of its derivative
in both variables is enough: the bound is a maximum. -/
theorem derivativeIntegralCompact {f f' : ℝ → ℝ → E} (a b x : ℝ)
    (hf : ∀ y, Continuous (f y)) (hf' : Continuous fun p : ℝ × ℝ => f' p.1 p.2)
    (derivative : ∀ y t, HasDerivAt (f · t) (f' y t) y) :
    HasDerivAt (fun y => ∫ t in a..b, f y t) (∫ t in a..b, f' x t) x := by
  have compact : IsCompact (Metric.closedBall x 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn hf'.continuousOn
  have slice : Continuous (f' x) := hf'.comp (continuous_const.prodMk continuous_id)
  exact derivativeIntegralParameter (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    ((hf x).intervalIntegrable a b) slice.aestronglyMeasurable
    (Eventually.of_forall fun t ht y hy => hM (y, t) ⟨hy, uIoc_subset_uIcc ht⟩)
    (continuous_const.intervalIntegrable a b)
    (Eventually.of_forall fun t _ y _ => derivative y t)
end Verin.Rules
