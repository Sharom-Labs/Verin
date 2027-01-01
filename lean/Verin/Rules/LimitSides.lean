module
public import Verin.Rules.Limits
public import Verin.Rules.GruntzComparison
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! One-sided limits put together, composition, squeezing, and real powers
of an eventually positive base. -/
public section
namespace Verin.Rules
open Filter Topology Asymptotics

variable {α Y : Type*} {l : Filter α}

/-- Without a limit on one side there is none on both. `L` may be any
target, so also `atTop` or the complex infinity. -/
theorem limitSideAbsent {f : ℝ → Y} {a : ℝ} {L : Filter Y}
    (absent : ¬ Tendsto f (𝓝[<] a) L ∨ ¬ Tendsto f (𝓝[>] a) L) : ¬ Tendsto f (𝓝[≠] a) L :=
  fun h => absent.elim (fun n => n (h.mono_left (nhdsWithin_mono a fun _ ht => ne_of_lt ht)))
    (fun n => n (h.mono_left (nhdsWithin_mono a fun _ ht => ne_of_gt ht)))

/-- Composition. Either the inner function avoids its limit, or the outer one
is continuous there: without one of the two the rule is false. -/
theorem limitComposition {X Z : Type*} [TopologicalSpace X] {g : α → X} {f : X → Z}
    {b : X} {L : Filter Z} (inner : Tendsto g l (𝓝 b)) (outer : Tendsto f (𝓝[≠] b) L)
    (avoids : (∀ᶠ x in l, g x ≠ b) ∨ Tendsto f (𝓝 b) L) : Tendsto (f ∘ g) l L :=
  avoids.elim (fun h => outer.comp (tendsto_nhdsWithin_iff.mpr ⟨inner, h⟩))
    (fun h => h.comp inner)

/-- Squeezing between real bounds, and by a norm. -/
theorem limitSqueeze {u f v : α → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (low : ∀ᶠ x in l, u x ≤ f x) (high : ∀ᶠ x in l, f x ≤ v x) : Tendsto f l (𝓝 a) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hv low high

theorem limitSqueezeNorm {E : Type*} [SeminormedAddCommGroup E] {f : α → E} {a : E}
    {v : α → ℝ} (hv : Tendsto v l (𝓝 0)) (bound : ∀ᶠ x in l, ‖f x - a‖ ≤ v x) :
    Tendsto f l (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (limitSqueeze tendsto_const_nhds hv (Eventually.of_forall fun _ => norm_nonneg _) bound)

/-- A fixed real power of a base that tends to `0⁺` or to `+∞`. -/
theorem limitPositivePower {f : α → ℝ} {p : ℝ} :
    (Tendsto f l (𝓝[>] 0) → 0 < p → Tendsto (fun x => f x ^ p) l (𝓝 0)) ∧
    (Tendsto f l (𝓝[>] 0) → p < 0 → Tendsto (fun x => f x ^ p) l atTop) ∧
    (Tendsto f l atTop → 0 < p → Tendsto (fun x => f x ^ p) l atTop) ∧
    (Tendsto f l atTop → p < 0 → Tendsto (fun x => f x ^ p) l (𝓝 0)) := by
  refine ⟨fun h hp => ?_, fun h hp => (tendsto_rpow_neg_nhdsGT_zero hp).comp h,
    fun h hp => (tendsto_rpow_atTop hp).comp h, fun h hp => ?_⟩
  · have t := (h.mono_right nhdsWithin_le_nhds).rpow_const (p := p) (Or.inr hp.le)
    rwa [Real.zero_rpow hp.ne'] at t
  · have t := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp h
    simp only [neg_neg] at t
    exact t

/-- The principal complex power agrees with it, also for the exponent zero. -/
theorem limitPositivePowerComplex {f : α → ℝ} (p : ℝ) (positive : ∀ᶠ x in l, 0 < f x) :
    (fun x => (f x : ℂ) ^ (p : ℂ)) =ᶠ[l] fun x => ((f x ^ p : ℝ) : ℂ) := by
  filter_upwards [positive] with x hx
  exact (Complex.ofReal_cpow hx.le p).symm
end Verin.Rules
