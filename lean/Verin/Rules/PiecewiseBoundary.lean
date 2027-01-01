module
public import Verin.Rules.PiecewiseDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.TangentCone.DimOne
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Derivatives of a piecewise value at the boundary of a branch. The
branch formula can be wrong only where the region of the branch is isolated
at the point, as `{0}` is for the condition `x = 0`. -/
public section
namespace Verin.Rules
open Filter Topology Asymptotics

variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
  {F u v : K → E} {x : K} {d du dv : E} {s : Set K}

/-- Where the branch's region accumulates at the point, a derivative of the
value, if there is one, is the derivative of the branch. The branch formula
never gives a wrong value there; existence is a separate question. -/
theorem derivativeBranchAccumulates (accumulates : AccPt x (𝓟 s)) (here : F x = u x)
    (region : ∀ t ∈ s, F t = u t) (branch : HasDerivWithinAt u du s x)
    (whole : HasDerivAt F d x) : d = du :=
  UniqueDiffWithinAt.eq_deriv s accumulates.uniqueDiffWithinAt whole.hasDerivWithinAt
    (branch.congr region here)

/-- At a boundary point the two branches on a neighborhood must agree in the
derivative, and both must take the value's value there. Each branch is only
asked on its own side. -/
theorem derivativePiecewiseGlue (cover : ∀ᶠ t in 𝓝 x, t ∈ s ∨ F t = v t)
    (region : ∀ t ∈ s, F t = u t) (left : F x = u x) (right : F x = v x)
    (hu : HasDerivWithinAt u d s x) (hv : HasDerivWithinAt v d {t | F t = v t} x) :
    HasDerivAt F d x := by
  have a : HasDerivWithinAt F d s x := hu.congr region left
  have b : HasDerivWithinAt F d {t | F t = v t} x := hv.congr (fun _ ht => ht) right
  exact (a.union b).hasDerivAt cover

/-- A seam of any number of branches. Near the point the value is one of the
branches, in any pattern, and at the point all branches have its value and
the same derivative. What is chosen at the point itself does not matter. -/
theorem derivativePiecewiseAgree {ι : Type*} (branches : Finset ι) {u : ι → K → E}
    (near : ∀ᶠ t in 𝓝 x, t = x ∨ ∃ i ∈ branches, F t = u i t)
    (value : ∀ i ∈ branches, u i x = F x) (slope : ∀ i ∈ branches, HasDerivAt (u i) d x) :
    HasDerivAt F d x := by
  refine hasDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr fun ε hε => ?_)
  have each : ∀ᶠ t in 𝓝 x, ∀ i ∈ branches,
      ‖u i t - u i x - (t - x) • d‖ ≤ ε * ‖t - x‖ :=
    (Filter.eventually_all_finset branches).mpr fun i hi =>
      isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp (slope i hi)) hε
  filter_upwards [near, each] with t ht bound
  rcases ht with rfl | ⟨i, hi, e⟩
  · simp only [sub_self, zero_smul, norm_zero, mul_zero, le_refl]
  · rw [e, ← value i hi]
    exact bound i hi

/-- The one-sided form on the reals: the usual boundary `x < a`, `x ≥ a`. -/
theorem derivativePiecewiseSides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F u v : ℝ → E} {a : ℝ} {d : E} (below : ∀ t < a, F t = u t) (above : ∀ t > a, F t = v t)
    (left : F a = u a) (right : F a = v a) (hu : HasDerivWithinAt u d (Set.Iic a) a)
    (hv : HasDerivWithinAt v d (Set.Ici a) a) : HasDerivAt F d a := by
  have p : HasDerivWithinAt F d (Set.Iic a) a := hu.congr
    (fun t ht => (lt_or_eq_of_le ht).elim (below t) fun e => e ▸ left) left
  have q : HasDerivWithinAt F d (Set.Ici a) a := hv.congr
    (fun t ht => (lt_or_eq_of_le ht).elim (above t) fun e => e ▸ right) right
  refine (p.union q).hasDerivAt ?_
  rw [Set.Iic_union_Ici]
  exact univ_mem

/-- Different one-sided derivatives: there is no derivative at the point. -/
theorem derivativePiecewiseCorner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {a : ℝ} {du dv : E} (hu : HasDerivWithinAt F du (Set.Iic a) a)
    (hv : HasDerivWithinAt F dv (Set.Ici a) a) (different : du ≠ dv) :
    ¬ DifferentiableAt ℝ F a := by
  intro h
  refine different ?_
  have p := (uniqueDiffOn_Iic a a Set.self_mem_Iic).eq_deriv (Set.Iic a) hu
    h.hasDerivAt.hasDerivWithinAt
  have q := (uniqueDiffOn_Ici a a Set.self_mem_Ici).eq_deriv (Set.Ici a) hv
    h.hasDerivAt.hasDerivWithinAt
  exact p.trans q.symm

/-- An isolated exceptional value, `Piecewise((c, x = a), otherwise=u)`:
differentiable exactly with the derivative of the other branch, and only if
the exceptional value continues it. The branch `c` gives nothing. -/
theorem derivativePiecewiseIsolated (others : ∀ t, t ≠ x → F t = u t)
    (hu : HasDerivAt u du x) : HasDerivAt F d x ↔ F x = u x ∧ d = du := by
  constructor
  · intro h
    have same : F =ᶠ[𝓝[≠] x] u := by
      filter_upwards [self_mem_nhdsWithin] with t ht using others t ht
    have limit : Tendsto F (𝓝[≠] x) (𝓝 (u x)) :=
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' same.symm
    have value := tendsto_nhds_unique
      (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) limit
    have all : F = u := funext fun t => by
      by_cases e : t = x
      · rw [e, value]
      · exact others t e
    have h' : HasDerivAt u d x := by rw [← all]; exact h
    exact ⟨value, h'.unique hu⟩
  · rintro ⟨value, rfl⟩
    have all : F = u := funext fun t => by
      by_cases e : t = x
      · rw [e, value]
      · exact others t e
    rw [all]
    exact hu
end Verin.Rules
