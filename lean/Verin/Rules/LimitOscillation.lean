module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith

public section
namespace Verin.Rules
open Filter Topology Set

private theorem frequentPeriodic {p u : ℝ → ℝ} {a T : ℝ} (period : Function.Periodic p T)
    (pos : 0 < T) (cont : ContinuousOn u (Ici a)) (hu : Tendsto u atTop atTop) (x : ℝ) :
    ∃ᶠ t in atTop, p (u t) = p x := by
  refine frequently_atTop.mpr fun b => ?_
  let m := max a b
  obtain ⟨n,hn⟩ := exists_nat_ge ((u m - x) / T)
  have large : x + n • T ∈ Ici (u m) := by
    rw [mem_Ici,nsmul_eq_mul]; linarith [(div_le_iff₀ pos).mp hn]
  obtain ⟨t,ht,e⟩ := intermediate_value_Ici (cont.mono (Ici_subset_Ici.mpr (le_max_left a b))) hu large
  exact ⟨t,(le_max_right a b).trans ht,by rw [e]; exact period.nsmul n x⟩

/-- The bounds witness more than nonconvergence: every intermediate
value is attained arbitrarily far along the real path. -/
theorem limitOscillationBounds {u : ℝ → ℝ} {a : ℝ} (cont : ContinuousOn u (Ici a))
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot) {y : ℝ} (hy : y ∈ Icc (-1) 1) :
    (∃ᶠ t in atTop, Real.sin (u t) = y) ∧ (∃ᶠ t in atTop, Real.cos (u t) = y) := by
  obtain ⟨s,rfl⟩ := show y ∈ range Real.sin by rwa [Real.range_sin]
  obtain ⟨c,hc⟩ := show Real.sin s ∈ range Real.cos by rwa [Real.range_cos]
  have pos := mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos
  rcases hu with h|h
  · exact ⟨frequentPeriodic Real.sin_periodic pos cont h s,
      hc ▸ frequentPeriodic Real.cos_periodic pos cont h c⟩
  · have ht : Tendsto (-u) atTop atTop := tendsto_neg_atBot_atTop.comp h
    constructor
    · simpa using frequentPeriodic Real.sin_periodic pos cont.neg ht (-s)
    · simpa [hc] using frequentPeriodic Real.cos_periodic pos cont.neg ht c

private theorem noLimit {f : ℝ → ℝ} (h : ∀ y ∈ Icc (-1:ℝ) 1, ∃ᶠ t in atTop, f t = y) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  have eq (y) (hy : y ∈ Icc (-1:ℝ) 1) :=
    tendsto_nhds_unique_of_frequently_eq hL (tendsto_const_nhds (x := y)) (h y hy)
  linarith [eq 1 (by simp), eq 0 (by simp)]

theorem limitOscillation {u : ℝ → ℝ} {a : ℝ} (cont : ContinuousOn u (Ici a))
    (hu : Tendsto u atTop atTop ∨ Tendsto u atTop atBot) :
    (¬ ∃ L, Tendsto (Real.sin ∘ u) atTop (𝓝 L)) ∧
    (¬ ∃ L, Tendsto (Real.cos ∘ u) atTop (𝓝 L)) :=
  ⟨noLimit fun _ hy => (limitOscillationBounds cont hu hy).1,
   noLimit fun _ hy => (limitOscillationBounds cont hu hy).2⟩
