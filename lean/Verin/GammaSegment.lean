/- Segment-integral lemmas adapted from OSR-Lean, MIT License; see the license notice. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Primitives along segments from the origin

`primitive f z = ∫_{[0, z]} f`, for a function `f` that is holomorphic on an open set `U`: where
the whole segment `[0, z]` lies in `U`, the derivative of `primitive f` at `z` is `f z`.  (The set
of these `z` is star-shaped, so `primitive f` is the antiderivative of `f` there that vanishes at
`0`, whatever path one integrates along inside the set.)  Over ℝ the same holds for the interval
integral of a function that is continuous at the points of the segment.
-/

namespace Verin.GammaBranch

open MeasureTheory Filter Topology Set

noncomputable def primitive (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ t : ℝ in 0..1, f ((t : ℂ) * z)

/-- On a convex open set `N` around `0`, `primitive f` differs from any antiderivative of `f` by a
constant. -/
theorem primitive_eq_sub {f g : ℂ → ℂ} {N : Set ℂ} (hNc : Convex ℝ N) (h0 : (0 : ℂ) ∈ N)
    (hf : ContinuousOn f N) (hg : ∀ w ∈ N, HasDerivAt g (f w) w) {w : ℂ} (hw : w ∈ N) :
    primitive f w = g w - g 0 := by
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * w ∈ N := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using hNc.starConvex h0 |>.smul_mem hw ht.1 ht.2
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => g (u * w)) (w * f (t * w)) t := fun t ht => by
    simpa [mul_comm] using
      ((hg _ (hmem t ht)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const w)).comp_ofReal
  have hi : IntervalIntegrable (fun t : ℝ => w * f (t * w)) volume 0 1 :=
    (continuousOn_const.mul (hf.comp (by fun_prop) hmem)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  simpa [primitive, intervalIntegral.integral_const_mul] using h

/-- A segment in an open set `U` has a convex open neighbourhood in `U`. -/
theorem exists_convex_open_segment {U : Set ℂ} (hU : IsOpen U) {a z : ℂ}
    (hz : segment ℝ a z ⊆ U) :
    ∃ N ⊆ U, IsOpen N ∧ Convex ℝ N ∧ a ∈ N ∧ z ∈ N := by
  have hK : IsCompact (segment ℝ a z) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hN⟩ := hK.exists_thickening_subset_open hU hz
  exact ⟨_, hN, Metric.isOpen_thickening, (convex_segment a z).thickening δ,
    Metric.self_subset_thickening hδ _ (left_mem_segment ℝ a z),
    Metric.self_subset_thickening hδ _ (right_mem_segment ℝ a z)⟩

/-- A holomorphic function has an antiderivative on a convex open set. -/
theorem exists_hasDerivAt_of_convex {f : ℂ → ℂ} {N : Set ℂ} (hNo : IsOpen N) (hNc : Convex ℝ N)
    (hf : DifferentiableOn ℂ f N) : ∃ g : ℂ → ℂ, ∀ w ∈ N, HasDerivAt g (f w) w := by
  obtain ⟨g, hg⟩ := hNc.exists_forall_hasDerivWithinAt hf
  exact ⟨g, fun w hw => (hg w hw).hasDerivAt (hNo.mem_nhds hw)⟩

/-- Where the segment `[0, z]` lies in an open set on which `f` is holomorphic. -/
theorem hasDerivAt_primitive_of_segment {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U) :
    HasDerivAt (primitive f) (f z) z := by
  have hseg : segment ℝ 0 z ⊆ U := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    simpa [Complex.real_smul] using hz t ht
  obtain ⟨N, hNU, hNo, hNc, h0, hzN⟩ := exists_convex_open_segment hU hseg
  have hfN := hf.mono hNU
  obtain ⟨g, hg⟩ := exists_hasDerivAt_of_convex hNo hNc hfN
  exact ((hg z hzN).sub_const (g 0)).congr_of_eventuallyEq (Filter.eventually_of_mem
    (hNo.mem_nhds hzN) fun _ hw => primitive_eq_sub hNc h0 hfN.continuousOn hg hw)

end Verin.GammaBranch
