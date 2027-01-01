module
public import Verin.Rules.EllipticCompleteContinuation

/-! The third kind at characteristic zero, complete and incomplete, with the
definedness on both sides.

An argument outside the principal domain of a model has no value there. The
zero characteristic never leaves its own domain, so the third kind has a value
exactly where the first kind has one. -/
@[expose] public section
namespace Verin.Rules
open MeasureTheory Set
open Verin.EllipticCompleteIntegral (domain zeroMemDomain thirdAtCharacteristicZero)

open Classical in
/-- `K(m)` for `m` off `[1, ∞)`. -/
noncomputable def completeFirstValue (m : ℂ) : Option ℂ :=
  if m ∈ domain then some (EllipticCompleteIntegral.first m) else none

open Classical in
/-- `Π(n | m)` for `n` and `m` off `[1, ∞)`. -/
noncomputable def completeThirdValue (n m : ℂ) : Option ℂ :=
  if n ∈ domain ∧ m ∈ domain then some (EllipticCompleteIntegral.third n m) else none

/-- `Π(0 | m) = K(m)` for every `m`, with the same domain. -/
theorem completeEllipticThirdAtCharacteristicZero (m : ℂ) :
    completeThirdValue 0 m = completeFirstValue m := by
  unfold completeThirdValue completeFirstValue
  by_cases h : m ∈ domain
  · rw [ite_eq_left ⟨zeroMemDomain, h⟩, ite_eq_left h, thirdAtCharacteristicZero]
  · rw [ite_eq_right fun hh => h hh.2, ite_eq_right h]

/-- The central chart of the incomplete integrals with characteristic `n`. -/
def CentralChart (φ n : ℂ) : Prop :=
  |φ.re| < Real.pi / 2 ∧ 1 - n * Complex.sin φ ^ 2 ∈ Complex.slitPlane

open Classical in
/-- `F(φ | m)` on the central chart. -/
noncomputable def ellipticFirstValue (φ m : ℂ) : Option ℂ :=
  if CentralChart φ m then some (EllipticCentral.first φ m) else none

open Classical in
/-- `Π(n; φ | m)` on the central chart. -/
noncomputable def ellipticThirdValue (φ n m : ℂ) : Option ℂ :=
  if CentralChart φ n ∧ CentralChart φ m then some (EllipticCentral.third φ n m) else none

/-- `Π(0; φ | m) = F(φ | m)` with the same path, branch, and domain. -/
theorem ellipticThirdAtCharacteristicZero (φ m : ℂ) :
    ellipticThirdValue φ 0 m = ellipticFirstValue φ m := by
  have hv : EllipticCentral.third φ 0 m = EllipticCentral.first φ m := by
    unfold EllipticCentral.third EllipticCentral.first
    simp only [zero_mul, sub_zero, one_mul]
  have hc : CentralChart φ m → CentralChart φ 0 := fun h => by
    refine ⟨h.1, ?_⟩
    rw [zero_mul, sub_zero]
    exact Complex.one_mem_slitPlane
  unfold ellipticThirdValue ellipticFirstValue
  by_cases h : CentralChart φ m
  · rw [ite_eq_left ⟨hc h, h⟩, ite_eq_left h, hv]
  · rw [ite_eq_right fun hh => h hh.2, ite_eq_right h]

/-- The oriented real integral of the third kind, for amplitudes of any size. -/
noncomputable def ellipticThirdReal (φ n m : ℝ) : ℝ :=
  ∫ t in 0..φ, ((1 - n * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2))⁻¹

/-- An identity of total integrals. Where a radicand reaches zero or changes
sign on the path, both sides are junk values; the statement with the domain is
`ellipticThirdRealValueAtCharacteristicZero`. -/
private theorem ellipticThirdRealAtCharacteristicZero (φ m : ℝ) :
    ellipticThirdReal φ 0 m = ellipticFirstReal φ m := by
  unfold ellipticThirdReal ellipticFirstReal
  simp only [zero_mul, sub_zero, one_mul]

/-- The factor `1 - n sin² t` stays positive on the whole path from zero. -/
def RealPath (φ n : ℝ) : Prop := ∀ t ∈ uIcc 0 φ, 0 < 1 - n * Real.sin t ^ 2

open Classical in
/-- `F(φ | m)` for real arguments whose path meets no singularity. -/
noncomputable def ellipticFirstRealValue (φ m : ℝ) : Option ℝ :=
  if RealPath φ m then some (ellipticFirstReal φ m) else none

open Classical in
/-- `Π(n; φ | m)` for real arguments whose path meets no singularity. -/
noncomputable def ellipticThirdRealValue (φ n m : ℝ) : Option ℝ :=
  if RealPath φ n ∧ RealPath φ m then some (ellipticThirdReal φ n m) else none

/-- `Π(0; φ | m) = F(φ | m)` for real arguments, with the same domain. -/
theorem ellipticThirdRealValueAtCharacteristicZero (φ m : ℝ) :
    ellipticThirdRealValue φ 0 m = ellipticFirstRealValue φ m := by
  have h0 : RealPath φ 0 := fun t _ => by
    rw [zero_mul, sub_zero]
    exact one_pos
  unfold ellipticThirdRealValue ellipticFirstRealValue
  by_cases h : RealPath φ m
  · rw [ite_eq_left ⟨h0, h⟩, ite_eq_left h, ellipticThirdRealAtCharacteristicZero]
  · rw [ite_eq_right fun hh => h hh.2, ite_eq_right h]

private theorem realPathNeg {φ n : ℝ} (h : RealPath φ n) : RealPath (-φ) n := fun t ht => by
  have hm : -t ∈ uIcc 0 φ := by
    rw [mem_uIcc] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := h _ hm
  rwa [Real.sin_neg, neg_sq] at this

private theorem ellipticThirdRealNeg (φ n m : ℝ) :
    ellipticThirdReal (-φ) n m = -ellipticThirdReal φ n m := by
  unfold ellipticThirdReal
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := φ)
    (fun t : ℝ => ((1 - n * Real.sin t ^ 2) * Real.sqrt (1 - m * Real.sin t ^ 2))⁻¹)
  simp only [Real.sin_neg, neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- The third kind is odd in the amplitude, for real arguments whose path meets
no singularity; the domain is the same on both sides. -/
theorem ellipticThirdRealOdd (φ n m : ℝ) :
    ellipticThirdRealValue (-φ) n m = (ellipticThirdRealValue φ n m).map (-·) := by
  have iff (k : ℝ) : RealPath (-φ) k ↔ RealPath φ k :=
    ⟨fun h => by simpa only [neg_neg] using realPathNeg h, realPathNeg⟩
  unfold ellipticThirdRealValue
  have both := and_congr (iff n) (iff m)
  by_cases h : RealPath φ n ∧ RealPath φ m
  · rw [ite_eq_left h, ite_eq_left (both.2 h), Option.map_some, ellipticThirdRealNeg]
  · rw [ite_eq_right h, ite_eq_right (mt both.1 h)]
    rfl

end Verin.Rules
