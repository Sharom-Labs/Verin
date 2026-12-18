module
public import Verin.Theory.Reduction
public import Verin.Theory.Reduced
@[expose] public section
namespace Verin.Rules
open MvPolynomial Verin.Theory.Groebner
variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)
local notation "P" => MvPolynomial σ K

/-- The mathematical checks in `check_basis` for a complete payload. The
order of each pair is immaterial; no monicity assumption is needed for a
primitive integer basis over ℚ. Sorting and the choice of a
positive primitive or monic representative concern only presentation. -/
structure CheckedBasis (F G : Finset (MvPolynomial σ K)) : Prop where
  nonzero : ∀ g ∈ G, g ≠ 0
  reduced : Reduced m (G : Set P)
  inputs : ∀ f ∈ F, ReducesToZero m G f
  cofactors : ∀ g ∈ G, ∃ q : P → P, g = ∑ f ∈ F, q f * f
  pairs : ∀ f ∈ G, ∀ g ∈ G, f ≠ g → (∃ i, m.degree f i ≠ 0 ∧ m.degree g i ≠ 0) →
    ReducesToZero m G (sPolynomial m f g) ∨ ReducesToZero m G (sPolynomial m g f)

variable {F G : Finset (MvPolynomial σ K)}

theorem buchbergerCriterion : BuchbergerCriterion (K := K) m := buchberger m

/-- The basis generates the input ideal and is its unique reduced basis
up to nonzero rescaling. Both primitive and monic outputs are permitted. -/
theorem groebnerBasisCertificate (h : CheckedBasis m F G) :
    Ideal.span (F : Set P) = Ideal.span (G : Set P) ∧
    IsGroebnerBasis m (G : Set P) (Ideal.span (F : Set P)) ∧
    ∀ H : Set P, IsGroebnerBasis m H (Ideal.span (F : Set P)) → Reduced m H →
      (∀ g ∈ H, g ≠ 0) → Theory.Groebner.normalize m '' (G : Set P) = Theory.Groebner.normalize m '' H := by
  have he : Ideal.span (F : Set P) = Ideal.span (G : Set P) := by
    apply span_eq_of_mutual _ (fun f hf => (h.inputs f hf).mem)
    intro g hg; obtain ⟨q,e⟩ := h.cofactors g hg; rw [e]
    exact Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ (Ideal.subset_span ha)
  suffices b : IsGroebnerBasis m (G : Set P) (Ideal.span (F : Set P)) from
    ⟨he,b,fun _ c r n => reducedUnique b c h.reduced r h.nonzero n⟩
  rw [he]; apply buchbergerCriterion m G h.nonzero
  intro f hf g hg
  by_cases e : f = g
  · subst g; unfold sPolynomial; rw [sub_self]; exact belowZero
  by_cases c : ∃ i, m.degree f i ≠ 0 ∧ m.degree g i ≠ 0
  · rcases h.pairs f hf g hg e c with a|a
    · exact checkedPair h.nonzero hf hg a
    have b := (checkedPair h.nonzero hg hf a).neg
    rwa [sPolynomial,neg_sub,sup_comm (m.degree g)] at b
  apply productPair hf hg (h.nonzero f hf) (h.nonzero g hg)
  intro i; by_contra! n; exact c ⟨i,n⟩

theorem idealMembershipCertificate (h : CheckedBasis m F G) (p r : P)
    (q : P → P) (multiplyBack : p = r + ∑ g ∈ G, q g * g)
    (normal : ∀ a ∈ r.support, ∀ g ∈ G, ¬ m.degree g ≤ a) :
    p ∈ Ideal.span (F : Set P) ↔ r = 0 := by
  have div : p-r ∈ Ideal.span (G : Set P) := by
    rw [multiplyBack,add_sub_cancel_left]
    exact Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ (Ideal.subset_span ha)
  have b := (groebnerBasisCertificate m h).2.1
  constructor
  · exact fun hp => remainder_eq_zero_of_mem m b hp div normal
  · rintro rfl; exact mem_of_remainder_eq_zero b.1 div
end Verin.Rules
