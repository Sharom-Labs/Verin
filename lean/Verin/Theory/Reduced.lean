module
public import Verin.Theory.Groebner
@[expose] public section
namespace Verin.Theory.Groebner
open MvPolynomial MonomialOrder
variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ}
local notation "P" => MvPolynomial σ K

/-- The interreduction test in `check_basis`. -/
def Reduced (m : MonomialOrder σ) (G : Set (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∀ a ∈ f.support, ¬ m.degree g ≤ a

noncomputable def normalize (m : MonomialOrder σ) (f : P) := C (m.leadingCoeff f)⁻¹ * f

variable {G H : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}

/-- In a reduced basis the leading ideal hits a basis element's support
only at its leading monomial. -/
lemma onlyHead (h : Reduced m G) {f g : MvPolynomial σ K} (hf : f ∈ G) (hg : g ∈ G)
    {a : σ →₀ ℕ} (ha : a ∈ f.support) (le : m.degree g ≤ a) : a = m.degree f := by
  have e : f = g := by_contra fun n => h f hf g hg n a ha le
  subst g; exact m.toSyn.injective ((m.le_degree ha).antisymm (m.toSyn_monotone le))

lemma normalizedSubset (b : IsGroebnerBasis m G I) (c : IsGroebnerBasis m H I)
    (r : Reduced m G) (s : Reduced m H) (n : ∀ f ∈ G, f ≠ 0) :
    normalize m '' G ⊆ normalize m '' H := by
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨g,hg,ng,le⟩ := c.2 f (b.1 hf) (n f hf)
  obtain ⟨u,hu,_,k⟩ := b.2 g (c.1 hg) ng
  have uf : f = u := by_contra fun z => r f hf u hu z _ (m.degree_mem_support (n f hf)) (k.trans le)
  subst u
  have eq := le.antisymm k
  refine ⟨g,hg,?_⟩
  apply sub_eq_zero.mp; by_contra ne
  have mem : normalize m g - normalize m f ∈ I :=
    I.sub_mem (I.mul_mem_left _ (c.1 hg)) (I.mul_mem_left _ (b.1 hf))
  obtain ⟨v,hv,nv,l⟩ := b.2 _ mem ne
  obtain ⟨w,hw,_,j⟩ := c.2 v (b.1 hv) nv
  let a := m.degree (normalize m g - normalize m f)
  have support : a ∈ (normalize m g - normalize m f).support := m.degree_mem_support ne
  rw [mem_support_iff,normalize,normalize,coeff_sub,coeff_C_mul,coeff_C_mul] at support
  have hit : a = m.degree f := by
    by_cases z : f.coeff a = 0
    · have y : g.coeff a ≠ 0 := fun e => support (by rw [z,e]; ring)
      exact (onlyHead s hg hw (mem_support_iff.mpr y) (j.trans l)).trans eq
    exact onlyHead r hf hv (mem_support_iff.mpr z) l
  have cg : g.coeff a = m.leadingCoeff g := by rw [hit,← eq]; rfl
  have cf : f.coeff a = m.leadingCoeff f := by rw [hit]; rfl
  exact support (by rw [cg,cf,inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr ng),
    inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.mpr (n f hf)),sub_self])

theorem reducedUnique (b : IsGroebnerBasis m G I) (c : IsGroebnerBasis m H I)
    (r : Reduced m G) (s : Reduced m H) (n : ∀ f ∈ G, f ≠ 0) (t : ∀ g ∈ H, g ≠ 0) :
    normalize m '' G = normalize m '' H :=
  Set.Subset.antisymm (normalizedSubset b c r s n) (normalizedSubset c b s r t)
end Verin.Theory.Groebner
