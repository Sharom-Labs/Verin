module
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.RingTheory.Ideal.Span
@[expose] public section
namespace Cedar.Theory.Groebner
open MvPolynomial

variable {σ : Type*} {K : Type*} [Field K] (m : MonomialOrder σ)

/-- `G` is a Gröbner basis of the ideal `I` under the monomial order `m`:
`G ⊆ I`, and the leading monomial of every nonzero element of `I` is
divisible by the leading monomial of a nonzero element of `G`. -/
def IsGroebnerBasis (G : Set (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K)) : Prop :=
  G ⊆ I ∧ ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree f

/-- The S-polynomial `lcm/lt(f) * f - lcm/lt(g) * g` (leading coefficients
inverted, so the leading terms cancel). -/
noncomputable def sPolynomial (f g : MvPolynomial σ K) : MvPolynomial σ K :=
  monomial (m.degree f ⊔ m.degree g - m.degree f) (m.leadingCoeff f)⁻¹ * f -
    monomial (m.degree f ⊔ m.degree g - m.degree g) (m.leadingCoeff g)⁻¹ * g

/-- `p = Σ q g` over `G` with every nonzero summand of degree strictly below
`bound`: what an S-polynomial reducing to zero by `G` provides (each summand
of a division has degree at most that of the S-polynomial, which is below
the lcm of the two leading monomials). -/
def HasRepresentationBelow (G : Finset (MvPolynomial σ K)) (p : MvPolynomial σ K)
    (bound : σ →₀ ℕ) : Prop :=
  ∃ q : MvPolynomial σ K → MvPolynomial σ K, p = ∑ g ∈ G, q g * g ∧
    ∀ g ∈ G, q g * g = 0 ∨ m.toSyn (m.degree (q g * g)) < m.toSyn bound

/-- Buchberger's criterion (Becker and Weispfenning, Gröbner Bases, theorem
5.64 with lcm representations): a finite set of nonzero polynomials whose
S-polynomials all have representations below the lcm of their leading
monomials is a Gröbner basis of the ideal it generates. Stated here as the
claim the `buchberger_criterion` checker relies on; Mathlib (pinned version)
has the division algorithm (`MonomialOrder.div_set`) but not this theorem,
and its proof is not done yet. -/
def BuchbergerCriterion : Prop :=
  ∀ G : Finset (MvPolynomial σ K), (∀ g ∈ G, g ≠ 0) →
    (∀ f ∈ G, ∀ g ∈ G, HasRepresentationBelow m G (sPolynomial m f g) (m.degree f ⊔ m.degree g)) →
    IsGroebnerBasis m (G : Set (MvPolynomial σ K)) (Ideal.span G)

/-- Cofactors both ways give the same ideal: the checker's `⟨F⟩ ⊆ ⟨G⟩`
(inputs reduce to zero) and `⟨G⟩ ⊆ ⟨F⟩` (cofactors multiply back). -/
theorem span_eq_of_mutual {F G : Set (MvPolynomial σ K)}
    (hG : ∀ g ∈ G, g ∈ Ideal.span F) (hF : ∀ f ∈ F, f ∈ Ideal.span G) :
    Ideal.span F = Ideal.span G :=
  le_antisymm (Ideal.span_le.mpr hF) (Ideal.span_le.mpr hG)

/-- A Gröbner basis decides membership: when `f - r` lies in the span of
`G` and no monomial of `r` is divisible by a leading monomial of `G` (a
remainder of division, as `MonomialOrder.div_set` gives), `f` is in the
ideal exactly when `r = 0`. This direction is the one a certificate of
non-membership needs. -/
theorem remainder_eq_zero_of_mem {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : IsGroebnerBasis m G I) {f r : MvPolynomial σ K} (hf : f ∈ I)
    (hsub : f - r ∈ Ideal.span G) (hr : ∀ c ∈ r.support, ∀ b ∈ G, ¬ m.degree b ≤ c) :
    r = 0 := by
  by_contra hne
  have hspan : Ideal.span G ≤ I := Ideal.span_le.mpr hG.1
  have hrI : r ∈ I := by
    have : r = f - (f - r) := by ring
    rw [this]
    exact I.sub_mem hf (hspan hsub)
  obtain ⟨g, hg, _, hle⟩ := hG.2 r hrI hne
  exact hr (m.degree r) (m.degree_mem_support hne) g hg hle

/-- The converse: a zero remainder means membership. -/
theorem mem_of_remainder_eq_zero {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : G ⊆ I) {f : MvPolynomial σ K} (hsub : f - 0 ∈ Ideal.span G) : f ∈ I := by
  rw [sub_zero] at hsub
  exact Ideal.span_le.mpr hG hsub

end Cedar.Theory.Groebner
