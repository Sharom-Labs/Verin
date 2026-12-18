module
public import Verin.Theory.Buchberger
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Verin.Theory.Groebner
open MvPolynomial MonomialOrder
variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ}
local notation "P" => MvPolynomial σ K
variable {G : Finset (MvPolynomial σ K)} {d : σ →₀ ℕ} {f g : MvPolynomial σ K}

lemma HasRepresentationBelow.scale (h : HasRepresentationBelow m G f d) (c : K) :
    HasRepresentationBelow m G (C c * f) d := by
  simpa [← MvPolynomial.C_apply] using h.shift le_rfl c

lemma HasRepresentationBelow.neg (h : HasRepresentationBelow m G f d) :
    HasRepresentationBelow m G (-f) d := by simpa using h.scale (-1)

lemma normalizedS (m : MonomialOrder σ) (nf : f ≠ 0) (ng : g ≠ 0) :
    sPolynomial m f g = C ((m.leadingCoeff f * m.leadingCoeff g)⁻¹) * m.sPolynomial f g := by
  have a := m.leadingCoeff_ne_zero_iff.mpr nf
  have b := m.leadingCoeff_ne_zero_iff.mpr ng
  rw [sPolynomial,m.sPolynomial_def,mul_sub,← mul_assoc,← mul_assoc,C_mul_monomial,C_mul_monomial,
    show (m.leadingCoeff f*m.leadingCoeff g)⁻¹*m.leadingCoeff g = (m.leadingCoeff f)⁻¹ by field_simp,
    show (m.leadingCoeff f*m.leadingCoeff g)⁻¹*m.leadingCoeff f = (m.leadingCoeff g)⁻¹ by field_simp]

/-- Product criterion: the checker skips pairs with disjoint leading supports. -/
lemma productPair (hf : f ∈ G) (hg : g ∈ G) (nf : f ≠ 0) (ng : g ≠ 0)
    (h : ∀ i, m.degree f i = 0 ∨ m.degree g i = 0) :
    HasRepresentationBelow m G (sPolynomial m f g) (m.degree f ⊔ m.degree g) := by
  have e : m.degree f ⊔ m.degree g = m.degree f + m.degree g := by
    ext i; rcases h i with z|z <;> simp [Finsupp.sup_apply,z]
  rw [normalizedS m nf ng]; apply HasRepresentationBelow.scale
  have id : m.sPolynomial f g = -((g-m.leadingTerm g)*f) + (f-m.leadingTerm f)*g := by
    rw [m.sPolynomial_def,e,add_tsub_cancel_left,add_tsub_cancel_right]
    unfold MonomialOrder.leadingTerm; ring
  rw [id,e]; apply HasRepresentationBelow.add
  · apply HasRepresentationBelow.neg; apply belowTerm hf
    simpa only [m.degree_mul ng nf,add_comm (m.degree g)] using tailBelow m g f nf
  · apply belowTerm hg; simpa only [m.degree_mul nf ng] using tailBelow m f g ng

/-- A zero-remainder trace has no keep step (the checker only appends to
`kept`). Each step subtracts a multiple cancelling the current head. -/
inductive ReducesToZero (m : MonomialOrder σ) (G : Finset (MvPolynomial σ K)) : P → Prop
  | done : ReducesToZero m G 0
  | cancel (p g : P) (nz : p ≠ 0) (hg : g ∈ G) (div : m.degree g ≤ m.degree p)
      (next : ReducesToZero m G (p - C (m.leadingCoeff p) * liftTo m (m.degree p) g)) :
      ReducesToZero m G p

lemma headMultiple (m : MonomialOrder σ) (nf : f ≠ 0) (ng : g ≠ 0) (div : m.degree g ≤ m.degree f) :
    let q := C (m.leadingCoeff f) * monomial (m.degree f - m.degree g) (m.leadingCoeff g)⁻¹
    m.degree (q*g) = m.degree f ∧ m.leadingCoeff (q*g) = m.leadingCoeff f := by
  classical
  have a := m.leadingCoeff_ne_zero_iff.mpr nf
  have b := m.leadingCoeff_ne_zero_iff.mpr ng
  dsimp only; rw [C_mul_monomial]
  have n := mul_ne_zero a (inv_ne_zero b)
  have z : monomial (m.degree f - m.degree g) (m.leadingCoeff f * (m.leadingCoeff g)⁻¹) ≠ 0 := by
    rw [← m.leadingCoeff_ne_zero_iff,m.leadingCoeff_monomial]; exact n
  constructor
  · rw [m.degree_mul z ng,m.degree_monomial,ite_eq_right n,tsub_add_cancel_of_le div]
  · rw [MonomialOrder.leadingCoeff,m.degree_mul z ng,coeff_mul_of_degree_add,m.leadingCoeff_monomial,
      inv_mul_cancel_right₀ b]

lemma ReducesToZero.rep (h : ReducesToZero m G f) (hn : ∀ g ∈ G, g ≠ 0)
    (bound : f = 0 ∨ m.toSyn (m.degree f) < m.toSyn d) : HasRepresentationBelow m G f d := by
  induction h with
  | done => exact belowZero
  | cancel p g nz hg div _ ih =>
    have l := bound.resolve_left nz
    obtain ⟨e,_⟩ := headMultiple m nz (hn g hg) div
    unfold liftTo at ih; rw [← mul_assoc] at ih
    have t := ih (.inr (degree_sub_le.trans_lt (max_lt l (by rw [e]; exact l))))
    have a := belowSingle (m := m) (d := d) hg _ (by rw [e]; exact l : m.toSyn (m.degree
      (C (m.leadingCoeff p) * monomial (m.degree p - m.degree g) (m.leadingCoeff g)⁻¹ * g)) < m.toSyn d)
    simpa using t.add a

lemma ReducesToZero.mem (h : ReducesToZero m G f) : f ∈ Ideal.span (G : Set P) := by
  induction h with
  | done => exact zero_mem _
  | cancel p g _ hg _ _ ih =>
    unfold liftTo at ih; rw [← mul_assoc] at ih
    have t := (Ideal.span (G : Set P)).add_mem ih (Ideal.mul_mem_left _ (C (m.leadingCoeff p) * monomial (m.degree p - m.degree g) (m.leadingCoeff g)⁻¹) (Ideal.subset_span hg))
    rw [sub_add_cancel] at t; exact t

lemma checkedPair (hn : ∀ g ∈ G, g ≠ 0) (hf : f ∈ G) (hg : g ∈ G)
    (h : ReducesToZero m G (sPolynomial m f g)) :
    HasRepresentationBelow m G (sPolynomial m f g) (m.degree f ⊔ m.degree g) := by
  apply h.rep hn; rw [normalizedS m (hn f hf) (hn g hg)]
  rcases m.degree_sPolynomial f g with l|z
  · right; apply degree_mul_le.trans_lt; rwa [m.degree_C,zero_add]
  left; rw [z,mul_zero]

end Verin.Theory.Groebner
