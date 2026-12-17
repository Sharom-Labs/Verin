module
public import Cedar.Theory.Groebner
@[expose] public section
namespace Cedar.Theory.Groebner
open MvPolynomial MonomialOrder
variable {σ : Type*} {K : Type*} [Field K] {m : MonomialOrder σ}
local notation "P" => MvPolynomial σ K
variable {G : Finset (MvPolynomial σ K)} {d : σ →₀ ℕ} {f g : MvPolynomial σ K}

lemma belowZero : HasRepresentationBelow m G (0 : P) d := by
  exact ⟨fun _ => 0, by simp, by simp⟩

lemma belowSingle (hg : g ∈ G) (q : P)
    (h : m.toSyn (m.degree (q*g)) < m.toSyn d) : HasRepresentationBelow m G (q*g) d := by
  classical
  refine ⟨fun a => if a = g then q else 0, by simp [ite_mul,hg], ?_⟩
  intro a _; by_cases e : a = g <;> simp [e,h]

lemma HasRepresentationBelow.add (hf : HasRepresentationBelow m G f d)
    (hg : HasRepresentationBelow m G g d) : HasRepresentationBelow m G (f+g) d := by
  obtain ⟨q,rfl,hq⟩ := hf; obtain ⟨r,rfl,hr⟩ := hg
  refine ⟨fun a => q a + r a, by simp [add_mul,Finset.sum_add_distrib], ?_⟩
  intro a ha; rw [add_mul]
  rcases hq a ha with z|l
  · rw [z,zero_add]; exact hr a ha
  rcases hr a ha with z|k
  · rw [z,add_zero]; exact .inr l
  exact .inr (degree_add_le.trans_lt (max_lt l k))

lemma belowSum {ι : Type*} (s : Finset ι) (p : ι → P)
    (h : ∀ i ∈ s, HasRepresentationBelow m G (p i) d) :
    HasRepresentationBelow m G (∑ i ∈ s, p i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (belowZero (m := m) (G := G) (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma HasRepresentationBelow.shift {b : σ →₀ ℕ} (hf : HasRepresentationBelow m G f b)
    (h : b ≤ d) (c : K) : HasRepresentationBelow m G (monomial (d-b) c * f) d := by
  obtain ⟨q,rfl,hq⟩ := hf
  refine ⟨fun a => monomial (d-b) c * q a, by simp [Finset.mul_sum,mul_assoc], ?_⟩
  intro a ha; rw [mul_assoc]
  rcases hq a ha with z|l
  · simp [z]
  right; apply degree_mul_le.trans_lt
  rw [map_add]; exact (add_lt_add_of_le_of_lt (m.degree_monomial_le c) l).trans_eq
    (by rw [← map_add, tsub_add_cancel_of_le h])

/-- Removing the leading monomial lowers the degree, unless nothing remains. -/
lemma tailBelow (m : MonomialOrder σ) (q g : P) (hg : g ≠ 0) :
    (q - m.leadingTerm q)*g = 0 ∨
    m.toSyn (m.degree ((q - m.leadingTerm q)*g)) < m.toSyn (m.degree (q*g)) := by
  by_cases z : q - m.leadingTerm q = 0
  · simp [z]
  right; apply (degree_mul_lt_iff_left_lt_of_ne_zero z hg).mpr
  have h : m.toSyn (m.degree (q - m.leadingTerm q)) ≤ m.toSyn (m.degree q) :=
    degree_sub_le.trans (by rw [m.degree_leadingTerm,max_self])
  refine h.lt_of_ne fun e => ?_
  have k := m.degree_mem_support z
  rw [m.toSyn.injective e,mem_support_iff] at k
  exact k (by classical simp [coeff_monomial,MonomialOrder.leadingTerm,MonomialOrder.leadingCoeff])

noncomputable def liftTo (m : MonomialOrder σ) (d : σ →₀ ℕ) (g : P) : P :=
  monomial (d - m.degree g) (m.leadingCoeff g)⁻¹ * g

lemma liftShift {b : σ →₀ ℕ} (h : m.degree g ≤ b) (k : b ≤ d) (c : K) :
    monomial (d-b) c * liftTo m b g = C c * liftTo m d g := by
  have e : d-b+(b-m.degree g) = d-m.degree g := by
    rw [← add_tsub_assoc_of_le h,tsub_add_cancel_of_le k]
  unfold liftTo; rw [← mul_assoc,← mul_assoc,monomial_mul_monomial,C_mul_monomial,e]

lemma belowTerm (hg : g ∈ G) (q : P) (h : q*g = 0 ∨ m.toSyn (m.degree (q*g)) < m.toSyn d) :
    HasRepresentationBelow m G (q*g) d := by
  rcases h with z|l
  · rw [z]; exact belowZero
  exact belowSingle hg q l

/-- At a common maximal degree, replace each leading multiple by the same
normalized pivot. The discrepancy is a shifted S-polynomial plus a tail. -/
lemma cancelTop (hg : g ∈ G) (ng : g ≠ 0) (q : P) (nq : q ≠ 0)
    (le : m.toSyn (m.degree (q*g)) ≤ m.toSyn d) (hf : m.degree f ≤ d)
    (hs : HasRepresentationBelow m G (sPolynomial m g f) (m.degree g ⊔ m.degree f)) :
    HasRepresentationBelow m G (q*g - C ((q*g).coeff d) * liftTo m d f) d := by
  rcases le.eq_or_lt with eq|lt
  · have e := m.toSyn.injective eq
    have a : m.degree q + m.degree g = d := (m.degree_mul nq ng).symm.trans e
    have k : m.degree g ⊔ m.degree f ≤ d := sup_le (a ▸ le_add_self) hf
    have t := hs.shift k ((q*g).coeff d)
    change HasRepresentationBelow m G (monomial _ _ * (liftTo m _ g - liftTo m _ f)) d at t
    rw [mul_sub,liftShift le_sup_left k,liftShift le_sup_right k] at t
    have u : C ((q*g).coeff d) * liftTo m d g = m.leadingTerm q * g := by
      unfold liftTo MonomialOrder.leadingTerm
      rw [← a,coeff_mul_of_degree_add,add_tsub_cancel_right,← mul_assoc,C_mul_monomial,
        mul_inv_cancel_right₀ (m.leadingCoeff_ne_zero_iff.mpr ng)]
    rw [u] at t
    have l := tailBelow m q g ng
    rw [e] at l
    convert (belowTerm hg _ l).add t using 1; ring
  · rw [coeff_eq_zero_of_lt lt,map_zero,zero_mul,sub_zero]; exact belowSingle hg q lt

/-- Every representation of a nonzero polynomial has a largest nonzero term. -/
def Peak (m : MonomialOrder σ) (G : Finset (MvPolynomial σ K)) (p : P) (b : m.syn) : Prop :=
  ∃ (q : P → P) (f : P), p = ∑ g ∈ G, q g*g ∧ f ∈ G ∧ q f*f ≠ 0 ∧
    m.toSyn (m.degree (q f*f)) = b ∧ ∀ g ∈ G, q g*g ≠ 0 → m.toSyn (m.degree (q g*g)) ≤ b

lemma peakExists (m : MonomialOrder σ) (q : P → P) (nz : (∑ g ∈ G, q g*g) ≠ 0) :
    ∃ f ∈ G, q f*f ≠ 0 ∧ ∀ g ∈ G, q g*g ≠ 0 →
      m.toSyn (m.degree (q g*g)) ≤ m.toSyn (m.degree (q f*f)) := by
  classical
  obtain ⟨g,hg,ng⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨f,hf,h⟩ := Finset.exists_max_image (G.filter fun a => q a*a ≠ 0)
    (fun a => m.toSyn (m.degree (q a*a))) ⟨g,Finset.mem_filter.mpr ⟨hg,ng⟩⟩
  exact ⟨f,(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2,
    fun a ha na => h a (Finset.mem_filter.mpr ⟨ha,na⟩)⟩

/-- Choose the least possible peak. If it were above the degree of the
sum, the pivot contributions would sum to zero, contradicting minimality. -/
theorem buchberger (m : MonomialOrder σ) : BuchbergerCriterion (K := K) m := by
  classical
  intro G hn hs
  refine ⟨Ideal.subset_span, ?_⟩
  intro p hp np
  let peaks := {b | Peak m G p b}
  have ne : peaks.Nonempty := by
    obtain ⟨q,_,e⟩ := Submodule.mem_span_finset.mp hp
    simp only [smul_eq_mul] at e
    obtain ⟨f,hf,nf,h⟩ := peakExists m q (e.symm ▸ np : (∑ g ∈ G, q g*g) ≠ 0)
    exact ⟨_,q,f,e.symm,hf,nf,rfl,h⟩
  have wf : WellFounded ((· < ·) : m.syn → m.syn → Prop) := wellFounded_lt
  obtain ⟨q,f,ep,hf,nf,ef,h⟩ := (wf.min_mem peaks ne : Peak m G p _)
  let b := m.degree (q f*f)
  have div : m.degree f ≤ b := by unfold b; rw [degree_mul' nf]; exact le_add_self
  have ub : m.toSyn (m.degree p) ≤ m.toSyn b := by
    rw [ep]; apply degree_sum_le.trans; apply Finset.sup_le; intro g hg
    by_cases z : q g*g = 0
    · rw [z,degree_zero]; exact m.toSyn_monotone bot_le
    exact (h g hg z).trans_eq ef.symm
  rcases ub.eq_or_lt with eq|lt
  · exact ⟨f,hf,hn f hf,(m.toSyn.injective eq).symm ▸ div⟩
  have low : HasRepresentationBelow m G p b := by
    have t := belowSum (m := m) (G := G) (d := b) G
      (fun g => q g*g - C ((q g*g).coeff b) * liftTo m b f) (by
        intro g hg; by_cases z : q g*g = 0
        · simp [z]; exact belowZero
        exact cancelTop hg (hn g hg) _ (left_ne_zero_of_mul z) ((h g hg z).trans_eq ef.symm) div (hs g hg f hf))
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,← coeff_sum,← ep,coeff_eq_zero_of_lt lt,
      map_zero,zero_mul,sub_zero] at t
    exact t
  obtain ⟨r,er,l⟩ := low
  obtain ⟨g,hg,ng,k⟩ := peakExists m r (er ▸ np : (∑ a ∈ G, r a*a) ≠ 0)
  exact False.elim (wf.not_lt_min peaks (show m.toSyn (m.degree (r g*g)) ∈ peaks from
    ⟨r,g,er,hg,ng,rfl,k⟩) (((l g hg).resolve_left ng).trans_eq ef))

end Cedar.Theory.Groebner
