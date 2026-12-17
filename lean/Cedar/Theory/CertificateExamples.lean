module
public import Cedar.Rules.Groebner
public import Cedar.Rules.Winding
public import Cedar.Rules.RootIsolation
public import Cedar.Rules.Derivatives
@[expose] public section
namespace Cedar.Theory
open Cedar.Rules

section Basis
open MvPolynomial Groebner

/-- Two actual cancellations and a skipped coprime pair, for any order. -/
theorem coordinateBasis (m : MonomialOrder Bool) :
    let G : Finset (MvPolynomial Bool ℚ) := {X false, X true}
    CheckedBasis m G G ∧ IsGroebnerBasis m G (Ideal.span (G : Set (MvPolynomial Bool ℚ))) := by
  intro G
  have nz : ∀ f ∈ G, f ≠ 0 := by simp [G,X_ne_zero]
  have h : CheckedBasis m G G := by
    refine ⟨nz,?_,?_,?_,?_⟩
    · intro f hf g hg ne a ha le
      change f ∈ G at hf; change g ∈ G at hg
      simp [G] at hf hg
      rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> try contradiction
      · rw [support_X,Finset.mem_singleton] at ha; subst a; simpa [MonomialOrder.degree_X] using Finsupp.le_def.mp le true
      · rw [support_X,Finset.mem_singleton] at ha; subst a; simpa [MonomialOrder.degree_X] using Finsupp.le_def.mp le false
    · intro f hf; apply ReducesToZero.cancel f f (nz f hf) hf le_rfl
      have c : m.leadingCoeff f = 1 := by
        simp [G] at hf; rcases hf with rfl|rfl <;> exact m.leadingCoeff_X
      simp only [liftTo,c,tsub_self,inv_one,monomial_zero',map_one,one_mul,sub_self]
      exact .done
    · intro f hf; exact ⟨fun g => if g = f then 1 else 0,by simp [ite_mul,hf]⟩
    · rintro f hf g hg ne ⟨i,u,v⟩
      simp [G] at hf hg
      rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> cases i <;>
        simp [MonomialOrder.degree_X] at ne u v
  exact ⟨h,(groebnerBasisCertificate m h).2.1⟩
end Basis

open Polynomial Sturm Winding Winding.Rect

/-- Ordinary (unscaled) Euclidean division is a witness for the chain
interface, including early termination at a common divisor. -/
theorem euclideanChain (p q : ℝ[X]) (hp : p ≠ 0) : Chain p q (sturmSeq p q) := by
  induction p,q using sturmSeq.induct with
  | case1 => contradiction
  | case2 p q h ih =>
    by_cases z : q = 0
    · simpa [z,sturmSeq_zero_right,h] using Chain.last h
    rw [sturmSeq_cons h]
    apply Chain.step h z 1 zero_lt_one _ (degree_mod_lt _ z) (ih z)
    rw [map_one,one_mul]
    exact ⟨-p / q,by rw [sub_eq_iff_eq_add',EuclideanDomain.mod_add_div]⟩

theorem realLinearBox : ∃ l, Chain X (derivative X) l ∧
    (l.map (eval (-1))).signVariations - (l.map (eval 1)).signVariations = 1 := by
  have c := euclideanChain X (derivative X) X_ne_zero
  refine ⟨_,c,?_⟩
  rw [c.variations_eq,c.variations_eq,sturmVariations X_ne_zero (by norm_num) (by simp) (by simp)]
  rw [roots_X,Multiset.toFinset_singleton,Finset.filter_singleton]; norm_num

/-- The square around the origin has no degenerate corner or edge for X. -/
noncomputable def square : Rect := ⟨-1,1,-1,1,by norm_num,by norm_num⟩

lemma identityIndex (a b : ℂ) (ha : a.im ≠ 0) (hb : b.im ≠ 0)
    (nz : ∀ t ∈ Winding.unitInterval, edge a b t ≠ 0) : ∃ n, EdgeIndex X a b n := by
  let p : ℝ[X] := C a.im + X * C (b.im - a.im)
  let q : ℝ[X] := C a.re + X * C (b.re - a.re)
  have np : p ≠ 0 := by intro h; have e := congrArg (eval 0) h; simp [p,ha] at e
  have i (t : ℝ) : p.eval t = (edge a b t).im := by simp [p,edge]
  have r (t : ℝ) : q.eval t = (edge a b t).re := by simp [q,edge]
  refine ⟨_,p,q,1,_,zero_lt_one,by simp [i],by simp [r],by simp [i,ha],by simp [i,hb],
    euclideanChain p q np,?_,rfl⟩
  intro t ht
  by_cases e : p.eval t = 0
  · have nq : q.eval t ≠ 0 := by rw [i] at e; rw [r]; exact fun z => nz t ht (Complex.ext z e)
    rw [sturmSeq_cons np]
    exact ⟨q,List.mem_cons_of_mem _ (mem_sturmSeq_self (by intro z; simp [z] at nq)),nq⟩
  exact ⟨p,mem_sturmSeq_self np,e⟩

theorem squareCount : ∃ a b c d, EdgeIndex X square.bl square.br a ∧ EdgeIndex X square.br square.tr b ∧
    EdgeIndex X square.tr square.tl c ∧ EdgeIndex X square.tl square.bl d ∧ a+b+c+d = 2 := by
  obtain ⟨a,h⟩ := identityIndex square.bl square.br (by simp [square,bl]) (by simp [square,br])
    (by intro t _ e; have := congrArg Complex.im e; simp [edge,square,bl,br] at this)
  obtain ⟨b,k⟩ := identityIndex square.br square.tr (by simp [square,br]) (by simp [square,tr])
    (by intro t _ e; have := congrArg Complex.re e; simp [edge,square,br,tr] at this)
  obtain ⟨c,l⟩ := identityIndex square.tr square.tl (by simp [square,tr]) (by simp [square,tl])
    (by intro t _ e; have := congrArg Complex.im e; simp [edge,square,tr,tl] at this)
  obtain ⟨d,u⟩ := identityIndex square.tl square.bl (by simp [square,tl]) (by simp [square,bl])
    (by intro t _ e; have := congrArg Complex.re e; simp [edge,square,tl,bl] at this)
  refine ⟨a,b,c,d,h,k,l,u,?_⟩
  rw [rectangleRootCount h k l u,roots_X,show ({0} : Multiset ℂ) = 0 ::ₘ 0 from rfl,Multiset.countP_cons]
  rw [Multiset.countP_zero]; norm_num [inside,square]

theorem varyingAtOne : HasDerivAt (fun z : ℂ => z^z) 1 1 := by
  simpa using derivativePowerSlitPlane (hasDerivAt_id' (1:ℂ)) (hasDerivAt_id' (1:ℂ))
    (by simp [Complex.mem_slitPlane_iff])
end Cedar.Theory
