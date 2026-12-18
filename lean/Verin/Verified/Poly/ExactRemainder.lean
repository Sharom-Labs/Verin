module
public import Verin.Verified.Poly.DivisionSuffix
import all Verin.Verified.Poly.DivisionTrace

/-! A nonzero multiple of a single divisor cannot be fully reduced.
    This direction is essential for the `NotDivisible` result. -/
public section
namespace Verin.Verified.Poly.Multivariate
variable {n : Nat} {o : Order} {R : Type} [CommRing R] [IsDomain R]

private theorem total (o : Order) (a b : Power n) : a = b ∨ lt o a b ∨ lt o b a := by
  classical
  by_cases e : a = b
  · exact .inl e
  right
  let s := Finset.univ.filter (fun i => a i ≠ b i)
  have ne : s.Nonempty := by
    by_contra empty; apply e; ext i; by_contra h; exact empty ⟨i,by simp [s,h]⟩
  have lex : lexLT a b ∨ lexLT b a := by
    let i := s.min' ne
    have hi : a i ≠ b i := (Finset.mem_filter.mp (s.min'_mem ne)).2
    have eq (j) (hj : j < i) : a j = b j := by
      by_contra h; exact (not_le.mpr hj) (s.min'_le j (by simp [s,h]))
    exact (lt_or_gt_of_ne hi).imp (fun h => ⟨i,h,eq⟩) (fun h => ⟨i,h,fun j hj => (eq j hj).symm⟩)
  have rev : grevlexTieLT a b ∨ grevlexTieLT b a := by
    let i := s.max' ne
    have hi : a i ≠ b i := (Finset.mem_filter.mp (s.max'_mem ne)).2
    have eq (j) (hj : i < j) : a j = b j := by
      by_contra h; exact (not_le.mpr hj) (s.le_max' j (by simp [s,h]))
    exact (lt_or_gt_of_ne hi.symm).imp (fun h => ⟨i,h,eq⟩) (fun h => ⟨i,h,fun j hj => (eq j hj).symm⟩)
  cases o <;> simp only [lt]
  · exact lex
  all_goals
    rcases lt_trichotomy (degree a) (degree b) with h|h|h
    · exact .inl (.inl h)
    · first | exact lex.imp (fun l => .inr ⟨h,l⟩) (fun l => .inr ⟨h.symm,l⟩)
            | exact rev.imp (fun l => .inr ⟨h,l⟩) (fun l => .inr ⟨h.symm,l⟩)
    · exact .inr (.inl h)

private theorem top (o : Order) (s : Finset (Power n)) (ne : s.Nonempty) :
    ∃ m ∈ s, ∀ k ∈ s, k = m ∨ lt o k m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert a s _ ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨m,hm,bd⟩ := ih hn
      rcases total o a m with e|e|e
      · subst a; exact ⟨m,by simp,by simpa using bd⟩
      · exact ⟨m,by simp [hm],by simpa [e] using bd⟩
      · refine ⟨a,by simp,?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl|hk
        · exact .inl rfl
        · exact .inr ((bd k hk).elim (fun h => h ▸ e) (fun h => lt_transitive h e))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

omit [IsDomain R] in private theorem productHead {f g : Polynomial n R} {m k : Power n}
    (hf : leading o f m) (hg : leading o g k) :
    (f*g).coeff (m+k) = f.coeff m * g.coeff k := by
  have absent : m+k ∉ ((f - MvPolynomial.monomial m (f.coeff m))*g).support := by
    intro h
    obtain ⟨u,hu,v,hv,e⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h)
    have small := lt_shift v (moveHead hf u hu)
    rw [add_comm v u,e,add_comm v m] at small
    apply lt_irreflexive o (m+k)
    rcases hg.2 _ hv with rfl|l
    · exact small
    · exact lt_transitive small (lt_shift m l)
  have zero := MvPolynomial.notMem_support_iff.mp absent
  rwa [sub_mul,MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial_mul,sub_eq_zero] at zero

theorem notExact {f g q r : Polynomial n R} {eligible : R → R → Prop}
    (ok : ∀ x y, eligible x (y*x)) (e : f = q*g+r) (nz : r ≠ 0)
    (irr : irreducibleRemainder eligible o [g] r) : ¬ g ∣ f := by
  intro h
  have dvd : g ∣ r := by rw [← show f-q*g = r by rw [e]; abel]; exact dvd_sub h (dvd_mul_left _ _)
  obtain ⟨p,hp⟩ := dvd
  rw [mul_comm] at hp
  rw [hp] at irr nz
  have pn := left_ne_zero_of_mul nz
  have gn := right_ne_zero_of_mul nz
  obtain ⟨m,hm⟩ : ∃ m, leading o p m := top o p.support (by simpa using pn)
  obtain ⟨k,hk⟩ : ∃ k, leading o g k := top o g.support (by simpa using gn)
  have eq := productHead hm hk
  refine irr (m+k) ?_ g (by simp) k hk ⟨?_,by rw [eq]; exact ok _ _⟩
  · rw [MvPolynomial.mem_support_iff,eq]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm.1) (MvPolynomial.mem_support_iff.mp hk.1)
  · intro i; simp

end Verin.Verified.Poly.Multivariate
