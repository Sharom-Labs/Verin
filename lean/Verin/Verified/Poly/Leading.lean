module

public import Verin.Verified.Poly.DivisionTrace

/-! The head of a canonical sparse term list is the leading term of the
    polynomial it denotes, with the stored coefficient. The division loop
    reads the leading term of the current dividend and of each divisor this
    way. -/
public section
namespace Verin.Verified.Poly.Multivariate

variable {n : Nat} {o : Order} {C R : Type} [CommRing R] {read : C → R} {okC : C → Prop}

theorem sparseSupport (ts : List (M × C)) :
    ∀ k ∈ (sparse read n ts).support, ∃ t ∈ ts, power n t.1 = k := by
  induction ts with
  | nil => simp [sparse]
  | cons t ts ih =>
    intro k hk
    simp only [sparse] at hk
    rcases Finset.mem_union.mp (MvPolynomial.support_add hk) with hk | hk
    · have := MvPolynomial.support_monomial_subset hk
      rw [Finset.mem_singleton] at this
      exact ⟨t, by simp, this.symm⟩
    · obtain ⟨u, hu, e⟩ := ih k hk
      exact ⟨u, by simp [hu], e⟩

theorem sparseCoeffAbsent (ts : List (M × C)) (k : Power n) (h : ∀ t ∈ ts, power n t.1 ≠ k) :
    (sparse read n ts).coeff k = 0 := by
  by_contra ne
  obtain ⟨t, ht, e⟩ := sparseSupport ts k (MvPolynomial.mem_support_iff.mpr ne)
  exact h t ht e

/-- The head of a canonical list is the leading term, with its coefficient. -/
theorem canonicalLeading {t : M × C} {ts : List (M × C)}
    (h : canonical read okC n o (t :: ts)) :
    leading o (sparse read n (t :: ts)) (power n t.1) ∧
      (sparse read n (t :: ts)).coeff (power n t.1) = read t.2 := by
  have below : ∀ u ∈ ts, lt o (power n u.1) (power n t.1) := (List.pairwise_cons.mp h.2).1
  have absent : (sparse read n ts).coeff (power n t.1) = 0 :=
    sparseCoeffAbsent ts _ fun u hu e => lt_irreflexive o _ (e ▸ below u hu)
  have coeff : (sparse read n (t :: ts)).coeff (power n t.1) = read t.2 := by
    simp [sparse, MvPolynomial.coeff_monomial, absent]
  refine ⟨⟨?_, ?_⟩, coeff⟩
  · rw [MvPolynomial.mem_support_iff, coeff]
    exact (h.1 t (by simp)).2.2
  · intro k hk
    obtain ⟨u, hu, e⟩ := sparseSupport (t :: ts) k hk
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl e.symm
    · exact .inr (e ▸ below u hu)

end Verin.Verified.Poly.Multivariate
