module
public import Cedar.Verified.Checking.Reduction
public import Cedar.Verified.Checking.Comparison
public import Cedar.Verified.Checking.Staircase

/-! Consequences for the basis checks. Vectors are stacked as rows for
    independence; in particular no complex conjugation is involved. -/
public section
namespace Cedar.Verified.Checking.Dense
open Matrix Module
variable {m n k : ℕ} {A : Mat m n} {S : Mat k n}

private theorem rowsIndependent (full : S.rank = k) : LinearIndependent ℂ S.row := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_row,full,Fintype.card_fin]

/-- The null-space test checks each product and compares the two pivot counts. -/
theorem kernelBasis (products : ∀ i, A *ᵥ S.row i = 0) (full : S.rank = k)
    (size : k = n - A.rank) : LinearIndependent ℂ S.row ∧
    Submodule.span ℂ (Set.range S.row) = LinearMap.ker A.mulVecLin := by
  refine ⟨rowsIndependent full,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact LinearMap.mem_ker.mpr (products i)
  · rw [← rank_eq_finrank_span_row,full,size]
    have dim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at dim
    unfold Matrix.rank; omega

/-- The columns at the reported pivots contain an identity minor after
    reduction. This proves independence in the original matrix too. -/
theorem columns {s} (h : Reduction A s) (c : Fin (pivots s).length → Fin n)
    (chosen : ∀ j, (c j).val = (pivots s)[j.val]!) :
    LinearIndependent ℂ (A.submatrix id c).col ∧
    Submodule.span ℂ (Set.range (A.submatrix id c).col) = Submodule.span ℂ (Set.range A.col) := by
  have rk := h.rank
  obtain ⟨E,_,_,form,_⟩ := h
  let r := Fin.castLE form.rows
  have sub : (E * A).submatrix r c = 1 := by
    ext i j
    simpa [Matrix.one_apply,r,Fin.ext_iff] using form.unit j.val j.isLt (r i) (c j) (chosen j)
  have eq : E.submatrix r id * A.submatrix id c = 1 :=
    (Matrix.submatrix_mul E A r id c Function.bijective_id).trans sub
  have lb := Matrix.rank_mul_le_right (E.submatrix r id) (A.submatrix id c)
  rw [eq,Matrix.rank_one,Fintype.card_fin] at lb
  have rank := le_antisymm (A.submatrix id c).rank_le_width lb
  constructor
  · rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_cols,rank,Fintype.card_fin]
  · apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono; rintro _ ⟨i,rfl⟩; exact ⟨c i,rfl⟩
    rw [← rank_eq_finrank_span_cols,← rank_eq_finrank_span_cols,rank,rk]

private theorem rowSpan (E : Mat m m) (ne : E.det ≠ 0) :
    Submodule.span ℂ (Set.range (E * A).row) = Submodule.span ℂ (Set.range A.row) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    rw [row_mul_eq_vecMul_row,vecMul_eq_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show A j ∈ Set.range A.row from ⟨j,rfl⟩))
  rw [← rank_eq_finrank_span_row,← rank_eq_finrank_span_row,rank_mul_eq_right_of_det_ne_zero E A ne]

/-- The independent stack agrees with the first `k` reduced rows of `A`;
    equality of the trimmed dimensions supplies the rank equality. -/
theorem rows {s t} (ha : Reduction A s) (hs : Reduction S t)
    (size : (pivots s).length = k) (full : (pivots t).length = k) (le : k ≤ m)
    (trim : ∀ (E : Mat m m) (F : Mat k k), Stores s.reduced (E*A) → Stores t.reduced (F*S) →
      F*S = (E*A).submatrix (Fin.castLE le) id) :
    LinearIndependent ℂ S.row ∧
    Submodule.span ℂ (Set.range S.row) = Submodule.span ℂ (Set.range A.row) := by
  have rs := hs.rank.trans full
  have ra := ha.rank.trans size
  obtain ⟨E,en,ea,_⟩ := ha
  obtain ⟨F,fn',fs,_⟩ := hs
  refine ⟨rowsIndependent rs,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [← rowSpan F fn',← rowSpan E en,trim E F ea fs]
    apply Submodule.span_mono; rintro _ ⟨i,rfl⟩; exact ⟨Fin.castLE le i,rfl⟩
  rw [← rank_eq_finrank_span_row,← rank_eq_finrank_span_row,rs,ra]
