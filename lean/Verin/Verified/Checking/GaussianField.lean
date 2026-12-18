module
public import Verin.Verified.Checking.Reduction
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Field.Subfield.Basic

/-! The scalar proofs use the canonical complex embedding. Descend products,
    the determinant, row equivalence and rank to ℚ(i) itself. In particular
    row combinations need not use any coefficients outside this field. -/
@[expose] public section
noncomputable section
namespace Verin.Verified.Checking.Dense
open Aeneas Std Result verin_checking.core.gaussian verin_checking.core.matrix
open Poly (Exec)

abbrev QI : Subfield ℂ := Subfield.closure {Complex.I}
abbrev QMat (m n : ℕ) := Matrix (Fin m) (Fin n) QI
variable {m n k : ℕ} {a b z : PointMatrix} {A : QMat m n} {B : QMat n k}

def embed (A : QMat m n) : Mat m n := A.map QI.subtype

theorem coordinates (x : Gaussian) : denote x ∈ QI := by
  have e : denote x = (ratValue x.real : ℂ) + (ratValue x.imaginary : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [denote]
  rw [e]
  exact QI.add_mem (SubfieldClass.ratCast_mem QI _) (QI.mul_mem (SubfieldClass.ratCast_mem QI _)
    (Subfield.subset_closure (Set.mem_singleton _)))

theorem rationalEntries {M : Mat m n} (ha : Stores a M) : ∃ R : QMat m n, embed R = M := by
  have mem (i : Fin m) (j : Fin n) : M i j ∈ QI := by
    obtain ⟨x,_,ex⟩ := ha.data.2 i j (offset i j)
    rw [← ex.2]; exact coordinates x
  exact ⟨Matrix.of fun i j => ⟨_,mem i j⟩,rfl⟩

theorem productQI (ha : Stores a (embed A)) (hb : Stores b (embed B)) {run : Exec}
    (h : PointMatrix.multiply a b run = ok (.Ok z)) : Stores z (embed (A*B)) := by
  unfold embed; rw [Matrix.map_mul]; exact multiply ha hb h

theorem detQI {D : QMat n n} (ha : Stores a (embed D)) {s : PointReduction} {run : Exec}
    (h : row_reduce a run = ok (.Ok s)) : Entry s.determinant (D.det : ℂ) := by
  rw [← Subfield.subtype_apply, RingHom.map_det]; exact (rowReduce ha h).determinant

private theorem descend {R : QMat m n} (E : Mat m m) (e : embed R = E * embed A) :
    ∃ F : QMat m m, R = F*A := by
  let inc := Algebra.linearMap QI ℂ
  obtain ⟨π,hπ⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr QI.subtype.injective)
  have fixed (x : QI) : π x = x := DFunLike.congr_fun hπ x
  refine ⟨E.map π,?_⟩
  apply Matrix.ext; intro i j
  have h : (R i j : ℂ) = ∑ r, E i r * (A r j : ℂ) := congrArg (fun M : Mat m n => M i j) e
  rw [← fixed (R i j),h,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro r _
  rw [mul_comm,Matrix.map_apply,mul_comm (π _)]
  exact π.map_smul (A r j) (E i r)

private theorem reflectForm {R : QMat m n} {p : List ℕ} (h : Form (embed R) p n) : Form R p n := by
  refine ⟨h.rows,h.cols,h.inc,?_,?_,?_⟩
  · intro i j hi hj; exact Subtype.ext (h.leading i j hi hj)
  · intro t ht i j hj
    apply QI.subtype.injective
    rw [apply_ite QI.subtype,map_one,map_zero]; exact h.unit t ht i j hj
  · intro i j hi hj; exact Subtype.ext (h.tail i j hi hj)

theorem reduceQI (ha : Stores a (embed A)) {s : PointReduction} {run : Exec}
    (h : row_reduce a run = ok (.Ok s)) : A.rank = (pivots s).length ∧
    ∃ R : QMat m n, Stores s.reduced (embed R) ∧ Form R (pivots s) n ∧
      ∃ U V : QMat m m, R = U*A ∧ A = V*R := by
  obtain ⟨E,ne,hs,form,_⟩ := rowReduce ha h
  obtain ⟨R,eq⟩ := rationalEntries hs
  obtain ⟨U,hu⟩ := descend E eq
  obtain ⟨V,hv⟩ := descend (A := R) (R := A) E⁻¹ (by
    rw [eq,Matrix.nonsing_inv_mul_cancel_left E _ (isUnit_iff_ne_zero.mpr ne)])
  rw [← eq] at hs form
  have fr := reflectForm form
  refine ⟨?_,R,hs,fr,U,V,hu,hv⟩
  rw [← fr.rank]
  exact _root_.le_antisymm (hv ▸ Matrix.rank_mul_le_right V R : A.rank ≤ R.rank)
    (hu ▸ Matrix.rank_mul_le_right U A : R.rank ≤ A.rank)
