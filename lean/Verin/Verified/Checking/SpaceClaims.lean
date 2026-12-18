module
public import Verin.Verified.Checking.Bases
import all Verin.Verified.Checking.Gaussian

/-! From extracted basis checks to linear independence and span. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic
open verin_checking.core.gaussian verin_checking.core.matrix
namespace Verin.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

private theorem project (ha : Stores a A) {d w f : Usize} (hd : d.val = l)
    {k : ℕ} (hw : w.val = k) (le : l ≤ m) (cols : Fin k → Fin n)
    (ec : ∀ j, (cols j).val = f.val + j.val) {run : Exec}
    (h : build Projection.Insts.Verin_checkingCoreMatrixGrid ⟨f⟩ a a d w run = ok (.Ok z)) :
    Stores z (A.submatrix (Fin.castLE le) cols) := by
  refine buildOk hd hw ?_ h
  intro i j x hi hj eq
  simp only [Projection.Insts.Verin_checkingCoreMatrixGrid.cell] at eq
  obtain ⟨u,hu,eq⟩ := splitBind eq
  obtain ⟨g,hg,eq⟩ := splitBind eq
  simp [Gaussian.Insts.CoreCloneClone.clone,ratClone] at eq; subst x
  have e : u.val = (cols ⟨_,hj⟩).val := (plus hu).trans (ec ⟨_,hj⟩).symm
  have lt := e.trans_lt (cols ⟨_,hj⟩).isLt
  rw [Matrix.submatrix_apply,← (show (⟨_,lt⟩ : Fin n) = _ from Fin.ext e)]
  exact ha.read (hi.trans_le le) lt hg

theorem columnIs (ha : Stores a A) {V : Mat m 1} (hv : Stores b V) {j : Usize}
    (hj : j.val < n) {run : Exec} (h : PointMatrix.column_is a j b run = ok (.Ok true)) :
    V.col 0 = A.col ⟨_,hj⟩ := by
  simp only [PointMatrix.column_is,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨v,hv',h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨q,hq,h⟩ := splitBind h; simp at h; subst q
  have col := project ha ha.rows (k := 1) rfl le_rfl (fun _ => ⟨_,hj⟩)
    (fun _ => by simp) hv'
  rw [← same col hv hq]; rfl

theorem kernelSize (ha : Stores a A) {S : Mat l n} (hb : Stores b S)
    (products : ∀ i, Matrix.mulVec A (S.row i) = 0) {run : Exec} (h : kernel_size a b run = ok (.Ok true)) :
    LinearIndependent ℂ S.row ∧ Submodule.span ℂ (Set.range S.row) = LinearMap.ker A.mulVecLin := by
  simp only [kernel_size,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨s,hs,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨t,ht,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  split at h
  case isFalse => simp at h
  rename_i eq
  obtain ⟨d,hd,h⟩ := splitBind h
  simp at h
  apply kernelBasis products
  · rw [(rowReduce hb hs).rank,← pivotCount,eq,hb.rows]
  · have sub := UScalar.sub_equiv a.columns t.pivots.len
    rw [hd] at sub
    rw [(rowReduce ha ht).rank,← pivotCount,← ha.cols,← hb.rows,h]
    have := sub.2.1; scalar_tac

theorem rowBasis (ha : Stores a A) {S : Mat l n} (hb : Stores b S)
    {run : Exec} (h : row_basis a b run = ok (.Ok true)) :
    LinearIndependent ℂ S.row ∧
    Submodule.span ℂ (Set.range S.row) = Submodule.span ℂ (Set.range A.row) := by
  simp only [row_basis,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨s,hs,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok,bne_iff_ne] at h
  split at h
  case isTrue => simp at h
  rename_i full
  obtain ⟨t,ht,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  split at h
  case isTrue => simp at h
  rename_i size
  obtain ⟨v,hv,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨q,hq,h⟩ := splitBind h; simp at h; subst q
  have red := rowReduce ha ht
  have rk : (pivots t).length = l := by rw [← pivotCount,not_ne_iff.mp size,hb.rows]
  have le : l ≤ m := by rw [← rk,← red.rank]; exact A.rank_le_height
  refine rows red (rowReduce hb hs) rk (by rw [← pivotCount,not_ne_iff.mp full,hb.rows]) le ?_
  intro E F he hf
  exact same hf (project he hb.rows he.cols le id (fun _ => by simp) hv) hq
