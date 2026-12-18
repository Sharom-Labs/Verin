module
public import Verin.Verified.Checking.Reduction
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import all Verin.Verified.Checking.Gaussian

/-! Deleted rows and columns use `Fin.succAbove`, including at size one. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic
open verin_checking.core.gaussian verin_checking.core.matrix
namespace Verin.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

private theorem skipped {i r k : Usize} (hi : i.val < n) (hr : r.val < n+1)
    (h : verin_checking.core.matrix.skip i r = ok k) :
    k.val = (Fin.succAbove ⟨_,hr⟩ ⟨_,hi⟩).val := by
  unfold verin_checking.core.matrix.skip at h
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split at h
  · rename_i lt; simp at h; subst k; rw [ite_eq_left (show i.val < r.val from lt)]; rfl
  · rename_i ge; rw [ite_eq_right (show ¬i.val < r.val from ge)]; exact plus h

private theorem minor {M : Mat (n+1) (n+1)} (ha : Stores a M) {r c d : Usize}
    (hr : r.val < n+1) (hc : c.val < n+1) (hd : d.val = n) {run : Exec}
    (h : build Minor.Insts.Verin_checkingCoreMatrixGrid ⟨r,c⟩ a a d d run = ok (.Ok z)) :
    Stores z (M.submatrix (Fin.succAbove ⟨_,hr⟩) (Fin.succAbove ⟨_,hc⟩)) := by
  refine buildOk hd hd ?_ h
  intro i j x hi hj eq
  simp only [Minor.Insts.Verin_checkingCoreMatrixGrid.cell] at eq
  obtain ⟨u,hu,eq⟩ := splitBind eq
  obtain ⟨v,hv,eq⟩ := splitBind eq
  obtain ⟨g,hg,eq⟩ := splitBind eq
  simp [Gaussian.Insts.CoreCloneClone.clone,ratClone] at eq; subst x
  have eu := skipped hi hr hu
  have ev := skipped hj hc hv
  have lu : u.val < n+1 := eu.trans_lt (Fin.isLt _)
  have lv : v.val < n+1 := ev.trans_lt (Fin.isLt _)
  rw [Matrix.submatrix_apply,← (show (⟨_,lu⟩ : Fin (n+1)) = _ from Fin.ext eu),
    ← (show (⟨_,lv⟩ : Fin (n+1)) = _ from Fin.ext ev)]
  exact ha.read lu lv hg

theorem cofactor {M : Mat (n+1) (n+1)} (ha : Stores a M) {r c : Usize}
    (hr : r.val < n+1) (hc : c.val < n+1) {run : Exec} {x : Gaussian}
    (h : PointMatrix.cofactor a r c run = ok (.Ok x)) :
    Entry x (M.adjugate ⟨_,hc⟩ ⟨_,hr⟩) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [PointMatrix.cofactor,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨d,hd,h⟩ := splitBind h
  have sub := UScalar.sub_equiv a.rows 1#usize
  rw [hd] at sub
  have size : d.val = n := by have := sub.2.1; have := ha.rows; scalar_tac
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨s,hs,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  have det := (rowReduce (minor ha hr hc size hw) hs).determinant
  simp only [bind_ok] at h
  obtain ⟨k,hk,h⟩ := splitBind h
  obtain ⟨e,he,h⟩ := splitBind h
  have parity : e.val = (r.val+c.val) % 2 := by
    rw [← plus hk]; exact post (UScalar.rem_spec k (y := 2#usize) (by decide)) he
  split at h
  · rename_i odd
    obtain ⟨u,hu,h⟩ := splitBind h
    simp at h; subst x
    have ho : Odd (r.val+c.val) := Nat.odd_iff.mpr (by scalar_tac)
    rw [ho.neg_one_pow,neg_one_mul]; exact negEntry det hu
  · simp at h; subst x
    have hev : Even (r.val+c.val) := Nat.even_iff.mpr (by scalar_tac)
    rw [hev.neg_one_pow,one_mul]; exact det
