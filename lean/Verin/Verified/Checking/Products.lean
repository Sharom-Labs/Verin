module
public import Verin.Verified.Checking.Storage
import all Verin.Verified.Checking.Gaussian

/-! Products over Gaussian rationals, embedded in Mathlib's complex matrices. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic
open verin_checking.core.gaussian verin_checking.core.matrix
namespace Verin.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

private theorem initialZero : Entry gZero 0 := ⟨⟨gZero_b.1.1,gZero_b.2.1⟩,gZero_v⟩
private theorem initialOne : Entry gOne 1 := ⟨⟨gOne_b.1.1,gOne_b.2.1⟩,gOne_v⟩

private theorem mac {x y s t : Gaussian} {u v w : ℂ} {run : Exec}
    (hs : Entry s u) (hx : Entry x v) (hy : Entry y w)
    (h : verin_checking.core.matrix.accumulate s x y run = ok (.Ok t)) : Entry t (u + v*w) := by
  simp only [verin_checking.core.matrix.accumulate,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨q,hq,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  obtain ⟨nq,eq⟩ := mulOk hx.1 hy.1 run hq
  simp at h
  obtain ⟨nt,et⟩ := addOk hs.1 nq run h
  exact ⟨nt,by rw [et,eq,hs.2,hx.2,hy.2]⟩

open Product.Insts.Verin_checkingCoreMatrixGrid in
private theorem dot (ha : Stores a A) (hb : Stores b B) {run : Exec} {t : Gaussian}
    {i j : Usize} (hi : i.val < m) (hj : j.val < l)
    (h : cell () a b i j run = ok (.Ok t)) : Entry t ((A * B) ⟨_,hi⟩ ⟨_,hj⟩) := by
  let f := fun k : ℕ => if hk : k < n then A ⟨_,hi⟩ ⟨k,hk⟩ * B ⟨k,hk⟩ ⟨_,hj⟩ else 0
  let sum := fun r => ∑ k ∈ Finset.range r, f k
  have all : (A * B) ⟨_,hi⟩ ⟨_,hj⟩ = sum n := by
    rw [Matrix.mul_apply,show sum n = _ from (Fin.sum_univ_eq_sum_range f n).symm]
    simp [f]
  rw [all]
  simp only [cell,zero_mk,bind_ok,cell_loop] at h
  refine loopOk (fun s : Gaussian × Usize => cell_loop.body a b i j run s.1 s.2)
    (fun s r => r = .Ok t → s.2.val ≤ n → Entry s.1 (sum s.2.val) → Entry t (sum n))
    ?_ ?_ _ _ h rfl (by simp) (by simpa [sum] using initialZero)
  · rintro ⟨x,k⟩ _ hd rfl le ex
    simp only [cell_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨v,_,hd⟩ := splitBind hd
      cases v <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · rename_i ge; simp at hd; subst t
      have eq : k.val = n := by have := ha.cols; dsimp at le; scalar_tac
      simpa only [eq] using ex
  · rintro ⟨x,k⟩ ⟨y,d⟩ _ hs ih rfl le ex
    simp only [cell_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hs
    split at hs
    case isFalse => simp at hs
    rename_i lt
    have hk : k.val < n := by rw [← ha.cols]; exact lt
    obtain ⟨u,hu,hs⟩ := splitBind hs
    obtain ⟨v,hv,hs⟩ := splitBind hs
    obtain ⟨q,hq,hs⟩ := splitBind hs
    cases q <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
    obtain ⟨w,hw,hs⟩ := splitBind hs
    simp at hs; obtain ⟨rfl,rfl⟩ := hs
    have next : w.val = k.val + 1 := plus hw
    apply ih rfl (by dsimp; omega)
    simpa [next,sum,Finset.sum_range_succ,f,hk] using mac ex (ha.read hi hk hu) (hb.read hk hj hv) hq

theorem multiply (ha : Stores a A) (hb : Stores b B) {run : Exec}
    (h : PointMatrix.multiply a b run = ok (.Ok z)) : Stores z (A * B) := by
  simp only [PointMatrix.multiply,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨_,_,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  simp at h
  exact buildOk ha.rows hb.cols (fun _ _ _ hi hj => dot ha hb hi hj) h

theorem identity {run : Exec} (hr : a.rows.val = m)
    (h : PointMatrix.identity a run = ok (.Ok z)) : Stores z (1 : Mat m m) := by
  unfold PointMatrix.identity at h
  refine buildOk hr hr ?_ h
  intro i j x hi hj eq
  simp only [
    Identity.Insts.Verin_checkingCoreMatrixGrid.cell,one_mk,zero_mk,bind_ok] at eq
  split at eq
  · rename_i e; simp at eq; subst x; subst j; simpa using initialOne
  · rename_i e; simp at eq; subst x
    have ne : i.val ≠ j.val := fun h => e (by scalar_tac)
    simpa [Matrix.one_apply,Fin.ext_iff,ne] using initialZero

theorem power {M : Mat m m} (ha : Stores a M) {run : Exec} {n : Usize}
    (h : PointMatrix.power a n run = ok (.Ok z)) : Stores z (M ^ n.val) := by
  simp only [PointMatrix.power,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨b,hb,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok,PointMatrix.power_loop] at h
  suffices Stores z (1 * M ^ n.val) by simpa using this
  refine loopOk (fun s : Usize × PointMatrix => PointMatrix.power_loop.body a run s.1 s.2)
    (fun s r => r = .Ok z → ∀ C : Mat m m, Stores s.2 C → Stores z (C * M ^ s.1.val))
    ?_ ?_ (n,b) _ h rfl _ (identity ha.rows hb)
  · rintro ⟨j,x⟩ _ hd rfl C hx
    simp only [PointMatrix.power_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · obtain ⟨r,_,hd⟩ := splitBind hd
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · simp at hd; subst z
      simpa [show j.val = 0 by scalar_tac] using hx
  · rintro ⟨j,x⟩ ⟨k,y⟩ _ hs ih rfl C hx
    simp only [PointMatrix.power_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hs
    split at hs
    case isFalse => simp at hs
    obtain ⟨r,hr,hs⟩ := splitBind hs
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
    obtain ⟨d,hd,hs⟩ := splitBind hs
    simp at hs; obtain ⟨rfl,rfl⟩ := hs
    have sub : (j - 1#usize) ⦃ t => t.val + 1 = j.val ⦄ := by step; omega
    dsimp only; rw [← post sub hd,pow_succ',← mul_assoc]
    exact ih rfl _ (multiply hx ha hr)
