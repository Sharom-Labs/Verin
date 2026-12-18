module
public import Verin.Verified.Checking.Arithmetic
public import Verin.Verified.Checking.Pivot
import all Verin.Verified.Checking.Gaussian

/-! Row-major representation and the shared extracted tabulation loop. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic
open verin_checking.core.gaussian verin_checking.core.matrix
namespace Verin.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

def Entry (x : Gaussian) (v : ℂ) := Canonical x ∧ denote x = v

def Filled (xs : List Gaussian) (k : ℕ) (M : Mat m n) :=
  xs.length = k ∧ ∀ (i : Fin m) (j : Fin n), i.val * n + j.val < k →
    ∃ x, xs[i.val * n + j.val]? = some x ∧ Entry x (M i j)

structure Stores (a : PointMatrix) (M : Mat m n) : Prop where
  rows : a.rows.val = m
  cols : a.columns.val = n
  data : Filled a.entries.val (m*n) M

theorem offset (i : Fin m) (j : Fin n) : i.val * n + j.val < m * n := by
  have e := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at e; omega

theorem plus {x y z : Usize} (h : (x + y : Result Usize) = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y; rw [h] at e; exact e.2.1

theorem times {x y z : Usize} (h : (x * y : Result Usize) = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at h; rw [h] at e; exact e.2.1

theorem pushOk {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  · simp at h

theorem vecRead {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have s : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ⦃ x => x = v.val[i.val] ⦄ := by
    step
    assumption
  cases eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i <;>
    simp [eq, WP.spec_ok, WP.spec_vis, WP.spec_div] at s ⊢
  exact s

theorem Stores.read (ha : Stores a A) {i j : Usize} {x : Gaussian}
    (hi : i.val < m) (hj : j.val < n) (h : PointMatrix.at a i j = ok x) :
    Entry x (A ⟨_,hi⟩ ⟨_,hj⟩) := by
  unfold PointMatrix.at at h
  obtain ⟨t,ht,h⟩ := splitBind h
  obtain ⟨k,hk,h⟩ := splitBind h
  have eq : k.val = i.val * n + j.val := by rw [plus hk,times ht,ha.cols]
  obtain ⟨y,hy,ey⟩ := ha.data.2 ⟨_,hi⟩ ⟨_,hj⟩ (offset _ _)
  change a.entries.val[i.val * n + j.val]? = some y at hy
  rw [← eq,List.getElem?_eq_some_iff] at hy
  obtain ⟨lt,rfl⟩ := hy
  rw [vecRead _ _ lt] at h; simp at h; subst x; exact ey

theorem buildOk {G : Type} {g : Grid G} {v : G} {r c : Usize} {run : Exec}
    (hr : r.val = m) (hc : c.val = n)
    (cell : ∀ (i j : Usize) (x : Gaussian) (hi : i.val < m) (hj : j.val < n),
      g.cell v a b i j run = ok (.Ok x) → Entry x (A ⟨_,hi⟩ ⟨_,hj⟩))
    (h : build g v a b r c run = ok (.Ok z)) : Stores z A := by
  unfold build at h
  obtain ⟨count,he,h⟩ := splitBind h
  have total : count.val = m*n := by rw [times he,hr,hc]
  unfold build_loop at h
  refine loopOk (fun s : alloc.vec.Vec Gaussian × Usize =>
      build_loop.body g v a b r c run count s.1 s.2)
    (fun s t => t = .Ok z → s.2.val ≤ count.val → Filled s.1.val s.2.val A → Stores z A)
    ?_ ?_ _ _ h rfl (by simp) (by simp [Filled,alloc.vec.Vec.with_capacity])
  · rintro ⟨xs,k⟩ _ hd rfl le fill
    simp only [build_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨t,_,hd⟩ := splitBind hd
      cases t <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · rename_i hn; simp at hd; subst z
      have e : k.val = m*n := by dsimp at le; scalar_tac
      exact ⟨hr,hc,by simpa only [← e] using fill⟩
  · rintro ⟨xs,k⟩ ⟨ys,d⟩ _ hs ih rfl le fill
    simp only [build_loop.body,core.result.Result.Insts.CoreOpsTry.branch] at hs
    split at hs
    case isFalse => simp at hs
    rename_i lt
    have bound : k.val < m*n := by rw [← total]; exact lt
    have nz : c.val ≠ 0 := by intro e; rw [← hc,e,Nat.mul_zero] at bound; omega
    obtain ⟨i,di,ei⟩ := UScalar.div_spec k nz
    rw [di,bind_ok] at hs
    obtain ⟨j,dj,hs⟩ := splitBind hs
    have ej := post (UScalar.rem_spec k nz) dj
    obtain ⟨t,ht,hs⟩ := splitBind hs
    cases t <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
    rename_i x
    obtain ⟨w,hw,hs⟩ := splitBind hs
    obtain ⟨e,he,hs⟩ := splitBind hs
    simp at hs; obtain ⟨rfl,rfl⟩ := hs
    have next : e.val = k.val + 1 := plus he
    apply ih rfl (by dsimp; omega)
    dsimp only at fill ⊢
    rw [next,pushOk hw]
    refine ⟨by simp [fill.1],?_⟩
    intro u v uv
    by_cases small : u.val*n+v.val < k.val
    · rw [List.getElem?_append_left (by rw [fill.1]; exact small)]
      exact fill.2 u v small
    have pos : 0 < n := by omega
    have eq : k.val = u.val*n+v.val := by omega
    have ir : i.val = u.val := by
      rw [ei,hc,eq,Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt v.isLt,Nat.add_zero]
    have jc : j.val = v.val := by rw [ej,hc,eq,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt v.isLt]
    refine ⟨x,by rw [← eq,← fill.1]; simp,?_⟩
    simpa [ir,jc] using cell i j x (by omega) (by omega) ht
