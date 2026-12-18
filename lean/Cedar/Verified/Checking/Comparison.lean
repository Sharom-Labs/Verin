module
import all Aeneas.Std.Core.Cmp
public import Cedar.Verified.Checking.Elimination
public import Cedar.Verified.Checking.Truth

/-! Matrix comparison on the same normalized representation as multiplication. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic
open cedar_checking.core.gaussian cedar_checking.core.matrix
namespace Cedar.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

private theorem decode {k : Usize} (lt : k.val < m*n) :
    ∃ (i : Fin m) (j : Fin n), i.val*n + j.val = k.val := by
  have pos : 0 < n := by by_contra! h; rw [show n = 0 by omega,Nat.mul_zero] at lt; omega
  exact ⟨⟨_,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩,⟨_,Nat.mod_lt k.val pos⟩,Nat.div_add_mod' _ _⟩

theorem readFlat (ha : Stores a A) {k : Usize} {i : Fin m} {j : Fin n}
    (eq : i.val*n+j.val = k.val) {x : Gaussian}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Gaussian) a.entries k = ok x) :
    Entry x (A i j) := by
  obtain ⟨y,hy,ey⟩ := ha.data.2 i j (offset i j)
  rw [eq,List.getElem?_eq_some_iff] at hy
  obtain ⟨lt,rfl⟩ := hy
  rw [vecRead _ _ lt] at h; simp at h; subst x; exact ey

theorem zero (ha : Stores a A) {b : Bool} (h : PointMatrix.is_zero a = ok b) : b = true ↔ A = 0 := by
  unfold PointMatrix.is_zero at h
  obtain ⟨⟨v,k⟩,hl,h⟩ := splitBind h
  simp at h; subst b
  have len : a.entries.len.val = m*n := by simpa using ha.data.1
  have goal : v = a.entries ∧ (k = a.entries.len ↔
      ∀ (i : Fin m) (j : Fin n), 0 ≤ i.val*n+j.val → A i j = 0) := by
    unfold PointMatrix.is_zero_loop at hl
    refine loopOk (PointMatrix.is_zero_loop.body a)
      (fun t p => t.val ≤ m*n → p.1 = a.entries ∧ (p.2 = a.entries.len ↔
        ∀ (i : Fin m) (j : Fin n), t.val ≤ i.val*n+j.val → A i j = 0))
      ?_ ?_ _ _ hl (by simp)
    · rintro t ⟨xs,d⟩ hd le
      simp only [PointMatrix.is_zero_loop.body] at hd
      split at hd
      · rename_i lt
        obtain ⟨i,j,e⟩ := decode (k := t) (m := m) (n := n) (by rw [← len]; exact lt)
        obtain ⟨x,hx,hd⟩ := splitBind hd
        have ex := readFlat ha e hx
        simp only [zeroEq x ex.1,ex.2,bind_ok,decide_eq_true_eq] at hd
        split at hd
        · obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
        · rename_i nz; simp at hd; obtain ⟨rfl,rfl⟩ := hd
          exact ⟨rfl,fun eq => (lt.ne eq).elim,fun all => (nz (all i j e.ge)).elim⟩
      · simp at hd; obtain ⟨rfl,rfl⟩ := hd
        exact ⟨rfl,fun eq i j ge => by have := offset i j; scalar_tac,fun _ => by scalar_tac⟩
    · intro t d p hs ih le
      simp only [PointMatrix.is_zero_loop.body] at hs
      split at hs
      case isFalse => simp at hs
      rename_i lt
      obtain ⟨i,j,e⟩ := decode (k := t) (m := m) (n := n) (by rw [← len]; exact lt)
      obtain ⟨x,hx,hs⟩ := splitBind hs
      have ex := readFlat ha e hx
      simp only [zeroEq x ex.1,ex.2,bind_ok,decide_eq_true_eq] at hs
      split at hs
      case isFalse => simp at hs
      rename_i z
      obtain ⟨u,hu,hs⟩ := splitBind hs
      simp at hs; subst d
      have next : u.val = t.val + 1 := plus hu
      obtain ⟨ev,iff⟩ := ih (by scalar_tac)
      refine ⟨ev,fun eq r c ge => ?_,fun all => iff.mpr fun r c ge => all r c (by omega)⟩
      by_cases gt : u.val ≤ r.val*n+c.val
      · exact iff.mp eq r c gt
      have same : r.val*n+c.val = i.val*n+j.val := by omega
      have er : r = i := by
        apply Fin.ext
        have hdiv := congrArg (· / n) same
        simpa [Nat.mul_comm _ n,Nat.mul_add_div (show 0<n by omega),Nat.div_eq_of_lt c.isLt,Nat.div_eq_of_lt j.isLt] using hdiv
      subst r; rw [show c = j by omega]; exact z
  rw [goal.1,decide_eq_true_eq,goal.2]; simp
  exact ⟨fun h => Matrix.ext h,fun h i j => by rw [h]; rfl⟩

theorem same {C : Mat m n} (ha : Stores a A) (hb : Stores b C)
    (h : PointMatrix.same a b = ok true) : A = C := by
  unfold PointMatrix.same at h
  split at h
  case isTrue => simp at h
  split at h
  case isTrue => simp at h
  obtain ⟨k,hl,h⟩ := splitBind h
  have endAt : k = a.entries.len := by simpa using h
  unfold PointMatrix.same_loop at hl
  ext i j
  have len : a.entries.len.val = m*n := by simpa using ha.data.1
  refine loopOk (PointMatrix.same_loop.body a.entries b.entries)
    (fun t d => d = a.entries.len → t.val ≤ i.val*n+j.val → A i j = C i j)
    ?_ ?_ _ _ hl endAt (by simp)
  · intro t d hd e le
    simp only [PointMatrix.same_loop.body] at hd
    split at hd
    · obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      obtain ⟨_,_,hd⟩ := splitBind hd
      split at hd
      · simp at hd; subst d; scalar_tac
      · obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · have := offset i j; scalar_tac
  · intro t d w hs ih e le
    simp only [PointMatrix.same_loop.body] at hs
    split at hs
    case isFalse => simp at hs
    obtain ⟨x,hx,hs⟩ := splitBind hs
    obtain ⟨y,hy,hs⟩ := splitBind hs
    simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default] at hs
    obtain ⟨q,hq,hs⟩ := splitBind hs
    cases q <;> simp at hs
    obtain ⟨u,hu,hs⟩ := splitBind hs
    simp at hs; subst d
    have next : u.val = t.val+1 := plus hu
    by_cases eq : i.val*n+j.val = t.val
    · have ex := readFlat ha eq hx
      have ey := readFlat hb eq hy
      obtain ⟨q,he,hq⟩ := splitBind hq
      rw [← ex.2,← ey.2]; exact (post (equalOk ex.1 ey.1) he).mp (by simpa using hq)
    exact ih e (by omega)

theorem solves {C : Mat m l} (ha : Stores a A) (hb : Stores b B) (hz : Stores z C)
    {run : Exec} (h : PointMatrix.solves a b z run = ok (.Ok true)) : A * B = C := by
  simp only [PointMatrix.solves,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨v,hv,h⟩ := splitBind h
  simp at h; subst v
  exact same (multiply ha hb hw) hz hv

theorem inverse {M R : Mat m m} (ha : Stores a M) (hb : Stores b R) {run : Exec}
    (h : PointMatrix.inverse_of b a run = ok (.Ok true)) : M * R = 1 := by
  simp only [PointMatrix.inverse_of,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp at h; exact solves ha hb (identity ha.rows hw) h

theorem checkPower {M R : Mat m m} (ha : Stores a M) (hb : Stores b R) {run : Exec}
    {k : Usize} {neg : Bool} (h : PointMatrix.check_power a k neg b run = ok (.Ok true)) :
    if neg then R * M ^ k.val = 1 else M ^ k.val = R := by
  simp only [PointMatrix.check_power,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  split at h
  · rename_i hn; rw [ite_eq_left hn]; exact inverse hb (power ha hw) h
  · rename_i hn; rw [ite_eq_right hn]
    obtain ⟨v,hv,h⟩ := splitBind h
    simp at h; subst v; exact same (power ha hw) hb hv
