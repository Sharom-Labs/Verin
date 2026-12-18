module
public import Cedar.Verified.Checking.Elimination
import all Cedar.Verified.Checking.Gaussian

/-! Gauss–Jordan on arbitrary rectangular matrices. The determinant
    accumulator is the inverse determinant of the transformation so far. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic
open cedar_checking.core.gaussian cedar_checking.core.matrix
namespace Cedar.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

def pivots (s : PointReduction) := s.pivots.val.map (fun i => i.val)

def InvState (A : Mat m n) (s : PointReduction) (k : ℕ) :=
  ∃ E : Mat m m, Stores s.reduced (E * A) ∧ Form (E * A) (pivots s) k ∧
    Canonical s.determinant ∧ E.det * denote s.determinant = 1

theorem pivotCount (s : PointReduction) : s.pivots.len.val = (pivots s).length := by
  simp [pivots]

private theorem advanceOk {s t : PointReduction} {j : Usize} {run : Exec}
    (inv : InvState A s j.val) (hj : j.val < n)
    (h : advance s j run = ok (.Ok t)) : InvState A t (j.val+1) := by
  obtain ⟨E,ha,form,nd,ed⟩ := inv
  simp only [advance,core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨q,_,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    error.ArithmeticError.Insts.CoreConvertFromInterrupt.from])
  simp only [bind_ok] at h
  obtain ⟨f,hs,h⟩ := splitBind h
  have hr := pivotCount s
  obtain ⟨le,found⟩ := searchOk ha (hr.trans_le form.rows) hj hs
  split at h
  · rename_i endRow; simp at h; subst t
    rw [dite_eq_right (show ¬f.val < m by rw [endRow,ha.rows]; omega)] at found
    refine ⟨E,ha,form.skip ?_,nd,ed⟩
    intro i c hi hc
    rw [show c = ⟨_,hj⟩ from Fin.ext hc]; exact found.2 i (hr.trans_le hi)
  rename_i ne
  have hf : f.val < m := by
    by_contra bad; rw [dite_eq_right bad] at found
    exact ne (by have := found.1; have := ha.rows; scalar_tac)
  rw [dite_eq_left hf] at found
  have lr : s.pivots.len.val < m := le.trans_lt hf
  obtain ⟨x,hx,h⟩ := splitBind h
  obtain ⟨u,hu,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨d,hd,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨v,hv,h⟩ := splitBind h
  obtain ⟨w,hw,h⟩ := passed h (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  simp only [bind_ok] at h
  obtain ⟨p,hp,h⟩ := splitBind h
  simp at h; subst t
  have ex := ha.read hf hj hx
  obtain ⟨nu,eu⟩ := invOk ex.1 (ex.2.trans_ne found) run hu
  have sw := updated ha lr hf hj (inv := u) ⟨nu,by rw [eu,ex.2]⟩ hw
  have fw := form.step ⟨_,lr⟩ ⟨_,hf⟩ ⟨_,hj⟩ hr (hr.symm.trans_le le) rfl found
  obtain ⟨F,ef,df⟩ := pivot_factor (E*A) ⟨_,lr⟩ ⟨_,hf⟩ ⟨_,hj⟩ found
  rw [ef,← Matrix.mul_assoc] at sw fw
  have pp : pivots ⟨w,p,v⟩ = pivots s ++ [j.val] := by simp [pivots,pushOk hp]
  obtain ⟨nd',ed'⟩ := mulOk nd ex.1 run hd
  refine ⟨F*E,sw,by rw [pp]; exact fw,?_⟩
  simp only [Matrix.det_mul,signed,Fin.ext_iff,← ex.2] at df ⊢
  split at hv
  · rename_i same; simp at hv; subst v
    rw [ite_eq_left (show f.val = s.pivots.len.val by rw [same])] at df
    exact ⟨nd',by rw [ed']; linear_combination E.det * denote s.determinant * df + ed⟩
  · rename_i diff
    rw [ite_eq_right (show f.val ≠ s.pivots.len.val by scalar_tac)] at df
    obtain ⟨nv,ev⟩ := negEntry (v := denote s.determinant * denote x) ⟨nd',ed'⟩ hv
    exact ⟨nv,by rw [ev]; linear_combination E.det * denote s.determinant * df + ed⟩

/-- A reduced echelon form reached by invertible left multiplication.
    Only square callers use the determinant field. -/
def Reduction (A : Mat m n) (s : PointReduction) :=
  ∃ E : Mat m m, E.det ≠ 0 ∧ Stores s.reduced (E * A) ∧ Form (E * A) (pivots s) n ∧
    Canonical s.determinant ∧ (if (pivots s).length = n then E.det * denote s.determinant = 1
      else denote s.determinant = 0)

theorem rowReduce (ha : Stores a A) {s : PointReduction} {run : Exec}
    (h : row_reduce a run = ok (.Ok s)) : Reduction A s := by
  simp only [row_reduce,one_mk,bind_ok,row_reduce_loop] at h
  refine loopOk (fun u : PointReduction × Usize => row_reduce_loop.body run a.columns u.1 u.2)
    (fun u r => r = .Ok s → u.2.val ≤ n → InvState A u.1 u.2.val → Reduction A s)
    ?_ ?_ _ _ h rfl (by simp) ?_
  · rintro ⟨t,j⟩ _ hd rfl le inv
    simp only [row_reduce_loop.body,core.result.Result.Insts.CoreOpsTry.branch,zero_mk,bind_ok] at hd
    split at hd
    · obtain ⟨r,_,hd⟩ := splitBind hd
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hd
      obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · have endCol : j.val = n := by have := ha.cols; dsimp at le; scalar_tac
      obtain ⟨E,he,form,nd,ed⟩ := inv
      have ne : E.det ≠ 0 := left_ne_zero_of_mul_eq_one ed
      dsimp only at form; rw [endCol] at form
      simp only [bne_iff_ne] at hd
      split at hd
      · rename_i short; simp at hd; subst s
        have diff : (pivots t).length ≠ n := by rw [← pivotCount,← ha.cols]; scalar_tac
        refine ⟨E,ne,he,form,⟨gZero_b.1.1,gZero_b.2.1⟩,?_⟩
        change if (pivots t).length = n then E.det * denote gZero = 1 else denote gZero = 0
        rw [ite_eq_right diff]; exact gZero_v
      · rename_i full; simp at hd; subst s
        have eq : (pivots t).length = n := by rw [← pivotCount,← ha.cols]; scalar_tac
        exact ⟨E,ne,he,form,nd,by rw [ite_eq_left eq]; exact ed⟩
  · rintro ⟨t,j⟩ ⟨w,k⟩ _ hs ih rfl le inv
    simp only [row_reduce_loop.body,core.result.Result.Insts.CoreOpsTry.branch,zero_mk,bind_ok] at hs
    split at hs
    case isFalse => split at hs <;> simp at hs
    rename_i lt
    have hj : j.val < n := by rw [← ha.cols]; exact lt
    obtain ⟨r,hr,hs⟩ := splitBind hs
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
    obtain ⟨d,hd,hs⟩ := splitBind hs
    simp at hs; obtain ⟨rfl,rfl⟩ := hs
    have next : d.val = j.val + 1 := plus hd
    apply ih rfl (by dsimp; omega)
    dsimp only; rw [next]; exact advanceOk inv hj hr
  · refine ⟨1,by simpa using ha,?_,⟨gOne_b.1.1,gOne_b.2.1⟩,by simp [gOne_v]⟩
    simpa [pivots,alloc.vec.Vec.new] using start A

theorem Reduction.rank {s : PointReduction} (h : Reduction A s) : A.rank = (pivots s).length := by
  obtain ⟨E,ne,_,f,_⟩ := h
  exact (Matrix.rank_mul_eq_right_of_det_ne_zero E A ne).symm.trans f.rank

theorem Reduction.determinant {M : Mat n n} {s : PointReduction} (h : Reduction M s) :
    Entry s.determinant M.det := by
  have rank := h.rank
  obtain ⟨E,ne,_,f,nd,eq⟩ := h
  refine ⟨nd,?_⟩
  split at eq
  · rename_i full
    apply mul_left_cancel₀ ne
    rw [eq,← Matrix.det_mul,f.full full,Matrix.det_one]
  · rename_i short
    rw [eq]; by_contra nz
    exact short (rank.symm.trans (by simpa using Matrix.rank_of_det_ne_zero (Ne.symm nz)))
