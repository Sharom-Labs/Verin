module
public import Cedar.Verified.Checking.Products
public import Cedar.Verified.Checking.Echelon
public import Cedar.Verified.Checking.Power

/-! The actual pivot search and simultaneous update in the extracted checker. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic
open cedar_checking.core.gaussian cedar_checking.core.matrix
namespace Cedar.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

theorem negEntry {x y : Gaussian} {v : ℂ} (ex : Entry x v)
    (h : Gaussian.negate x = ok y) : Entry y (-v) := by
  unfold Gaussian.negate at h
  obtain ⟨r,hr,h⟩ := splitBind h
  obtain ⟨i,hi,h⟩ := splitBind h
  obtain ⟨⟨nr,er⟩,_⟩ := post (rational_negate_spec _ ex.1.1) hr
  obtain ⟨⟨ni,ei⟩,_⟩ := post (rational_negate_spec _ ex.1.2) hi
  simp at h; subst y
  refine ⟨⟨nr,ni⟩,?_⟩
  rw [← ex.2]; apply Complex.ext <;> simp [denote,er,ei]

theorem searchOk (ha : Stores a A) {i j f : Usize} (hi : i.val ≤ m) (hj : j.val < n)
    (h : search a i j = ok f) : i.val ≤ f.val ∧
      (if hf : f.val < m then A ⟨_,hf⟩ ⟨_,hj⟩ ≠ 0 else f.val = m ∧
       ∀ r : Fin m, i.val ≤ r.val → A r ⟨_,hj⟩ = 0) := by
  unfold search search_loop at h
  refine loopOk (search_loop.body a j) (fun k t => k.val ≤ m → k.val ≤ t.val ∧
    (if ht : t.val < m then A ⟨_,ht⟩ ⟨_,hj⟩ ≠ 0 else t.val = m ∧
      ∀ r : Fin m, k.val ≤ r.val → A r ⟨_,hj⟩ = 0)) ?_ ?_ i f h hi
  · intro k t hd le
    unfold search_loop.body at hd
    split at hd
    · rename_i lt
      have hk : k.val < m := by rw [← ha.rows]; exact lt
      obtain ⟨g,hg,hd⟩ := splitBind hd
      have eg := ha.read hk hj hg
      simp only [zeroEq _ eg.1,bind_ok,eg.2,decide_eq_true_eq] at hd
      split at hd
      · obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
      · rename_i nz; simp at hd; subst t; simpa [hk] using nz
    · have e : k.val = m := by have := ha.rows; scalar_tac
      simp at hd; subst t; simp [e]
  · intro k d t hs ih le
    unfold search_loop.body at hs
    split at hs
    case isFalse => simp at hs
    rename_i lt
    have hk : k.val < m := by rw [← ha.rows]; exact lt
    obtain ⟨g,hg,hs⟩ := splitBind hs
    have eg := ha.read hk hj hg
    simp only [zeroEq _ eg.1,bind_ok,eg.2,decide_eq_true_eq] at hs
    split at hs
    case isFalse => simp at hs
    rename_i zero
    obtain ⟨u,hu,hs⟩ := splitBind hs
    simp at hs; subst d
    have next : u.val = k.val+1 := plus hu
    obtain ⟨le',ht⟩ := ih (by omega)
    refine ⟨by omega,?_⟩
    split at ht
    · rename_i ok; simpa [ok] using ht
    · rename_i bad; rw [dite_eq_right bad]
      refine ⟨ht.1,fun r hr => ?_⟩
      by_cases eq : r.val = k.val
      · rw [show r = ⟨_,hk⟩ from Fin.ext eq]; exact zero
      exact ht.2 r (by omega)

theorem updated (ha : Stores a A) {r f c : Usize} {inv : Gaussian} {run : Exec}
    (hr : r.val < m) (hf : f.val < m) (hc : c.val < n)
    (hi : Entry inv (A ⟨_,hf⟩ ⟨_,hc⟩)⁻¹)
    (h : build Pivot.Insts.Cedar_checkingCoreMatrixGrid ⟨r,c,f,inv⟩ a a a.rows a.columns run = ok (.Ok z)) :
    Stores z (pivot A ⟨_,hr⟩ ⟨_,hf⟩ ⟨_,hc⟩) := by
  refine buildOk ha.rows ha.cols ?_ h
  intro i j x li lj eq
  simp only [Pivot.Insts.Cedar_checkingCoreMatrixGrid.cell,core.result.Result.Insts.CoreOpsTry.branch] at eq
  obtain ⟨s,hs,eq⟩ := splitBind eq
  have es : (s.val < m) ∧ (s.val = if i.val = f.val then r.val else i.val) := by
    split at hs <;> simp at hs <;> subst s <;> split <;> scalar_tac
  obtain ⟨g,hg,eq⟩ := splitBind eq
  obtain ⟨v,hv,eq⟩ := passed eq (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  have eg := ha.read hf lj hg
  obtain ⟨nv,ev⟩ := mulOk eg.1 hi.1 run hv
  rw [eg.2,hi.2] at ev
  simp only [bind_ok] at eq
  simp only [pivot,Matrix.of_apply,Fin.ext_iff]
  split at eq
  · rename_i e; simp at eq; rw [ite_eq_left (congrArg UScalar.val e),← eq]; exact ⟨nv,ev⟩
  rename_i ne
  rw [ite_eq_right (show i.val ≠ r.val by scalar_tac)]
  obtain ⟨d,hd,eq⟩ := splitBind eq
  obtain ⟨t,ht,eq⟩ := passed eq (by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
  have ed := ha.read es.1 hc hd
  obtain ⟨nt,et⟩ := mulOk ed.1 nv run ht
  simp only [bind_ok] at eq
  obtain ⟨y,hy,eq⟩ := splitBind eq
  obtain ⟨u,hu,eq⟩ := splitBind eq
  have ey := ha.read es.1 lj hy
  have eu := negEntry (v := denote d * denote v) ⟨nt,et⟩ hu
  obtain ⟨nx,ex⟩ := addOk ey.1 eu.1 run eq
  have src : (⟨s.val,es.1⟩ : Fin m) = if i.val = f.val then ⟨_,hr⟩ else ⟨_,li⟩ := by
    apply Fin.ext; exact es.2.trans (by split <;> rfl)
  exact ⟨nx,by rw [ex,ey.2,eu.2,ed.2,ev,src]⟩
