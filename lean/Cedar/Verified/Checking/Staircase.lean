module
public import Cedar.Verified.Checking.Elimination

/-! For each nonzero entry every earlier row has a nonzero entry strictly
    to its left. In particular a zero row cannot precede a nonzero row. -/
@[expose] public section
open Aeneas Std Result WP cedar_arithmetic
open cedar_checking.core.gaussian cedar_checking.core.matrix
namespace Cedar.Verified.Checking.Dense
open Poly (Exec)
open Returned
variable {m n l : ℕ} {a b z : PointMatrix} {A : Mat m n} {B : Mat n l}

private theorem leadOk (ha : Stores a A) {i j : Usize} (hi : i.val < m)
    (h : PointMatrix.lead a i = ok j) :
    (∀ c : Fin n, A ⟨_,hi⟩ c ≠ 0 → j.val ≤ c.val) ∧
    (∀ hj : j.val < n, A ⟨_,hi⟩ ⟨_,hj⟩ ≠ 0) := by
  unfold PointMatrix.lead PointMatrix.lead_loop at h
  refine loopOk (PointMatrix.lead_loop.body a i)
    (fun k t => (∀ c : Fin n, k.val ≤ c.val → A ⟨_,hi⟩ c ≠ 0 → t.val ≤ c.val) ∧
      (∀ ht : t.val < n, A ⟨_,hi⟩ ⟨_,ht⟩ ≠ 0)) ?_ ?_ _ _ h |>.imp_left ?_
  · intro k t hd
    unfold PointMatrix.lead_loop.body at hd
    split at hd
    · rename_i lt
      have hk : k.val < n := by rw [← ha.cols]; exact lt
      obtain ⟨x,hx,hd⟩ := splitBind hd
      have ex := ha.read hi hk hx
      simp only [zeroEq _ ex.1,ex.2,bind_ok,decide_eq_true_eq] at hd
      split at hd
      · obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
      · rename_i nz; simp at hd; subst t; exact ⟨fun _ e _ => e,fun _ => nz⟩
    · simp at hd; subst t
      exact ⟨fun _ e _ => e,fun ht => by have := ha.cols; scalar_tac⟩
  · intro k u t hs ih
    unfold PointMatrix.lead_loop.body at hs
    split at hs
    case isFalse => simp at hs
    rename_i lt
    have hk : k.val < n := by rw [← ha.cols]; exact lt
    obtain ⟨x,hx,hs⟩ := splitBind hs
    have ex := ha.read hi hk hx
    simp only [zeroEq _ ex.1,ex.2,bind_ok,decide_eq_true_eq] at hs
    split at hs
    case isFalse => simp at hs
    rename_i z
    obtain ⟨w,hw,hs⟩ := splitBind hs
    simp at hs; subst u
    refine ⟨fun c le nz => ih.1 c ?_ nz,ih.2⟩
    have ne : c.val ≠ k.val := fun e => nz (by rw [show c = ⟨_,hk⟩ from Fin.ext e]; exact z)
    have next : w.val = k.val+1 := plus hw
    omega
  · exact fun all c => all c (by simp)

def Staircase (A : Mat m n) (start minimum : ℕ) :=
  ∀ (i : Fin m) (c : Fin n), start ≤ i.val → A i c ≠ 0 → minimum ≤ c.val ∧
    ∀ r : Fin m, start ≤ r.val → r.val < i.val → ∃ j : Fin n, j.val < c.val ∧ A r j ≠ 0

theorem echelon (ha : Stores a A) (h : PointMatrix.is_echelon a = ok true) : Staircase A 0 0 := by
  unfold PointMatrix.is_echelon at h
  obtain ⟨⟨u,v⟩,hl,h⟩ := splitBind h
  simp at h
  unfold PointMatrix.is_echelon_loop at hl
  refine loopOk (fun s : Usize × Usize => PointMatrix.is_echelon_loop.body a s.1 s.2)
    (fun s t => t.2 = t.1 → Staircase A s.1.val s.2.val) ?_ ?_ _ _ hl h
  · rintro ⟨i,d⟩ t hd e
    simp only [PointMatrix.is_echelon_loop.body] at hd
    split at hd
    · rename_i lt; obtain ⟨_,_,hd⟩ := splitBind hd
      split at hd
      · simp at hd; subst t; exact (lt.ne e).elim
      · obtain ⟨_,_,hd⟩ := splitBind hd; obtain ⟨_,_,hd⟩ := splitBind hd; simp at hd
    · intro r c le; dsimp at le; have := ha.rows; scalar_tac
  · rintro ⟨i,d⟩ t w hs ih e
    simp only [PointMatrix.is_echelon_loop.body] at hs
    split at hs
    case isFalse => simp at hs
    rename_i lt
    have hi : i.val < m := by rw [← ha.rows]; exact lt
    obtain ⟨j,hj,hs⟩ := splitBind hs
    have lead := leadOk ha hi hj
    split at hs
    case isTrue => simp at hs
    rename_i ge
    have lb : d.val ≤ j.val := by scalar_tac
    obtain ⟨b,hb,hs⟩ := splitBind hs
    obtain ⟨k,hk,hs⟩ := splitBind hs
    simp at hs; subst t
    have step : k.val = i.val+1 := plus hk
    intro r c le nz; dsimp only at le ⊢
    by_cases eq : r.val = i.val
    · rw [show r = ⟨_,hi⟩ from Fin.ext eq] at nz
      exact ⟨lb.trans (lead.1 c nz),fun _ _ _ => by omega⟩
    obtain ⟨later,prev⟩ := ih e r c (by dsimp; omega) nz
    dsimp only at later prev
    have smaller : j.val < c.val := by
      split at hb
      · simp at hb; subst b; have := ha.cols; scalar_tac
      · have next : b.val = j.val+1 := plus hb; omega
    refine ⟨lb.trans smaller.le,fun q lq uq => ?_⟩
    by_cases e' : q.val = i.val
    · rw [show q = ⟨_,hi⟩ from Fin.ext e']; exact ⟨⟨_,smaller.trans c.isLt⟩,smaller,lead.2 _⟩
    exact prev q (by omega) uq
