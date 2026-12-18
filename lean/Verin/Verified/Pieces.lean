module
public import Verin.Verified.Accumulate
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

/-- Induction interface shared by Karatsuba and the unbalanced case. -/
def Smaller (run : Run) (n : Nat) := ∀ a b : View, a.val.length + b.val.length < n →
  multiply a b run ⦃ product a b ⦄

theorem recurse {run : Run} {n : Nat} (ih : Smaller run n) (v : Words) (b : View)
    (lt : v.val.length + b.val.length < n) :
    multiply v.deref b run ⦃ r => ∃ w, r = .Ok w ∧ normalized w.val ∧
      mag w.val = mag v.val * mag b.val ⦄ := by
  have h := ih v.deref b (by simpa [alloc.vec.Vec.deref] using lt)
  unfold product at h
  simpa [alloc.vec.Vec.deref] using h

theorem accumulate_vec (v w : Words) (s : Usize) (hn : normalized w.val)
    (hs : s.val ≤ v.val.length) (fit : mag v.val + mag w.val * weight s.val < weight v.val.length) :
    add_into v w.deref s ⦃ u => u.val.length = v.val.length ∧
      mag u.val = mag v.val + mag w.val * weight s.val ⦄ := by
  simpa [alloc.vec.Vec.deref] using accumulate v w.deref s
    (by simpa [alloc.vec.Vec.deref] using hn) hs (by simpa [alloc.vec.Vec.deref] using fit)

theorem pieces (a b : View) (run : Run) (hr : ready run) (short : b.val.length < a.val.length)
    (pos : 0 < b.val.length) (fit : a.val.length + b.val.length < Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) (v : Words) (i : Usize)
    (len : v.val.length = a.val.length + b.val.length)
    (e : mag v.val = low a.val i.val * mag b.val) :
    add_pieces_from a b run v i ⦃ p => p.1 = .Ok () ∧ mag p.2.val = mag a.val * mag b.val ⦄ := by
  rw [add_pieces_from.eq_1]
  dsimp only
  split
  · simp [e,low_extra _ _ (show a.val.length ≤ i.val by scalar_tac)]
  · have lt : i.val < a.val.length := by scalar_tac
    unfold ready at hr
    simp [hr,core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨k,hk⟩
    have clamp : (if k > a.len then ok a.len else ok k) ⦃ j =>
        j.val = min a.val.length (i.val+b.val.length) ⦄ := by split <;> simp <;> scalar_tac
    apply spec_bind clamp
    intro j hj
    apply spec_bind (copy_spec a i j (by omega) (by omega))
    rintro u ⟨_,lu,eu⟩
    apply spec_bind (recurse ih u b (by omega))
    rintro _ ⟨w,rfl,hn,ew⟩
    simp
    have sum : mag v.val + mag w.val * weight i.val = low a.val j.val * mag b.val := by
      rw [e,ew,← eu]; ring
    have bound := product_bound a.val b.val
    have sub := Nat.mul_le_mul_right (mag b.val) (low_le a.val j.val)
    apply spec_bind (accumulate_vec v w i hn (by omega) (by rw [sum,len]; omega))
    rintro z ⟨lz,ez⟩
    exact pieces a b run hr short pos fit ih z j (lz.trans len) (ez.trans sum)
termination_by a.val.length - i.val
decreasing_by omega

theorem zeroed (n : Usize) : magnitude.zeroed n ⦃ v => v.val.length = n.val ∧ mag v.val = 0 ⦄ := by
  unfold magnitude.zeroed
  apply spec_mono (alloc.vec.from_elem_global_spec _ _ _ rfl)
  rintro v ⟨hv,hl⟩; exact ⟨hl,by rw [hv,zero_mag]⟩

theorem unbalanced_spec (a b : View) (run : Run) (hr : ready run) (short : b.val.length < a.val.length)
    (pos : 0 < b.val.length) (fit : a.val.length + b.val.length < Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) : unbalanced a b run ⦃ product a b ⦄ := by
  rw [unbalanced.eq_1]
  step as ⟨n,hn⟩
  apply spec_bind (zeroed n)
  rintro v ⟨lv,ev⟩
  apply spec_bind (pieces a b run hr short pos fit ih v 0#usize (by scalar_tac) (by simp [ev,low]))
  rintro ⟨r,w⟩ ⟨h,e⟩
  simp only at h e
  subst r
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (trim_all w)
  rintro z ⟨hz,ez⟩
  simp only [spec_ok]; exact ⟨z,rfl,hz,ez.trans e⟩

end Verin.Verified
