module
public import Verin.Verified.Dispatch
/-! The magnitude product under the non-strict bound `a + b ≤ Usize.max`:
    the recursion's strict bound is only needed below the top call. -/
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

theorem piecesLe (a b : View) (run : Run) (hr : ready run) (short : b.val.length < a.val.length)
    (pos : 0 < b.val.length) (fit : a.val.length + b.val.length ≤ Usize.max)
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
    exact piecesLe a b run hr short pos fit ih z j (lz.trans len) (ez.trans sum)
termination_by a.val.length - i.val
decreasing_by omega

theorem unbalancedLe (a b : View) (run : Run) (hr : ready run) (short : b.val.length < a.val.length)
    (pos : 0 < b.val.length) (fit : a.val.length + b.val.length ≤ Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) : unbalanced a b run ⦃ product a b ⦄ := by
  rw [unbalanced.eq_1]
  step as ⟨n,hn⟩
  apply spec_bind (zeroed n)
  rintro v ⟨lv,ev⟩
  apply spec_bind (piecesLe a b run hr short pos fit ih v 0#usize (by scalar_tac) (by simp [ev,low]))
  rintro ⟨r,w⟩ ⟨h,e⟩
  simp only at h e
  subst r
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (trim_all w)
  rintro z ⟨hz,ez⟩
  simp only [spec_ok]; exact ⟨z,rfl,hz,ez.trans e⟩

/-- The two subtractions are exact in Nat. All intermediate accumulated
    sums are bounded by the true product, including when a half is empty. -/
theorem karatsubaLe (a b : View) (run : Run) (hr : ready run)
    (order : b.val.length ≤ a.val.length) (large : 32 ≤ b.val.length)
    (balanced : a.val.length < 2*b.val.length) (fit : a.val.length + b.val.length ≤ Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) : karatsuba a b run ⦃ product a b ⦄ := by
  rw [karatsuba.eq_1]
  unfold ready at hr
  simp [hr,core.result.Result.Insts.CoreOpsTry.branch]
  step as ⟨m,hm⟩
  have half : m.val = a.val.length / 2 := by scalar_tac
  apply spec_bind (copy_spec a 0#usize m (by scalar_tac) (by omega))
  rintro x ⟨_,lx,ex⟩
  apply spec_bind (copy_spec a m a.len (by scalar_tac) (by scalar_tac))
  rintro y ⟨_,ly,ey⟩
  apply spec_bind (copy_spec b 0#usize m (by scalar_tac) (by omega))
  rintro z ⟨_,lz,ez⟩
  apply spec_bind (copy_spec b m b.len (by scalar_tac) (by scalar_tac))
  rintro w ⟨_,lw,ew⟩
  simp [low,weight] at lx ex lz ez
  simp at ly lw ey ew
  apply spec_bind (recurse_pair ih x z (by omega))
  rintro _ ⟨lo,rfl,nlo,elo,_⟩
  simp
  apply spec_bind (recurse_pair ih y w (by omega))
  rintro _ ⟨hi,rfl,nhi,ehi,_⟩
  simp
  apply spec_bind (sum_pair x y (by omega) (by omega))
  rintro u ⟨lu,eu⟩
  apply spec_bind (sum_pair z w (by omega) (by omega))
  rintro v ⟨lv,ev⟩
  apply spec_bind (recurse_pair ih u v (by omega))
  rintro _ ⟨full,rfl,_,ef,lf⟩
  simp
  have cross : mag full.val = mag lo.val + mag hi.val + (mag x.val * mag w.val + mag y.val * mag z.val) := by
    rw [ef,elo,ehi,eu,ev]; ring
  apply spec_bind (diff_pair full lo nlo (by omega) (by omega))
  rintro t ⟨_,et,lt⟩
  apply spec_bind (diff_pair t hi nhi (by omega) lt)
  rintro mid ⟨nm,em,_⟩
  have middle : mag mid.val = mag x.val * mag w.val + mag y.val * mag z.val := by omega
  have total : mag lo.val + mag mid.val * weight m.val + mag hi.val * weight (2*m.val) =
      mag a.val * mag b.val := by
    change _ = mag a.val at ey
    change _ = mag b.val at ew
    rw [← ey,← ew,← ex,← ez,middle,elo,ehi,two_mul,weight_add]; ring
  have bound := product_bound a.val b.val
  step as ⟨n,hn⟩
  have size : n.val = a.val.length + b.val.length := by scalar_tac
  apply spec_bind (zeroed n)
  rintro r ⟨lr,er⟩
  have one : weight (0#usize).val = 1 := rfl
  apply spec_bind (accumulate_vec r lo 0#usize nlo (by scalar_tac) (by rw [one,Nat.mul_one,lr,size]; omega))
  rintro s ⟨ls,es⟩
  rw [one,Nat.mul_one,er,Nat.zero_add] at es
  apply spec_bind (accumulate_vec s mid m nm (by omega) (by rw [ls,lr,size]; omega))
  rintro p ⟨lp,ep⟩
  step as ⟨j,hj⟩
  have twice : j.val = 2*m.val := by scalar_tac
  apply spec_bind (accumulate_vec p hi j nhi (by omega) (by rw [lp,ls,lr,size,twice]; omega))
  rintro q ⟨_,eq⟩
  apply spec_bind (trim_all q)
  rintro out ⟨no,eo⟩
  simp only [spec_ok]
  exact ⟨out,rfl,no,by rw [eo,eq,ep,es,twice,total]⟩

theorem orderedLe (a b : View) (run : Run) (hr : ready run)
    (pos : 0 < b.val.length) (order : b.val.length ≤ a.val.length)
    (fit : a.val.length + b.val.length ≤ Usize.max)
    (ih : Smaller run (a.val.length+b.val.length)) :
    (if b.len = 1#usize then do
       let x ← b.index_usize 0#usize
       let u ← multiply_limb a x
       ok (core.result.Result.Ok u)
     else if b.len < KARATSUBA_THRESHOLD then schoolbook a b run
     else do
       let twice ← 2#usize * b.len
       if twice ≤ a.len then unbalanced a b run else karatsuba a b run)
       ⦃ product a b ⦄ := by
  split
  · have one : b.val.length = 1 := by scalar_tac
    step as ⟨x,hx⟩
    apply spec_bind (limb_spec a x (by omega))
    rintro w ⟨hn,e⟩
    simp only [spec_ok]
    exact ⟨w,rfl,hn,by rw [e,mag_one one,hx]⟩
  · unfold KARATSUBA_THRESHOLD
    split
    · exact schoolbook_spec a b run hr (by omega) (by omega)
    · have large : 32 ≤ b.val.length := by scalar_tac
      step as ⟨d,hd⟩
      split
      · exact unbalancedLe a b run hr (by scalar_tac) pos fit ih
      · exact karatsubaLe a b run hr order large (by scalar_tac) fit ih

/-- Strong induction by total limb count. Neither the inputs nor intermediate
    sums need be normalized: the result always is. -/
theorem multiplyWordsLe (a b : View) (run : Run) (hr : ready run)
    (fit : a.val.length + b.val.length ≤ Usize.max) : multiply a b run ⦃ product a b ⦄ := by
  have ih : Smaller run (a.val.length+b.val.length) := by
    intro x y lt
    exact multiply_words x y run hr (by omega)
  rw [multiply.eq_1]
  by_cases az : a.val.length = 0
  · simp [core.slice.Slice.is_empty,az,product,normalized,mag,low]
  by_cases bz : b.val.length = 0
  · simp [core.slice.Slice.is_empty,az,bz,product,normalized,mag,low]
  simp [core.slice.Slice.is_empty,az,bz]
  split
  · simpa using orderedLe a b run hr (by omega) (by scalar_tac) fit ih
  · have swap : product b a = product a b := by
      funext r; simp [product,Nat.mul_comm (mag b.val)]
    rw [Nat.add_comm] at ih
    simpa [swap] using orderedLe b a run hr (by omega) (by scalar_tac) (by omega) ih

end Verin.Verified
