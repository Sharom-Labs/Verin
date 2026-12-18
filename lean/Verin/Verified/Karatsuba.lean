module
public import Verin.Verified.Pieces
@[expose] public section
open Aeneas Std Result WP verin_arithmetic magnitude.multiplication
namespace Verin.Verified

theorem recurse_pair {run : Run} {n : Nat} (ih : Smaller run n) (v w : Words)
    (lt : v.val.length + w.val.length < n) :
    multiply v.deref w.deref run ⦃ r => ∃ z, r = .Ok z ∧ normalized z.val ∧
      mag z.val = mag v.val * mag w.val ∧ z.val.length < n ⦄ := by
  apply spec_mono (recurse ih v w.deref (by simpa [alloc.vec.Vec.deref] using lt))
  rintro _ ⟨z,rfl,hn,e⟩
  simp [alloc.vec.Vec.deref] at e
  exact ⟨z,rfl,hn,e,Nat.lt_of_le_of_lt (length_bound hn (by rw [e]; exact product_bound _ _)) lt⟩

theorem sum_pair (a b : Words) (ha : a.val.length < Usize.max) (hb : b.val.length < Usize.max) :
    magnitude.addition.add a.deref b.deref ⦃ v =>
      v.val.length ≤ max a.val.length b.val.length + 1 ∧ mag v.val = mag a.val + mag b.val ⦄ := by
  simpa [alloc.vec.Vec.deref] using add_size a.deref b.deref
    (by simpa [alloc.vec.Vec.deref] using ha) (by simpa [alloc.vec.Vec.deref] using hb)

theorem diff_pair (a b : Words) (hb : normalized b.val) (le : mag b.val ≤ mag a.val)
    (room : a.val.length < Usize.max) : magnitude.addition.subtract a.deref b.deref
    ⦃ v => normalized v.val ∧ mag v.val + mag b.val = mag a.val ∧ v.val.length < Usize.max ⦄ := by
  apply spec_mono (sub_normal a.deref b.deref (by simpa [alloc.vec.Vec.deref] using hb)
    (by simpa [alloc.vec.Vec.deref] using le) (by simpa [alloc.vec.Vec.deref] using room))
  rintro v ⟨hn,e⟩
  simp [alloc.vec.Vec.deref] at e
  have bound := mag_bound a.val
  exact ⟨hn,e,Nat.lt_of_le_of_lt (length_bound hn (show mag v.val < weight a.val.length by omega)) room⟩

/-- The two subtractions are exact in Nat. All intermediate accumulated
    sums are bounded by the true product, including when a half is empty. -/
theorem karatsuba_spec (a b : View) (run : Run) (hr : ready run)
    (order : b.val.length ≤ a.val.length) (large : 32 ≤ b.val.length)
    (balanced : a.val.length < 2*b.val.length) (fit : a.val.length + b.val.length < Usize.max)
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

end Verin.Verified
