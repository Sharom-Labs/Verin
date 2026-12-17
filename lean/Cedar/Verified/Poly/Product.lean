module
import all Aeneas.Std.Scalar.EqOrd
public import Cedar.Verified.Poly.Row
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate
namespace Cedar.Verified.Poly

def rowCost (n m i : Nat) := 1+i*(n+m+1)

theorem rowNext (n m i : Nat) : rowCost n m (i+1) = rowCost n m i+(n+m)+1 := by unfold rowCost; ring

theorem rowMono (n m : Nat) {i j : Nat} (h : i ≤ j) : rowCost n m i ≤ rowCost n m j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem zProduct (a b : Buf Z) {n m : Nat} (ha : Fits (ZB n) a.val) (hb : Fits (ZB m) b.val)
    (cap : workspace (rowCost n m a.val.length)) (sz : a.val.length+b.val.length+4096 ≤ Usize.max)
    (run : Exec) (hr : ready (some run)) : integer.arithmetic.multiply_coefficients a b run
    ⦃ success (fun v => Fits valid v.val ∧ trimmed value v.val ∧ dense value v.val = dense value a.val * dense value b.val) ⦄ := by
  have check : cedar_arithmetic.cedar_execution.run.Run.check run = ok (.Ok ()) := hr
  have zero : value z0 = 0 := by rfl
  have nil : ZB 1 z0 := zNil _
  have cl : cedar_arithmetic.integer.Integer.Insts.CoreCloneClone.clone z0 = ok z0 := integer_clone _
  simp [integer.arithmetic.multiply_coefficients,core.slice.Slice.is_empty,check,core.result.Result.Insts.CoreOpsTry.branch,
    cedar_arithmetic.integer.Integer.ZERO,cedar_arithmetic.integer.Integer.small]
  split
  · rename_i h; simp [success,Fits,trimmed,h,dense,part]
  split
  · rename_i h; simp [success,Fits,trimmed,h,dense,part]
  rename_i na nb; have pa := List.length_pos_iff.mpr na; step as ⟨l,hl⟩; step as ⟨d,hd⟩; simp at hl
  apply spec_bind (alloc.vec.from_elem_spec _ _ d cl)
  rintro v ⟨hv,_⟩
  unfold integer.arithmetic.multiply_coefficients_loop
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length-i.val) (fun (w,c,i) =>
    i.val ≤ a.val.length ∧ c.val < 4096 ∧ w.val.length = d.val ∧ Fits (ZB (rowCost n m i.val)) w.val ∧
    dense value w.val = part value a.val i.val * dense value b.val)
  · rintro ⟨w,c,i⟩ ⟨le,small,len,h,e⟩
    simp only [integer.arithmetic.multiply_coefficients_loop.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      have cost := rowNext n m i.val
      step as ⟨x,hx⟩; subst x
      simp [zero_eq _ (ha _ lt).1,lift,alloc.vec.Vec.deref_mut]
      split
      · rename_i eq
        step as ⟨j,hj⟩
        rw [hj,cost]
        exact ⟨by omega,small,len,h.mono (fun _ h => zGrow h (by omega)),by simp [part,atD,lt,eq,e],by omega⟩
      · apply spec_bind (zRow w.slice i _ b run hr h (ha _ lt) hb (cap.down (by rw [← cost]; exact rowMono _ _ lt)) (by change _ ≤ w.val.length; omega))
        rintro ⟨_,s⟩ ⟨rfl,ls,hs,es⟩
        change s.val.length = w.val.length at ls
        change dense value s.val = dense value w.val + _ at es
        simp [core.result.Result.Insts.CoreOpsTry.branch,integer.arithmetic.PRODUCTS_PER_CHECK,check]
        step as ⟨c',hc⟩
        split <;> step as ⟨j,hj⟩
        all_goals
          rw [hj,cost]
          refine ⟨by omega,by scalar_tac,ls.trans len,hs,?_,by omega⟩
          change dense value s.val = _
          rw [es,e,part,add_mul]; simp [atD,lt]
    · have eq : i.val = a.val.length := by scalar_tac
      apply spec_bind (zscan_vec w (zFits h))
      intro l' cut
      apply spec_bind (shrink value valid _ z0 cl w (zFits h) l' cut)
      rintro u ⟨hu,t,eu⟩
      simp only [spec_ok]; exact ⟨u,rfl,hu,t,by rw [eu,e,eq]; rfl⟩
  · dsimp only; rw [hv]; exact ⟨Nat.zero_le _,by decide,by simp,by intro i hi; rw [List.getElem_replicate]; simpa [rowCost] using nil,
      by simp [dense_zero _ _ zero,part]⟩

theorem qProduct (a b : Buf Q) {n m : Nat} (ha : Fits (QB n) a.val) (hb : Fits (QB m) b.val)
    (cap : workspace (rowCost n m a.val.length)) (sz : a.val.length+b.val.length+1024 ≤ Usize.max)
    (run : Exec) (hr : ready (some run)) : rational.arithmetic.multiply_coefficients a b run
    ⦃ success (fun v => Fits Normal v.val ∧ trimmed ratValue v.val ∧ dense ratValue v.val = dense ratValue a.val * dense ratValue b.val) ⦄ := by
  have check : cedar_arithmetic.cedar_execution.run.Run.check run = ok (.Ok ()) := hr
  have zero : ratValue q0 = 0 := zero_normal.2
  have nil : QB 1 q0 := qNil (by decide)
  have cl : cedar_arithmetic.rational.Rational.Insts.CoreCloneClone.clone q0 = ok q0 := qclone _
  simp [rational.arithmetic.multiply_coefficients,core.slice.Slice.is_empty,check,core.result.Result.Insts.CoreOpsTry.branch,
    rat_zero]
  split
  · rename_i h; simp [success,Fits,trimmed,h,dense,part]
  split
  · rename_i h; simp [success,Fits,trimmed,h,dense,part]
  rename_i na nb; have pa := List.length_pos_iff.mpr na; step as ⟨l,hl⟩; step as ⟨d,hd⟩; simp at hl
  apply spec_bind (alloc.vec.from_elem_spec _ _ d cl)
  rintro v ⟨hv,_⟩
  unfold rational.arithmetic.multiply_coefficients_loop
  apply loop.spec_decr_nat (fun (_,_,i) => a.val.length-i.val) (fun (w,c,i) =>
    i.val ≤ a.val.length ∧ c.val < 1024 ∧ w.val.length = d.val ∧ Fits (QB (rowCost n m i.val)) w.val ∧
    dense ratValue w.val = part ratValue a.val i.val * dense ratValue b.val)
  · rintro ⟨w,c,i⟩ ⟨le,small,len,h,e⟩
    simp only [rational.arithmetic.multiply_coefficients_loop.body]
    split
    · have lt : i.val < a.val.length := by scalar_tac
      have cost := rowNext n m i.val
      step as ⟨x,hx⟩; subst x
      simp [qzero _ (ha _ lt).1,lift,alloc.vec.Vec.deref_mut]
      split
      · rename_i eq
        step as ⟨j,hj⟩
        rw [hj,cost]
        exact ⟨by omega,small,len,h.mono (fun _ h => qGrow h (by omega)),by simp [part,atD,lt,eq,e],by omega⟩
      · apply spec_bind (qRow w.slice i _ b run hr h (ha _ lt) hb (cap.down (by rw [← cost]; exact rowMono _ _ lt)) (by change _ ≤ w.val.length; omega))
        rintro ⟨_,s⟩ ⟨rfl,ls,hs,es⟩
        change s.val.length = w.val.length at ls
        change dense ratValue s.val = dense ratValue w.val + _ at es
        simp [core.result.Result.Insts.CoreOpsTry.branch,rational.arithmetic.PRODUCTS_PER_CHECK,check]
        step as ⟨c',hc⟩
        split <;> step as ⟨j,hj⟩
        all_goals
          rw [hj,cost]
          refine ⟨by omega,by scalar_tac,ls.trans len,hs,?_,by omega⟩
          change dense ratValue s.val = _
          rw [es,e,part,add_mul]; simp [atD,lt]
    · have eq : i.val = a.val.length := by scalar_tac
      apply spec_bind (qscan_vec w (qFits h))
      intro l' cut
      apply spec_bind (shrink ratValue Normal _ q0 cl w (qFits h) l' cut)
      rintro u ⟨hu,t,eu⟩
      simp only [spec_ok]; exact ⟨u,rfl,hu,t,by rw [eu,e,eq]; rfl⟩
  · dsimp only; rw [hv]; exact ⟨Nat.zero_le _,by decide,by simp,by intro i hi; rw [List.getElem_replicate]; simpa [rowCost] using nil,
      by simp [dense_zero _ _ zero,part]⟩

theorem zSchoolbook (x y : ZP) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val)
    (hy : Fits (ZB m) y.coefficients.val) (cap : workspace (rowCost n m x.coefficients.val.length))
    (sz : x.coefficients.val.length+y.coefficients.val.length+4096 ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    integer.arithmetic.IntegerPolynomial.multiply_schoolbook x y run ⦃ success (zRep (zVal x * zVal y)) ⦄ := by
  unfold integer.arithmetic.IntegerPolynomial.multiply_schoolbook; dsimp only
  apply spec_bind (zProduct x.coefficients.deref y.coefficients.deref (n := n) (m := m) (by simpa [alloc.vec.Vec.deref] using hx) (by simpa [alloc.vec.Vec.deref] using hy) (by simpa [alloc.vec.Vec.deref] using cap) (by simpa [alloc.vec.Vec.deref] using sz) run hr)
  rintro _ ⟨v,rfl,h,_,e⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (zNew v h); intro z hz; simp only [spec_ok]; exact ⟨z,rfl,by rw [e] at hz; simpa [alloc.vec.Vec.deref,zVal,qVal] using hz⟩

theorem qMultiply (x y : QP) {n m : Nat} (hx : Fits (QB n) x.coefficients.val)
    (hy : Fits (QB m) y.coefficients.val) (cap : workspace (rowCost n m x.coefficients.val.length))
    (sz : x.coefficients.val.length+y.coefficients.val.length+1024 ≤ Usize.max) (run : Exec) (hr : ready (some run)) :
    rational.arithmetic.RationalPolynomial.multiply x y run ⦃ success (qRep (qVal x * qVal y)) ⦄ := by
  unfold rational.arithmetic.RationalPolynomial.multiply; dsimp only
  apply spec_bind (qProduct x.coefficients.deref y.coefficients.deref (n := n) (m := m) (by simpa [alloc.vec.Vec.deref] using hx) (by simpa [alloc.vec.Vec.deref] using hy) (by simpa [alloc.vec.Vec.deref] using cap) (by simpa [alloc.vec.Vec.deref] using sz) run hr)
  rintro _ ⟨v,rfl,h,t,e⟩
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  apply spec_bind (qRaw v h t); intro z hz; simp only [spec_ok]; exact ⟨z,rfl,by rw [e] at hz; simpa [alloc.vec.Vec.deref,zVal,qVal] using hz⟩

theorem min_size (x y : Usize) : (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdUsize.min; split <;> scalar_tac

theorem zMultiply (x y : ZP) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val)
    (hy : Fits (ZB m) y.coefficients.val) (cap : workspace (rowCost n m x.coefficients.val.length))
    (sz : x.coefficients.val.length+y.coefficients.val.length+4096 ≤ Usize.max) (run : Exec) (hr : ready (some run))
    (short : min x.coefficients.val.length y.coefficients.val.length < 16) :
    integer.arithmetic.IntegerPolynomial.multiply x y run ⦃ success (zRep (zVal x * zVal y)) ⦄ := by
  simp [integer.arithmetic.IntegerPolynomial.multiply,lift,integer.arithmetic.KRONECKER_THRESHOLD,
    Nat.not_le.mpr short]
  exact zSchoolbook x y hx hy cap sz run hr

end Cedar.Verified.Poly
