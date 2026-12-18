module
import all Aeneas.Std.Scalar.EqOrd
public import Verin.Verified.Poly.Bounds
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials.univariate.integer
open verin_arithmetic.integer
namespace Verin.Verified.Poly

theorem max_size (x y : Usize) : (core.cmp.impls.OrdUsize.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdUsize.max; split <;> scalar_tac

theorem zZip (a b : Buf Z) (n m : Nat) (ha : Fits (ZB n) a.val) (hb : Fits (ZB m) b.val)
    (cap : workspace (n+m+1)) (sub : Bool) :
    (if sub then arithmetic.subtract_coefficients a b else arithmetic.add_coefficients a b)
      ⦃ v => Fits valid v.val ∧ dense value v.val =
        if sub then dense value a.val - dense value b.val else dense value a.val + dense value b.val ⦄ := by
  let p := if sub then dense value a.val - dense value b.val else dense value a.val + dense value b.val
  let op := if sub then verin_arithmetic.integer.arithmetic.Integer.subtract else verin_arithmetic.integer.arithmetic.Integer.add
  let tail := if sub then Integer.negate else Integer.Insts.CoreCloneClone.clone
  let l := core.cmp.impls.OrdUsize.max a.len b.len
  have len : l.val = max a.val.length b.val.length := max_size _ _
  let single := fun i : Usize => if i < a.len then do
      let x ← Slice.index_usize a i
      Integer.Insts.CoreCloneClone.clone x
    else do
      let y ← Slice.index_usize b i
      tail y
  let entry := fun i : Usize => if i < a.len then
      if i < b.len then do
        let x ← Slice.index_usize a i
        let y ← Slice.index_usize b i
        op x y
      else single i
    else single i
  have digit (i : Usize) (hi : i.val < l.val) : entry i ⦃ x => valid x ∧ value x = p.coeff i.val ⦄ := by
    unfold entry single
    split
    · rename_i left
      have ia : i.val < a.val.length := by scalar_tac
      split
      · have ib : i.val < b.val.length := by scalar_tac
        step as ⟨x,hx⟩; step as ⟨y,hy⟩
        subst x y
        cases sub
        · apply spec_mono (zPlus (ha _ ia) (hb _ ib) cap)
          rintro z ⟨hz,e⟩; exact ⟨hz.1,by simp [p,e,inside _ _ _ ia,inside _ _ _ ib]⟩
        · apply spec_mono (zMinus (ha _ ia) (hb _ ib) cap)
          rintro z ⟨hz,e⟩; exact ⟨hz.1,by simp [p,e,inside _ _ _ ia,inside _ _ _ ib]⟩
      · have ib : b.val.length ≤ i.val := by scalar_tac
        simp [integer_clone]
        step as ⟨x,hx⟩; subst x
        exact ⟨(ha _ ia).1,by cases sub <;> simp [p,inside _ _ _ ia,outside _ _ _ ib]⟩
    · have ia : a.val.length ≤ i.val := by scalar_tac
      have ib : i.val < b.val.length := by omega
      step as ⟨y,hy⟩; subst y
      cases sub
      · simp [tail,integer_clone,(hb _ ib).1,p,outside _ _ _ ia,inside _ _ _ ib]
      · simpa [tail,p,outside _ _ _ ia,inside _ _ _ ib] using negate_spec _ (hb _ ib).1
  suffices loop (fun (v,i) => (do
      if i < l then
        let x ← entry i
        let w ← alloc.vec.Vec.push v x
        let j ← i + 1#usize
        ok (.cont (w,j))
      else ok (.done v))) (alloc.vec.Vec.with_capacity Z l,0#usize)
      ⦃ v => Fits valid v.val ∧ dense value v.val = p ⦄ by
    cases sub <;> simp [arithmetic.add_coefficients,arithmetic.subtract_coefficients,lift] <;> exact this
  apply loop.spec_decr_nat (fun (_,i) => l.val-i.val) (fun (v,i) => i.val ≤ l.val ∧ Builds valid value p v.val i.val)
  · rintro ⟨v,i⟩ ⟨le,built⟩
    have := built.size
    dsimp only; split
    · have lt : i.val < l.val := by scalar_tac
      apply spec_bind (digit i lt)
      rintro x ⟨hx,e⟩
      step as ⟨w,hw⟩; step as ⟨j,hj⟩
      exact ⟨by omega,by rw [hw,hj]; exact built.push hx e,by omega⟩
    · have eq : i.val = l.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨built.2.1,built.finish (by intro k hk; cases sub <;> simp [p,
        outside value a.val k (by omega),outside value b.val k (by omega)])⟩
  · exact ⟨Nat.zero_le _,start _ _ _⟩


theorem zAdd (x y : ZP) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val)
    (hy : Fits (ZB m) y.coefficients.val) (cap : workspace (n+m+1)) :
    arithmetic.IntegerPolynomial.add x y ⦃ zRep (zVal x + zVal y) ⦄ := by
  have h := zZip x.coefficients.deref y.coefficients.deref n m
    (by simpa [alloc.vec.Vec.deref] using hx) (by simpa [alloc.vec.Vec.deref] using hy) cap false
  simp [alloc.vec.Vec.deref] at h
  unfold arithmetic.IntegerPolynomial.add; dsimp only
  apply spec_bind h
  rintro v ⟨hv,e⟩; simpa only [e,zVal] using zNew v hv

theorem zSubtract (x y : ZP) {n m : Nat} (hx : Fits (ZB n) x.coefficients.val)
    (hy : Fits (ZB m) y.coefficients.val) (cap : workspace (n+m+1)) :
    arithmetic.IntegerPolynomial.subtract x y ⦃ zRep (zVal x - zVal y) ⦄ := by
  have h := zZip x.coefficients.deref y.coefficients.deref n m
    (by simpa [alloc.vec.Vec.deref] using hx) (by simpa [alloc.vec.Vec.deref] using hy) cap true
  simp [alloc.vec.Vec.deref] at h
  unfold arithmetic.IntegerPolynomial.subtract; dsimp only
  apply spec_bind h
  rintro v ⟨hv,e⟩; simpa only [e,zVal] using zNew v hv

end Verin.Verified.Poly
