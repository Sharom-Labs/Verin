module
public import Verin.Verified.Poly.Residue
@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials univariate.modular verin_number_theory.modular
namespace Verin.Verified.Poly

theorem mAdd (x y : MP) (m : M) (pos : 0 < modulus m) (ex : x.modulus = m) (ey : y.modulus = m)
    (hx : Fits (reduced m) x.coefficients.val) (hy : Fits (reduced m) y.coefficients.val) :
    arithmetic.ModularPolynomial.add x y ⦃ success (mRep m (mVal m x + mVal m y)) ⦄ := by
  let p := mVal m x + mVal m y
  let l := core.cmp.impls.OrdUsize.max x.coefficients.len y.coefficients.len
  have len : l.val = max x.coefficients.val.length y.coefficients.val.length := max_size _ _
  have loopSpec : arithmetic.ModularPolynomial.add_loop x.modulus x.coefficients y.modulus y.coefficients m l
      (alloc.vec.Vec.with_capacity U64 l) 0#usize ⦃ w => Builds (reduced m) (residue m) p w.val l.val ⦄ := by
    unfold arithmetic.ModularPolynomial.add_loop
    apply loop.spec_decr_nat (fun (_,i) => l.val-i.val) (fun (v,i) =>
      i.val ≤ l.val ∧ Builds (reduced m) (residue m) p v.val i.val)
    · rintro ⟨v,i⟩ ⟨le,b⟩
      have := b.size
      simp only [arithmetic.ModularPolynomial.add_loop.body]
      split
      · have lt : i.val < l.val := by scalar_tac
        apply spec_bind (mCoeff m pos x hx i); rintro a ⟨ha,ea⟩
        apply spec_bind (mCoeff m pos y hy i); rintro c ⟨hc,ec⟩
        apply spec_bind (modAdd m a c ha hc); rintro z ⟨hz,ez⟩
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hw,hj]; exact b.push hz (by rw [ez,ea,ec,← coeff_add])
      · have eq : i.val = l.val := by scalar_tac
        simp only [spec_ok]; rwa [eq] at b
    · exact ⟨Nat.zero_le _,start _ _ _⟩
  rw [ex,ey] at loopSpec
  simp [arithmetic.ModularPolynomial.add,arithmetic.ModularPolynomial.check_modulus,
    Modulus.Insts.CoreCmpPartialEqModulus.eq,ex,ey,core.result.Result.Insts.CoreOpsTry.branch,lift]
  apply spec_bind loopSpec
  intro w b
  have e := b.finish (by intro i hi; unfold p mVal; rw [coeff_add,outside _ _ _ (by omega),outside _ _ _ (by omega),add_zero])
  apply spec_bind (mScan m w b.2.1); intro d cut
  apply spec_bind (shrink _ _ core.clone.CloneU64 0#u64 rfl w b.2.1 d cut)
  rintro v ⟨hv,t,ev⟩
  apply spec_bind (mRaw m v hv t); intro z hz
  simp only [spec_ok]; exact ⟨z,rfl,by rw [ev,e] at hz; exact hz⟩

private theorem modSubtract (m : M) (x y : U64) (hx : reduced m x) (hy : reduced m y) :
    Modulus.subtract m x y ⦃ z => reduced m z ∧ residue m z = residue m x - residue m y ⦄ := by
  unfold reduced at hx hy ⊢
  unfold Modulus.subtract
  split
  · have xy : y.val ≤ x.val := by scalar_tac
    step as ⟨z,hz⟩
    refine ⟨by omega,?_⟩
    simp only [residue,hz,Nat.cast_sub xy]
  · have yx : x.val < y.val := by scalar_tac
    step as ⟨a,ha⟩; step as ⟨z,hz⟩
    change a.val = modulus m-y.val at ha
    refine ⟨by omega,?_⟩
    simp only [residue,hz,ha,Nat.cast_add,Nat.cast_sub hy.le,ZMod.natCast_self,zero_sub]
    abel

theorem mSubtract (x y : MP) (m : M) (pos : 0 < modulus m) (ex : x.modulus = m) (ey : y.modulus = m)
    (hx : Fits (reduced m) x.coefficients.val) (hy : Fits (reduced m) y.coefficients.val) :
    arithmetic.ModularPolynomial.subtract x y ⦃ success (mRep m (mVal m x - mVal m y)) ⦄ := by
  let p := mVal m x - mVal m y
  let l := core.cmp.impls.OrdUsize.max x.coefficients.len y.coefficients.len
  have len : l.val = max x.coefficients.val.length y.coefficients.val.length := max_size _ _
  have loopSpec : arithmetic.ModularPolynomial.subtract_loop x.modulus x.coefficients y.modulus y.coefficients m l
      (alloc.vec.Vec.with_capacity U64 l) 0#usize ⦃ w => Builds (reduced m) (residue m) p w.val l.val ⦄ := by
    unfold arithmetic.ModularPolynomial.subtract_loop
    apply loop.spec_decr_nat (fun (_,i) => l.val-i.val) (fun (v,i) =>
      i.val ≤ l.val ∧ Builds (reduced m) (residue m) p v.val i.val)
    · rintro ⟨v,i⟩ ⟨le,b⟩
      have := b.size
      simp only [arithmetic.ModularPolynomial.subtract_loop.body]
      split
      · have lt : i.val < l.val := by scalar_tac
        apply spec_bind (mCoeff m pos x hx i); rintro a ⟨ha,ea⟩
        apply spec_bind (mCoeff m pos y hy i); rintro c ⟨hc,ec⟩
        apply spec_bind (modSubtract m a c ha hc); rintro z ⟨hz,ez⟩
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hw,hj]; exact b.push hz (by rw [ez,ea,ec,← coeff_sub])
      · have eq : i.val = l.val := by scalar_tac
        simp only [spec_ok]; rwa [eq] at b
    · exact ⟨Nat.zero_le _,start _ _ _⟩
  rw [ex,ey] at loopSpec
  simp [arithmetic.ModularPolynomial.subtract,arithmetic.ModularPolynomial.check_modulus,
    Modulus.Insts.CoreCmpPartialEqModulus.eq,ex,ey,core.result.Result.Insts.CoreOpsTry.branch,lift]
  apply spec_bind loopSpec
  intro w b
  have e := b.finish (by intro i hi; unfold p mVal; rw [coeff_sub,outside _ _ _ (by omega),outside _ _ _ (by omega),sub_zero])
  apply spec_bind (mScan m w b.2.1); intro d cut
  apply spec_bind (shrink _ _ core.clone.CloneU64 0#u64 rfl w b.2.1 d cut)
  rintro v ⟨hv,t,ev⟩
  apply spec_bind (mRaw m v hv t); intro z hz
  simp only [spec_ok]; exact ⟨z,rfl,by rw [ev,e] at hz; exact hz⟩

end Verin.Verified.Poly
