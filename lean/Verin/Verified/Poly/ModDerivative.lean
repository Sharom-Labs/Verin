module
public import Verin.Verified.Poly.ModProduct
public import Verin.Verified.Denormalize

@[expose] public section
open Aeneas Std Result WP Polynomial verin_polynomials univariate.modular verin_number_theory.modular
namespace Verin.Verified.Poly

private theorem reduce_coeff (m : M) (pos : 0 < modulus m) (x : U64) :
    Modulus.reduce m x ⦃ y => reduced m y ∧ residue m y = residue m x ⦄ := by
  unfold Modulus.reduce
  have mp : 0 < m.value.val := pos
  step as ⟨y,hy⟩
  exact ⟨by unfold reduced; rw [hy]; exact Nat.mod_lt _ mp,
    by simp [residue,hy,← show modulus m = m.value.val from rfl,ZMod.natCast_mod]⟩

private theorem multiply_coeff (m : M) (pos : 0 < modulus m) (x y : U64) :
    Modulus.multiply m x y ⦃ z => reduced m z ∧ residue m z = residue m x * residue m y ⦄ := by
  unfold Modulus.multiply
  step as ⟨a,ea⟩; step as ⟨b,eb⟩
  have room := accRoom x y
  have prod : a.val*b.val ≤ U128.max := by rw [ea,eb,widen,widen]; omega
  step as ⟨s,es⟩; step as ⟨w,ew⟩
  have ew' : w.val = modulus m := by rw [ew,widen]
  have wp : 0 < w.val := by rwa [ew']
  step as ⟨t,et⟩
  have small : t.val < modulus m := by rw [et,ew']; exact Nat.mod_lt _ pos
  have tiny : t.val < 2^64 := by unfold modulus at small; scalar_tac
  simp only [reduced,residue,narrow _ tiny]
  refine ⟨small,?_⟩
  rw [et,ew',ZMod.natCast_mod,es,ea,eb,widen,widen,Nat.cast_mul]

/-- The extracted formal derivative over the residue ring, including
normalization when some nonzero coefficients vanish in the characteristic. -/
theorem mDerivative (x : MP) (m : M) (pos : 0 < modulus m) (ex : x.modulus = m) :
    arithmetic.ModularPolynomial.derivative x ⦃ mRep m (derivative (mVal m x)) ⦄ := by
  unfold arithmetic.ModularPolynomial.derivative
  dsimp only
  rw [ex]
  split
  · have short : x.coefficients.val.length ≤ 1 := by scalar_tac
    have zero : derivative (mVal m x) = 0 := by
      ext i; rw [coeff_derivative,mVal,outside _ _ _ (by omega),zero_mul,coeff_zero]
    rw [zero]
    simp [ModularPolynomial.zero,mRep,mVal,Fits,trimmed,dense,part]
  have len : 1 < x.coefficients.val.length := by scalar_tac
  step as ⟨l,hl⟩
  apply spec_bind (k := fun out => do
    let n ← normalized_length out.deref
    let v ← alloc.vec.Vec.resize core.clone.CloneU64 out n 0#u64
    ModularPolynomial.from_normalized m v)
    (Pₘ := fun out => Fits (reduced m) out.val ∧ dense (residue m) out.val = derivative (mVal m x))
  · unfold arithmetic.ModularPolynomial.derivative_loop
    apply loop.spec_decr_nat (fun (_,i) => x.coefficients.val.length-i.val) (fun (v,i) =>
      1 ≤ i.val ∧ i.val ≤ x.coefficients.val.length ∧
        Builds (reduced m) (residue m) (derivative (mVal m x)) v.val (i.val-1))
    · rintro ⟨v,i⟩ ⟨lo,le,b⟩
      have := b.size
      simp only [arithmetic.ModularPolynomial.derivative_loop.body]
      split
      · have lt : i.val < x.coefficients.val.length := by scalar_tac
        simp only [lift,bind_ok]
        apply spec_bind (reduce_coeff m pos (UScalar.cast .U64 i))
        rintro p ⟨_,ep⟩
        step as ⟨a,ea⟩
        apply spec_bind (multiply_coeff m pos a p)
        rintro d ⟨hd,ed⟩
        step as ⟨w,hw⟩; step as ⟨j,hj⟩
        refine ⟨by omega,by omega,?_,by omega⟩
        rw [hw,show j.val-1 = i.val-1+1 by omega]
        apply b.push hd
        rw [coeff_derivative,mVal,Nat.sub_add_cancel lo,inside _ _ _ lt,ed,ea,ep]
        simp only [residue,usize64]

        rw [← Nat.cast_add_one,Nat.sub_add_cancel lo]
      · have eq : i.val = x.coefficients.val.length := by scalar_tac
        rw [eq] at b
        have e := b.finish (by intro k hk; rw [coeff_derivative,mVal,outside _ _ _ (by omega),zero_mul])
        simp only [spec_ok]; exact ⟨b.2.1,e⟩
    · exact ⟨by decide,by scalar_tac,start _ _ _⟩
  · rintro v ⟨hv,eq⟩
    apply spec_bind (mScan m v hv); intro n cut
    apply spec_bind (shrink _ _ core.clone.CloneU64 0#u64 rfl v hv n cut)
    rintro z ⟨hz,t,ez⟩
    rw [← eq,← ez]
    exact mRaw m z hz t

end Verin.Verified.Poly
