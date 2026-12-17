module
public import Cedar.Verified.Poly.Trim
@[expose] public section
open Aeneas Std Result WP Polynomial cedar_polynomials.univariate.integer cedar_polynomials.univariate.rational
open cedar_arithmetic.integer cedar_arithmetic.rational
namespace Cedar.Verified.Poly

theorem zNew (v : Vec Z) (h : Fits valid v.val) :
    IntegerPolynomial.new v ⦃ zRep (dense value v.val) ⦄ := by
  unfold IntegerPolynomial.new; dsimp only
  apply spec_bind (zscan_vec v h)
  intro n cut
  simp [Integer.ZERO,Integer.small]
  apply spec_bind (shrink value valid Integer.Insts.CoreCloneClone z0 (integer_clone _) v h n cut)
  rintro w ⟨hw,t,e⟩; simp only [spec_ok]; exact ⟨⟨hw,t⟩,e⟩

theorem qNew (v : Vec Q) (h : Fits Normal v.val) :
    RationalPolynomial.new v ⦃ qRep (dense ratValue v.val) ⦄ := by
  unfold RationalPolynomial.new; dsimp only
  apply spec_bind (qscan_vec v h)
  intro n cut
  simp [rat_zero]
  apply spec_bind (shrink ratValue Normal Rational.Insts.CoreCloneClone q0 (qclone _) v h n cut)
  rintro w ⟨hw,t,e⟩; simp only [spec_ok]; exact ⟨⟨hw,t⟩,e⟩

theorem zRaw (v : Vec Z) (h : Fits valid v.val) (t : trimmed value v.val) :
    IntegerPolynomial.from_normalized v ⦃ zRep (dense value v.val) ⦄ := by
  unfold IntegerPolynomial.from_normalized; dsimp only
  apply spec_bind (zscan_vec v h)
  intro n cut
  rw [show n = v.len from UScalar.eq_of_val_eq (cut.full t)]; simp [massert]; exact ⟨⟨h,t⟩,rfl⟩

theorem qRaw (v : Vec Q) (h : Fits Normal v.val) (t : trimmed ratValue v.val) :
    RationalPolynomial.from_normalized v ⦃ qRep (dense ratValue v.val) ⦄ := by
  unfold RationalPolynomial.from_normalized; dsimp only
  apply spec_bind (qscan_vec v h)
  intro n cut
  rw [show n = v.len from UScalar.eq_of_val_eq (cut.full t)]; simp [massert]; exact ⟨⟨h,t⟩,rfl⟩

theorem zZero : IntegerPolynomial.zero ⦃ zRep 0 ⦄ := by
  simp [IntegerPolynomial.zero,zRep,zValid,Fits,trimmed,zVal,dense,part]

theorem qZero : RationalPolynomial.zero ⦃ qRep 0 ⦄ := by
  simp [RationalPolynomial.zero,qRep,qValid,Fits,trimmed,qVal,dense,part]

theorem zConstant (x : Z) (h : valid x) : IntegerPolynomial.constant x ⦃ zRep (C (value x)) ⦄ := by
  unfold IntegerPolynomial.constant
  step as ⟨s,hs⟩
  have e : (alloc.slice.Slice.into_vec s).val = [x] := by rw [hs]; rfl
  simpa [e,dense,part,atD] using zNew (alloc.slice.Slice.into_vec s)
    (by rw [e]; exact Fits.append (xs := []) (by simp [Fits]) h)

theorem qConstant (x : Q) (h : Normal x) : RationalPolynomial.constant x ⦃ qRep (C (ratValue x)) ⦄ := by
  unfold RationalPolynomial.constant
  step as ⟨s,hs⟩
  have e : (alloc.slice.Slice.into_vec s).val = [x] := by rw [hs]; rfl
  simpa [e,dense,part,atD] using qNew (alloc.slice.Slice.into_vec s)
    (by rw [e]; exact Fits.append (xs := []) (by simp [Fits]) h)

theorem zVariable : IntegerPolynomial.variable ⦃ zRep X ⦄ := by
  simp [IntegerPolynomial.variable,Integer.ZERO,Integer.ONE,Integer.small]
  step as ⟨s,hs⟩
  have e : (alloc.slice.Slice.into_vec s).val = [z0,z1] := by rw [hs]; rfl
  simp [zRep,zValid,zVal,e,trimmed,dense,part,atD,z0,z1,value]
  exact Fits.append (xs := [z0]) (a := z1) (P := valid) (Fits.append (a := z0) (xs := []) (by simp [Fits]) trivial) trivial

theorem qOne : represents 1 q1 := by
  simpa [q1,z1,Rational.ONE,Integer.ONE,Integer.small] using rational_one_spec

theorem qVariable : RationalPolynomial.variable ⦃ qRep X ⦄ := by
  simp [RationalPolynomial.variable,rat_zero,Rational.ONE,Integer.ONE,Integer.small]
  step as ⟨s,hs⟩
  have e : (alloc.slice.Slice.into_vec s).val = [q0,q1] := by rw [hs]; rfl
  have z : ratValue q0 = 0 := zero_normal.2
  simp [qRep,qValid,qVal,e,trimmed,dense,part,atD,z,qOne.2]
  exact Fits.append (xs := [q0]) (a := q1) (Fits.append (a := q0) (xs := []) (by simp [Fits]) zero_normal.1) qOne.1

end Cedar.Verified.Poly
